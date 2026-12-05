import Mathlib
import Theorems.PappusCentroidTheorem.A
import Theorems.PappusCentroidTheorem.Equiv

namespace TuriMath.PappusCentroidTheorem

open MeasureTheory Real Set

/-- With `F ⊆ {x ≥ 0}` the solid is the set of points whose cylindrical coordinates `(r, z)` lie in `F`. -/
lemma solid_eq_preimage (F : Set (ℝ × ℝ)) (hx : ∀ q ∈ F, 0 ≤ q.1) :
    A.solid F = {p : ℝ × ℝ × ℝ | (√(p.1 ^ 2 + p.2.1 ^ 2), p.2.2) ∈ F} := by
  ext ⟨a, b, z⟩
  simp only [A.solid, mem_setOf_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x, w⟩, hq, θ, rfl, rfl, rfl⟩
    have h0 := hx _ hq
    have : √((x * cos θ) ^ 2 + (x * sin θ) ^ 2) = x := by
      have : (x * cos θ) ^ 2 + (x * sin θ) ^ 2 = x ^ 2 := by
        nlinarith [cos_sq_add_sin_sq θ]
      rw [this, Real.sqrt_sq h0]
    simpa [this] using hq
  · intro h
    refine ⟨(√(a ^ 2 + b ^ 2), z), h, Complex.arg ⟨a, b⟩, ?_⟩
    have h1 := Complex.norm_mul_cos_arg (⟨a, b⟩ : ℂ)
    have h2 := Complex.norm_mul_sin_arg (⟨a, b⟩ : ℂ)
    have hn : ‖(⟨a, b⟩ : ℂ)‖ = √(a ^ 2 + b ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_mk]; congr 1; ring
    simp only [Complex.re, Complex.im] at h1 h2
    rw [hn] at h1 h2
    exact ⟨h1.symm, h2.symm, rfl⟩


/-- Slice measure. -/
noncomputable def g (F : Set (ℝ × ℝ)) (r : ℝ) : ENNReal := volume (Prod.mk r ⁻¹' F)

lemma measurable_g {F : Set (ℝ × ℝ)} (hF : MeasurableSet F) : Measurable (g F) :=
  measurable_measure_prodMk_left hF

lemma volume_preimage_cyl {F : Set (ℝ × ℝ)} (hF : MeasurableSet F) :
    volume {p : ℝ × ℝ × ℝ | (√(p.1 ^ 2 + p.2.1 ^ 2), p.2.2) ∈ F} =
      ∫⁻ p : ℝ × ℝ, g F (√(p.1 ^ 2 + p.2 ^ 2)) := by
  set S' : Set ((ℝ × ℝ) × ℝ) := {q | (√(q.1.1 ^ 2 + q.1.2 ^ 2), q.2) ∈ F} with hS'
  have hm : Measurable (fun q : (ℝ × ℝ) × ℝ => (√(q.1.1 ^ 2 + q.1.2 ^ 2), q.2)) := by fun_prop
  have hS'm : MeasurableSet S' := hm hF
  have : {p : ℝ × ℝ × ℝ | (√(p.1 ^ 2 + p.2.1 ^ 2), p.2.2) ∈ F} =
      (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)).symm ⁻¹' S' := rfl
  rw [this, (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)).symm.measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_apply hS'm]
  rfl

lemma lintegral_polar {F : Set (ℝ × ℝ)} (hF : MeasurableSet F) :
    ∫⁻ p : ℝ × ℝ, g F (√(p.1 ^ 2 + p.2 ^ 2)) =
      ENNReal.ofReal (2 * π) * ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * g F r := by
  rw [← lintegral_comp_polarCoord_symm]
  have hT : polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-π) π := rfl
  have : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • g F (√((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)) = ENNReal.ofReal p.1 * g F p.1 := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    simp only [polarCoord_symm_apply, smul_eq_mul]
    have : (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 = p.1 ^ 2 := by nlinarith [cos_sq_add_sin_sq p.2]
    rw [this, Real.sqrt_sq hp1.le]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet this, hT,
    Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ (by
      exact ((ENNReal.measurable_ofReal.comp measurable_fst).mul
        ((measurable_g hF).comp measurable_fst)).aemeasurable)]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioo]
  rw [← lintegral_const_mul' _ _ (by simp [ENNReal.mul_eq_top])]
  congr 1
  ext r
  rw [mul_comm]
  congr 2
  rw [show π - -π = 2 * π by ring]


lemma lintegral_x {F : Set (ℝ × ℝ)} (hF : MeasurableSet F) :
    ∫⁻ q in F, ENNReal.ofReal q.1 = ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * g F r := by
  have hm : Measurable (F.indicator fun q : ℝ × ℝ => ENNReal.ofReal q.1) :=
    (by fun_prop : Measurable fun q : ℝ × ℝ => ENNReal.ofReal q.1).indicator hF
  rw [← lintegral_indicator hF, Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  have h1 : ∀ x : ℝ, ∫⁻ z : ℝ, F.indicator (fun q : ℝ × ℝ => ENNReal.ofReal q.1) (x, z) =
      ENNReal.ofReal x * g F x := by
    intro x
    have : ∀ z, F.indicator (fun q : ℝ × ℝ => ENNReal.ofReal q.1) (x, z) =
        (Prod.mk x ⁻¹' F).indicator (fun _ => ENNReal.ofReal x) z := by
      intro z; by_cases h : (x, z) ∈ F <;> simp [h, indicator]
    simp_rw [this]
    rw [lintegral_indicator_const (measurable_prodMk_left hF)]
    rfl
  simp_rw [h1]
  rw [← lintegral_indicator measurableSet_Ioi]
  congr 1; ext r
  by_cases h : 0 < r
  · simp [h]
  · simp [h, ENNReal.ofReal_of_nonpos (not_lt.1 h)]

theorem main : A.Statement := by
  intro F hF hb hv hx
  have hfin : volume F < ⊤ := hb.measure_lt_top
  have hint : IntegrableOn (fun q : ℝ × ℝ => q.1) F := by
    obtain ⟨C, hC⟩ := hb.exists_norm_le
    refine Measure.integrableOn_of_bounded (M := C) hfin.ne ?_ ?_
    · exact measurable_fst.aestronglyMeasurable
    · exact (ae_restrict_iff' hF).2 (Filter.Eventually.of_forall fun q hq =>
        (norm_fst_le q).trans (hC q hq))
  have hApos : 0 < A.area F := ENNReal.toReal_pos hv.ne' hfin.ne
  have hI : 0 ≤ ∫ q in F, q.1 :=
    setIntegral_nonneg hF fun q hq => hx q hq
  have hd := dist_eq F hF hb hv
  have hc : |B.centroidX F| = (A.area F)⁻¹ * ∫ q in F, q.1 := by
    rw [B.centroidX, abs_of_nonneg (mul_nonneg (by rw [one_div]; exact inv_nonneg.2 hApos.le) hI)]
    simp [A.area, B.area]
  rw [hd, hc]
  have e1 : A.area F * (2 * π * ((A.area F)⁻¹ * ∫ q in F, q.1)) = 2 * π * ∫ q in F, q.1 := by
    field_simp
  rw [e1, solid_eq_preimage F hx, volume_preimage_cyl hF, lintegral_polar hF,
    ← lintegral_x hF,
    ENNReal.ofReal_mul (p := 2 * π) (q := ∫ q in F, q.1) (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' hF).2 (Filter.Eventually.of_forall hx))]

end TuriMath.PappusCentroidTheorem
