import Mathlib
import Theorems.PappusCentroidTheorem.A
import Theorems.PappusCentroidTheorem.B

namespace TuriMath.PappusCentroidTheorem

open MeasureTheory Real

/-- The two definitions of the solid agree (both are the set of rotated points). -/
lemma solid_eq (F : Set (ℝ × ℝ)) : A.solid F = B.solid F := rfl

lemma area_eq (F : Set (ℝ × ℝ)) : A.area F = B.area F := rfl

/-- The distance of A's centroid to the axis is B's `|centroidX|`. -/
lemma dist_eq (F : Set (ℝ × ℝ)) (hF : MeasurableSet F) (hb : Bornology.IsBounded F)
    (hv : 0 < MeasureTheory.volume F) :
    A.distToAxis (A.centroid F) = |B.centroidX F| := by
  have hfin : MeasureTheory.volume F < ⊤ := hb.measure_lt_top
  have hint : IntegrableOn (fun q : ℝ × ℝ => q) F := by
    obtain ⟨C, hC⟩ := hb.exists_norm_le
    refine Measure.integrableOn_of_bounded (M := C) hfin.ne ?_ ?_
    · exact aestronglyMeasurable_id
    · exact (ae_restrict_iff' hF).2 (Filter.Eventually.of_forall hC)
  have h1 : (∫ q in F, q).1 = ∫ q in F, q.1 :=
    (ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.fst ℝ ℝ ℝ) hint).symm
  simp only [A.distToAxis, A.centroid, B.centroidX, Prod.smul_fst, smul_eq_mul, h1,
    one_div]
  rfl

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro h F hF hb hv hx
    have := h F hF hb hv hx
    rw [solid_eq, area_eq] at this
    rw [B.centroidPath, ← dist_eq F hF hb hv]
    exact this
  · intro h F hF hb hv hx
    have := h F hF hb hv hx
    rw [← solid_eq, ← area_eq] at this
    rw [this, B.centroidPath, dist_eq F hF hb hv]

end TuriMath.PappusCentroidTheorem
