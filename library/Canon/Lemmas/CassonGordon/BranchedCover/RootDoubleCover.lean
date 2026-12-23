/-
The double root cover as a double branched covering.
-/
import Canon.Lemmas.BranchedCover.Homeomorph
import Canon.Lemmas.BranchedCover.SqrtCover
import Canon.Lemmas.CassonGordon.BranchedCover.RootCover

/-!
# The double root cover is a double branched covering

The double root cover of a knot is the space of square roots of the function that cuts out the
knot, and in the base charts this function is a multiple of the complex coordinate.  So its
projection is a double covering branched along the knot.

## Main results

* `Knot.CutOut.isDoubleBranchedCover_proj`.
-/

open Set Metric
open scoped Manifold

noncomputable section

namespace Knot.CutOut

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (C : CutOut K)

/-- **The double root cover is a double covering branched along the knot.** -/
theorem isDoubleBranchedCover_proj : Manifold3.IsDoubleBranchedCover (C.proj 2) K.carrier := by
  let F : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ := fun y => C.g y
  have hF : Continuous F := C.contDiff.continuous.comp continuous_subtype_val
  have hB : F ⁻¹' {0} = K.carrier := Set.ext fun y => C.zero_iff y
  let e : C.rootCover 2 ≃ₜ {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℂ // F q.1 = q.2 ^ 2} :=
    { toFun := fun q => ⟨(C.proj 2 q, q.1.2), (C.snd_pow 2 q).symm⟩
      invFun := fun q => ⟨((q.1.1 : EuclideanSpace ℝ (Fin 4)), q.1.2),
        (C.mem_rootCover 2).2 ⟨q.1.1.2, q.2.symm⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((C.continuous_proj 2).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp (continuous_fst.comp
        continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _ }
  rw [← hB]
  refine BranchedCover.isDoubleBranchedCover_comp_homeomorph
    (BranchedCover.isDoubleBranchedCover_sqrt hF fun b hb => ?_) e
  obtain ⟨t, rfl⟩ := C.exists_eq_core ((C.zero_iff b).1 hb)
  exact ⟨(C.baseChart t).toOpenPartialHomeomorph, fun _ => 1 / 4,
    (C.core_mem_baseChart_source t).1, continuousOn_const, fun x _ => ⟨by norm_num, by
      show C.g x = (C.baseChart t x).1 * (1 / 4)
      rw [C.baseChart_fst]
      ring⟩⟩

end Knot.CutOut
