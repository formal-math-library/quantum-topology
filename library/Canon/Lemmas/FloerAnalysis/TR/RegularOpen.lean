/-
Surjectivity of bounded maps with complemented kernels is open.
-/
import Canon.Lemmas.FloerAnalysis.SS.Straightening
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Regularity is open

A surjective bounded map of Banach spaces with complemented kernel has a neighbourhood of
surjective maps.

## Main results

* `FloerAnalysis.eventually_surjective_of_closedComplemented`: surjectivity is open.
-/

open Filter
open scoped Topology

noncomputable section

namespace FloerAnalysis

/-- The maps near a surjective one with complemented kernel are surjective. -/
theorem eventually_surjective_of_closedComplemented {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {T : X →L[ℝ] Y} (hT : Function.Surjective T) (hker : T.ker.ClosedComplemented) :
    ∀ᶠ T' : X →L[ℝ] Y in 𝓝 T, Function.Surjective T' := by
  obtain ⟨e, he, -⟩ := exists_kerProdEquiv T (LinearMap.range_eq_top.2 hT) hker
  set R : Y →L[ℝ] X :=
    (e.symm : Y × T.ker →L[ℝ] X).comp (ContinuousLinearMap.inl ℝ Y T.ker)
  have hR : T.comp R = ContinuousLinearMap.id ℝ Y := by
    ext z
    simp [R, ← he]
  have hc : Continuous fun T' : X →L[ℝ] Y => T'.comp R :=
    ((ContinuousLinearMap.compL ℝ Y X Y).flip R).continuous
  have hunit : ∀ᶠ T' in 𝓝 T, IsUnit (T'.comp R) :=
    hc.continuousAt.eventually (Units.isOpen.mem_nhds (x := T.comp R)
      (by rw [hR]; exact isUnit_one))
  filter_upwards [hunit] with T' hu z
  obtain ⟨g, hg⟩ := hu.exists_right_inv
  exact ⟨R (g z), DFunLike.congr_fun hg z⟩

end FloerAnalysis
