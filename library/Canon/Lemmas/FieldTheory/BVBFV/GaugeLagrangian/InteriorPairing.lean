/-
Smooth forms on a manifold with boundary are detected by the relative forms.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GaugeLagrangian.KernelPairing
import Canon.Lemmas.FieldTheory.BVBFV.CohomologyPairing
import Canon.Lemmas.Manifold.Integral.InteriorTests
import Canon.Lemmas.Manifold.Integral.WedgeNondegenerate

/-!
# The pairing detects forms in the interior

A smooth form on a compact oriented manifold with boundary is zero at the interior points if its
products with all the forms which vanish on a given part of the boundary have integral zero.

## Main results

* `BVBFV.apply_eq_zero_of_forall_wedgeIntegral`
-/

open Set Filter Module Manifold Manifold.LocalCohomology
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {p q : ℕ}

/-- **A smooth form which pairs to zero with all forms vanishing on a part of the boundary is zero
at the interior points.** -/
theorem apply_eq_zero_of_forall_wedgeIntegral (h : q + p = n + 1) {θ : P.PointForm p}
    (hθ : IsSmoothForm (𝓡∂ (n + 1)) θ) (s : Set P.N)
    (hz : ∀ κ ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q, P.wedgeIntegral κ θ = 0) {x : P.M}
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) : θ x = 0 := by
  by_contra hne
  have hk : q + p = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rwa [finrank_euclideanSpace_fin]
  obtain ⟨a, ha⟩ := WedgeAlgebra.exists_wedgeAt_ne_zero hk
    (b := show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ from θ x) hne
  set U : Set P.M := (extChartAt (𝓡∂ (n + 1)) x).source ∩ (range P.incl)ᶜ
  have hrange : IsClosed (range P.incl) := (isCompact_range P.incl_spec.1.continuous).isClosed
  have hU : IsOpen U := (isOpen_extChartAt_source x).inter hrange.isOpen_compl
  have hxU : x ∈ U := ⟨mem_extChartAt_source x, fun h => by
    rw [P.incl_spec.2.1] at h
    exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint x).1 h hx⟩
  have hη : chartForm (𝓡∂ (n + 1)) x (fun _ => a) ∈
      smoothFormsOn (tangentialZero (P.incl '' s)) U q := fun y hy =>
    ⟨contDiffWithinAt_chartForm hy.1 contDiffWithinAt_const,
      fun h => absurd (image_subset_range _ _ h) hy.2⟩
  obtain ⟨κ, hκ, W, -, hxW, -, heq⟩ :=
    exists_global_eqOn hU isCompact_singleton (singleton_subset_iff.2 hxU) hη
  have hκx : κ x = a := (heq x (hxW rfl)).trans (ContinuousAlternatingMap.ext fun u =>
    congrArg a (funext fun i => tangentCoordChange_self (I := 𝓡∂ (n + 1)) (v := u i)
      (mem_extChartAt_source x)))
  have hmem := fun κ : P.PointForm q =>
    mem_relativeForms_iff (η := κ) P.smooth_incl P.incl_spec.2.1.subset P.incl_spec.2.2 s
  have hT : wedgeForms κ θ x = 0 :=
    apply_eq_zero_of_forall_integral_fun_smul P.orientation hk
      (WedgeAlgebra.isSmoothForm_wedgeForms ((hmem κ).2 hκ).1 hθ)
      (ModelWithCorners.isInteriorPoint_iff.1 hx) fun g hg => Eq.trans
        (congrArg _ (funext fun y => (WedgeAlgebra.wedgeAt_smul_left
          (E := EuclideanSpace ℝ (Fin (n + 1))) (g y) (κ y) (θ y)).symm))
        (hz (fun y => g y • κ y) ((hmem _).2 (fun_smul_mem_smoothFormsOn hg hκ)))
  refine ha ?_
  rw [← hκx]
  exact hT

end BVBFV
