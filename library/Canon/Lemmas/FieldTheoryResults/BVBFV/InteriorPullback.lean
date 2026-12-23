/-
A form on pairs of points pulled back to two points of a collapse in the bulk.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.InteriorEdges

/-!
# Pairs of points of a collapse in the bulk

* `FieldTheoryResults.BVBFV.eventually_pullback_interiorPoints`: the pull-back of a form on pairs of points to
  two points of a collapse, in terms of the differentials of the two points.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n j : ℕ} {P : PolarisedManifold n}

/-- A form on pairs pulled back to two points of a collapse. -/
theorem eventually_pullback_interiorPoints {q : ℕ} (η : P.PairForm q) {x : P.M}
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) (ε : ℝ) (u : ConfigurationVector n j 1)
    (a b : Fin (j + 2)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ
        from η (interiorPoints x ε t (0, u) a, interiorPoints x ε t (0, u) b)
        ).compContinuousLinearMap
        ((show InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv 𝓘(ℝ, InteriorSpace n j) (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z a)
            (0, u)).prod
        (show InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv 𝓘(ℝ, InteriorSpace n j) (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z b)
            (0, u))) =
      Manifold.pullback 𝓘(ℝ, InteriorSpace n j) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (fun z => (interiorPoints x ε t z a, interiorPoints x ε t z b)) η (0, u) := by
  have hx' : extChartAt (𝓡∂ (n + 1)) x x ∈ interior (extChartAt (𝓡∂ (n + 1)) x).target :=
    (ModelWithCorners.isInteriorPoint_iff).1 hx
  have hlim : ∀ v : Fin (j + 2), Tendsto (fun t : ℝ => extChartAt (𝓡∂ (n + 1)) x x +
      (0 : EuclideanSpace ℝ (Fin (n + 1))) + t • interiorRelative ε u v) (𝓝[>] 0)
      (𝓝 (extChartAt (𝓡∂ (n + 1)) x x)) := fun v =>
    ((by fun_prop : Continuous fun t : ℝ => extChartAt (𝓡∂ (n + 1)) x x +
      (0 : EuclideanSpace ℝ (Fin (n + 1))) + t • interiorRelative ε u v).tendsto' 0 _
        (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [eventually_all.2 fun v => (hlim v).eventually (isOpen_interior.mem_nhds hx')]
    with t ht
  have hd : ∀ v, MDifferentiableAt 𝓘(ℝ, InteriorSpace n j) (𝓡∂ (n + 1))
      (fun z => interiorPoints x ε t z v) (0, u) := fun v => by
    have hr : ∀ z : InteriorSpace n j, HasFDerivAt (fun z : InteriorSpace n j =>
        interiorRelative ε z.2 v)
        ((interiorRelativeDeriv v).comp (ContinuousLinearMap.snd ℝ _ _)) z := fun z =>
      (hasFDerivAt_interiorRelative ε z.2 v).comp z hasFDerivAt_snd
    have hg : HasFDerivAt (fun z : InteriorSpace n j =>
        extChartAt (𝓡∂ (n + 1)) x x + z.1 + t • interiorRelative ε z.2 v)
        (ContinuousLinearMap.fst ℝ _ _ +
          t • (interiorRelativeDeriv v).comp (ContinuousLinearMap.snd ℝ _ _)) (0, u) :=
      ((hasFDerivAt_fst).const_add _).add ((hr _).const_smul t)
    exact (mfderiv_eq_of_eventuallyEq (x₀ := x) hg.differentiableAt
      (hg.continuousAt.eventually (mem_interior_iff_mem_nhds.1 (ht v))) EventuallyEq.rfl).1
  rw [Manifold.pullback, mfderiv_prodMk (hd a) (hd b)]
  rfl

end FieldTheoryResults.BVBFV

end
