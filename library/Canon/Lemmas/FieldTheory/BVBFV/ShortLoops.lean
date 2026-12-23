/-
When the graphs with a short loop drop out of the master equation.
-/
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation
import Canon.Lemmas.QuantisationTheory.BVBFV.ShortLoops.Remainder

/-!
# The condition on short loops

An edge from a vertex to itself is felt in the master equation only through the differential of its
form, the top form `∑ ± χ ∧ χ'` of the residual fields.  Short loops contribute zero exactly when
at every point this top form vanishes or the target satisfies there the unimodularity relation in
degree zero, and then the graphs with a short loop drop out of the Laplacian of the state.

## Main results

* `BVBFV.shortLoopsContributeZero_iff`: the condition, point by point.
* `BVBFV.ShortLoopsContributeZero.sum_loopRemainder`: what it says about the graphs.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} {ι : Type} [Fintype ι] [DecidableEq ι] {V : Interaction n M ι} {G : GaugeData n M N}

/-- **Short loops contribute zero** exactly when at every point either the differential of the
form of a short loop vanishes, whatever the interaction, or the interaction satisfies the
unimodularity relation in degree zero. -/
theorem shortLoopsContributeZero_iff :
    ShortLoopsContributeZero V G ↔ ∀ x : M, (∀ u, shortLoopDifferential G x u = 0) ∨
      ∀ w, V.loopCoefficient w x (![] : Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
  refine ⟨fun h x => or_iff_not_imp_left.2 fun hx w => ?_, fun h w x u => ?_⟩
  · obtain ⟨u, hu⟩ := not_forall.1 hx
    exact (mul_eq_zero.1 (h w x u)).resolve_right hu
  · rcases h x with h | h
    · exact mul_eq_zero_of_right _ (h u)
    · exact mul_eq_zero_of_left (h w) _

open Classical in
/-- Where short loops contribute zero, the graphs with a short loop, which the Laplacian leaves on
the state, add up to zero at every order and for all fields on the boundary. -/
theorem ShortLoopsContributeZero.sum_loopRemainder [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M]
    [CompactSpace M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
    {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}
    (h : ShortLoopsContributeZero V G) (hdeg : ∀ r, G.deg r ≤ n + 1)
    (hconv : FeynmanStateConverges V G oM oN) (K : ℕ) (e : ℤ) (l : List (G.variables ι).Point) :
    ∑ r, hbarMonomial ((laplacianSign G r : ℤ) : ℂ) e * loopRemainder V l oM oN K r = 0 := by
  refine QuantisationTheory.BVBFV.sum_laplacianSign_loopRemainder_eq_zero (fun w x u => ?_) hdeg
    hconv K e
  have := h w x u
  rwa [Subsingleton.elim (![] : Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) fun i => i.elim0] at this

end BVBFV
