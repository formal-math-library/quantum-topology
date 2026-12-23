import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifting maps of standard simplices through covering maps

A standard simplex is convex, hence simply connected and locally path connected, so every
continuous map from it to the base of a surjective covering map lifts to the total space
(`IsCoveringMap.exists_stdSimplex_lift`).  For the quotient map of a free and properly
discontinuous action of a group `G`, two lifts of one map differ by an element of `G`
(`IsQuotientCoveringMap.exists_smul_eq_of_stdSimplex_lifts`), and a lift of a constant map is
constant (`IsCoveringMap.stdSimplex_lift_const`).
-/

open Topology

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
  {ι : Type*} [Fintype ι] [Nonempty ι]

namespace IsCoveringMap

/-- Every continuous map from a standard simplex to the base of a surjective covering map lifts
to the total space. -/
theorem exists_stdSimplex_lift (cov : IsCoveringMap p) (hp : Function.Surjective p)
    (f : C(stdSimplex ℝ ι, X)) : ∃ F : C(stdSimplex ℝ ι, E), ∀ s, p (F s) = f s := by
  obtain ⟨a₀⟩ := (inferInstance : Nonempty (stdSimplex ℝ ι))
  have : ContractibleSpace (stdSimplex ℝ ι) :=
    (convex_stdSimplex ℝ ι).contractibleSpace ⟨a₀.1, a₀.2⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ ι) :=
    (convex_stdSimplex ℝ ι).locallyPathConnectedSpace
  obtain ⟨e₀, he⟩ := hp (f a₀)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts f a₀ e₀ he
  exact ⟨F, fun s => congrFun hF s⟩

/-- A lift of a constant map from a standard simplex through a covering map is constant. -/
theorem stdSimplex_lift_const (cov : IsCoveringMap p) (F : C(stdSimplex ℝ ι, E))
    (h : ∀ s t, p (F s) = p (F t)) (s t : stdSimplex ℝ ι) : F s = F t :=
  cov.const_of_comp F.continuous h s t

end IsCoveringMap

namespace IsQuotientCoveringMap

variable {G : Type*} [Group G] [MulAction G E]

/-- Two lifts of one map from a standard simplex through the quotient map of a free and properly
discontinuous group action differ by an element of the group. -/
theorem exists_smul_eq_of_stdSimplex_lifts (hp : IsQuotientCoveringMap p G)
    {F F' : C(stdSimplex ℝ ι, E)} (h : ∀ s, p (F' s) = p (F s)) :
    ∃ g : G, ∀ s, F' s = g • F s := by
  obtain ⟨a₀⟩ := (inferInstance : Nonempty (stdSimplex ℝ ι))
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 (h a₀)
  have := hp.toContinuousConstSMul
  have key : (F' : stdSimplex ℝ ι → E) = fun s => g • F s :=
    hp.isCoveringMap.eq_of_comp_eq F'.continuous ((continuous_const_smul g).comp F.continuous)
      (funext fun s => by
        change p (F' s) = p (g • F s)
        rw [h s, hp.map_smul]) a₀ hg.symm
  exact ⟨g, fun s => congrFun key s⟩

end IsQuotientCoveringMap
