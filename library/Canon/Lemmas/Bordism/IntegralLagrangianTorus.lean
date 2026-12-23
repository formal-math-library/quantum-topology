/-
Lagrangian subgroups of the torus and of the disjoint union of two tori.
-/
import Canon.Bordism.IntegralLagrangian
import Canon.Lemmas.Bordism.ComponentLagrangian
import Mathlib.Topology.Separation.Connected

/-!
# Lagrangian subgroups of the torus

The subgroups of the first integral cohomology of the torus `ℝ² / ℤ²` spanned by a primitive
class are Lagrangian in the sense of `BordismB.ClosedOrientedManifold.IsCupLagrangian`, and
in the disjoint union of two tori the subgroup of the classes with the same first period and
opposite second periods on the two tori is not.
-/

open AlgebraicTopology Manifold.FlatTorus

namespace BordismB

/-- On a connected surface, a subgroup which is maximal among the subgroups on which the cup
product pairing vanishes is a Lagrangian subgroup. -/
theorem ClosedOrientedManifold.IsCupLagrangian.of_isLagrangianB
    {S : ClosedOrientedManifold 2} [PreconnectedSpace S.carrier]
    {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
    {L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
    (hβ : S.IsCupPairing (p := 1) (q := 1) ℤ β) (hL : β.IsLagrangianB L) :
    S.IsCupLagrangian L :=
  ⟨β, hβ, (singularCohomologyB.iSup_inf_ker_and_isLagrangianB_restrict_iff β L).2 hL⟩

/-- The subgroup spanned by a primitive class of the torus is a Lagrangian subgroup. -/
theorem isIntegralLagrangian_flatTorus_span_singleton
    {v : singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1}
    (h : IsCoprime (periodOne ℤ v) (periodTwo ℤ v)) :
    flatTorus.IsCupLagrangian (Submodule.span ℤ {v}) := by
  have : ConnectedSpace flatTorus.carrier := connectedSpace_two
  exact ClosedOrientedManifold.IsCupLagrangian.of_isLagrangianB (S := flatTorus)
    (ClosedOrientedManifold.isCupPairing_flatTorus_periodForm ℤ)
    (isLagrangian_periodForm_span_singleton_of_isCoprime h)

/-- The subgroup spanned by the second winding class of the torus, the class dual to the first
circle, is a Lagrangian subgroup. -/
theorem isIntegralLagrangian_flatTorus_span_windingClassTwo :
    flatTorus.IsCupLagrangian (Submodule.span ℤ {windingClassTwo ℤ}) :=
  isIntegralLagrangian_flatTorus_span_singleton (by
    rw [periodOne_windingClassTwo, periodTwo_windingClassTwo]
    exact isCoprime_zero_left.2 isUnit_one)

/-- In the disjoint union of two tori, the subgroup of the classes with the same first period
and opposite second periods on the two tori is not a Lagrangian subgroup: it is not the sum of
its parts in the summands of the two components. -/
theorem not_isIntegralLagrangian_sum_flatTorus_ker_inf_ker :
    ¬ (flatTorus.sum flatTorus).IsCupLagrangian
      (LinearMap.ker
          (periodOne ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
              (ContinuousMap.sumInl : C(Manifold.FlatTorus 2, _)) -
            periodOne ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
              (ContinuousMap.sumInr : C(Manifold.FlatTorus 2, _))) ⊓
        LinearMap.ker
          (periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
              (ContinuousMap.sumInl : C(Manifold.FlatTorus 2, _)) +
            periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
              (ContinuousMap.sumInr : C(Manifold.FlatTorus 2, _)))) :=
  fun ⟨_, _, h, _⟩ => ker_inf_ker_ne_iSup_inf_ker h

end BordismB

namespace Manifold.FlatTorus

/-- The first coordinate vector of the plane is not zero. -/
theorem single_zero_one_ne_zero : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := fun h => by
  have h0 := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x.ofLp) h) 0
  simp at h0

/-- The torus `ℝ² / ℤ²` has infinitely many points. -/
theorem infinite_two : Infinite (FlatTorus 2) := by
  have := connectedSpace_two
  have : Nontrivial (FlatTorus 2) := by
    refine ⟨proj 0, proj (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)), fun h => ?_⟩
    obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 h 0
    have h2 : (1 / 2 : ℝ) = n := by simpa using hn
    have h3 : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      push_cast
      linarith
    have h4 : 2 * n = 1 := by exact_mod_cast h3
    omega
  exact PreconnectedSpace.infinite

end Manifold.FlatTorus
