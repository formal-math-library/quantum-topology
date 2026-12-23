/-
Marked tori: the flat torus with marked points, one ray and a Lagrangian subgroup.
-/
import Canon.Bordism.MarkedSurface
import Canon.Lemmas.Bordism.IntegralLagrangianTorus

/-!
# Marked tori

The torus `ℝ² / ℤ²` with a finite set of marked points, the ray of one vector of the plane at
each of them and a Lagrangian subgroup is a marked surface; these marked surfaces are the
models on which the morphisms of marked surfaces are tested.

* `BordismB.MarkedSurface.markedTorus P hv hL`: the torus marked at the points of `P` with the
  ray of `v`, and with the Lagrangian subgroup `L`.
* `BordismB.isIntegralLagrangian_flatTorus_span_windingClassOne`: the subgroup spanned by the
  first winding class is Lagrangian;
  `BordismB.span_windingClassTwo_ne_span_windingClassOne`: it is not the subgroup spanned by
  the second winding class.
-/

open AlgebraicTopology

noncomputable section

namespace BordismB

open Manifold.FlatTorus

/-- The torus `ℝ² / ℤ²` with its standard orientation, marked at the points of the finite set
`P` with the ray of the non-zero vector `v` at each of them, and with the Lagrangian subgroup
`L`. -/
def MarkedSurface.markedTorus (P : Finset (Manifold.FlatTorus 2))
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    {L : Submodule ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)}
    (hL : flatTorus.IsCupLagrangian L) : MarkedSurface :=
  ⟨flatTorus, P, fun _ => rayOfNeZero ℝ v hv, L, hL⟩

/-- The subgroup spanned by the first winding class of the torus is a Lagrangian subgroup. -/
theorem isIntegralLagrangian_flatTorus_span_windingClassOne :
    flatTorus.IsCupLagrangian (Submodule.span ℤ {windingClassOne ℤ}) :=
  isIntegralLagrangian_flatTorus_span_singleton (by
    rw [periodOne_windingClassOne, periodTwo_windingClassOne]
    exact isCoprime_zero_right.2 isUnit_one)

/-- The subgroups spanned by the two winding classes of the torus are different. -/
theorem span_windingClassTwo_ne_span_windingClassOne :
    Submodule.span ℤ {windingClassTwo ℤ} ≠ Submodule.span ℤ {windingClassOne ℤ} := fun h => by
  have h1 : windingClassOne ℤ ∈ Submodule.span ℤ {windingClassTwo ℤ} := by
    rw [h]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
  have h2 := congrArg (periodOne ℤ) hc
  rw [map_smul, periodOne_windingClassTwo, periodOne_windingClassOne, smul_zero] at h2
  exact zero_ne_one h2

end BordismB
