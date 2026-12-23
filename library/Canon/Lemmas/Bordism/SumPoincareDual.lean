/-
Injectivity of the Poincaré duality map in degree one, and the disjoint union of two tori.
-/
import Canon.Lemmas.Bordism.ComponentLagrangian
import Canon.Lemmas.Bordism.SurfaceHomologyPairing

/-!
# Injectivity of Poincaré duality in degree one

The value of a cohomology class `a` of a closed oriented surface on the Poincaré dual of a
class `b` is the cup product pairing of `a` and `b`.  Hence the Poincaré duality map is
injective as soon as no class other than zero pairs to zero with every class.  This holds on
the torus `ℝ² / ℤ²` and on the disjoint union of two tori.

## Main results

* `BordismB.ClosedOrientedManifold.poincareDualMap_injective_of_forall_eq_zero`: the criterion.
* `BordismB.ClosedOrientedManifold.poincareDualMap_sum_flatTorus_injective`: the disjoint union
  of two tori.
-/

open CategoryTheory AlgebraicTopology Manifold.FlatTorus

namespace BordismB.ClosedOrientedManifold

variable {S : ClosedOrientedManifold 2}

/-- If no class of the first cohomology of a closed oriented surface other than zero has the
cup product pairing zero with every class, the Poincaré duality map of the surface in degree
one is injective. -/
theorem poincareDualMap_injective_of_forall_eq_zero
    {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
    (hβ : S.IsCupPairing (p := 1) (q := 1) ℤ β) (h : ∀ b, (∀ a, β a b = 0) → b = 0) :
    Function.Injective (S.poincareDualMap (q := 1) (p := 1)) := by
  refine (injective_iff_map_eq_zero _).2 fun b hb => h b fun a => ?_
  rw [← hβ.kronecker_poincareDualMap a b, hb, map_zero]

/-- A class of the first cohomology of the torus whose period form with every class vanishes
is zero. -/
theorem eq_zero_of_forall_periodForm_eq_zero (x : singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)
    (h : ∀ a, periodForm ℤ a x = 0) : x = 0 := by
  have h1 := eq_periodForm_smul_windingClassOne_add x
  have h2 : periodForm ℤ x (windingClassTwo ℤ) = 0 := by
    have h3 := h (windingClassTwo ℤ)
    rw [periodForm_apply] at h3 ⊢
    linarith
  rw [h1, h2, h (windingClassOne ℤ), zero_smul, zero_smul, add_zero]

/-- **Poincaré duality on the disjoint union of two tori is injective** in degree one. -/
theorem poincareDualMap_sum_flatTorus_injective :
    Function.Injective ((flatTorus.sum flatTorus).poincareDualMap (q := 1) (p := 1)) := by
  refine poincareDualMap_injective_of_forall_eq_zero
    (IsCupPairing.sumForm (M := flatTorus) (N := flatTorus)
      (isCupPairing_flatTorus_periodForm ℤ) (isCupPairing_flatTorus_periodForm ℤ)) fun b hb => ?_
  refine singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero ℤ ℤ 1 b ?_ ?_
  · refine eq_zero_of_forall_periodForm_eq_zero _ fun a₁ => ?_
    obtain ⟨a, ha1, ha2⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq
      (X := Manifold.FlatTorus 2) (Y := Manifold.FlatTorus 2) ℤ ℤ 1 a₁ 0
    have h : periodForm ℤ (singularCohomologyB.map ℤ ℤ 1 ContinuousMap.sumInl a)
          (singularCohomologyB.map ℤ ℤ 1 ContinuousMap.sumInl b) +
        periodForm ℤ (singularCohomologyB.map ℤ ℤ 1 ContinuousMap.sumInr a)
          (singularCohomologyB.map ℤ ℤ 1 ContinuousMap.sumInr b) = 0 := hb a
    rw [ha1, ha2, LinearMap.map_zero₂, add_zero] at h
    exact h
  · refine eq_zero_of_forall_periodForm_eq_zero _ fun a₂ => ?_
    obtain ⟨a, ha1, ha2⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq
      (X := Manifold.FlatTorus 2) (Y := Manifold.FlatTorus 2) ℤ ℤ 1 0 a₂
    have h : periodForm ℤ (singularCohomologyB.map ℤ ℤ 1 ContinuousMap.sumInl a)
          (singularCohomologyB.map ℤ ℤ 1 ContinuousMap.sumInl b) +
        periodForm ℤ (singularCohomologyB.map ℤ ℤ 1 ContinuousMap.sumInr a)
          (singularCohomologyB.map ℤ ℤ 1 ContinuousMap.sumInr b) = 0 := hb a
    rw [ha1, ha2, LinearMap.map_zero₂, zero_add] at h
    exact h

end BordismB.ClosedOrientedManifold
