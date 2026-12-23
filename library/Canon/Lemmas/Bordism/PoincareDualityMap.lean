/-
The Poincaré duality map of a closed oriented manifold.
-/
import Canon.Bordism.Lagrangian
import Canon.Lemmas.Bordism.PoincareDual

/-!
# The Poincaré duality map

The Poincaré dual of a cohomology class of a closed oriented manifold is unique and additive in
the class, so sending a class to its Poincaré dual is a homomorphism from cohomology to
homology: the Poincaré duality map.

## Main definitions

* `BordismB.ClosedOrientedManifold.poincareDualMap M`: the map `γ ↦ γ ∩ [M]` from `H^p(M; ℤ)`
  to `H_q(M; ℤ)`, for `M` of dimension `q + p`.

## Main results

* `BordismB.ClosedOrientedManifold.isPoincareDual_iff_poincareDualMap_eq`: the class `y` is the
  Poincaré dual of `γ` if and only if `y` is the value of the Poincaré duality map at `γ`.
* `BordismB.ClosedOrientedManifold.IsCupPairing.kronecker_poincareDualMap`: the value of a class
  `a` on the Poincaré dual of `b` is the cup product pairing of `a` and `b`; on a surface, in
  degree one, it is their intersection form.
-/

open CategoryTheory AlgebraicTopology

namespace BordismB.ClosedOrientedManifold

variable {q p : ℕ} (M : ClosedOrientedManifold (q + p))

/-- The **Poincaré duality map** of a closed oriented manifold of dimension `q + p`: it sends a
cohomology class of degree `p` to its Poincaré dual, a homology class of degree `q`. -/
noncomputable def poincareDualMap :
    singularCohomologyB ℤ M.carrier ℤ p →ₗ[ℤ]
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of M.carrier)) where
  toFun γ := (exists_isPoincareDual M γ).choose
  map_add' γ γ' :=
    (exists_isPoincareDual M (γ + γ')).choose_spec.eq
      ((exists_isPoincareDual M γ).choose_spec.add (exists_isPoincareDual M γ').choose_spec)
  map_smul' r γ :=
    ((exists_isPoincareDual M (r • γ)).choose_spec.eq
      ((exists_isPoincareDual M γ).choose_spec.zsmul r)).trans (int_smul_eq_zsmul _ r _).symm

variable {M}

/-- The value of the Poincaré duality map at a class is the Poincaré dual of the class. -/
theorem isPoincareDual_poincareDualMap (γ : singularCohomologyB ℤ M.carrier ℤ p) :
    M.IsPoincareDual γ (M.poincareDualMap γ) :=
  (exists_isPoincareDual M γ).choose_spec

/-- A homology class is the Poincaré dual of a cohomology class if and only if it is the value
of the Poincaré duality map at that class. -/
theorem isPoincareDual_iff_poincareDualMap_eq {γ : singularCohomologyB ℤ M.carrier ℤ p}
    {y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M.carrier)} :
    M.IsPoincareDual γ y ↔ M.poincareDualMap γ = y :=
  ⟨fun h => (isPoincareDual_poincareDualMap γ).eq h, fun h => h ▸ isPoincareDual_poincareDualMap γ⟩

/-- An isomorphism of cohomology with homology that sends every class to its Poincaré dual is
the Poincaré duality map. -/
theorem eq_poincareDualMap_of_forall_isPoincareDual
    (D : singularCohomologyB ℤ M.carrier ℤ p ≃ₗ[ℤ]
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of M.carrier)))
    (hD : ∀ γ, M.IsPoincareDual γ (D γ)) (γ : singularCohomologyB ℤ M.carrier ℤ p) :
    D γ = M.poincareDualMap γ :=
  (isPoincareDual_iff_poincareDualMap_eq.1 (hD γ)).symm

/-- If an isomorphism of cohomology with homology sends every class to its Poincaré dual, the
Poincaré duality map is bijective. -/
theorem bijective_poincareDualMap_of_forall_isPoincareDual
    (D : singularCohomologyB ℤ M.carrier ℤ p ≃ₗ[ℤ]
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of M.carrier)))
    (hD : ∀ γ, M.IsPoincareDual γ (D γ)) : Function.Bijective M.poincareDualMap := by
  have h : ⇑M.poincareDualMap = ⇑D :=
    funext fun γ => (eq_poincareDualMap_of_forall_isPoincareDual D hD γ).symm
  rw [h]
  exact D.bijective

/-- **The Kronecker pairing with a Poincaré dual is the cup product pairing**: on a closed
oriented manifold of dimension `q + p`, the value of a cohomology class `a` of degree `q` on the
Poincaré dual of a class `b` of degree `p` is the value of the cup product `a ∪ b` on the
fundamental class.  On a surface, with `q = p = 1`, this is the intersection form of `a` and
`b`. -/
theorem IsCupPairing.kronecker_poincareDualMap
    {β : singularCohomologyB ℤ M.carrier ℤ q →ₗ[ℤ] singularCohomologyB ℤ M.carrier ℤ p →ₗ[ℤ] ℤ}
    (h : M.IsCupPairing ℤ β) (a : singularCohomologyB ℤ M.carrier ℤ q)
    (b : singularCohomologyB ℤ M.carrier ℤ p) :
    singularCohomologyB.kronecker ℤ M.carrier ℤ q a (M.poincareDualMap b) = β a b := by
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨α, rfl⟩ := singularCohomologyB.exists_mk_eq b
  obtain ⟨z, hz, hβ⟩ := h
  rw [hβ]
  exact (isPoincareDual_poincareDualMap (Submodule.Quotient.mk α)).kronecker_eq_linearCombination
    ψ hz

end BordismB.ClosedOrientedManifold
