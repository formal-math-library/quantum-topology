import Canon.ClassicalLanglands.Pinning
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.TorusWeights
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.RootCurve
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.RootTangent

/-!
# Pinnings by isomorphisms onto the root subgroups

A pinning is given in the literature by vectors in the root spaces of the simple roots or by
isomorphisms from the additive group onto their root subgroups.  In characteristic zero the vectors
are the derivatives of the isomorphisms, and both say the same.

## Main results

* `HopfAlgebra.BorelTorus.existsUnique_isRootHom`
* `HopfAlgebra.BorelTorus.existsUnique_pinning`
-/

noncomputable section

open Polynomial

universe u

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (P : BorelTorus k H X)

/-- A non-zero vector in the root space of a non-zero character is the derivative of exactly one
root homomorphism. -/
theorem existsUnique_isRootHom {α : X} (hα : α ≠ 0) {ξ : PointDerivation k H}
    (hξ : ξ ∈ P.weightSpace α) (h0 : ξ ≠ 0) :
    ∃! u : H →ₐ[k] k[X], IsRootHom (P.torus : H →ₐ[k] AddMonoidAlgebra k X) α u ∧
      ∀ a, PointDerivation.toForm k H ξ a = (u a).coeff 1 := by
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  have hl := P.mem_weightSpace_iff_forall_lie.1 hξ
  obtain ⟨i, hi⟩ : ∃ i, (Module.Free.chooseBasis ℤ X).coord i α ≠ 0 := by
    by_contra! h
    exact hα ((Module.Free.chooseBasis ℤ X).ext_elem fun i => by simpa using h i)
  let l : X →+ k :=
    (Int.castAddHom k).comp ((Module.Free.chooseBasis ℤ X).coord i).toAddMonoidHom
  have hn := exists_iterate_invariantDerivation_eq_zero (h := torusLie P.torus l) (c := l α)
    (Int.cast_ne_zero.2 hi) (hl l)
  refine ⟨expCurve ξ hn, ⟨isRootHom_expCurve ξ hn h0 hl, fun a => by simp [coeff_expCurve]⟩, ?_⟩
  rintro u ⟨hu, hu'⟩
  refine AlgHom.ext fun a => Polynomial.ext fun n => ?_
  induction n generalizing a with
  | zero => rw [hu.coeff_zero, (isRootHom_expCurve ξ hn h0 hl).coeff_zero]
  | succ n ih =>
    have h₁ := congrArg (coeff · n) (hu.apply_invariantDerivation hu' a)
    have h₂ := congrArg (coeff · n) (expCurve_invariantDerivation ξ hn a)
    simp only [coeff_derivative, ih] at h₁ h₂
    exact mul_right_cancel₀ (Nat.cast_add_one_ne_zero n) (h₁.symm.trans h₂)

/-- **Pinnings by isomorphisms onto the root subgroups.**  A Borel subgroup with a maximal torus
and an isomorphism from the additive group onto the root subgroup of every simple root come from
exactly one pinning: its vectors are the derivatives of the isomorphisms, which they determine by
`existsUnique_isRootHom`. -/
theorem existsUnique_pinning (u : P.simpleRoots → H →ₐ[k] k[X])
    (hu : ∀ α : P.simpleRoots, IsRootHom (P.torus : H →ₐ[k] AddMonoidAlgebra k X) (α : X) (u α)) :
    ∃! Q : Pinning k H X, Q.toBorelTorus = P ∧
      ∀ (α : P.simpleRoots) a,
        PointDerivation.toForm k H (Q.rootVector α) a = (u α a).coeff 1 := by
  classical
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  have h (α : P.simpleRoots) : ∃ ξ : PointDerivation k H, ξ ∈ P.weightSpace α ∧ ξ ≠ 0 ∧
      ∀ a, PointDerivation.toForm k H ξ a = (u α a).coeff 1 := by
    let ξ : PointDerivation k H := PointDerivation.mk (lcoeff k 1 ∘ₗ (u α).toLinearMap)
      fun a b => by simp [mul_coeff_one, (hu α).coeff_zero]
    have hξ a : PointDerivation.toForm k H ξ a = (u α a).coeff 1 := rfl
    refine ⟨ξ, P.mem_weightSpace_iff_forall_lie.2 ((hu α).lie_torusLie hξ), fun h0 => ?_, hξ⟩
    obtain ⟨a, ha⟩ := (hu α).1 .X
    simpa [h0, ha] using hξ a
  choose ξ hmem h0 hξ using h
  refine ⟨{ toBorelTorus := P
            rootVector := fun α => if h : α ∈ P.simpleRoots then ξ ⟨α, h⟩ else 0
            rootVector_mem := fun α => ?_
            rootVector_ne_zero_iff := fun α => ?_ }, ⟨rfl, fun α a => ?_⟩, ?_⟩
  · split_ifs with h
    exacts [hmem ⟨α, h⟩, zero_mem _]
  · split_ifs with h
    · simp [h, h0]
    · simp [h]
  · simp only [α.2, dif_pos]
    exact hξ α a
  · rintro ⟨Q, v, hv, hv'⟩ ⟨rfl, hQ⟩
    congr 1
    ext1 α
    by_cases h : α ∈ Q.simpleRoots
    · rw [dif_pos h]
      exact PointDerivation.ext fun a => (hQ ⟨α, h⟩ a).trans (hξ ⟨α, h⟩ a).symm
    · rw [dif_neg h]
      exact not_not.1 (mt (hv' α).1 h)

end HopfAlgebra.BorelTorus

end
