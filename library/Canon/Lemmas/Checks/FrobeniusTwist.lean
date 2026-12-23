/-
The Frobenius structures of one commutative algebra differ by units.
-/
import Canon.Frobenius.Twist

/-!
# Twists of commutative Frobenius algebras

A theorem of Kadison, which Khovanov recalls, compares all Frobenius structures on one commutative
algebra: each of them arises from any other one by a twist.

## Main results

* `Checks.FrobeniusTwist.existsUnique_twist_iso`: every Frobenius structure on the algebra of `F` is
  the twist of `F` by exactly one unit.
-/

universe u v

namespace Checks.FrobeniusTwist

open CategoryTheory Coalgebra FrobeniusAlgebra

variable {R : Type u} [CommRing R]

/-- Every linear form is `a ↦ ε (y a)` for the counit `ε` of a Frobenius algebra. -/
theorem exists_counit_mul {A : Type v} [CommRing A] [Algebra R A] [Coalgebra R A]
    [FrobeniusAlgebra R A] (l : A →ₗ[R] R) : ∃ y : A, ∀ a, l a = counit (R := R) (y * a) := by
  obtain ⟨S, hS⟩ := exists_comul_one_eq_sum R A
  refine ⟨∑ i ∈ S, l i.1 • i.2, fun a => ?_⟩
  conv_lhs => rw [← sum_counit_mul_smul' S Prod.fst Prod.snd hS a]
  rw [Finset.sum_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_mul_assoc, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

/-- **Two Frobenius structures on one algebra differ by a twist**: if the algebras of `F` and `G`
are isomorphic by `e`, then for exactly one unit `y` of `F` this is an isomorphism of Frobenius
algebras from the twist of `F` by `y` to `G`. -/
theorem existsUnique_twist_iso (F G : CommFrobAlgCat.{u, v} R) (e : F.carrier ≃ₐ[R] G.carrier) :
    ∃! y : F.carrierˣ, ∃ i : F.twist y ≅ G, ∀ a : F.carrier, i.hom a = e a := by
  obtain ⟨y, hy⟩ := exists_counit_mul ((counit : G.carrier →ₗ[R] R) ∘ₗ e.toLinearMap)
  obtain ⟨z, hz⟩ := exists_counit_mul ((counit : F.carrier →ₗ[R] R) ∘ₗ e.symm.toLinearMap)
  replace hy : ∀ a, counit (R := R) (e a) = counit (R := R) (y * a) := hy
  replace hz : ∀ a, counit (R := R) (e.symm a) = counit (R := R) (z * a) := hz
  have hyz : y * e.symm z = 1 := eq_of_counit_mul_left (R := R) fun b => by
    rw [mul_assoc, ← hy, map_mul, e.apply_symm_apply, ← hz, e.symm_apply_apply, one_mul]
  refine ⟨⟨y, e.symm z, hyz, (mul_comm _ y).trans hyz⟩, ?_, ?_⟩
  · let e' : (F.twist ⟨y, e.symm z, hyz, (mul_comm _ y).trans hyz⟩).carrier ≃ₐ[R] G.carrier := e
    obtain ⟨f, hf⟩ := exists_bialgHom_of_algEquiv e' hy
    obtain ⟨g, hgf, hfg⟩ := exists_bialgHom_inverse f
    exact ⟨{ hom := f, inv := g, hom_inv_id := hgf, inv_hom_id := hfg }, hf⟩
  · rintro x ⟨i, hi⟩
    refine Units.ext (eq_of_counit_mul_left (R := R) fun b => ?_)
    rw [← hy, ← hi]
    let f : (F.twist x).carrier →ₐc[R] G.carrier := i.hom
    exact (DFunLike.congr_fun f.counit_comp (b : (F.twist x).carrier)).symm

end Checks.FrobeniusTwist
