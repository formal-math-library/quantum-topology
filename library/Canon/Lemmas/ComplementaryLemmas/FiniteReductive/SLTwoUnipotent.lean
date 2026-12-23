import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.DoublyTransitive
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.SLTwoNonsplitInduction
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.SLTwoSplitInduction

/-!
# The unipotent characters of `SL₂(q)`

The unipotent characters of `SL₂(q)` are the trivial character and the Steinberg character.

## Main definitions

* `ComplementaryLemmas.SLTwoFrobenius.diagonalTorus`: the diagonal torus in the group of the upper
  triangular matrices.
* `ComplementaryLemmas.SLTwoFrobenius.steinberg`: the Steinberg character.

## Main results

* `ComplementaryLemmas.SLTwoFrobenius.unipotentCharacters_eq_steinberg`: the unipotent characters.
-/

noncomputable section

open scoped MatrixGroups
open HopfAlgebra HopfAlgebra.SLTwo Matrix MulAction

namespace ComplementaryLemmas.SLTwoFrobenius

variable (k : Type) [Field k]

/-- The diagonal cocharacter of `SL₂`. -/
theorem ofAlgHom_torus : Points.ofAlgHom k (Coord k) (torus k : Coord k →ₐ[k] LaurentPolynomial k) =
    pointsEquiv k (LaurentPolynomial k) (SpecialLinearGroup.map LaurentPolynomial.C 1 *
      monomialDiag k (1 : ℕ) * (SpecialLinearGroup.map LaurentPolynomial.C 1)⁻¹) := by
  rw [map_one, one_mul, inv_one, mul_one]
  apply ptMat_injective
  rw [ptMat_pointsEquiv, torus_coe, ptMat_ofAlgHom]
  exact Matrix.ext fun i j => torusAlg_gen k i j

/-- The centraliser of the diagonal cocharacter is the diagonal torus. -/
theorem dynamicLevi_torus :
    dynamicLevi (torus k) k = diagHom.range.map (pointsEquiv k k).toMonoidHom := by
  ext g
  obtain ⟨g, rfl⟩ := (pointsEquiv k k).surjective g
  have h := mem_dynamicLevi_iff (ofAlgHom_torus k) g
  rw [one_mul, inv_one, mul_one] at h
  rw [h, exists_conj_eq_constant_iff one_ne_zero g, Subgroup.mem_map_equiv,
    MulEquiv.symm_apply_apply]
  rfl

/-- The unipotent radical of the diagonal cocharacter consists of the upper unitriangular
matrices. -/
theorem dynamicRadical_torus :
    dynamicRadical (torus k) k = upperHom.range.map (pointsEquiv k k).toMonoidHom := by
  ext g
  obtain ⟨g, rfl⟩ := (pointsEquiv k k).surjective g
  have h := mem_dynamicRadical_iff (ofAlgHom_torus k) g
  rw [one_mul, inv_one, mul_one] at h
  rw [h, exists_conj_eq_polynomial_iff one_ne_zero g, Subgroup.mem_map_equiv,
    MulEquiv.symm_apply_apply]
  rfl

variable [IsAlgClosed k] (p f : ℕ) [Fact p.Prime] [CharP k p]

/-- The diagonal torus of `SL₂` with the upper triangular matrices, as a torus stable under
Frobenius. -/
def diagonalTorus : FrobeniusTorus (frobenius k p f) where
  cocharacter := torus k
  comm := by
    rw [dynamicLevi_torus]
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩ _ ⟨_, ⟨b, rfl⟩, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm a b, map_mul, map_mul]
  map_torus := by
    have h : ∀ a : kˣ, pointsEnd (frobenius k p f) k (pointsEquiv k k (diagHom a)) =
        pointsEquiv k k (diagHom (a ^ p ^ f)) := fun a => by
      rw [pointsEnd_pointsEquiv, map_diagHom fun x => iterateFrobenius_def p f x]
    rw [dynamicLevi_torus]
    ext g
    constructor
    · rintro ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, (h a).symm⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (a : k)
        (pow_pos (Fact.out : p.Prime).pos f)
      have hb0 : b ≠ 0 := fun h0 => a.ne_zero (by
        rw [← hb, h0, zero_pow (pow_ne_zero f (Fact.out : p.Prime).ne_zero)])
      refine ⟨_, ⟨_, ⟨Units.mk0 b hb0, rfl⟩, rfl⟩, (h _).trans ?_⟩
      rw [show Units.mk0 b hb0 ^ p ^ f = a from Units.ext hb]
      rfl

variable {p f} (hf : 1 ≤ f) (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
  [Finite (finiteGroup k p f)]

/-- The Steinberg character of `SL₂(q)`: the number of fixed points on the projective line over the
field with `q` elements, less one. -/
def steinberg (g : finiteGroup k p f) : K := Nat.card (fixedBy (FiniteLine k p f) g) - 1

include hf

/-- The constituents of the sum and the difference of the trivial character and the Steinberg
character. -/
theorem irreducibleConstituents_one_add {b : K} (hb : b ≠ 0) :
    irreducibleConstituents (fun g => 1 + b * steinberg k K g) =
      {fun _ : finiteGroup k p f => 1, steinberg k K} := by
  have := finite_finiteLine k p f hf
  refine irreducibleConstituents_doublyTransitive ?_ exists_smul_eq_and one_ne_zero hb
  have := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega : f ≠ 0)
  rw [card_finiteLine k p f hf]
  omega

/-- The trivial character and the Steinberg character are unipotent. -/
theorem subset_unipotentCharacters : {fun _ => 1, steinberg k K} ⊆
    DeligneLusztigDatum.unipotentCharacters (frobenius k p f) K := fun χ hχ => by
  refine ⟨diagonalTorus k p f, ?_⟩
  have h : (diagonalTorus k p f).induction K (fun _ => 1) = fun g => 1 + 1 * steinberg k K g :=
    funext fun g => by
      have h1 : ∀ S : Subgroup SL(2, k), S = S.map (MulAut.conj 1).toMonoidHom := fun S => by
        rw [map_one]
        exact (Subgroup.map_id S).symm
      rw [induction_one_of_map_eq hf K (diagonalTorus k p f) (map_one _)
        ((dynamicLevi_torus k).trans (congrArg _ (h1 _)))
        ((dynamicRadical_torus k).trans (congrArg _ (h1 _))), steinberg, one_mul, add_sub_cancel]
  rw [h, irreducibleConstituents_one_add k hf K one_ne_zero]
  exact hχ

/-- The unipotent characters of `SL₂(q)` are the trivial character and the Steinberg character. -/
theorem unipotentCharacters_eq_steinberg :
    DeligneLusztigDatum.unipotentCharacters (frobenius k p f) K = {fun _ ↦ 1, steinberg k K} := by
  refine Set.Subset.antisymm ?_ (subset_unipotentCharacters k hf K)
  rintro χ ⟨T, hχ⟩
  obtain ⟨h, hh | hh, hT, hU⟩ := exists_conj_of_frobeniusTorus hf T
  · have h1 : T.induction K (fun _ ↦ 1) = fun g ↦ 1 + 1 * steinberg k K g := funext fun g ↦ by
      rw [induction_one_of_map_eq hf K T hh hT hU, steinberg]
      ring
    rwa [h1, irreducibleConstituents_one_add k hf K one_ne_zero] at hχ
  · have h1 : T.induction K (fun _ ↦ 1) = fun g ↦ 1 + -1 * steinberg k K g := funext fun g ↦ by
      rw [induction_one_of_map_eq_mul_weyl hf K T hh hT hU, steinberg]
      ring
    rwa [h1, irreducibleConstituents_one_add k hf K (neg_ne_zero.2 one_ne_zero)] at hχ

end ComplementaryLemmas.SLTwoFrobenius
