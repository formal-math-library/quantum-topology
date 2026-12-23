import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.SLTwoUnipotent
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.StableToriTwo

/-!
# The unipotent characters of `SL₂` over the field with two elements

Let `k` be an algebraically closed field of characteristic two, and let the Frobenius endomorphism
of `SL₂` square the matrix entries. Its fixed points are the group `SL₂(𝔽₂)` with six elements. A
stable maximal torus is conjugate to the diagonal torus or to the torus with three fixed points, and
it induces the sum or the difference of the trivial and the Steinberg character.

* `unipotentCharacters_eq_of_forall`: for every group with the fixed points `SL₂(𝔽₂)` whose stable
  maximal tori induce these two functions, the unipotent characters are the trivial character and
  the Steinberg character.
* `SLTwoFrobenius.unipotentCharacters_eq`: this holds for `SL₂`.
* `character_signRepresentation_notMem`: the sign character is then not unipotent.
-/

noncomputable section

open HopfAlgebra HopfAlgebra.SLTwo Matrix ComplementaryLemmas.DeligneLusztig

namespace ComplementaryLemmas

section General

variable {k H : Type} [Field k] [CommRing H] [HopfAlgebra k H] {φ : H →ₐc[k] H}
  [Finite ((pointsEnd φ k).eqLocus (MonoidHom.id _))]
  (e : SpecialLinearGroup (Fin 2) (ZMod 2) ≃* (pointsEnd φ k).eqLocus (MonoidHom.id _))
  (K : Type) [Field K] [CharZero K]

include e in
/-- The unipotent characters of a group with the fixed points `SL₂(𝔽₂)`, from the functions induced
by its stable maximal tori. -/
theorem unipotentCharacters_eq_of_forall [IsAlgClosed K] [Nonempty (FrobeniusTorus φ)]
    (hT : ∀ T : FrobeniusTorus φ, (T.induction K fun _ ↦ 1) = valuesByOrder 3 1 0 ∨
      (T.induction K fun _ ↦ 1) = valuesByOrder (-1) 1 2) :
    DeligneLusztigDatum.unipotentCharacters φ K = {fun _ ↦ 1, valuesByOrder 2 0 (-1)} := by
  have hne : IsEmpty ((Representation.trivial K ((pointsEnd φ k).eqLocus (MonoidHom.id _))
      K).Equiv (steinberg e K)) := ⟨fun i ↦ by
    have h1 := congrFun (Representation.char_iso i) 1
    rw [character_trivial, character_steinberg] at h1
    simp [valuesByOrder] at h1⟩
  have key (T : FrobeniusTorus φ) : irreducibleConstituents (T.induction K fun _ ↦ 1) =
      {fun _ ↦ 1, valuesByOrder 2 0 (-1)} := by
    have h1 := irreducibleConstituents_add _ _ hne one_ne_zero (one_ne_zero (α := K))
    have h2 := irreducibleConstituents_add _ _ hne one_ne_zero
      (neg_ne_zero.2 (one_ne_zero (α := K)))
    rw [character_trivial, character_steinberg] at h1 h2
    obtain h | h := hT T
    · rw [h, ← h1]
      congr 1
      funext γ
      simp only [valuesByOrder]
      split_ifs <;> norm_num
    · rw [h, ← h2]
      congr 1
      funext γ
      simp only [valuesByOrder]
      split_ifs <;> norm_num
  ext χ
  constructor
  · rintro ⟨T, hT⟩
    rwa [key] at hT
  · intro h
    exact ⟨Classical.arbitrary _, by rwa [key]⟩

/-- The sign character of `SL₂(𝔽₂)` as a representation on a line. -/
def signRepresentation {Γ : Type*} [Group Γ] (e : SpecialLinearGroup (Fin 2) (ZMod 2) ≃* Γ)
    (K : Type*) [Field K] : Representation K Γ K :=
  (Algebra.lmul K K : K →* Module.End K K).comp ((Int.castRingHom K : ℤ →* K).comp
    ((Units.coeHom ℤ).comp (signCharacter.comp e.symm.toMonoidHom)))

/-- The values of the sign character. -/
theorem character_signRepresentation {Γ : Type*} [Group Γ]
    (e : SpecialLinearGroup (Fin 2) (ZMod 2) ≃* Γ) (K : Type*) [Field K] :
    (signRepresentation e K).character = valuesByOrder 1 (-1) 1 := by
  rw [character_line]
  funext γ
  obtain ⟨g, rfl⟩ := e.surjective γ
  rw [valuesByOrder_apply]
  change ((signCharacter (e.symm (e g)) : ℤ) : K) * 1 = _
  rw [MulEquiv.symm_apply_apply, mul_one]
  by_cases h1 : g = 1
  · simp [h1]
  by_cases h2 : g * g = 1 <;> simp [signCharacter, h1, h2]

/-- The sign character of `SL₂(𝔽₂)` is neither the trivial nor the Steinberg character. -/
theorem character_signRepresentation_notMem {Γ : Type*} [Group Γ]
    (e : SpecialLinearGroup (Fin 2) (ZMod 2) ≃* Γ) (K : Type*) [Field K] [CharZero K] :
    (signRepresentation e K).character ∉ ({fun _ ↦ 1, valuesByOrder 2 0 (-1)} : Set (Γ → K)) := by
  rw [character_signRepresentation]
  have ht : transvection (ZMod 2) ≠ 1 ∧ transvection (ZMod 2) * transvection (ZMod 2) = 1 := by
    decide
  rintro (h | h) <;> have h' := congrFun h (e (transvection (ZMod 2)))
  · rw [valuesByOrder_apply, if_neg ht.1, if_pos ht.2] at h'
    norm_num at h'
  · rw [valuesByOrder_apply, valuesByOrder_apply, if_neg ht.1, if_pos ht.2, if_neg ht.1,
      if_pos ht.2] at h'
    norm_num at h'

end General

namespace SLTwoFrobenius

variable (k : Type) [Field k] [CharP k 2]

/-- The matrices over `k` as the points of `SL₂`, with the Frobenius endomorphisms. -/
theorem isLangInclusion_pointsEquiv : IsLangInclusion (squareEntries k)
    (pointsEnd (frobenius k 2 1) k) (pointsEquiv k k).toMonoidHom :=
  .of_equiv (pointsEquiv k k) fun x ↦ by
    rw [pointsEnd_pointsEquiv, iterateFrobenius_one]
    rfl

instance : Finite ((pointsEnd (frobenius k 2 1) k).eqLocus (MonoidHom.id _)) :=
  .of_equiv _ (isLangInclusion_pointsEquiv k).fixedEquiv.toEquiv

variable {k} [IsAlgClosed k] (K : Type) [Field K] [CharZero K]

/-- A stable maximal torus of `SL₂` has one or three fixed points, and it induces the sum or the
difference of the trivial and the Steinberg character. -/
theorem induction_one (T : FrobeniusTorus (frobenius k 2 1)) :
    Nat.card T.fixed = 1 ∧ (T.induction K fun _ ↦ 1) = valuesByOrder 3 1 0 ∨
      Nat.card T.fixed = 3 ∧ (T.induction K fun _ ↦ 1) = valuesByOrder (-1) 1 2 := by
  obtain ⟨x, hx, hT, hU⟩ := exists_conj_of_frobeniusTorus le_rfl T
  rw [iterateFrobenius_one] at hx
  have hT' : T.torus.comap (pointsEquiv k k).toMonoidHom =
      diagHom.range.map (MulAut.conj x).toMonoidHom := by
    rw [hT, Subgroup.comap_map_eq_self_of_injective]
    exact (pointsEquiv k k).injective
  have h := deligneLusztigInduction_one (isLangInclusion_pointsEquiv k) K hx hT'
  rwa [← hU] at h

/-- The unipotent characters of `SL₂` over the field with two elements are the trivial character and
the Steinberg character. -/
theorem unipotentCharacters_eq [IsAlgClosed K] :
    DeligneLusztigDatum.unipotentCharacters (frobenius k 2 1) K =
      {fun _ ↦ 1, valuesByOrder 2 0 (-1)} :=
  have : Nonempty (FrobeniusTorus (frobenius k 2 1)) := ⟨diagonalTorus k 2 1⟩
  unipotentCharacters_eq_of_forall
    ((fixedEquiv k).trans (isLangInclusion_pointsEquiv k).fixedEquiv) K fun T ↦
      (induction_one K T).imp And.right And.right

end SLTwoFrobenius

end ComplementaryLemmas
