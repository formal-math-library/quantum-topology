import Canon.Lemmas.ComplementaryLemmas.BlockCharacters.Orthogonal

/-!
# The canonical linear extension from the characters of a block

* `ComplementaryLemmas.existsUnique_linearMap_orthogonal`: in characteristic zero there is exactly one linear
  map with given values on the characters of a block that vanishes on the functions orthogonal to
  them.
-/

namespace ComplementaryLemmas

open MonoidAlgebra

variable {K : Type*} [Field K] [CharZero K] {H : Type*} [Group H] [Fintype H]

/-- In characteristic zero there is exactly one linear map that agrees with `I` on the characters of
a block and vanishes on the functions orthogonal to them. -/
theorem existsUnique_linearMap_orthogonal {M : Type*} [AddCommGroup M] [Module K M] (f : K[H])
    (I : (H → K) →ₗ[K] M) : ∃! L : (H → K) →ₗ[K] M, (∀ β : blockCharacters f, L β = I β) ∧
      ∀ β, (∀ χ ∈ blockCharacters f, classFunctionInner χ β = 0) → L β = 0 := by
  let N : Submodule K (H → K) :=
    { carrier := {β | ∀ χ ∈ blockCharacters f, classFunctionInner χ β = 0}
      add_mem' := fun {a b} ha hb χ hχ => by
        have h := congrArg₂ (· + ·) (ha χ hχ) (hb χ hχ)
        simpa [classFunctionInner, mul_add, Finset.sum_add_distrib] using h
      zero_mem' := fun χ _ => by simp [classFunctionInner]
      smul_mem' := fun c β hβ χ hχ => by
        have h := congrArg (c * ·) (hβ χ hχ)
        simpa [classFunctionInner, Finset.mul_sum, mul_left_comm] using h }
  have hN : IsCompl (Submodule.span K (blockCharacters f : Set (H → K))) N :=
    isCompl_span_blockCharacters fun a => forall₂_congr fun b _ => by
      rw [classFunctionInner, Nat.card_eq_fintype_card, Fintype.sum_equiv (Equiv.inv H) _
        (fun g => a g * b g⁻¹) fun g => by simp [mul_comm]]
  refine ⟨LinearMap.ofIsCompl hN (I.domRestrict _) 0, ⟨fun β => ?_, fun β hβ => ?_⟩,
    fun L hL => (LinearMap.ofIsCompl_eq hN (fun β => ?_) fun β => ?_).symm⟩
  · exact LinearMap.ofIsCompl_apply_left hN ⟨β, Submodule.subset_span β.2⟩
  · exact LinearMap.ofIsCompl_apply_right hN ⟨β, hβ⟩
  · exact LinearMap.eqOn_span (f := I) (g := L) (fun χ hχ => (hL.1 ⟨χ, hχ⟩).symm) β.2
  · exact (hL.2 β β.2).symm

end ComplementaryLemmas
