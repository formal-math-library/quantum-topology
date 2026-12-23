import Canon.RingTheory.FormalGroup.FunctionalEquation.Integrality
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Functional equation ingredients of a local ring

A local ring `A ⊂ K` with finite residue field of `q` elements, the identity of `K` and the maximal
ideal of `A` are functional equation ingredients.
-/

noncomputable section

open IsLocalRing

namespace ComplementaryLemmas.FunctionalEquation

/-- A ring map `A → V` into a local ring that is surjective modulo `𝔪` identifies the residue field
of `V` with `A/P`, where `P` is the preimage of `𝔪`. -/
theorem nonempty_quotient_equiv_residueField {A V : Type*} [CommRing A] [CommRing V] [IsLocalRing V]
    {P : Ideal A} (φ : A →+* V) (hP : ∀ a, φ a ∈ maximalIdeal V ↔ a ∈ P)
    (hφ : ∀ x, ∃ a, φ a - x ∈ maximalIdeal V) : Nonempty (A ⧸ P ≃+* ResidueField V) := by
  have hsurj : Function.Surjective ((residue V).comp φ) := fun y ↦ by
    obtain ⟨x, rfl⟩ := residue_surjective y
    obtain ⟨a, ha⟩ := hφ x
    refine ⟨a, ?_⟩
    rwa [RingHom.comp_apply, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  have hker : RingHom.ker ((residue V).comp φ) = P := Ideal.ext fun a ↦ by
    rw [RingHom.mem_ker, RingHom.comp_apply, residue_eq_zero_iff, hP]
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)⟩

/-- In `ℤᵐ⁰`, multiplication by `exp 1` carries the elements `< 1` to elements `≤ 1`. -/
theorem exp_one_mul_le_one {x : WithZero (Multiplicative ℤ)} (h : x < 1) :
    WithZero.exp 1 * x ≤ 1 := by
  rw [← WithZero.lt_mul_exp_iff_le one_ne_zero, mul_comm]
  exact mul_lt_mul_of_pos_right h (by simp)

/-- In a local ring with finite residue field of `q` elements, `a ≡ a ^ q` modulo `𝔪`. -/
theorem sub_pow_card_mem_maximalIdeal {A : Type*} [CommRing A] [IsLocalRing A]
    [Finite (ResidueField A)] (a : A) : a - a ^ Nat.card (ResidueField A) ∈ maximalIdeal A := by
  have := Fintype.ofFinite (ResidueField A)
  rw [← residue_eq_zero_iff, map_sub, map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card,
    sub_self]

/-- Functional equation ingredients over a local ring `A ⊂ K` with finite residue field: `σ = id`,
`𝔞 = 𝔪`, and `q` is the number of elements of the residue field. -/
def residueData (A K : Type*) [CommRing A] [IsLocalRing A] [Finite (ResidueField A)] [CommRing K]
    [Algebra A K] [FaithfulSMul A K] : FunctionalEquationData A K where
  injective := FaithfulSMul.algebraMap_injective A K
  σ := RingHom.id K
  p := ringChar (ResidueField A)
  p_prime := CharP.char_is_prime (ResidueField A) _
  q := Nat.card (ResidueField A)
  exists_q_eq := by
    have := Fintype.ofFinite (ResidueField A)
    obtain ⟨n, -, h⟩ := FiniteField.card (ResidueField A) (ringChar (ResidueField A))
    exact ⟨n, n.pos, Nat.card_eq_fintype_card.trans h⟩
  𝔞 := maximalIdeal A
  s := 0
  frobenius a :=
    ⟨_, sub_pow_card_mem_maximalIdeal a, by rw [add_sub_cancel, RingHom.id_apply]⟩
  p_mem := by rw [← residue_eq_zero_iff, map_natCast, ringChar.Nat.cast_ringChar]
  s_mul_mem _ _ _ := by rw [Pi.zero_apply, zero_mul]; exact zero_mem _
  σ_mul_mem _ _ h := h

end ComplementaryLemmas.FunctionalEquation
