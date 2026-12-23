/-
A linearly independent set of vectors over `ℚ` does not contain a vector together with its
negative.
-/
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Signs in a linearly independent set

A set of vectors that is linearly independent over `ℚ` does not contain `-b` together with `b`.
This is used for the crystals `B(∞)` and `B(λ)`, which are bases of `L / q L` and so are not
closed under the change of sign.
-/

namespace Crystal

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- A linearly independent set of vectors over `ℚ` does not contain the negative of one of its
members. -/
theorem neg_notMem_of_linearIndependent {B : Set M}
    (h : LinearIndependent ℚ (fun b : B => (b : M))) {b : M} (hb : b ∈ B) : -b ∉ B := by
  intro hnb
  have hb0 : b ≠ 0 := h.ne_zero ⟨b, hb⟩
  have hne : (⟨b, hb⟩ : B) ≠ ⟨-b, hnb⟩ := by
    intro he
    have h1 : b = -b := congrArg Subtype.val he
    have h2 : (2 : ℚ) • b = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr h1
    exact hb0 ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
  have h2 := linearIndependent_iff.mp h
    (Finsupp.single ⟨b, hb⟩ 1 + Finsupp.single ⟨-b, hnb⟩ 1)
    (by rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      one_smul, one_smul, add_neg_cancel])
  have h3 := DFunLike.congr_fun h2 ⟨b, hb⟩
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne,
    add_zero, Finsupp.zero_apply] at h3
  exact one_ne_zero h3

end Crystal
