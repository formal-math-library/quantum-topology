import Canon.Braid.Dehornoy.Statements
import Canon.Lemmas.Braid.Dehornoy.BiOrder
import Canon.Lemmas.Braid.Dehornoy.Order

/-!
# Bi-orderability of the braid groups: proof

The braid group on two strands is bi-orderable, the braid groups on three or more strands are
not, and on them the Dehornoy ordering is not invariant under multiplication on the right.
-/

namespace Braid

namespace BraidGroup

/-- The braid `σ i * (σ j)⁻¹` of two neighbouring generators `j = i + 1` is `σ`-positive: the
two-letter word `σ_i σ_j⁻¹` is `σ_i`-positive. -/
theorem isSigmaPositive_σ_mul_inv {n : ℕ} {i j : Fin (n - 1)} (hij : i.val + 1 = j.val) :
    (σ i * (σ j)⁻¹ : BraidGroup n).IsSigmaPositive := by
  refine isSigmaPositive_iff_exists_mk.2 ⟨i, [(i, true), (j, false)], ⟨by simp, ?_, ?_⟩, ?_⟩
  · intro h
    simp only [List.mem_cons, Prod.mk.injEq, Bool.false_eq_true, and_false, and_true,
      List.not_mem_nil, or_false, false_or] at h
    rw [h] at hij
    omega
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact le_refl _
    · exact Fin.le_def.mpr (by simp only; omega)
  · have h1 : (FreeGroup.mk [(i, true), (j, false)] : FreeGroup (Fin (n - 1))) =
        FreeGroup.of i * (FreeGroup.of j)⁻¹ := rfl
    rw [h1, map_mul, map_inv, mk_of, mk_of]

/-- The Dehornoy ordering of a braid group on at least three strands is not invariant under
multiplication on the right: `1` is below `σ 0 * (σ 1)⁻¹`, but after multiplication on the right
by the inverse of `σ 0 * σ 1 * σ 0` the order is reversed. -/
theorem exists_dehornoyLT_not_mul_right {n : ℕ} (hn : 3 ≤ n) :
    ∃ β β' γ : BraidGroup n, DehornoyLT β β' ∧ ¬DehornoyLT (β * γ) (β' * γ) := by
  have hij : (⟨0, by omega⟩ : Fin (n - 1)).val + 1 = (⟨1, by omega⟩ : Fin (n - 1)).val := rfl
  have hpos := isSigmaPositive_σ_mul_inv hij
  refine ⟨1, σ ⟨0, by omega⟩ * (σ ⟨1, by omega⟩)⁻¹,
    (σ ⟨0, by omega⟩ * σ ⟨1, by omega⟩ * σ ⟨0, by omega⟩)⁻¹, dehornoyLT_one_left.2 hpos, ?_⟩
  intro h
  have hconj := garside_conj_σ_mul_inv hij
  rw [DehornoyLT, one_mul, inv_inv, ← mul_assoc, hconj] at h
  exact hpos.not_isSigmaNegative h

/-- The braid group on two strands is bi-orderable; from three strands on the braid group is not
bi-orderable, and the Dehornoy ordering is not invariant under multiplication on the right;
conjugation by `σ_i σ_j σ_i` sends `σ_i σ_j⁻¹` to `σ_j σ_i⁻¹` for neighbouring generators, and
these two braids are distinct.

Route: (a) the exponent sum embeds the braid group on two strands in the integers, and the
order of the integers is pulled back (`Braid.BraidGroup.exists_biInvariant_two`); (b) Clay and
Rolfsen, Problem 7.4: conjugation by σ_1 σ_2 σ_1 sends σ_1 σ_2⁻¹ to its inverse
(`Braid.BraidGroup.garside_conj_σ_mul_inv`), the two generators are distinct because their
permutations differ (`Braid.BraidGroup.σ_ne_σ_of_succ`), and for an order invariant on both sides
a non-trivial element is not conjugate to its inverse (`Braid.BraidGroup.false_of_biInvariant`);
(c) the same conjugation applied to 1 <_D σ_1 σ_2⁻¹
(`Braid.BraidGroup.exists_dehornoyLT_not_mul_right`), where a σ-positive braid is not σ-negative
(`Braid.BraidGroup.IsSigmaPositive.not_isSigmaNegative`) by Property A: a σ-positive braid is not
trivial (`Braid.BraidGroup.IsSigmaPositive.ne_one`, Larue's argument on the Artin action on a free
group, the route of Problem 7.14). The last clause is Problem 7.4 itself, for any two neighbouring
generators: the conjugation identity is `Braid.BraidGroup.conj_σ_mul_inv_eq`, a consequence of the
braid relation, and the two braids are distinct because their permutations differ
(`Braid.BraidGroup.σ_mul_inv_ne`), as the hint of the source suggests. Departure: the source leaves
(a) and (c) to the reader. -/
theorem biOrderable_two_and_not_biOrderable_of_three_le_proved :
    Group.BiOrderable (BraidGroup 2) ∧
      (∀ n : ℕ, 3 ≤ n → ¬Group.BiOrderable (BraidGroup n)) ∧
        (∀ n : ℕ, 3 ≤ n →
          ∃ β β' γ : BraidGroup n, DehornoyLT β β' ∧ ¬DehornoyLT (β * γ) (β' * γ)) ∧
          ∀ (n : ℕ) (i j : Fin (n - 1)), i.val + 1 = j.val →
            σ i * σ j * σ i * (σ i * (σ j)⁻¹) * (σ i * σ j * σ i)⁻¹ =
                (σ j * (σ i)⁻¹ : BraidGroup n) ∧
              (σ i * (σ j)⁻¹ : BraidGroup n) ≠ σ j * (σ i)⁻¹ := by
  refine ⟨exists_biInvariant_two, fun n hn => ?_, fun n hn => exists_dehornoyLT_not_mul_right hn,
    fun n i j h => ⟨conj_σ_mul_inv_eq h, σ_mul_inv_ne h⟩⟩
  rintro ⟨lt, hlt, hl, hr⟩
  exact false_of_biInvariant hn hl hr

end BraidGroup

end Braid
