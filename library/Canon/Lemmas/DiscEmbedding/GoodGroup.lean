/-
The counting behind π₁-null discs in capped gropes over an abelian group.
-/
import Canon.Lemmas.Polynomial.EvalLtTwoPow
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Two leaves of a capped grope with one label

A dyadic grope of height `n` has `2 ^ n` leaves, the caps.  A round of height raising multiplies
the height and the length of the double point labels by bounded factors, so at height `n` the
labels are products of polynomially many elements of a finite set.  In an abelian group these
products are polynomially many, so for large `n` two leaves carry the same label.  Contracting at
the stage where their branches part makes that label trivial.

## Main results
-/

open Filter
open scoped Pointwise

namespace DiscEmbedding

variable {G : Type*} [CommMonoid G] [DecidableEq G]

/-- The products of `n` elements of a finite subset of a commutative monoid are at most
`(n + 1) ^ #S` in number. -/
theorem card_finset_pow_le (S : Finset G) (n : ℕ) : (S ^ n).card ≤ (n + 1) ^ S.card := by
  have hsub : S ^ n ⊆ Finset.univ.image
      (fun e : S → Fin (n + 1) => ∏ x : S, (x : G) ^ (e x : ℕ)) := by
    induction n with
    | zero =>
      intro a ha
      rw [pow_zero, Finset.mem_one] at ha
      exact Finset.mem_image.2 ⟨fun _ => 0, Finset.mem_univ _, by simp [ha]⟩
    | succ n ih =>
      intro a ha
      rw [pow_succ, Finset.mem_mul] at ha
      obtain ⟨b, hb, c, hc, rfl⟩ := ha
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 (ih hb)
      refine Finset.mem_image.2 ⟨fun x => ⟨(e x : ℕ) + if x = ⟨c, hc⟩ then 1 else 0, ?_⟩,
        Finset.mem_univ _, ?_⟩
      · have := (e x).2
        split_ifs <;> omega
      · simp only [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero]
        rw [Fintype.prod_ite_eq']
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

end DiscEmbedding
