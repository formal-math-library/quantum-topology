/-
A checker for rewriting cyclic braid words.
-/
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Braid.ClosedBraid.WellDefined

/-!
# Rewriting cyclic braid words

A move on a cyclic braid word turns the word and replaces the piece at its beginning by a piece
with the same braid: two inverse letters and the empty piece, two far letters in either order, or
the two sides of a braid relation with three exponents of one sign.  The moves do not change the
closure, and a list of moves is checked by computation.

## Main definitions and results

* `Braid.samePiece`: the test for two pieces.
* `Braid.cyclicRewrite`: the word after a list of moves, if all of them are allowed.
* `Braid.IsClosure.of_cyclicRewrite`: the moves keep the closures.
-/

open scoped Manifold

namespace Braid

open BraidGroup

variable {n : ℕ}

/-- Whether two pieces are the two sides of a free cancellation, of a commutation of far letters
or of a braid relation with exponents of one sign. -/
def samePiece : List (Fin (n - 1) × Bool) → List (Fin (n - 1) × Bool) → Bool
  | [], [a, b] => decide (b = (a.1, !a.2))
  | [a, b], [] => decide (b = (a.1, !a.2))
  | [a, b], [c, d] => decide (c = b ∧ d = a ∧ (a.1.val + 2 ≤ b.1.val ∨ b.1.val + 2 ≤ a.1.val))
  | [a, b, c], [d, e, f] => decide (c = a ∧ d = b ∧ e = a ∧ f = b ∧ a.2 = b.2 ∧
      (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val))
  | _, _ => false

/-- The word after a list of moves `(k, l, r)`: turn by `k` and replace the first `l` letters by
`r`; `none` if one of the replacements is not allowed by `samePiece`. -/
def cyclicRewrite (w : List (Fin (n - 1) × Bool)) :
    List (ℕ × ℕ × List (Fin (n - 1) × Bool)) → Option (List (Fin (n - 1) × Bool))
  | [] => some w
  | (k, l, r) :: ms =>
    if samePiece ((w.rotate k).take l) r then cyclicRewrite (r ++ (w.rotate k).drop l) ms
    else none

namespace BraidGroup

/-- The braid of two words one after the other is the product of their braids. -/
theorem mk_mk_append (u v : List (Fin (n - 1) × Bool)) :
    mk n (FreeGroup.mk (u ++ v)) = mk n (FreeGroup.mk u) * mk n (FreeGroup.mk v) := by
  rw [← map_mul, FreeGroup.mul_mk]

/-- The braid of a letter followed by its inverse is trivial. -/
theorem mk_mk_cancel (a : Fin (n - 1) × Bool) :
    mk n (FreeGroup.mk [a, (a.1, !a.2)]) = 1 := by
  have h : (FreeGroup.mk [a, (a.1, !a.2)] : FreeGroup (Fin (n - 1))) =
      FreeGroup.mk [a] * (FreeGroup.mk [a])⁻¹ := by
    rw [FreeGroup.inv_mk, FreeGroup.mul_mk]
    rfl
  rw [h, mul_inv_cancel, map_one]

/-- The braid of one letter. -/
theorem mk_mk_singleton (i : Fin (n - 1)) (s : Bool) :
    mk n (FreeGroup.mk [(i, s)]) = if s then σ i else (σ i)⁻¹ := by
  cases s
  · have h : (FreeGroup.mk [(i, false)] : FreeGroup (Fin (n - 1))) = (FreeGroup.of i)⁻¹ := rfl
    rw [h, map_inv, mk_of]
    rfl
  · exact mk_of i

/-- Far letters commute. -/
theorem mk_mk_swap {a b : Fin (n - 1) × Bool}
    (h : a.1.val + 2 ≤ b.1.val ∨ b.1.val + 2 ≤ a.1.val) :
    mk n (FreeGroup.mk [a, b]) = mk n (FreeGroup.mk [b, a]) := by
  have hc : Commute (σ a.1 : BraidGroup n) (σ b.1) :=
    h.elim (fun h => σ_comm h) fun h => (σ_comm h).symm
  rw [show [a, b] = [a] ++ [b] from rfl, show [b, a] = [b] ++ [a] from rfl, mk_mk_append,
    mk_mk_append, mk_mk_singleton, mk_mk_singleton]
  obtain ⟨i, s⟩ := a
  obtain ⟨j, t⟩ := b
  cases s <;> cases t
  exacts [hc.inv_inv.eq, hc.inv_left.eq, hc.inv_right.eq, hc.eq]

/-- The braid relation for neighbouring letters with exponents of one sign. -/
theorem mk_mk_triple {i j : Fin (n - 1)} (h : i.val + 1 = j.val) (s : Bool) :
    mk n (FreeGroup.mk [(i, s), (j, s), (i, s)]) =
      mk n (FreeGroup.mk [(j, s), (i, s), (j, s)]) := by
  have e : ∀ a b c : Fin (n - 1) × Bool, mk n (FreeGroup.mk [a, b, c]) =
      mk n (FreeGroup.mk [a]) * mk n (FreeGroup.mk [b]) * mk n (FreeGroup.mk [c]) := by
    intro a b c
    rw [← mk_mk_append, ← mk_mk_append]
    rfl
  rw [e, e, mk_mk_singleton, mk_mk_singleton]
  cases s
  · simp only [Bool.false_eq_true, if_false]
    simpa [mul_inv_rev, mul_assoc] using congrArg (·⁻¹) (σ_braid h)
  · exact σ_braid h

/-- Two pieces that pass the test have the same braid. -/
theorem mk_mk_eq_of_samePiece {r s : List (Fin (n - 1) × Bool)} (h : samePiece r s = true) :
    mk n (FreeGroup.mk r) = mk n (FreeGroup.mk s) := by
  unfold samePiece at h
  split at h
  · obtain rfl := of_decide_eq_true h
    exact (mk_mk_cancel _).symm ▸ map_one _
  · obtain rfl := of_decide_eq_true h
    exact (mk_mk_cancel _).trans (map_one _).symm
  · obtain ⟨rfl, rfl, hab⟩ := of_decide_eq_true h
    exact mk_mk_swap hab
  · rename_i a b c d e f
    obtain ⟨hc, hd, he, hf, hs, hab⟩ := of_decide_eq_true h
    obtain ⟨i, s⟩ := a
    obtain ⟨j, t⟩ := b
    subst hc hd he hf
    cases hs
    rcases hab with hab | hab
    · exact mk_mk_triple hab s
    · exact (mk_mk_triple hab s).symm
  · exact absurd h Bool.false_ne_true

end BraidGroup

variable {m : ℕ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- A turned word has the same closures. -/
theorem IsClosure.rotate {w : List (Fin (n - 1) × Bool)}
    (h : IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L) (k : ℕ) :
    IsClosure (BraidGroup.mk n (FreeGroup.mk (w.rotate k))) L := by
  rw [List.rotate_eq_drop_append_take_mod, mk_mk_append]
  have h' := h.conj (BraidGroup.mk n (FreeGroup.mk (w.take (k % w.length))))⁻¹
  conv at h' => arg 1; arg 1; arg 2; rw [← List.take_append_drop (k % w.length) w, mk_mk_append]
  simpa [mul_assoc] using h'

/-- An allowed list of moves keeps the closures. -/
theorem IsClosure.of_cyclicRewrite {w w' : List (Fin (n - 1) × Bool)}
    {ms : List (ℕ × ℕ × List (Fin (n - 1) × Bool))}
    (h : IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L) (hms : cyclicRewrite w ms = some w') :
    IsClosure (BraidGroup.mk n (FreeGroup.mk w')) L := by
  induction ms generalizing w with
  | nil =>
    obtain rfl := Option.some.inj hms
    exact h
  | cons x ms ih =>
    obtain ⟨k, l, r⟩ := x
    unfold cyclicRewrite at hms
    split_ifs at hms with hr
    refine ih ?_ hms
    have h' := h.rotate k
    rw [← List.take_append_drop l (w.rotate k), mk_mk_append, mk_mk_eq_of_samePiece hr,
      ← mk_mk_append] at h'
    exact h'

end Braid
