/-
The symmetry of discs with two crossings, and relations between longer words.
-/
import Canon.JonesUnknot.Proofs.Halves.SingleCrossing

/-!
# Discs with two crossings, and longer words

A disc with two crossings that are joined by one or two arcs may be grown from either of them.  So
it has a symmetry, up to the labels, and this gives relations between longer words: a relation
between two words that make the same disc up to a picture is still one when a letter is added on
both sides.

## Main results

* `RefinedNotions.JonesUnknot.Disc.single_attach_equiv`: the two crossings change roles.
* `RefinedNotions.JonesUnknot.relates_single_swap`: the same in letters.
* `RefinedNotions.JonesUnknot.Relates.concat`: one more letter on both sides of a relation.
-/

namespace RefinedNotions.JonesUnknot

open Disc

/-- The two crossings of a disc change roles. -/
theorem Disc.single_attach_equiv {r : ℕ} (h0 : 0 < r) (h3 : r < 3) (b b' : Bool) :
    (single b).attach r b' ≈ ((single b').attach r b).rotate (4 - r) := by
  have hσ : ∀ d, rename (Equiv.swap 0 1) (fun _ => 0) d =
      if d < 4 then d + 4 else if d < 8 then d - 4 else d := fun d => by
    simp only [rename, Equiv.swap_apply_def]
    split_ifs <;> lia
  have h : IsRenamed (Equiv.swap 0 1) (fun _ => 0) ((single b).attach r b')
      (((single b').attach r b).rotate (4 - r)) := by
    refine ⟨rfl, fun c => ?_, fun c => ?_, fun x y => ?_, ?_⟩
    · change Equiv.swap 0 1 c < 2 ↔ c < 2
      rw [Equiv.swap_apply_def]
      split_ifs <;> lia
    · match c with
      | 0 | 1 => simp [single, attach, rotate]
      | c + 2 =>
        rw [Equiv.swap_apply_of_ne_of_ne (by lia) (by lia)]
        simp [single, attach, rotate]
    · have key : ∀ d n, n < 8 → (rename (Equiv.swap 0 1) (fun _ => 0) d = n ↔
          d = (n + 4) % 8) := fun d n hn => by
        rw [hσ]
        split_ifs <;> lia
      interval_cases r <;> simp [single, attach, rotate, key, List.range'] <;> tauto
    · interval_cases r <;> simp [single, attach, rotate, hσ, List.range']
  exact h.equiv (((isWellFormed_single b').attach (by lia) b).rotate _)
    ((isWellFormed_single b).attach (by omega) b')

/-- **The two crossings of a disc change roles**, in letters. -/
theorem relates_single_swap (b : Bool) {g : ℕ} (hg : g % 6 / 2 < 2) :
    Relates (single b) [] g [g % 6 / 2 * 2 + (g / 6 + g) % 2]
      (4 * (3 - g % 6 / 2) + (b ^^ (g % 2 == 1)).toNat) := by
  obtain ⟨r, hr⟩ : ∃ r, g % 6 / 2 = r := ⟨_, rfl⟩
  have he := (b ^^ (g % 2 == 1)).toNat_le
  refine ⟨⟨Nat.le_succ 3, trivial⟩, ⟨Nat.le_succ 3, trivial⟩, fun _ => ?_, fun h => by lia⟩
  have h1 : (single b).act g ≈ ((single (g % 2 == 1)).attach (r + 1)
      (b ^^ decide (g / 6 % 2 = 1))).rotate (4 - (r + 1)) := by
    rw [act, hr]
    exact Setoid.trans (attach_equiv ((isWellFormed_single b).rotate _) (isWellFormed_single _)
      (single_rotate_equiv b _) r.succ_pos (by omega) (by simp [single, rotate]; lia) _)
      (single_attach_equiv r.succ_pos (by lia) _ _)
  have h2 : (single b).act (r * 2 + (g / 6 + g) % 2) =
      (single b).attach (r + 1) ((g / 6 + g) % 2 == 1) := by
    rw [act, show (r * 2 + (g / 6 + g) % 2) / 6 = 0 by lia,
      show (r * 2 + (g / 6 + g) % 2) % 6 / 2 = r by lia,
      show (r * 2 + (g / 6 + g) % 2) % 2 = (g / 6 + g) % 2 by omega, rotate, List.rotate_zero]
  have h3 (e : Bool) : ((single b).attach (r + 1) ((g / 6 + g) % 2 == 1)).picture false e =
      (single (b ^^ e)).attach (r + 1) (((g / 6 + g) % 2 == 1) ^^ e) := by
    cases e
    · simp [picture]
    · exact (mirror_attach _ _ _).trans (by simp [mirror, single])
  rw [List.foldl_cons, List.foldl_nil, hr, h2, turn]
  have h4 : ((4 * (3 - r) + (b ^^ (g % 2 == 1)).toNat) % 2 == 1) = (b ^^ (g % 2 == 1)) := by
    rw [show (4 * (3 - r) + (b ^^ (g % 2 == 1)).toNat) % 2 = (b ^^ (g % 2 == 1)).toNat by lia]
    cases b ^^ (g % 2 == 1) <;> rfl
  have h5 : (b ^^ decide (g / 6 % 2 = 1)) = ((g / 6 + g) % 2 == 1 ^^ (b ^^ (g % 2 == 1))) := by
    rcases Nat.mod_two_eq_zero_or_one g with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one (g / 6) with h' | h' <;> simp [h, h', Nat.add_mod]
  rw [h4, show (4 * (3 - r) + (b ^^ (g % 2 == 1)).toNat) / 2 % 2 = 0 by lia,
    show (4 * (3 - r) + (b ^^ (g % 2 == 1)).toNat) / 4 = 4 - (r + 1) by lia, List.foldl_nil]
  change _ ≈ (((single b).attach (r + 1) ((g / 6 + g) % 2 == 1)).picture false _).rotate _
  rwa [h3, ← h5, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

variable {A : Disc} {u v : List ℕ} {g s i : ℕ}

/-- A word can be read if its beginning can and more than two arcs are left for its last letter. -/
theorem Fits.concat : ∀ {u : List ℕ} {A : Disc}, Fits A.rim.length u →
    3 ≤ (u.foldl act A).rim.length → Fits A.rim.length (u ++ [i])
  | [], _, _, h => ⟨h, trivial⟩
  | j :: u, A, h, h3 => ⟨h.1, by
      have := Fits.concat (u := u) (A := A.act j) (by rw [length_rim_act h.1]; exact h.2) h3
      rwa [length_rim_act h.1] at this⟩

/-- **One more letter on both sides of a relation.** -/
theorem Relates.concat (h : Relates A u g v s) (hA : A.IsWellFormed) (hs : s < 32) {m : ℕ}
    (hm : (v.foldl Disc.act A).rim.length = m) (h3 : 3 ≤ m) (h8 : m ≤ 8) (i : ℕ) :
    Relates A (u ++ [g]) i (v ++ [turnedLetter m s i]) (turnAfter m s i) := by
  have h1 := h.equiv hs
  have h2 : ((u ++ [g]).foldl Disc.act A).rim.length = m := by
    rw [List.foldl_append, ← hm]
    exact h1.1.trans (length_rim_turn _ _)
  have h4 : turnAfter m s i < 32 := by
    unfold turnAfter
    cases s / 2 % 2 == 1 <;> simp only [cond_true, cond_false] <;> lia
  refine ⟨h.fits_left.concat (h2 ▸ h3), h.fits_right.concat (hm ▸ h3), fun _ => ?_,
    fun h => absurd h (not_le.2 h4)⟩
  have hv : (v.foldl Disc.act A).IsWellFormed := hA.foldl v
  rw [List.foldl_append, List.foldl_append]
  refine Setoid.trans (act_equiv ((hA.foldl u).act g) (hv.turn s) h1 ?_ i) ?_
  · rw [List.foldl_append] at h2
    exact h3.trans_eq h2.symm
  · have := turn_act hv (hm ▸ h3) s i
    rwa [hm] at this

end RefinedNotions.JonesUnknot
