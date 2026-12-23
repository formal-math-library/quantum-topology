/-
Strands from one end of a disc to another one as words of letters.
-/
import Canon.JonesUnknot.Proofs.Halves.PassBehind
import Canon.JonesUnknot.Proofs.Halves.PassLetters
import Canon.JonesUnknot.Proofs.Halves.ReceivedWords

/-!
# Strands that join two ends of a disc, in letters

Two opposite ends of a disc are joined by a strand that crosses all arcs on the rim between them,
always above them or always below them.  Then it may cross the arcs on the other side instead.

## Main results

* `RefinedNotions.JonesUnknot.isRelation_joining_two`: two arcs on each side.
* `RefinedNotions.JonesUnknot.isRelation_joining_three`: three arcs on each side.
-/

namespace RefinedNotions.JonesUnknot

open Disc

variable {A : Disc} {m p q q' t : ℕ} {b : Bool} {u w w' : List ℕ}

/-- Two words are the same strand on the other disc of the diagram, along one half of its rim and
along the other half. -/
theorem Disc.IsGrown.foldl_equiv (hA : A.IsGrown m) (h0 : 0 < p) (hw : Fits A.rim.length w)
    (hw' : Fits A.rim.length w') (hl : (w.foldl act A).rim.length = 2 * p)
    (hl' : (w'.foldl act A).rim.length = 2 * p)
    (hr : received A.rim.length w = (u, q)) (hr' : received A.rim.length w' = (u, q'))
    (hq : q' % A.rim.length = (q + (p + 1)) % A.rim.length)
    (hu : ∀ B : Disc, u.foldl act B = (B.rotate t).passed b p) :
    w.foldl act A ≈ (w'.foldl act A).rotate p := by
  have hAw := hA.isWellFormed
  refine ⟨by rw [length_rim_rotate, hl, hl'], fun K B => ?_⟩
  have comm : ∀ {X Y : Disc}, Draws K X Y ↔ Draws K Y X := ⟨Draws.symm, Draws.symm⟩
  have key : B.IsWellFormed → B.rim.length = 2 * p →
      (Draws K (w.foldl act A) B ↔ Draws K ((w'.foldl act A).rotate p) B) := fun hB hBl => by
    have h1 := (draws_foldl_act w hAw hB hw (hBl.trans hl.symm)).2 (K := K)
    have h2 := (draws_foldl_act w' hAw (hB.rotate p) hw' (by
      rw [length_rim_rotate, hBl, hl'])).2 (K := K)
    have h3 : Draws K (A.rotate q) ((B.rotate t).passed b p) ↔
        Draws K (A.rotate q') (((B.rotate p).rotate t).passed b p) := by
      rw [← A.rotate_mod q', hq, rotate_mod, ← rotate_rotate, draws_rotate (p := p + 1), comm,
        draws_passed_iff (hB.rotate t) (hA.rotate q) h0 ((length_rim_rotate _ _).trans hBl), comm,
        rotate_rotate, rotate_rotate, add_comm t]
    rw [h1, draws_rotate, h2, hr, hr', hu, hu, ← draws_rotate, h3, draws_rotate]
  exact ⟨fun h => (key h.symm.isWellFormed (h.length_rim.trans hl)).1 h, fun h =>
    (key h.symm.isWellFormed (h.length_rim.trans ((length_rim_rotate _ _).trans hl'))).2 h⟩

/-- A strand over two arcs that joins two ends, on the other disc of the diagram. -/
theorem received_two {h : ℕ} (hh : h % 6 / 2 = 1) :
    received 6 [h, 11 - h % 2] = ([18 + h % 2, 14 + h % 2], h / 6 + 2) := by
  have h1 : (11 - h % 2) % 6 = 5 - h % 2 := by lia
  have h2 : (5 - h % 2) / 2 = 2 := by lia
  simp [received, receivedLetter, hh, h1, h2]
  omega

/-- A strand over three arcs that joins two ends, on the other disc of the diagram. -/
theorem received_three {h : ℕ} (hh : h % 6 / 2 = 1) :
    received 8 [h, 8 + h % 2, 11 - h % 2] =
      ([30 + h % 2, 14 + h % 2, 8 + h % 2], h / 6 + 2) := by
  have h1 : (11 - h % 2) % 6 = 5 - h % 2 := by omega
  have h2 : (5 - h % 2) / 2 = 2 := by lia
  have h3 : (8 + h % 2) % 6 = 2 + h % 2 := by omega
  have h4 : (2 + h % 2) / 2 = 1 := by omega
  have h5 : (8 + h % 2) / 6 = 1 := by omega
  simp [received, receivedLetter, hh, h1, h2, h3, h4, h5]
  omega

/-- **A strand that joins two opposite ends** of a disc with six ends crosses two arcs on either
side. -/
theorem isRelation_joining_two {h : ℕ} (hh : h % 6 / 2 = 1) :
    IsRelation 6 [h] (11 - h % 2) [(h + 18) % 36, 11 - h % 2] 8 := by
  intro A k hA hm
  have h1 : (h + 18) % 36 % 6 / 2 = 1 := by omega
  have h2 : (h + 18) % 36 % 2 = h % 2 := by omega
  have hf : ∀ {i}, i % 6 / 2 = 1 → Fits A.rim.length [i, 11 - h % 2] := fun hi => by
    rw [hm]
    exact ⟨by lia, by lia, trivial⟩
  have hl : ∀ {i}, i % 6 / 2 = 1 → ([i, 11 - h % 2].foldl act A).rim.length = 2 * 2 :=
    fun {i} hi => by
      have h3 := length_rim_act (A := A) (by lia) i
      exact (length_rim_act (by lia) _).trans (by lia)
  refine ⟨hf hh, hf h1, fun _ => hA.foldl_equiv two_pos (hf hh) (hf h1) (hl hh) (hl h1)
    (by rw [hm, received_two hh]) (by rw [hm, ← h2, received_two h1]) (by rw [hm]; omega)
    (b := h % 2 == 1) (t := 3) fun B => ?_, fun h => absurd h (by norm_num)⟩
  have h3 : (18 + h % 2) % 2 = h % 2 := by omega
  have h4 := act_act_eq_passed (A := B) (h := 18 + h % 2) (by omega)
  rwa [h3, show (18 + h % 2) / 6 = 3 by omega] at h4

/-- **A strand that joins two opposite ends** of a disc with eight ends crosses three arcs on either
side. -/
theorem isRelation_joining_three {h : ℕ} (hh : h % 6 / 2 = 1) :
    IsRelation 8 [h, 8 + h % 2] (11 - h % 2) [(h + 24) % 48, 8 + h % 2, 11 - h % 2] 12 := by
  intro A k hA hm
  have h1 : (h + 24) % 48 % 6 / 2 = 1 := by lia
  have h2 : (h + 24) % 48 % 2 = h % 2 := by omega
  have hf : ∀ {i}, i % 6 / 2 = 1 → Fits A.rim.length [i, 8 + h % 2, 11 - h % 2] := fun hi => by
    rw [hm]
    exact ⟨by lia, by omega, by lia, trivial⟩
  have hl : ∀ {i}, i % 6 / 2 = 1 →
      ([i, 8 + h % 2, 11 - h % 2].foldl act A).rim.length = 2 * 3 := fun {i} hi => by
    have h3 := length_rim_act (A := A) (by lia) i
    have h4 := length_rim_act (A := A.act i) (by lia) (8 + h % 2)
    exact (length_rim_act (by lia) _).trans (by lia)
  refine ⟨hf hh, hf h1, fun _ => hA.foldl_equiv three_pos (hf hh) (hf h1) (hl hh) (hl h1)
    (by rw [hm, received_three hh]) (by rw [hm, ← h2, received_three h1]) (by rw [hm]; lia)
    (b := h % 2 == 1) (t := 5) fun B => ?_, fun h => absurd h (by norm_num)⟩
  have h3 : (30 + h % 2) % 2 = h % 2 := by lia
  have h4 := act_act_eq_passed (A := B) (h := 30 + h % 2) (by omega)
  rw [h3, show (30 + h % 2) / 6 = 5 by omega] at h4
  exact (congrArg (act · (8 + h % 2)) h4).trans (passed_act _ 1 (Nat.mod_lt _ two_pos))

end RefinedNotions.JonesUnknot
