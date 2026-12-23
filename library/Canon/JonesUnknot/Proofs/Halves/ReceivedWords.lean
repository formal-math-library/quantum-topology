/-
Words of crossings that change sides between the two discs of a knot diagram.
-/
import Canon.JonesUnknot.Proofs.Halves.Words

/-!
# Words that change sides

Let a knot diagram be made up of two discs, and let the first one arise from a smaller disc by a
word of crossings.  These crossings may be counted as a part of the second disc instead.  There they
are read in the opposite order, and a crossing that meets the first disc in `r` arcs meets the other
one in `4 - r` arcs.

* `RefinedNotions.JonesUnknot.Disc.received`: the word on the second disc.
* `RefinedNotions.JonesUnknot.draws_foldl_act`: all crossings of a word change sides.
-/

namespace RefinedNotions.JonesUnknot

namespace Disc

/-- The letter on a disc with `m` arcs on its rim, read from the place `q`, for a crossing that is
the letter `i` on the disc on the other side. -/
def receivedLetter (m q i : ℕ) : ℕ :=
  6 * ((q + (m - (3 - i % 6 / 2))) % m) + if i % 6 / 2 = 1 then i % 6 else 5 - i % 6

/-- The word on the other side of a disc for a word on a disc with `m` arcs on its rim, and the
place from which the rim is read afterwards. -/
def received : ℕ → List ℕ → List ℕ × ℕ
  | _, [] => ([], 0)
  | m, i :: w =>
    let m' := m + 2 - 2 * (i % 6 / 2)
    ((received m' w).1 ++ [receivedLetter m' (received m' w).2 i], i % 6 / 2 + 1 + i / 6)

/-- A crossing that comes from the other side is added by a letter. -/
theorem receive_rotate (B : Disc) (q i : ℕ) :
    (B.rotate q).receive (i % 6 / 2 + 1) (i % 2 == 1) =
      (B.act (receivedLetter B.rim.length q i)).rotate (i % 6 / 2 + 1) := by
  have key : ∀ a < 6, (if a / 2 = 1 then a else 5 - a) < 6 ∧
      4 - (a / 2 + 1) = (if a / 2 = 1 then a else 5 - a) / 2 + 1 ∧
      ((a % 2 == 1) ^^ decide ((a / 2 + 1) % 2 = 1)) =
        ((if a / 2 = 1 then a else 5 - a) % 2 == 1) := by decide
  obtain ⟨h1, h2, h3⟩ := key (i % 6) (Nat.mod_lt _ (by norm_num))
  have h4 : i % 6 % 2 = i % 2 := by lia
  rw [h4] at h3
  rw [receive, act, receivedLetter, h3, rotate_rotate, length_rim_rotate, h2]
  generalize (if i % 6 / 2 = 1 then i % 6 else 5 - i % 6) = a at *
  have e : 3 - i % 6 / 2 = a / 2 + 1 := by lia
  rw [e, show ∀ x, (6 * x + a) / 6 = x by omega, show ∀ x, (6 * x + a) % 6 = a by omega,
    show ∀ x, (6 * x + a) % 2 = a % 2 by lia, rotate_mod]

end Disc

open Disc

variable {A B : Disc}

/-- A crossing on the rim of one disc of a diagram may be counted as a part of the other one. -/
theorem draws_act_iff {K} (hA : A.IsWellFormed) (hB : B.IsWellFormed) (h3 : 3 ≤ A.rim.length)
    {i : ℕ} (hl : B.rim.length = (A.act i).rim.length) :
    Draws K (A.act i) B ↔
      Draws K A ((B.receive (i % 6 / 2 + 1) (i % 2 == 1)).rotate (i / 6)) := by
  rw [length_rim_act h3] at hl
  rw [← draws_rotate]
  exact ⟨fun h => h.receive (hA.rotate _) (by lia) (by rw [length_rim_rotate]; lia),
    fun h => h.attach hB (by lia) (by lia) (by omega)⟩

/-- **The crossings of a word may be counted as a part of the other disc.** -/
theorem draws_foldl_act : ∀ (w : List ℕ) {A B : Disc}, A.IsWellFormed → B.IsWellFormed →
    Fits A.rim.length w → B.rim.length = (w.foldl act A).rim.length →
      ((received A.rim.length w).1.foldl act B).rim.length = A.rim.length ∧
        ∀ {K}, Draws K (w.foldl act A) B ↔ Draws K A
          (((received A.rim.length w).1.foldl act B).rotate (received A.rim.length w).2)
  | [], A, B, _, _, _, hl => ⟨hl, by simp [received, rotate]⟩
  | i :: w, A, B, hA, hB, hw, hl => by
    have hm := length_rim_act hw.1 i
    obtain ⟨h1, h2⟩ := draws_foldl_act w (hA.act i) hB (by rw [hm]; exact hw.2) hl
    rw [hm] at h1 h2
    set m := A.rim.length + 2 - 2 * (i % 6 / 2) with hm'
    set u := received m w
    have hX := hB.foldl u.1
    have hr : received A.rim.length (i :: w) =
      (u.1 ++ [receivedLetter m u.2 i], i % 6 / 2 + 1 + i / 6) := rfl
    have h3 := hw.1
    rw [hr]
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨?_, fun {K} => ?_⟩
    · have h4 := length_rim_receive (r := i % 6 / 2 + 1) (by lia) ((u.1.foldl act B).rotate u.2)
        (i % 2 == 1)
      rw [receive_rotate, length_rim_rotate, length_rim_rotate, h1] at h4
      lia
    · rw [h2, draws_act_iff hA (hX.rotate _) hw.1 (by rw [length_rim_rotate, h1, hm]),
        receive_rotate, rotate_rotate, h1]

end RefinedNotions.JonesUnknot
