/-
Crossings that a disc of a knot diagram can give to the other disc.
-/
import Canon.JonesUnknot.Proofs.Halves.ExchangeLetters
import Canon.JonesUnknot.Proofs.Halves.ReceivedWords

/-!
# Crossings that a disc gives up

A knot diagram with the least number of crossings is made up of two discs.  The crossings on the rim
of one of them may be counted as a part of the other one, and this is a letter there.  Which letters
arise in this way, from all drawings of the disc, does not depend on the other disc.  So if one of
them makes of the other disc a disc that is no part of such a diagram, the two discs do not make up
a diagram with the least number of crossings.

## Main definitions

* `RefinedNotions.JonesUnknot.Disc.Gives`: the letters that a disc gives to the other one.
* `RefinedNotions.JonesUnknot.HasBound`: the size of the largest disc with at most six arcs on its rim
  that contains at most half of a diagram.

## Main results

* `RefinedNotions.JonesUnknot.draws_turn_iff`: a picture of one disc, or of the other one.
* `RefinedNotions.JonesUnknot.Disc.gives_act`: a disc gives up the crossing that has been added last.
* `RefinedNotions.JonesUnknot.Disc.Gives.act`, `RefinedNotions.JonesUnknot.Disc.Gives.turn`: what a larger
  disc and the pictures of a disc give up.
-/

namespace RefinedNotions.JonesUnknot

open Disc
open scoped Manifold

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {A A' B B' : Disc} {i s : ℕ}

/-- In diagrams of the knot `K` with the least number of crossings, two discs with at most six arcs
between them do not both have more than `a` crossings. -/
def HasBound (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (a : ℕ) :
    Prop :=
  ∀ A B, Draws K A B → A.rim.length ≤ 6 → min A.size B.size ≤ a

/-- The diagrams of a knot with the least number of crossings have equally many crossings. -/
theorem Draws.size_add_size (h : Draws K A B) (h' : Draws K A' B') :
    A.size + B.size = A'.size + B'.size := by
  obtain ⟨P, o, φ, ψ, hP, hA, hmin⟩ := h
  obtain ⟨P', o', φ', ψ', hP', hA', hmin'⟩ := h'
  have h1 := (hmin _ _ hP').1
  have h2 := (hmin' _ _ hP).1
  rw [hA.card, hA'.card] at h1 h2
  omega

namespace Disc

/-- The picture of one disc of a diagram that takes the place of the picture `s` of the other one,
if there are `m` arcs between them. -/
def facing (m s : ℕ) : ℕ := bif s / 2 % 2 == 1 then 4 * (m - s / 4 % m) + s % 4 else s

/-- The picture of a disc that takes the place of a picture of the other disc. -/
theorem turn_facing (A : Disc) (s : ℕ) : A.turn (facing A.rim.length s) =
    (A.rotate (s / 4)).picture (s / 2 % 2 == 1) (s % 2 == 1) := by
  rw [picture_rotate, turn, facing]
  cases hf : s / 2 % 2 == 1
  · simp [hf]
  · rw [cond_true, cond_true, show ∀ x, (4 * x + s % 4) / 2 % 2 = s / 2 % 2 by omega, hf,
      show ∀ x, (4 * x + s % 4) % 2 = s % 2 by omega, show ∀ x, (4 * x + s % 4) / 4 = x by omega]

/-- Turning the rim of one disc is turning the rim of the other one. -/
theorem facing_four_mul (m q : ℕ) : facing m (4 * q) = 4 * q := by
  rw [facing, show 4 * q / 2 % 2 = 0 by omega]
  rfl

end Disc

/-- **A picture of one disc of a diagram** may be replaced by a picture of the other one, for the
same knot or its mirror image. -/
theorem draws_turn_iff : Draws K A (B.turn s) ↔
    Draws (bif s % 2 == 1 then K.sphereMirror else K) (A.turn (facing A.rim.length s)) B := by
  rw [turn, ← draws_rotate, turn_facing]
  cases s / 2 % 2 == 1 <;> cases s % 2 == 1
  · exact Iff.rfl
  · rw [← draws_mirror_iff, picture, cond_true, cond_false, mirror_mirror]
    exact Iff.rfl
  · rw [← draws_turnOver_iff, picture, cond_true, cond_false, turnOver_turnOver]
    exact Iff.rfl
  · rw [← draws_turnOver_iff, ← draws_mirror_iff, picture, cond_true, cond_true, turnOver_turnOver,
      mirror_mirror, mirror_turnOver]
    exact Iff.rfl

namespace Disc

/-- The disc `B` gives up the crossing of the letter `i`: in each diagram that is made up of a disc
and `B`, or of discs that take their places, this crossing can be added to the first disc and taken
away from the other one. -/
def Gives (B : Disc) (i : ℕ) : Prop := ∀ K A, Draws K A B → ∃ C : Disc, Draws K (A.act i) C

/-- Equivalent discs give up the same crossings. -/
theorem Gives.congr (h : B.Gives i) (hB : B ≈ B') : B'.Gives i :=
  fun K A hA => h K A (hA.congr (Setoid.refl A) (Setoid.symm hB))

/-- **A disc gives up the crossing that has been added last.** -/
theorem gives_act (hA : A.IsWellFormed) (h3 : 3 ≤ A.rim.length) :
    (A.act i).Gives (receivedLetter (A.act i).rim.length 0 i) := by
  intro K B h
  have hl := h.length_rim
  have h1 := (draws_act_iff hA h.isWellFormed h3 hl.symm).1 h.symm
  have h2 := B.receive_rotate 0 i
  rw [rotate, List.rotate_zero] at h2
  rw [h2, rotate_rotate, ← draws_rotate, hl.symm] at h1
  exact ⟨_, h1.symm⟩

/-- **The crossings that a picture of a disc gives up.** -/
theorem Gives.turn (h : B.Gives i) (h3 : 3 ≤ B.rim.length) (s : ℕ) :
    (B.turn s).Gives (turnedLetter B.rim.length (facing B.rim.length s) i) := by
  intro K A hK
  have hl := hK.length_rim
  rw [length_rim_turn] at hl
  obtain ⟨C, hC⟩ := h _ _ (draws_turn_iff.1 hK)
  have h1 := draws_turn_iff.1
    (hC.congr (turn_act hK.isWellFormed (hl ▸ h3) _ i) (Setoid.refl C)).symm
  have h2 : turnAfter A.rim.length (facing A.rim.length s) i % 2 = s % 2 := by
    unfold turnAfter facing
    cases s / 2 % 2 == 1 <;> cases (_ : ℕ) / 2 % 2 == 1 <;> simp <;> omega
  have h4 : ∀ e : Bool, (bif e then (bif e then K.sphereMirror else K).sphereMirror
      else bif e then K.sphereMirror else K) = K := fun e => by
    cases e
    · rfl
    · exact LinkPoly.MortonCromwell.sphereMirror_sphereMirror_eq K
  rw [h2, h4] at h1
  exact ⟨_, hl ▸ h1.symm⟩

/-- **The crossings that a disc gives up are given up by a larger disc**, if they can change their
order with the new crossing. -/
theorem Gives.act {g g' i' : ℕ} (h : A.Gives g) (hA : A.IsWellFormed) (h3 : 3 ≤ A.rim.length)
    (H : exchangeLetters (A.act i).rim.length (receivedLetter (A.act i).rim.length 0 i)
      (turnedLetter A.rim.length (4 * (i % 6 / 2 + 1 + i / 6)) g) = some (g', i', s)) :
    (A.act i).Gives g' := by
  intro K B hK
  have hl := hK.length_rim
  have hB := hK.isWellFormed
  have h1 := (draws_act_iff hA hB h3 hl.symm).1 hK.symm
  have h2 := B.receive_rotate 0 i
  rw [rotate, List.rotate_zero] at h2
  rw [h2, rotate_rotate, ← draws_rotate, ← turn_four_mul] at h1
  obtain ⟨C, hC⟩ := h.turn h3 _ K _ h1.symm
  have hs : ∃ p, s = 4 * p := by
    simp only [exchangeLetters] at H
    split_ifs at H
    · exact ⟨_, (congrArg (fun x => x.2.2) (Option.some.inj H)).symm⟩
    · exact ⟨_, (congrArg (fun x => x.2.2) (Option.some.inj H)).symm⟩
  obtain ⟨p, rfl⟩ := hs
  rw [hl] at H
  rw [facing_four_mul] at hC
  have h5 := (fits_exchangeLetters H).2
  have h6 := hC.congr (act_act_equiv hB H) (Setoid.refl C)
  rw [turn_four_mul, draws_rotate] at h6
  exact ⟨_, (draws_act_iff (hB.act _) h6.symm.isWellFormed
    (by rw [length_rim_act h5.1]; exact h5.2.1) h6.length_rim).1 h6⟩

end Disc

end RefinedNotions.JonesUnknot
