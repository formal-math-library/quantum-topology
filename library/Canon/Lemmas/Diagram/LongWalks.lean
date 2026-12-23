/-
Long walks through the ways in which a diagram may go on.
-/
import Canon.Lemmas.Diagram.FewEnds

/-!
# Long walks

A long walk goes through all ways in which a diagram may go on.  It follows a list of numbers, one
for each place at which an end is looked at and one for the end of each way.

## Main definition

* `RefinedNotions.Sketch.longWalk`: the walk described by a list of numbers.

## Main result

* `RefinedNotions.Sketch.IsDrawn.of_longWalk`: what holds at the end of all ways holds.
-/

open Diagram

namespace RefinedNotions

namespace Sketch

/-- A walk through all ways in which a diagram may go on.  There are `k` pieces and the arcs `A`,
which have the number `X`, and the holes are `H`.  The instructions are the list `p`; what is left
of them is given back, or nothing if they do not fit. -/
def longWalk (f : ℕ → ℕ → List (ℕ × ℕ) → List (List ℕ) → ℕ → List ℕ → List ℕ) (n : ℕ) :
    ℕ → ℕ → List (ℕ × ℕ) → List (List ℕ) → List ℕ → List ℕ :=
  n.rec (fun _ _ _ _ _ => []) fun _ w k X A H p => p.rec [] fun q p _ =>
    (Nat.beq (Nat.mod q 2) 0).rec
      (follow [] (fun x y => w k (pushArc X x y) ((x, y) :: A))
        (fun x => w (Nat.succ k) (pushArc X x (Nat.mul 16 k)) ((x, Nat.mul 16 k) :: A))
        k (Nat.mod (Nat.div q 2) 32) (Nat.div q 64) H p)
      (f k X A H (Nat.div q 2) p)

variable {D : PD} {s : Sketch} {V V₀ : ℕ → Set D.Crossing} {φ φ₀ : ℕ → D.Dart} {P : Prop}
  {L : List Piece} {f : ℕ → ℕ → List (ℕ × ℕ) → List (List ℕ) → ℕ → List ℕ → List ℕ}

/-- **What holds at the end of all ways holds.**  The known pieces are `V₀ 0`, `V₀ 1`, …, with the
ends `φ₀ 0`, `φ₀ 1`, …, and the other ones are single crossings. -/
theorem IsDrawn.of_longWalk
    (hP : ∀ (s : Sketch) V φ j r p, s.IsDrawn D V φ → (∀ v < L.length, V v = V₀ v) →
      (∀ q < 16 * L.length, φ q = φ₀ q) → s.pieces = L ++ List.replicate j ⟨4, 1, true⟩ →
        f s.pieces.length (arcNumber s.arcs) s.arcs s.holes r p ≠ [] → P)
    {n j : ℕ} {p : List ℕ} (h : s.IsDrawn D V φ) (hV : ∀ v < L.length, V v = V₀ v)
    (hφ : ∀ q < 16 * L.length, φ q = φ₀ q) (hs : s.pieces = L ++ List.replicate j ⟨4, 1, true⟩)
    (hw : longWalk f n s.pieces.length (arcNumber s.arcs) s.arcs s.holes p ≠ []) : P := by
  induction n generalizing s V φ j p with
  | zero => exact absurd rfl hw
  | succ n ih =>
    have hnil : ∀ k X A H, longWalk f n k X A H [] = [] := fun k X A H => by cases n <;> rfl
    cases p with
    | nil => exact absurd rfl hw
    | cons q p =>
      change ((Nat.beq (Nat.mod q 2) 0).rec (follow _ _ _ _ _ _ _ _) (f _ _ _ _ _ _) : List ℕ) ≠ []
        at hw
      cases h0 : Nat.beq (Nat.mod q 2) 0 with
      | true =>
        rw [h0] at hw
        exact hP s V φ j _ _ h hV hφ hs hw
      | false =>
        rw [h0] at hw
        rcases h.of_follow (fun _ _ _ => hnil _ _ _ _) hw with
          ⟨x, y, A, B, H, p', h1, h2⟩ | ⟨x, t, H, V', φ', h1, h2, h3, h4⟩
        · exact ih h1 hV hφ hs h2
        · have h5 : L.length ≤ s.pieces.length := by simp [hs]
          refine ih (j := j + 1) (p := p) h1
            (fun v hv => (h2 v (hv.trans_le h5)).trans (hV v hv))
            (fun q hq => (h3 q (hq.trans_le (Nat.mul_le_mul_left 16 h5))).trans (hφ q hq)) ?_
            fun h6 => h4 ?_
          · change s.pieces ++ _ = _
            rw [hs, List.replicate_succ', List.append_assoc]
          · change longWalk f n (s.pieces ++ _).length _ _ _ _ = [] at h6
            rwa [List.length_append] at h6

end Sketch

end RefinedNotions
