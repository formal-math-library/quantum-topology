/-
Strands through rows with vertical strands beside them.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Pad
import Canon.Lemmas.Diagram.SlicedCycle
import Canon.Lemmas.Diagram.SlicedLookup

/-!
# Strands through a padded row

In a row with vertical strands on both sides the strands of the middle go as before, shifted, and
the others go straight. In an oriented row a strand keeps its direction from end to end.

## Main results

* `Kontsevich.Level.Shape.IsPadding.simpleThrough_middle`, `simpleThrough_outside`.
* `Diagram.dir_simpleThrough`: the direction at the other end of a strand.
-/

open Diagram (Elementary simpleEnds simpleThrough)
open Diagram.Sliced (orientedRow)

namespace Diagram

/-- A strand of a row in front goes as in that row. -/
theorem simpleThrough_append_left (s s' : List Elementary) (side : Bool) (a : ℕ)
    (ha : a < simpleEnds s side) :
    simpleThrough (s ++ s') (side, a) = simpleThrough s (side, a) := by
  induction s generalizing a with
  | nil => simp [simpleEnds] at ha
  | cons e s ih =>
    rw [simpleEnds_cons] at ha
    simp only [List.cons_append, simpleThrough]
    split_ifs with h
    · rfl
    · rw [ih _ (by omega)]

/-- A strand of a row behind goes as in that row, shifted by the ends of the row in front. -/
theorem simpleThrough_append_right (s s' : List Elementary) (side : Bool) (a : ℕ) :
    simpleThrough (s ++ s') (side, simpleEnds s side + a) =
      ((simpleThrough s' (side, a)).1,
        simpleEnds s (simpleThrough s' (side, a)).1 + (simpleThrough s' (side, a)).2) := by
  induction s generalizing a with
  | nil => simp [simpleEnds]
  | cons e s ih =>
    simp only [List.cons_append, simpleThrough, simpleEnds_cons]
    rw [if_neg (by omega), show e.ends side + simpleEnds s side + a - e.ends side =
      simpleEnds s side + a by omega, ih]
    exact Prod.ext rfl (by simp only; omega)

/-- The direction at an end of a row. -/
def endDir (t b : List Bool) (x : Bool × ℕ) : Bool :=
  if x.1 then t.getD x.2 false else b.getD x.2 false

/-- **A strand keeps its direction along an oriented row.** -/
theorem dir_simpleThrough : ∀ {s : List Elementary} {t b : List Bool},
    orientedRow s t b = true → ∀ {x : Bool × ℕ}, x.2 < simpleEnds s x.1 →
      endDir t b (simpleThrough s x) = ((x.1 ^^ (simpleThrough s x).1) ^^ !endDir t b x)
  | [], t, b, _, x, hx => by simp [simpleEnds] at hx
  | e :: s, t, b, h, (side, a), hx => by
    rw [simpleEnds_cons] at hx
    simp only [simpleThrough]
    have key : ∀ {e : Elementary} {t b : List Bool}, orientedRow (e :: s) t b = true →
        ∃ t₀ b₀ t₁ b₁, t = t₀ ++ t₁ ∧ b = b₀ ++ b₁ ∧ t₀.length = e.ends true ∧
          b₀.length = e.ends false ∧ orientedRow s t₁ b₁ = true ∧
          ∀ side a, a < e.ends side →
            endDir t₀ b₀ (e.through (side, a)) =
              ((side ^^ (e.through (side, a)).1) ^^ !endDir t₀ b₀ (side, a)) ∧
            (e.through (side, a)).2 < e.ends (e.through (side, a)).1 := by
      intro e t b h
      cases e with
      | id =>
        rcases t with _ | ⟨x, t⟩ <;> rcases b with _ | ⟨y, b⟩ <;>
          simp [orientedRow] at h
        obtain ⟨rfl, h⟩ := h
        exact ⟨[x], [x], t, b, rfl, rfl, rfl, rfl, h, fun side a ha => by
          cases side <;> simp [Elementary.ends] at ha <;> subst ha <;>
            simp [Elementary.through, endDir, Elementary.ends]⟩
      | crossPos =>
        rcases t with _ | ⟨x, _ | ⟨x', t⟩⟩ <;> rcases b with _ | ⟨y, _ | ⟨y', b⟩⟩ <;>
          simp [orientedRow] at h
        obtain ⟨⟨rfl, rfl⟩, h⟩ := h
        exact ⟨[x, x'], [x', x], t, b, rfl, rfl, rfl, rfl, h, fun side a ha => by
          rcases a with _ | _ | a <;> cases side <;>
            simp [Elementary.through, endDir, Elementary.ends] at ha ⊢⟩
      | crossNeg =>
        rcases t with _ | ⟨x, _ | ⟨x', t⟩⟩ <;> rcases b with _ | ⟨y, _ | ⟨y', b⟩⟩ <;>
          simp [orientedRow] at h
        obtain ⟨⟨rfl, rfl⟩, h⟩ := h
        exact ⟨[x, x'], [x', x], t, b, rfl, rfl, rfl, rfl, h, fun side a ha => by
          rcases a with _ | _ | a <;> cases side <;>
            simp [Elementary.through, endDir, Elementary.ends] at ha ⊢⟩
      | max =>
        rcases b with _ | ⟨y, _ | ⟨y', b⟩⟩ <;> simp [orientedRow] at h
        obtain ⟨hy, h⟩ := h
        exact ⟨[], [y, y'], t, b, rfl, rfl, rfl, rfl, h, fun side a ha => by
          rcases a with _ | _ | a <;> cases side <;>
            simp [Elementary.through, endDir, Elementary.ends] at ha ⊢ <;>
            cases y <;> cases y' <;> simp at hy ⊢⟩
      | min =>
        rcases t with _ | ⟨x, _ | ⟨x', t⟩⟩ <;> simp [orientedRow] at h
        obtain ⟨hy, h⟩ := h
        exact ⟨[x, x'], [], t, b, rfl, rfl, rfl, rfl, h, fun side a ha => by
          rcases a with _ | _ | a <;> cases side <;>
            simp [Elementary.through, endDir, Elementary.ends] at ha ⊢ <;>
            cases x <;> cases x' <;> simp at hy ⊢⟩
    obtain ⟨t₀, b₀, t₁, b₁, rfl, rfl, ht, hb, hs, he⟩ := key h
    have hlo : ∀ (σ : Bool) (c : ℕ), c < e.ends σ →
        endDir (t₀ ++ t₁) (b₀ ++ b₁) (σ, c) = endDir t₀ b₀ (σ, c) := by
      intro σ c hc
      cases σ <;> simp only [endDir, Bool.false_eq_true, if_false, if_true] <;>
        exact List.getD_append _ _ _ _ (by omega)
    have hhi : ∀ (σ : Bool) (c : ℕ),
        endDir (t₀ ++ t₁) (b₀ ++ b₁) (σ, e.ends σ + c) = endDir t₁ b₁ (σ, c) := by
      intro σ c
      cases σ <;> simp only [endDir, Bool.false_eq_true, if_false, if_true] <;>
        rw [List.getD_append_right _ _ _ _ (by omega)] <;> congr 1 <;> omega
    split_ifs with ha
    · obtain ⟨e1, e2⟩ := he side a ha
      rw [← Prod.eta (e.through (side, a)), hlo _ _ e2, hlo _ _ ha, e1]
    · have hx' : ((side, a - e.ends side) : Bool × ℕ).2 < simpleEnds s side := by
        simp only at hx ⊢; omega
      have ih := dir_simpleThrough hs hx'
      have ea : endDir (t₀ ++ t₁) (b₀ ++ b₁) (side, a) = endDir t₁ b₁ (side, a - e.ends side) := by
        rw [← hhi side (a - e.ends side)]
        congr 2
        omega
      rw [Nat.add_comm, hhi, ea]
      exact ih

end Diagram

namespace Kontsevich.Level.Shape

variable {o q : ℕ} {l l' : Shape}

/-- The middle of a padded row works as the old row. -/
theorem IsPadding.simpleThrough_middle (h : IsPadding o q l l') {side : Bool} {a : ℕ}
    (ha : a < simpleEnds l.row side) :
    simpleThrough l'.row (side, o + a) =
      ((simpleThrough l.row (side, a)).1, o + (simpleThrough l.row (side, a)).2) := by
  rw [h.row, List.append_assoc, Diagram.simpleThrough_replicate_right,
    Diagram.simpleThrough_append_left _ _ _ _ ha]

/-- The strands beside the middle of a padded row go straight. -/
theorem IsPadding.simpleThrough_outside (h : IsPadding o q l l') {side : Bool} {a : ℕ} :
    (a < o → simpleThrough l'.row (side, a) = (!side, a)) ∧
      (a < q → simpleThrough l'.row (side, o + (simpleEnds l.row side + a)) =
        (!side, o + (simpleEnds l.row (!side) + a))) := by
  rw [h.row, List.append_assoc]
  refine ⟨fun ha => Diagram.simpleThrough_replicate_left _ _ _ _ ha, fun ha => ?_⟩
  rw [Diagram.simpleThrough_replicate_right, Diagram.simpleThrough_append_right,
    ← List.append_nil (List.replicate q Elementary.id),
    Diagram.simpleThrough_replicate_left _ _ _ _ ha]

end Kontsevich.Level.Shape
