/-
Levels of q-tangle diagrams with vertical strands beside them.
-/
import Canon.Kontsevich.Combinatorial.Integral
import Canon.Lemmas.Kontsevich.Combinatorial.OfShapes
import Canon.Lemmas.Kontsevich.Combinatorial.SubstituteCoherence
import Canon.Lemmas.Kontsevich.Combinatorial.LevelSteps
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.Levels
import Canon.Lemmas.StrandChord.BraidRep

/-!
# Levels with vertical strands beside them

A word put to the left or to the right of both cuts of a level gives a level with vertical strands
beside the old piece. Its row is the old row between vertical strands and its value is the old
value moved to the places of the old strands.

## Main definitions and results

* `Kontsevich.Level.Shape.IsPadding`: a level is another one between vertical strands.
* `Kontsevich.Level.onLeft`, `Kontsevich.Level.onRight`: a word beside a level.
* `Kontsevich.Level.Shape.IsPadding.value`: the value of such a level.
-/

open StrandChord
open StrandChord.CompletedChordAlgebra (pull rMatrix)
open Diagram (Elementary)
open Diagram.Sliced (orientedRow)

noncomputable section

namespace Diagram

/-- Vertical strands on the right of a row keep their directions. -/
theorem orientedRow_append_replicate (R : List Bool) : ∀ (s : List Elementary) (t b : List Bool),
    orientedRow s t b = true →
      orientedRow (s ++ List.replicate R.length .id) (t ++ R) (b ++ R) = true
  | [], [], [], _ => orientedRow_replicate_self R
  | [], [], _ :: _, h => by simp [orientedRow] at h
  | [], _ :: _, _, h => by simp [orientedRow] at h
  | .id :: s, x :: t, y :: b, h => by
    simp only [orientedRow, Bool.and_eq_true] at h
    simp [orientedRow, h.1, orientedRow_append_replicate R s t b h.2] at h ⊢
  | .crossPos :: s, x :: x' :: t, y :: y' :: b, h => by
    simp only [orientedRow, Bool.and_eq_true] at h
    simp [orientedRow, orientedRow_append_replicate R s t b h.2] at h ⊢
    exact h.1
  | .crossNeg :: s, x :: x' :: t, y :: y' :: b, h => by
    simp only [orientedRow, Bool.and_eq_true] at h
    simp [orientedRow, orientedRow_append_replicate R s t b h.2] at h ⊢
    exact h.1
  | .max :: s, t, y :: y' :: b, h => by
    simp only [orientedRow, Bool.and_eq_true] at h
    simp [orientedRow, orientedRow_append_replicate R s t b h.2] at h ⊢
    exact h.1
  | .min :: s, x :: x' :: t, b, h => by
    simp only [orientedRow, Bool.and_eq_true] at h
    simp [orientedRow, orientedRow_append_replicate R s t b h.2] at h ⊢
    exact h.1
  | .id :: s, [], b, h => by simp [orientedRow] at h
  | .id :: s, _ :: _, [], h => by simp [orientedRow] at h
  | .crossPos :: s, [], b, h => by simp [orientedRow] at h
  | .crossPos :: s, [_], b, h => by simp [orientedRow] at h
  | .crossPos :: s, _ :: _ :: _, [], h => by simp [orientedRow] at h
  | .crossPos :: s, _ :: _ :: _, [_], h => by simp [orientedRow] at h
  | .crossNeg :: s, [], b, h => by simp [orientedRow] at h
  | .crossNeg :: s, [_], b, h => by simp [orientedRow] at h
  | .crossNeg :: s, _ :: _ :: _, [], h => by simp [orientedRow] at h
  | .crossNeg :: s, _ :: _ :: _, [_], h => by simp [orientedRow] at h
  | .max :: s, t, [], h => by simp [orientedRow] at h
  | .max :: s, t, [_], h => by simp [orientedRow] at h
  | .min :: s, [], b, h => by simp [orientedRow] at h
  | .min :: s, [_], b, h => by simp [orientedRow] at h

end Diagram

namespace Kontsevich

namespace Level

variable {R : Type*} [CommRing R] [Algebra ℚ R]

namespace Shape

/-- The shape `l'` is the shape `l` with `o` vertical strands on its left and `q` on its right. -/
inductive IsPadding : ℕ → ℕ → Shape → Shape → Prop
  | crossing (pos : Bool) {t t' : FreeMagma Unit} {i o q : ℕ} {hi : i < t.length}
      {hi' : o + i < t'.length} (ht : t'.length = o + t.length + q) :
      IsPadding o q (Shape.crossing pos t i (hi := hi)) (Shape.crossing pos t' (o + i) (hi := hi'))
  | cap {t t' : FreeMagma Unit} {i o q : ℕ} {hi : i < t.length} {hi' : o + i < t'.length}
      (ht : t'.length = o + t.length + q) :
      IsPadding o q (Shape.cap t i (hi := hi)) (Shape.cap t' (o + i) (hi := hi'))
  | cup {t t' : FreeMagma Unit} {i o q : ℕ} {hi : i < t.length} {hi' : o + i < t'.length}
      (ht : t'.length = o + t.length + q) :
      IsPadding o q (Shape.cup t i (hi := hi)) (Shape.cup t' (o + i) (hi := hi'))
  | move (rev : Bool) (A B C : FreeMagma Unit) {t t' : FreeMagma Unit} {i o q : ℕ}
      {hi : i < t.length} {hi' : o + i < t'.length} (ht : t'.length = o + t.length + q) :
      IsPadding o q (Shape.move rev t i A B C (hi := hi))
        (Shape.move rev t' (o + i) A B C (hi := hi'))

/-- A map of marked words applied to the mark of a shape. -/
def mapMark (F : Marked → Marked) : Shape → Shape :=
  Sum.map (Prod.map id F) (Sum.map F (Sum.map F (Prod.map id (Prod.map F id))))

/-- A word put on the left of both cuts. -/
def padLeft (u : FreeMagma Unit) : Shape → Shape :=
  mapMark fun m => ⟨u * m.1, u.length + m.2.1,
    show u.length + m.2.1 < u.length + m.1.length from Nat.add_lt_add_left m.2.2 _⟩

/-- A word put on the right of both cuts. -/
def padRight (u : FreeMagma Unit) : Shape → Shape :=
  mapMark fun m => ⟨m.1 * u, m.2.1,
    show m.2.1 < m.1.length + u.length from Nat.lt_of_lt_of_le m.2.2 (Nat.le_add_right _ _)⟩

theorem substAt_mul_right (v : NonAssocWord Unit) (u t : FreeMagma Unit) (i : ℕ) :
    NonAssocWord.substAt v (u * t) (u.length + i) =
      (u : NonAssocWord Unit) * NonAssocWord.substAt v t i := by
  show (if u.length + i < u.length then _ else _) = _
  rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem substAt_mul_left (v : NonAssocWord Unit) (t u : FreeMagma Unit) {i : ℕ}
    (hi : i < t.length) :
    NonAssocWord.substAt v (t * u) i =
      NonAssocWord.substAt v t i * (u : NonAssocWord Unit) := by
  show (if i < t.length then _ else _) = _
  rw [if_pos hi]

theorem padLeft_words (u : FreeMagma Unit) (l : Shape) :
    (l.padLeft u).above = (u : NonAssocWord Unit) * l.above ∧
      (l.padLeft u).below = (u : NonAssocWord Unit) * l.below := by
  cases l with
  | @crossing pos t i hi => exact ⟨substAt_mul_right _ u t i, substAt_mul_right _ u t i⟩
  | @cap t i hi => exact ⟨substAt_mul_right _ u t i, substAt_mul_right _ u t i⟩
  | @cup t i hi => exact ⟨substAt_mul_right _ u t i, substAt_mul_right _ u t i⟩
  | @move rev t i A B C hi => exact ⟨substAt_mul_right _ u t i, substAt_mul_right _ u t i⟩

theorem padRight_words (u : FreeMagma Unit) (l : Shape) :
    (l.padRight u).above = l.above * (u : NonAssocWord Unit) ∧
      (l.padRight u).below = l.below * (u : NonAssocWord Unit) := by
  cases l with
  | @crossing pos t i hi => exact ⟨substAt_mul_left _ t u hi, substAt_mul_left _ t u hi⟩
  | @cap t i hi => exact ⟨substAt_mul_left _ t u hi, substAt_mul_left _ t u hi⟩
  | @cup t i hi => exact ⟨substAt_mul_left _ t u hi, substAt_mul_left _ t u hi⟩
  | @move rev t i A B C hi => exact ⟨substAt_mul_left _ t u hi, substAt_mul_left _ t u hi⟩

theorem isPadding_padLeft (u : FreeMagma Unit) (l : Shape) :
    IsPadding u.length 0 l (l.padLeft u) := by
  have e : ∀ t : FreeMagma Unit, (u * t).length = u.length + t.length + 0 := fun _ => rfl
  cases l with
  | @crossing pos t i hi => exact IsPadding.crossing pos (e t)
  | @cap t i hi => exact IsPadding.cap (e t)
  | @cup t i hi => exact IsPadding.cup (e t)
  | @move rev t i A B C hi => exact IsPadding.move rev A B C (e t)

theorem isPadding_padRight (u : FreeMagma Unit) (l : Shape) :
    IsPadding 0 u.length l (l.padRight u) := by
  have e : ∀ t : FreeMagma Unit, (t * u).length = 0 + t.length + u.length := fun t => by
    show t.length + u.length = _
    omega
  cases l with
  | @crossing pos t i hi =>
    have h := IsPadding.crossing (o := 0) (i := i) pos (hi := hi)
      (hi' := by rw [e t]; omega) (e t)
    simp only [Nat.zero_add] at h; exact h
  | @cap t i hi =>
    have h := IsPadding.cap (o := 0) (i := i) (hi := hi) (hi' := by rw [e t]; omega) (e t)
    simp only [Nat.zero_add] at h; exact h
  | @cup t i hi =>
    have h := IsPadding.cup (o := 0) (i := i) (hi := hi) (hi' := by rw [e t]; omega) (e t)
    simp only [Nat.zero_add] at h; exact h
  | @move rev t i A B C hi =>
    have h := IsPadding.move (o := 0) (i := i) rev A B C (hi := hi)
      (hi' := by rw [e t]; omega) (e t)
    simp only [Nat.zero_add] at h; exact h

theorem IsPadding.refl (l : Shape) : IsPadding 0 0 l l := by
  cases l with
  | @crossing pos t i hi =>
    have h := IsPadding.crossing (o := 0) (q := 0) pos (t := t) (t' := t) (hi := hi)
      (hi' := by omega) (by omega)
    simpa only [Nat.zero_add] using h
  | @cap t i hi =>
    have h := IsPadding.cap (o := 0) (q := 0) (t := t) (t' := t) (hi := hi) (hi' := by omega)
      (by omega)
    simpa only [Nat.zero_add] using h
  | @cup t i hi =>
    have h := IsPadding.cup (o := 0) (q := 0) (t := t) (t' := t) (hi := hi) (hi' := by omega)
      (by omega)
    simpa only [Nat.zero_add] using h
  | @move rev t i A B C hi =>
    have h := IsPadding.move (o := 0) (q := 0) rev A B C (t := t) (t' := t) (hi := hi)
      (hi' := by omega) (by omega)
    simpa only [Nat.zero_add] using h

variable {o q : ℕ} {l l' : Shape}

/-- The cuts of a padded shape have so many points more. -/
theorem IsPadding.lengths (h : IsPadding o q l l') :
    l'.above.length = o + l.above.length + q ∧ l'.below.length = o + l.below.length + q := by
  cases h with
  | @crossing pos t t' i o q hi hi' ht =>
    obtain ⟨e1, e2⟩ := width_crossing pos t i hi
    obtain ⟨f1, f2⟩ := width_crossing pos t' (o + i) hi'
    omega
  | @cap t t' i o q hi hi' ht =>
    obtain ⟨e1, e2⟩ := width_cap t i hi
    obtain ⟨f1, f2⟩ := width_cap t' (o + i) hi'
    omega
  | @cup t t' i o q hi hi' ht =>
    obtain ⟨e1, e2⟩ := width_cup t i hi
    obtain ⟨f1, f2⟩ := width_cup t' (o + i) hi'
    omega
  | @move rev A B C t t' i o q hi hi' ht =>
    obtain ⟨e1, e2⟩ := width_move rev t i A B C hi
    obtain ⟨f1, f2⟩ := width_move rev t' (o + i) A B C hi'
    omega

/-- The row of a padded shape is the old row between vertical strands. -/
theorem IsPadding.row (h : IsPadding o q l l') :
    l'.row = List.replicate o .id ++ l.row ++ List.replicate q .id := by
  have hw := h.lengths
  cases h with
  | @crossing pos t t' i o q hi hi' ht =>
    simp only [Shape.row, List.append_assoc,
      show t'.length - 1 - (o + i) = t.length - 1 - i + q by omega, List.replicate_add]
  | @cap t t' i o q hi hi' ht =>
    simp only [Shape.row, List.append_assoc,
      show t'.length - 1 - (o + i) = t.length - 1 - i + q by omega, List.replicate_add]
  | @cup t t' i o q hi hi' ht =>
    simp only [Shape.row, List.append_assoc,
      show t'.length - 1 - (o + i) = t.length - 1 - i + q by omega, List.replicate_add]
  | @move rev A B C t t' i o q hi hi' ht =>
    simp only [Shape.row, width, hw.1, List.replicate_add]

/-- The piece of a padded shape sits on the places of the old strands. -/
theorem IsPadding.value (h : IsPadding o q l l') (Φ : CompletedChordAlgebra R (Fin 3))
    (f : Fin l'.width → Option (Fin l.width))
    (hf : ∀ k j, f k = some j ↔ (k : ℕ) = o + j) :
    l'.value Φ = pull R f (l.value Φ) := by
  have hlen := h.lengths
  have hf' : ∀ (k : Fin l'.width), f k = none → ¬(o ≤ k.1 ∧ k.1 < o + l.width) := by
    intro k hk hkk
    have := (hf k ⟨k.1 - o, by omega⟩).mpr (by simp only; omega)
    rw [hk] at this
    exact absurd this (by simp)
  have single : ∀ (a : Fin l.width) (b : Fin l'.width), (b : ℕ) = o + a →
      (Finset.univ.filter fun c => f c = some a) = {b} := fun a b hab => by
    refine Finset.ext fun c => ?_
    rw [Finset.mem_filter, Finset.mem_singleton, hf, Fin.ext_iff, hab]
    simp
  cases h with
  | @crossing pos t t' i o q hi hi' ht =>
    obtain ⟨e1, -⟩ := width_crossing pos t i hi
    obtain ⟨f1, -⟩ := width_crossing pos t' (o + i) hi'
    have h1 : o + i + 1 < (Shape.crossing pos t' (o + i) (hi := hi')).width := by
      simp only [width, f1]; omega
    have h2 : i + 1 < (Shape.crossing pos t i (hi := hi)).width := by
      simp only [width, e1]; omega
    show (if h : o + i + 1 < (Shape.crossing pos t' (o + i) (hi := hi')).width then
        (if pos then rMatrix R (⟨o + i, by omega⟩ : Fin _) ⟨o + i + 1, h⟩
          else (rMatrix R (⟨o + i, by omega⟩ : Fin _) ⟨o + i + 1, h⟩)⁻¹).val else 1) =
      pull R f (if h : i + 1 < (Shape.crossing pos t i (hi := hi)).width then
        (if pos then rMatrix R (⟨i, by omega⟩ : Fin _) ⟨i + 1, h⟩
          else (rMatrix R (⟨i, by omega⟩ : Fin _) ⟨i + 1, h⟩)⁻¹).val else 1)
    rw [dif_pos h1, dif_pos h2]
    have key := pullU_rMatrix_of_filter R f
      (i := (⟨i, by simp only [width, e1]; omega⟩ : Fin (Shape.crossing pos t i (hi := hi)).width))
      (j := ⟨i + 1, by simp only [width, e1]; omega⟩) (by simp [Fin.ext_iff])
      (single _ ⟨o + i, by simp only [width, f1]; omega⟩ rfl)
      (single _ ⟨o + i + 1, by simp only [width, f1]; omega⟩ (by simp only; omega))
    cases pos
    · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, ← key, ← map_inv]
      rfl
    · rw [if_pos rfl, if_pos rfl, ← key]
      rfl
  | @cap t t' i o q hi hi' ht => exact (map_one _).symm
  | @cup t t' i o q hi hi' ht => exact (map_one _).symm
  | @move rev A B C t t' i o q hi hi' ht =>
    obtain ⟨e1, -⟩ := width_move rev t i A B C hi
    unfold Shape.value
    rw [CompletedChordAlgebra.pull_pull]
    refine congrArg (fun F => pull R F _) (funext fun k => ?_)
    cases hk : f k with
    | none =>
      have := hf' k hk
      simp only [width] at this
      simp only [Option.bind_none, cabling]
      split_ifs <;> first | rfl | omega
    | some j =>
      have := (hf k j).mp hk
      simp only [Option.bind_some, cabling]
      split_ifs <;> first | rfl | omega

end Shape

theorem unsigned_coe (u : FreeMagma Bool) :
    unsigned (u : NonAssocWord Bool) =
      (FreeMagma.map (fun _ => ()) u : FreeMagma Unit) := rfl

/-- A word of signs has as many signs as its bracketing has places. -/
theorem length_map_eq (u : FreeMagma Bool) :
    (FreeMagma.map (fun _ => ()) u : FreeMagma Unit).length =
      (signList (u : NonAssocWord Bool)).length := by
  induction u using FreeMagma.recOnMul with
  | ih1 x => rfl
  | ih2 x y hx hy =>
    rw [map_mul, WithOne.coe_mul, signList_mul, List.length_append, ← hx, ← hy]
    rfl

/-- A word of signs put on the right of both cuts of a level. -/
def onRight (w : NonAssocWord Bool) (l : Level) : Level :=
  WithOne.recOneCoe l (fun u =>
    { shape := l.shape.padRight (FreeMagma.map (fun _ => ()) u)
      top := l.top * u
      bottom := l.bottom * u
      unsigned_top := by
        rw [unsigned_mul, (Shape.padRight_words _ _).1, l.unsigned_top, unsigned_coe]
      unsigned_bottom := by
        rw [unsigned_mul, (Shape.padRight_words _ _).2, l.unsigned_bottom, unsigned_coe]
      oriented := by
        have e := (length_map_eq u).symm
        rw [(Shape.isPadding_padRight _ _).row, List.replicate_zero, List.nil_append,
          signList_mul, signList_mul, ← e]
        exact Diagram.orientedRow_append_replicate _ _ _ _ l.oriented }) w

/-- A word of signs put on the left of both cuts of a level. -/
def onLeft (w : NonAssocWord Bool) (l : Level) : Level :=
  WithOne.recOneCoe l (fun u =>
    { shape := l.shape.padLeft (FreeMagma.map (fun _ => ()) u)
      top := u * l.top
      bottom := u * l.bottom
      unsigned_top := by
        rw [unsigned_mul, (Shape.padLeft_words _ _).1, l.unsigned_top, unsigned_coe]
      unsigned_bottom := by
        rw [unsigned_mul, (Shape.padLeft_words _ _).2, l.unsigned_bottom, unsigned_coe]
      oriented := by
        have e := (length_map_eq u).symm
        rw [(Shape.isPadding_padLeft _ _).row, List.replicate_zero, List.append_nil,
          signList_mul, signList_mul, ← e, Diagram.orientedRow_replicate_append_self]
        exact l.oriented }) w

theorem onRight_spec (w : NonAssocWord Bool) (l : Level) :
    (l.onRight w).top = l.top * w ∧ (l.onRight w).bottom = l.bottom * w ∧
      Shape.IsPadding 0 (signList w).length l.shape (l.onRight w).shape := by
  refine WithOne.cases_on w ?_ fun u => ?_
  · exact ⟨(mul_one _).symm, (mul_one _).symm, Shape.IsPadding.refl _⟩
  · refine ⟨rfl, rfl, ?_⟩
    rw [← length_map_eq]
    exact Shape.isPadding_padRight _ _

theorem onLeft_spec (w : NonAssocWord Bool) (l : Level) :
    (l.onLeft w).top = w * l.top ∧ (l.onLeft w).bottom = w * l.bottom ∧
      Shape.IsPadding (signList w).length 0 l.shape (l.onLeft w).shape := by
  refine WithOne.cases_on w ?_ fun u => ?_
  · exact ⟨(one_mul _).symm, (one_mul _).symm, Shape.IsPadding.refl _⟩
  · refine ⟨rfl, rfl, ?_⟩
    rw [← length_map_eq]
    exact Shape.isPadding_padLeft _ _

end Level

end Kontsevich

end
