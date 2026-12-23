/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.RowTurn
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Turned
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.TurnedTrace
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookRowLabels

/-!
# The turns of the gaps on colourings of rows

The colours of a turned row are those of a row away from the gaps; at a gap the side across gives
way to that from the bottom to the top and the two states to those beside the right and the left
end.  On these colours the product of the flips of the turned book before the row is the kernel of
the weights of the turns back of all gaps, and the product of those after it is the kernel of the
weights of the turns.

## Main definitions

* `FieldTheoryResults.CutBook.turnedColouring`: the colours of a turned row.
* `FieldTheoryResults.CutBook.gapBack`, `FieldTheoryResults.CutBook.gapTurn`: the weights at one gap.

## Main results

* `FieldTheoryResults.CutBook.turnStep_turned`: the flips before the row.
* `FieldTheoryResults.CutBook.turnBackStep_turned`: the flips after it.
-/

open Function Set
open scoped Classical

noncomputable section

namespace FieldTheoryResults.CutBook

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open StateSum (TetWeights RowLabels RowSlot RimLabels RowIndex)
open FieldTheoryResults.CouponRows (GapLabels gapsKernel setGaps gapsOf setAcross)

variable {J I₀ : Type*} {n : ℕ}

/-- The colours of the two triangles of a turned gap with the top `p` and the rest of a row after
it. -/
def turnedGapColours (p : J) (z : RowLabels J I₀) (b : Bool) : (Fin 3 → J) × I₀ :=
  bif b then (![z.firstUp, z.firstAcross, z.firstDown], z.state 1)
    else (![p, z.firstAcross, z.firstLow], z.state 0)

/-- **The colours of the triangles of the labels of a turned row**: those of a row away from the
gaps. -/
def turnedColouring (r : RimLabels J) (hl : Fin n → J × J) (x : RowLabels J I₀) :
    Index n → (Fin 3 → J) × I₀
  | .inr (.inl (g, b)) => turnedGapColours (x.topAt r.topLeft g) (x.shift g) b
  | y => rowColouring r hl x y

variable {K : Type*} [Field K] (gp gn : TetWeights K J I₀) (dim : J → K)

/-- The weight of the turn back of one gap. -/
def gapBack (p side low up down : J) (l l' : I₀) (z : GapLabels J I₀) : K :=
  dim z.1 * gn down low z.1 p up side z.2.1 l l' z.2.2

/-- The weight of the turn of one gap. -/
def gapTurn (p across low up down : J) (i i' : I₀) (z : GapLabels J I₀) : K :=
  dim z.1 * gp down low across p up z.1 i z.2.1 z.2.2 i'

/-- The colours of the four faces of the tetrahedron of a gap, from a turned gap and a gap. -/
def gapFaces (p p' : J) (y x : RowLabels J I₀) : Fin 4 → (Fin 3 → J) × I₀ :=
  ![gapColours p' x true, turnedGapColours p y false, turnedGapColours p y true,
    gapColours p' x false]

/-- The faces of a gap agree exactly when the gap and the turned gap have the same sides round
them. -/
theorem sidesAgree_gapFaces_iff (p p' : J) (y x : RowLabels J I₀) :
    SidesAgree (gapFaces p p' y x) ↔
      p' = p ∧ x.firstLow = y.firstLow ∧ x.firstUp = y.firstUp ∧ x.firstDown = y.firstDown := by
  constructor
  · intro h
    have h₁ := h 1 0
    have h₂ := h 1 2
    have h₃ := h 2 0
    have h₄ := h 2 2
    simp [gapFaces, gapColours, turnedGapColours, pairLabel, Fin.succAbove] at h₁ h₂ h₃ h₄
    exact ⟨h₁.symm, h₂.symm, h₃.symm, h₄.symm⟩
  · rintro ⟨rfl, h₂, h₃, h₄⟩ j m
    fin_cases j <;> fin_cases m <;>
      simp [gapFaces, gapColours, turnedGapColours, pairLabel, Fin.succAbove, h₂, h₃, h₄]

/-- The weights of the faces of an agreeing gap. -/
theorem colourWeight_gapFaces {p p' : J} {y x : RowLabels J I₀}
    (h : SidesAgree (gapFaces p p' y x)) :
    colourWeight gp gn false (gapFaces p p' y x) * dim (pairLabel (gapFaces p p' y x) 2 1) =
        gapBack gn dim p y.firstAcross y.firstLow y.firstUp y.firstDown (y.state 0) (y.state 1)
          (x.firstAcross, x.state 0, x.state 1) ∧
      colourWeight gp gn true (gapFaces p p' y x) * dim (pairLabel (gapFaces p p' y x) 0 3) =
        gapTurn gp dim p' x.firstAcross x.firstLow x.firstUp x.firstDown (x.state 0) (x.state 1)
          (y.firstAcross, y.state 0, y.state 1) := by
  obtain ⟨rfl, h₂, h₃, h₄⟩ := (sidesAgree_gapFaces_iff p p' y x).1 h
  constructor <;>
    · simp [colourWeight, gapFaces, gapColours, turnedGapColours, pairLabel, gapBack, gapTurn, h₂,
        h₃, h₄]
      ring

variable (r : RimLabels J) (hl : Fin n → J × J) (x₀ : RowSlot J I₀)

/-- The gap of an index of a row at a place. -/
theorem shift_labels_succ (x : RowIndex J I₀ n) (i : Fin n) :
    ((x.labels x₀).shift ((i : ℕ) + 1)).firstLow = (x.2.2 i).cut ∧
      ((x.labels x₀).shift ((i : ℕ) + 1)).firstAcross = (x.2.2 i).across ∧
      ((x.labels x₀).shift ((i : ℕ) + 1)).firstUp = (x.2.2 i).nextUp ∧
      ((x.labels x₀).shift ((i : ℕ) + 1)).firstDown = (x.2.2 i).nextLow ∧
      ((x.labels x₀).shift ((i : ℕ) + 1)).state 0 = (x.2.2 i).state 2 ∧
      ((x.labels x₀).shift ((i : ℕ) + 1)).state 1 = (x.2.2 i).state 3 ∧
      (x.labels x₀).topAt r.topLeft ((i : ℕ) + 1) = (x.2.2 i).upRight := by
  have e : (x.labels x₀).slot i = x.2.2 i := dif_pos i.isLt
  simp [shift_succ_eq, RowLabels.topAt, e]

/-- The faces at every gap of two indices of rows. -/
def facesAt (y x : RowIndex J I₀ n) (g : Fin (n + 1)) : Fin 4 → (Fin 3 → J) × I₀ :=
  gapFaces ((y.labels x₀).topAt r.topLeft g) ((x.labels x₀).topAt r.topLeft g)
    ((y.labels x₀).shift g) ((x.labels x₀).shift g)

/-- **Colours that agree off the gaps and at every gap** are those of rows that agree away from
their gaps, and conversely. -/
theorem agree_iff_setGaps (y x : RowIndex J I₀ n) :
    ((∀ z, (∀ g b, z ≠ .inr (.inl (g, b))) →
        rowColouring r hl (x.labels x₀) z = rowColouring r hl (y.labels x₀) z) ∧
      ∀ g, SidesAgree (facesAt r x₀ y x g)) ↔ setGaps y (gapsOf x) = x := by
  constructor
  · rintro ⟨hoff, hg⟩
    have h₀ := (sidesAgree_gapFaces_iff _ _ _ _).1 (hg 0)
    simp only [Fin.val_zero, RowLabels.shift, RowIndex.labels] at h₀
    obtain ⟨-, e₁, e₂, e₃⟩ := h₀
    have hF := congrArg Prod.snd (hoff (.inr (.inr false)) (by simp))
    have hT := congrArg Prod.snd (hoff (.inr (.inr true)) (by simp))
    simp only [rowColouring, RowIndex.labels] at hF hT
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · exact Prod.ext e₁.symm rfl
    · exact Prod.ext e₂.symm e₃.symm
    · fin_cases i
      exacts [rfl, rfl, hF.symm, hT.symm]
    · obtain ⟨-, a₁, a₂, a₃⟩ := (sidesAgree_gapFaces_iff _ _ _ _).1 (hg i.succ)
      have a₀ := ((sidesAgree_gapFaces_iff _ _ _ _).1 (hg i.succ)).1
      obtain ⟨q₁, -, q₂, q₃, -, -, q₄⟩ := shift_labels_succ r x₀ x i
      obtain ⟨p₁, -, p₂, p₃, -, -, p₄⟩ := shift_labels_succ r x₀ y i
      simp only [Fin.val_succ, q₁, q₂, q₃, q₄, p₁, p₂, p₃, p₄] at a₀ a₁ a₂ a₃
      have e : ∀ z : RowIndex J I₀ n, (z.labels x₀).slot i = z.2.2 i := fun z => dif_pos i.isLt
      have s₀ := congrArg Prod.snd (hoff (.inl (i, true)) (by simp))
      have s₁ := congrArg Prod.snd (hoff (.inl (i, false)) (by simp))
      simp only [rowColouring, e] at s₀ s₁
      show setAcross (y.2.2 i) ((x.2.2 i).across, (x.2.2 i).state 2, (x.2.2 i).state 3) = x.2.2 i
      revert a₀ a₁ a₂ a₃ s₀ s₁
      generalize x.2.2 i = b
      generalize y.2.2 i = a
      rcases a with ⟨_, _, _, _, _, σ⟩
      rcases b with ⟨_, _, _, _, _, τ⟩
      rintro rfl rfl rfl rfl h₀ h₁
      simp only [setAcross, RowSlot.mk.injEq, true_and]
      funext j
      fin_cases j
      exacts [h₀.symm, h₁.symm, rfl, rfl]
  · intro h
    set p := gapsOf x
    rw [← h]
    have e : ∀ (z : RowIndex J I₀ n) (i : Fin n), (z.labels x₀).slot i = z.2.2 i := fun z i =>
      dif_pos i.isLt
    refine ⟨fun z hz => ?_, fun g => (sidesAgree_gapFaces_iff _ _ _ _).2 ?_⟩
    · have hshift : ∀ k : ℕ, k ≤ n →
          (((setGaps y p).labels x₀).shift k).firstUp = ((y.labels x₀).shift k).firstUp ∧
            (((setGaps y p).labels x₀).shift k).firstDown = ((y.labels x₀).shift k).firstDown := by
        intro k hk
        cases k with
        | zero => exact ⟨rfl, rfl⟩
        | succ k =>
          obtain ⟨-, -, q₂, q₃, -⟩ := shift_labels_succ r x₀ (setGaps y p) ⟨k, hk⟩
          obtain ⟨-, -, p₂, p₃, -⟩ := shift_labels_succ r x₀ y ⟨k, hk⟩
          exact ⟨q₂.trans p₂.symm, q₃.trans p₃.symm⟩
      rcases z with ⟨i, b⟩ | ⟨g, b⟩ | b
      · obtain ⟨u, d⟩ := hshift i i.isLt.le
        cases b <;> simp only [rowColouring, e, u, d] <;> rfl
      · exact absurd rfl (hz g b)
      · cases b
        · simp [rowColouring, RowIndex.labels, setGaps]
        · simp only [rowColouring, (hshift n le_rfl).1]
          rfl
    · obtain ⟨g, hg⟩ := g
      cases g with
      | zero => exact ⟨rfl, rfl, rfl, rfl⟩
      | succ g =>
        obtain ⟨q₁, -, q₂, q₃, -, -, q₄⟩ :=
          shift_labels_succ r x₀ (setGaps y p) ⟨g, Nat.lt_of_succ_lt_succ hg⟩
        obtain ⟨p₁, -, p₂, p₃, -, -, p₄⟩ :=
          shift_labels_succ r x₀ y ⟨g, Nat.lt_of_succ_lt_succ hg⟩
        exact ⟨q₄.trans p₄.symm, q₁.trans p₁.symm, q₂.trans p₂.symm, q₃.trans p₃.symm⟩

/-- Agreement at a gap does not depend on which of the two indices is turned. -/
theorem sidesAgree_facesAt_comm (y x : RowIndex J I₀ n) (g : Fin (n + 1)) :
    SidesAgree (facesAt r x₀ y x g) ↔ SidesAgree (facesAt r x₀ x y g) := by
  simp only [facesAt, sidesAgree_gapFaces_iff, eq_comm]

/-- **A product over the gaps of weights that vanish where the faces disagree**, for colours that
agree off the gaps, is the kernel of the gaps. -/
theorem ite_prod_gaps (w : J → J → J → J → J → I₀ → I₀ → GapLabels J I₀ → K)
    (V : Fin (n + 1) → K) (y x : RowIndex J I₀ n)
    (hV : ∀ g, SidesAgree (facesAt r x₀ y x g) → V g =
      w ((y.labels x₀).topAt r.topLeft g) ((y.labels x₀).shift g).firstAcross
        ((y.labels x₀).shift g).firstLow ((y.labels x₀).shift g).firstUp
        ((y.labels x₀).shift g).firstDown (((y.labels x₀).shift g).state 0)
        (((y.labels x₀).shift g).state 1) (((x.labels x₀).shift g).firstAcross,
          ((x.labels x₀).shift g).state 0, ((x.labels x₀).shift g).state 1))
    (hV₀ : ∀ g, ¬ SidesAgree (facesAt r x₀ y x g) → V g = 0) {P : Prop} [Decidable P]
    (hP : P ↔ ∀ z, (∀ g b, z ≠ .inr (.inl (g, b))) →
      rowColouring r hl (x.labels x₀) z = rowColouring r hl (y.labels x₀) z) :
    (if P then ∏ g, V g else 0) = gapsKernel w r y x := by
  by_cases h : setGaps y (gapsOf x) = x
  · obtain ⟨hoff, hg⟩ := (agree_iff_setGaps r hl x₀ y x).2 h
    rw [if_pos (hP.2 hoff), gapsKernel, if_pos h, Fin.prod_univ_succ]
    refine congrArg₂ (· * ·) (hV 0 (hg 0)) (Finset.prod_congr rfl fun i _ => ?_)
    rw [hV i.succ (hg i.succ)]
    obtain ⟨-, q₁, -, -, q₂, q₃, -⟩ := shift_labels_succ r x₀ x i
    obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇⟩ := shift_labels_succ r x₀ y i
    simp only [Fin.val_succ, q₁, q₂, q₃, p₁, p₂, p₃, p₄, p₅, p₆, p₇, gapsOf]
  · rw [gapsKernel, if_neg h]
    split_ifs with hc
    · obtain ⟨g, hg⟩ : ∃ g, ¬ SidesAgree (facesAt r x₀ y x g) := not_forall.1 fun hg =>
        h ((agree_iff_setGaps r hl x₀ y x).1 ⟨hP.1 hc, hg⟩)
      exact Finset.prod_eq_zero (Finset.mem_univ g) (hV₀ g hg)
    · rfl

variable (w : List (Fin (n - 1) × Bool))

/-- The places of the gaps among the numbered triangles. -/
theorem gapFlip_pair_ne_iff (z : Index n) :
    (∀ g b, (gapFlip g).pair b ≠ number n z) ↔ ∀ g b, z ≠ .inr (.inl (g, b)) := by
  constructor
  · intro h g b e
    cases b
    · exact h g true (congrArg (number n) e.symm)
    · exact h g false (congrArg (number n) e.symm)
  · intro h g b e
    cases b
    · exact h g true ((number n).injective e).symm
    · exact h g false ((number n).injective e).symm

/-- The colours of a first flip of the turned book. -/
theorem flipColours_firstFlip (a c : Index n → (Fin 3 → J) × I₀) (g : Fin (n + 1)) :
    (turnedLayering w).flipColours (firstFlip (turnFlips w)
        ((bookSchedule w).exists_tri_eq (Nat.zero_le _)) (bookHomeomorph w)
        (bookHomeomorph_apply w)
        (fun p => (Model.pageMonodromy_mem_innerPage_iff w _).trans
          ((bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p)) g)
      (a ∘ (number n).symm) (c ∘ (number n).symm) =
      ![c (.inr (.inl (g, true))), a (.inr (.inl (g, false))), a (.inr (.inl (g, true))),
        c (.inr (.inl (g, false)))] := by
  set k := firstFlip (turnFlips w) ((bookSchedule w).exists_tri_eq (Nat.zero_le _))
    (bookHomeomorph w) (bookHomeomorph_apply w)
    (fun p => (Model.pageMonodromy_mem_innerPage_iff w _).trans
      ((bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p)) g
  have ho : (turnedLayering w).order k = turnOrder := by
    show (turnFlips w).flipOrder (Fin.castAdd _ g) = _
    simp [Layering.FirstFlips.flipOrder, turnFlips]
  have low := fun b => (turnedLayering w).flipColours_lowerFace k (a ∘ (number n).symm)
    (c ∘ (number n).symm) b
  have upp := fun b => (turnedLayering w).flipColours_upperFace k (a ∘ (number n).symm)
    (c ∘ (number n).symm) b
  have hpair : ∀ b, (turnedLayering w).pair k b = number n (.inr (.inl (g, !b))) := fun b =>
    (pair_firstFlip _ _ _ _ _ g b).trans (by cases b <;> rfl)
  rw [ho] at low upp
  simp only [hpair] at low upp
  funext j
  fin_cases j
  · exact (upp false).trans (congrArg c ((number n).symm_apply_apply _))
  · exact (low true).trans (congrArg a ((number n).symm_apply_apply _))
  · exact (low false).trans (congrArg a ((number n).symm_apply_apply _))
  · exact (upp true).trans (congrArg c ((number n).symm_apply_apply _))

/-- **The flips before the row are the turns back of its gaps.** -/
theorem turnStep_turned (y x : RowIndex J I₀ n) :
    turnStep (turnFlips w) ((bookSchedule w).exists_tri_eq (Nat.zero_le _)) (bookHomeomorph w)
        (bookHomeomorph_apply w)
        (fun p => (Model.pageMonodromy_mem_innerPage_iff w _).trans
          ((bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p))
        gp gn dim (turnedColouring r hl (y.labels x₀) ∘ (number n).symm)
        (rowColouring r hl (x.labels x₀) ∘ (number n).symm) =
      gapsKernel (gapBack gn dim) r y x := by
  let W : (Fin 4 → (Fin 3 → J) × I₀) → K := fun C =>
    if SidesAgree C then colourWeight gp gn false C * dim (pairLabel C 2 1) else 0
  refine Eq.trans ?_ (ite_prod_gaps r hl x₀ (gapBack gn dim)
    (fun g => W (facesAt r x₀ y x g)) y x
    (fun g h => (if_pos h).trans (colourWeight_gapFaces gp gn dim h).1) (fun g h => if_neg h)
    (P := _) Iff.rfl)
  have hval : ∀ z, (∀ g b, z ≠ .inr (.inl (g, b))) →
      turnedColouring r hl (y.labels x₀) z = rowColouring r hl (y.labels x₀) z := fun z hz => by
    rcases z with z | ⟨g, b⟩ | z
    exacts [rfl, absurd rfl (hz g b), rfl]
  have hiff : (∀ i, (∀ g b, (turnFlips w).pair g b ≠ i) →
      (rowColouring r hl (x.labels x₀) ∘ (number n).symm) i =
        (turnedColouring r hl (y.labels x₀) ∘ (number n).symm) i) ↔
      ∀ z, (∀ g b, z ≠ .inr (.inl (g, b))) →
        rowColouring r hl (x.labels x₀) z = rowColouring r hl (y.labels x₀) z := by
    refine ⟨fun h z hz => ?_, fun h i hi => ?_⟩
    · have := h (number n z) ((gapFlip_pair_ne_iff z).2 hz)
      simp only [comp_apply, Equiv.symm_apply_apply] at this
      exact this.trans (hval z hz)
    · obtain ⟨z, rfl⟩ := (number n).surjective i
      have hz := (gapFlip_pair_ne_iff z).1 hi
      simp only [comp_apply, Equiv.symm_apply_apply]
      exact (h z hz).trans (hval z hz).symm
  unfold turnStep
  by_cases hc : ∀ z, (∀ g b, z ≠ .inr (.inl (g, b))) →
      rowColouring r hl (x.labels x₀) z = rowColouring r hl (y.labels x₀) z
  · rw [if_pos hc]
    refine (if_pos (hiff.2 hc)).trans (Finset.prod_congr rfl fun g _ => ?_)
    set k := firstFlip (turnFlips w) ((bookSchedule w).exists_tri_eq (Nat.zero_le _))
      (bookHomeomorph w) (bookHomeomorph_apply w)
      (fun p => (Model.pageMonodromy_mem_innerPage_iff w _).trans
          ((bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p)) g with hk
    have ho : (turnedLayering w).order k = turnOrder := by
      show (turnFlips w).flipOrder (Fin.castAdd _ g) = _
      simp [Layering.FirstFlips.flipOrder, turnFlips]
    have hp : (turnedLayering w).positive k = false := by
      show (turnFlips w).flipPositive (Fin.castAdd _ g) = _
      simp [Layering.FirstFlips.flipPositive, turnFlips]
    have hfaces : (turnedLayering w).flipColours k
        (turnedColouring r hl (y.labels x₀) ∘ (number n).symm)
        (rowColouring r hl (x.labels x₀) ∘ (number n).symm) = facesAt r x₀ y x g :=
      flipColours_firstFlip w _ _ g
    refine (congrArg ((turnedLayering w).flipWeight gp gn dim k) hfaces).trans ?_
    show (if SidesAgree (facesAt r x₀ y x g) then
        colourWeight gp gn ((turnedLayering w).positive k) (facesAt r x₀ y x g) *
          dim (pairLabel (facesAt r x₀ y x g) ((turnedLayering w).order k 0)
            ((turnedLayering w).order k 2)) else 0) = W _
    rw [ho, hp]
    rfl
  · rw [if_neg hc]
    exact if_neg fun h => hc (hiff.1 h)

/-- **The flips after the row are the turns of its gaps.** -/
theorem turnBackStep_turned (x y : RowIndex J I₀ n) :
    turnBackStep (turnFlips w) ((bookSchedule w).exists_tri_eq (Nat.zero_le _)) (bookHomeomorph w)
        (bookHomeomorph_apply w)
        (fun p => (Model.pageMonodromy_mem_innerPage_iff w _).trans
          ((bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p))
        gp gn dim (rowColouring r hl (x.labels x₀) ∘ (number n).symm ∘ (bookLayering w).closing)
        (turnedColouring r hl (y.labels x₀) ∘ (number n).symm ∘ (bookLayering w).closing) =
      gapsKernel (gapTurn gp dim) r x y := by
  let W : (Fin 4 → (Fin 3 → J) × I₀) → K := fun C =>
    if SidesAgree C then colourWeight gp gn true C * dim (pairLabel C 0 3) else 0
  refine Eq.trans ?_ (ite_prod_gaps r hl x₀ (gapTurn gp dim)
    (fun g => W (facesAt r x₀ y x g)) x y
    (fun g h => (if_pos ((sidesAgree_facesAt_comm r x₀ y x g).2 h)).trans
      (colourWeight_gapFaces gp gn dim ((sidesAgree_facesAt_comm r x₀ y x g).2 h)).2)
    (fun g h => if_neg fun h' => h ((sidesAgree_facesAt_comm r x₀ y x g).1 h')) (P := _) Iff.rfl)
  have hval : ∀ z, (∀ g b, z ≠ .inr (.inl (g, b))) →
      turnedColouring r hl (y.labels x₀) z = rowColouring r hl (y.labels x₀) z := fun z hz => by
    rcases z with z | ⟨g, b⟩ | z
    exacts [rfl, absurd rfl (hz g b), rfl]
  set c : Equiv.Perm (Fin (4 * (n + 1))) := (bookLayering w).closing
  have hat : ∀ (C : Index n → (Fin 3 → J) × I₀) z,
      (C ∘ (number n).symm ∘ c) (c.symm (number n z)) = C z := fun C z =>
    congrArg C ((congrArg (number n).symm (c.apply_symm_apply _)).trans
      ((number n).symm_apply_apply z))
  have hiff : (∀ i, (∀ g b, (turnFlips w).pair g b ≠ c i) →
      (turnedColouring r hl (y.labels x₀) ∘ (number n).symm ∘ c) i =
        (rowColouring r hl (x.labels x₀) ∘ (number n).symm ∘ c) i) ↔
      ∀ z, (∀ g b, z ≠ .inr (.inl (g, b))) →
        rowColouring r hl (y.labels x₀) z = rowColouring r hl (x.labels x₀) z := by
    refine ⟨fun h z hz => ?_, fun h i hi => ?_⟩
    · have := h (c.symm (number n z)) fun g b => by
        rw [c.apply_symm_apply]
        exact (gapFlip_pair_ne_iff z).2 hz g b
      rw [hat, hat] at this
      exact (hval z hz).symm.trans this
    · obtain ⟨z, hz⟩ := (number n).surjective (c i)
      obtain rfl : i = c.symm (number n z) := c.injective (by rw [c.apply_symm_apply, hz])
      have hz' := (gapFlip_pair_ne_iff z).1 fun g b => by
        have := hi g b
        rwa [c.apply_symm_apply] at this
      rw [hat, hat]
      exact (hval z hz').trans (h z hz')
  unfold turnBackStep
  by_cases hc : ∀ z, (∀ g b, z ≠ .inr (.inl (g, b))) →
      rowColouring r hl (y.labels x₀) z = rowColouring r hl (x.labels x₀) z
  · rw [if_pos hc]
    refine (if_pos (hiff.2 hc)).trans (Finset.prod_congr rfl fun g _ => ?_)
    set k := lastFlip (turnFlips w) ((bookSchedule w).exists_tri_eq (Nat.zero_le _))
      (bookHomeomorph w) (bookHomeomorph_apply w)
      (fun p => (Model.pageMonodromy_mem_innerPage_iff w _).trans
          ((bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p)) g with hk
    have ho : (turnedLayering w).order k = turnOrder * crossPlaces := by
      show (turnFlips w).flipOrder (Fin.natAdd _ (Fin.natAdd _ g)) = _
      simp [Layering.FirstFlips.flipOrder, turnFlips]
    have hp : (turnedLayering w).positive k = true := by
      show (turnFlips w).flipPositive (Fin.natAdd _ (Fin.natAdd _ g)) = _
      simp [Layering.FirstFlips.flipPositive, turnFlips]
    have hfaces : (turnedLayering w).flipColours k
        (rowColouring r hl (x.labels x₀) ∘ (number n).symm ∘ c)
        (turnedColouring r hl (y.labels x₀) ∘ (number n).symm ∘ c) = facesAt r x₀ y x g := by
      have low := fun b => (turnedLayering w).flipColours_lowerFace k
        (rowColouring r hl (x.labels x₀) ∘ (number n).symm ∘ c)
        (turnedColouring r hl (y.labels x₀) ∘ (number n).symm ∘ c) b
      have upp := fun b => (turnedLayering w).flipColours_upperFace k
        (rowColouring r hl (x.labels x₀) ∘ (number n).symm ∘ c)
        (turnedColouring r hl (y.labels x₀) ∘ (number n).symm ∘ c) b
      have hpair : ∀ b, (turnedLayering w).pair k b =
          c.symm (number n (.inr (.inl (g, !b)))) := fun b =>
        (pair_lastFlip _ _ _ _ _ g b).trans (by cases b <;> rfl)
      rw [ho] at low upp
      simp only [lowerFace_crossed, upperFace_crossed, hpair] at low upp
      funext j
      fin_cases j
      · exact (low false).trans (hat _ _)
      · exact (upp true).trans (hat _ _)
      · exact (upp false).trans (hat _ _)
      · exact (low true).trans (hat _ _)
    refine (congrArg ((turnedLayering w).flipWeight gp gn dim k) hfaces).trans ?_
    show (if SidesAgree (facesAt r x₀ y x g) then
        colourWeight gp gn ((turnedLayering w).positive k) (facesAt r x₀ y x g) *
          dim (pairLabel (facesAt r x₀ y x g) ((turnedLayering w).order k 0)
            ((turnedLayering w).order k 2)) else 0) = W _
    rw [ho, hp]
    rfl
  · rw [if_neg hc]
    exact if_neg fun h => hc (hiff.1 h)

end FieldTheoryResults.CutBook

end
