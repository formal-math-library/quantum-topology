/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BendRows
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LetterRows
import Canon.Lemmas.Autonomous.SortWord
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.BendRows

/-!
# The transfers at the flips of a letter

On each side of a flip the strands of a window stand, at the ends of the legs, in the row of the
picture of the letter, and next to the middle of the spider in this row with the leg that changes
its band beside its mate.  The word between the two is the passing of this leg; it is layered for
the depths that put the leg between the two bands.  Strand by strand these facts are counts of
corners, a rest of a block standing for any strands of its band beyond the window, so they hold
for every number of slots and every crossing.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.outerRow`, `innerRow`: the rows of a band of a bend.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.transferWord`, `bendDepth`: its word and its depths.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.Fills`, `IsLaneExpansion`: strands for their names.

## Main results

* `pairwise_outerRow`, `pairwise_innerRow`, `apart_outerRow`: the two rows are in order.
* `fills_laneName`, `fills_slot`, `fills_row`, `fills_slot_outside`: the strands are where named.
* `IsLaneExpansion.isBend`, `pairwise_outer`, `pairwise_inner`, `braidList_transfer`,
  `isLayered_transfer`, `exists_pos_band`: the hypotheses of the slab of a bend.
-/

open Finset Function Autonomous
open DefectTQFT.BookPicture (Strand)
open DefectTQFT.SurgeryHQFT.BendTransfer (InBand IsBend across)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

open Model (Vertex peak mid)

/-! ### Strands by their corners -/

/-- The six corners of a named strand, a rest standing for what is beyond the window. -/
def strandCorners (b : Bool) : Strand → Fin 6 → Local
  | .rest blk r => beyond r ((blk.val : ℤ) - 1)
  | .slot c => (bif b then exchange else id) ∘ slotEnds c
  | .old j => (bif b then exchange else id) ∘ twice (windowStart j)
  | .new m c =>
    (bif b then exchange else id) ∘ twice ((bif c then (flipped m).2 else (flipped m).1).2)

/-- The band of a named strand. -/
def strandLevel (b : Bool) (x : Strand) : ℤ :=
  levelOf (strandCorners b x)

theorem strandCorners_windowName (b : Bool) : ∀ (k : ℕ) (j : Fin 10),
    strandCorners b (windowName k j) = (bif b then exchange else id) ∘ twice (window k j)
  | 0, _ => rfl
  | k + 1, j => by
    by_cases h : k < 9
    · simp only [windowName, window, dif_pos h, Function.update_apply]
      split_ifs
      · rfl
      · rfl
      · exact strandCorners_windowName b k j
    · simpa only [windowName, window, dif_neg h] using strandCorners_windowName b k j

/-- No strand of the window is a rest. -/
theorem windowName_ne_rest : ∀ (k : ℕ) (j : Fin 10) (blk : Fin 3) (r : Bool),
    windowName k j ≠ .rest blk r
  | 0, _, _, _ => by simp [windowName]
  | k + 1, j, blk, r => by
    by_cases h : k < 9
    · simp only [windowName, dif_pos h, Function.update_apply]
      split_ifs <;> simp [windowName_ne_rest k j]
    · simpa only [windowName, dif_neg h] using windowName_ne_rest k j blk r

theorem isBanded_strandCorners : ∀ (b : Bool) (x : Strand), IsBanded (strandCorners b x)
  | b, .rest blk r => by revert b blk r; decide +kernel
  | b, .slot c => by revert b c; decide +kernel
  | b, .old j => by revert b j; decide +kernel
  | b, .new m c => by revert b m c; decide +kernel

/-! ### The rows -/

/-- The strand at the end of a leg of the flip `k`, before it or, for `true`, after it. -/
def legName (b : Bool) (k : Fin 9) (e : Bool × Bool) : Strand :=
  laneName b (bif e.1 then k.succ else k.castSucc) ((windowFlip b k).pair e.2)

/-- The row at the ends of the legs on one side of a flip: that of the picture, at the beginning
of the turn the turned one. -/
def outerRow (b : Bool) (k : Fin 9) (a : Bool) : List Strand :=
  let s := windowStep b (bif a then k.succ else k.castSucc)
  if s = 4 ∧ isBack b k = b then braidList turnWord (pictureRow 4) else pictureRow s

/-- The band of the strand at the end of a leg. -/
def legLevel (b : Bool) (k : Fin 9) (e : Bool × Bool) : ℤ :=
  strandLevel b (legName b k e)

/-- The band of all legs but the one that changes it. -/
def legHome (b : Bool) (k : Fin 9) : ℤ :=
  match oddOf (legLevel b k) with
  | some o => legLevel b k (o.1, !o.2)
  | none => legLevel b k (false, false)

/-- The row next to the middle of the spider: the leg that changes its band stands beside its
mate, towards the band it goes to. -/
def innerRow (b : Bool) (k : Fin 9) (a : Bool) : List Strand :=
  match oddOf (legLevel b k) with
  | some o =>
    if o.1 = a then
      let l := (outerRow b k a).erase (legName b k o)
      l.insertIdx
        (l.idxOf (legName b k (o.1, !o.2)) + if legHome b k < legLevel b k o then 1 else 0)
        (legName b k o)
    else outerRow b k a
  | none => outerRow b k a

theorem legName_ne_rest (b : Bool) (k : Fin 9) (e : Bool × Bool) (blk : Fin 3) (r : Bool) :
    legName b k e ≠ .rest blk r :=
  windowName_ne_rest _ _ _ _

theorem legName_ne : ∀ (b : Bool) (k : Fin 9) (a : Bool),
    legName b k (a, false) ≠ legName b k (a, true) := by
  decide +kernel

theorem legName_mem (b : Bool) (k : Fin 9) (a c : Bool) : legName b k (a, c) ∈ outerRow b k a := by
  have h : legName b k (a, c) ∈ pictureRow (windowStep b (bif a then k.succ else k.castSucc)) :=
    (List.mem_filter.1 ((perm_laneName b _).mem_iff.2
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨_, rfl⟩))))).1
  simp only [outerRow]
  split_ifs with hs
  · exact (perm_braidList _ _).mem_iff.2 (hs.1 ▸ h)
  · exact h

theorem perm_innerRow (b : Bool) (k : Fin 9) (a : Bool) :
    (innerRow b k a).Perm (outerRow b k a) := by
  simp only [innerRow]
  split
  · next o _ =>
    by_cases ho : o.1 = a
    · rw [if_pos ho]
      obtain ⟨a', c⟩ := o
      obtain rfl : a' = a := ho
      have hne : legName b k (a', !c) ≠ legName b k (a', c) := by
        cases c
        exacts [(legName_ne b k a').symm, legName_ne b k a']
      refine (List.perm_insertIdx _ _ ?_).trans (List.perm_cons_erase (legName_mem b k a' c)).symm
      have := List.idxOf_lt_length_iff.2
        ((List.mem_erase_of_ne hne).2 (legName_mem b k a' (!c)))
      dsimp only
      split_ifs <;> omega
    · rw [if_neg ho]
  · rfl

/-! ### The words -/

/-- The depths at a bend: a leg that changes its band between the two bands. -/
def bendDepth (b : Bool) (k : Fin 9) (a : Bool) (x : Strand) : ℕ :=
  if x = legName b k (a, false) then (legHome b k + legLevel b k (a, false) + 2).toNat
  else if x = legName b k (a, true) then (legHome b k + legLevel b k (a, true) + 2).toNat
  else (2 * strandLevel b x + 2).toNat

/-- **The word of the transfer**, read upwards: below a flip from the ends of the legs to the
middle, above it back. -/
def transferWord (b : Bool) (k : Fin 9) (a : Bool) : List (ℕ × Bool) :=
  bif a then sortWord (bendDepth b k a) (outerRow b k a) (innerRow b k a)
  else sortWord (bendDepth b k a) (innerRow b k a) (outerRow b k a)

/-- The lower of the two rows of a band of a bend. -/
def bandBottom (b : Bool) (k : Fin 9) (a : Bool) : List Strand :=
  bif a then outerRow b k a else innerRow b k a

/-- The upper of the two rows of a band of a bend. -/
def bandTop (b : Bool) (k : Fin 9) (a : Bool) : List Strand :=
  bif a then innerRow b k a else outerRow b k a

theorem bendDepth_legName (b : Bool) (k : Fin 9) (a c : Bool) :
    bendDepth b k a (legName b k (a, c)) = (legHome b k + legLevel b k (a, c) + 2).toNat := by
  cases c
  · exact if_pos rfl
  · exact (if_neg (legName_ne b k a).symm).trans (if_pos rfl)

theorem transferWord_braidList (b : Bool) (k : Fin 9) (a : Bool) :
    braidList (transferWord b k a) (bandBottom b k a) = bandTop b k a ∧
      IsLayered (bendDepth b k a) (transferWord b k a) (bandBottom b k a) = true := by
  refine ⟨?_, by revert b k a; decide +kernel⟩
  cases a
  exacts [braidList_sortWord (perm_innerRow b k false),
    braidList_sortWord (perm_innerRow b k true).symm]

/-! ### The counts -/

theorem countOf_twice (t : Fin 3 → Local) (u : Local) :
    countOf (twice t) u = 2 * ∑ l, if t l = u then 1 else 0 := by
  rw [countOf, Fin.sum_univ_six, Fin.sum_univ_three]
  show (if t 0 = u then (1 : ℤ) else 0) + (if t 1 = u then 1 else 0) + (if t 2 = u then 1 else 0) +
    (if t 0 = u then 1 else 0) + (if t 1 = u then 1 else 0) + (if t 2 = u then 1 else 0) = _
  ring

theorem countOf_laneName (b : Bool) (k j : Fin 10) (u : Local) :
    countOf (twice (windowTable b k j).1) u = countOf (strandCorners b (laneName b k j)) u := by
  have e : strandCorners b (laneName b k j) = twice (anticlockwise (windowTable b k j)) := by
    have h := anticlockwise_windowTable k j
    rw [laneName, strandCorners_windowName]
    cases b
    · rw [h.1]
      rfl
    · rw [h.2]
      exact funext fun l => by fin_cases l <;> rfl
  rw [e, countOf_twice, countOf_twice]
  exact congrArg (2 * ·) (Equiv.sum_comp (turnover (windowTable b k j).2)
    fun l => if (windowTable b k j).1 l = u then (1 : ℤ) else 0).symm

theorem countOf_legName (b : Bool) (k : Fin 9) (e : Bool × Bool) (u : Local) :
    countOf (flipEnd b k e) u = countOf (strandCorners b (legName b k e)) u := by
  obtain ⟨a, c⟩ := e
  have hv := valid_windowFlips b k
  rw [legName, ← countOf_laneName]
  cases a
  · exact congrArg (fun t : Ordered Local => countOf (twice t.1) u) (hv.eq_lower c).symm
  · refine congrArg (fun t : Ordered Local => countOf (twice t.1) u) ?_
    have hk : k.val < (windowFlips b).length := by rw [length_windowFlips]; exact k.isLt
    have h : windowTable b (k.val + 1) = (windowFlip b k).apply (windowTable b k) := by
      rw [windowTable, ← List.take_append_getElem hk, after_append, after_cons, after_nil]
      rfl
    exact (Flip.apply_pair hv.pair_ne _ c).symm.trans (congrFun h.symm _)

theorem countOf_slot : ∀ (b r : Bool) (u : Local),
    countOf (slotEnds r) u = countOf (strandCorners b (.slot (xor b r))) u := by
  decide +kernel

theorem endLevel_eq (b : Bool) (k : Fin 9) : endLevel b k = legLevel b k := by
  funext e
  simp only [endLevel, legLevel, strandLevel, levelOf, countOf_legName]

theorem homeLevel_eq (b : Bool) (k : Fin 9) : homeLevel b k = legHome b k := by
  rw [homeLevel, oddEnd, endLevel_eq]
  rfl

/-! ### The order -/

/-- One strand is left of another: in a lower band, or in the same one by a gap. -/
def Precedes (b : Bool) (k : Fin 9) (x y : Strand) : Prop :=
  strandLevel b x < strandLevel b y ∨
    (strandLevel b x = strandLevel b y ∧ (∀ blk, x ≠ .rest blk true) ∧
      (∀ blk, y ≠ .rest blk false) ∧
      HasGap (isBack b k) (strandCorners b x) (strandCorners b y))

instance (b : Bool) (k : Fin 9) (x y : Strand) : Decidable (Precedes b k x y) := by
  unfold Precedes; infer_instance

/-- One strand is left of another next to the middle of the spider, where a leg stands at the
mean of the four ends and then by its own end. -/
def InnerPrecedes (b : Bool) (k : Fin 9) (a : Bool) (x y : Strand) : Prop :=
  if ∀ c, x ≠ legName b k (a, c) then
    if ∀ c, y ≠ legName b k (a, c) then Precedes b k x y
    else ∀ e, legLevel b k e = legHome b k →
      Precedes b k x (legName b k e) ∨ strandLevel b x < legHome b k
  else
    if ∀ c, y ≠ legName b k (a, c) then ∀ e, legLevel b k e = legHome b k →
      Precedes b k (legName b k e) y ∨ legHome b k < strandLevel b y
    else Precedes b k x y

instance (b : Bool) (k : Fin 9) (a : Bool) (x y : Strand) :
    Decidable (InnerPrecedes b k a x y) := by
  unfold InnerPrecedes; infer_instance

theorem HasGap.trans {back : Bool} {w w' w'' : Fin 6 → Local} (h : HasGap back w w')
    (h' : HasGap back w' w'') : HasGap back w w'' := by
  have hadd : ∀ u c d, gapPart back u c + gapPart back u d ≤ gapPart back u (c + d) := by
    intro u c d
    cases back <;> cases u <;> simp only [gapPart, endRange] <;> (try split_ifs) <;> omega
  refine ⟨h.1.trans h'.1, h'.2.1.trans h.2.1, h.2.2.1.trans h'.2.2.1, ?_⟩
  have hs := Finset.sum_le_sum fun u (_ : u ∈ univ) =>
    hadd u (countOf w' u - countOf w u) (countOf w'' u - countOf w' u)
  simp only [Finset.sum_add_distrib, show ∀ u, countOf w' u - countOf w u +
    (countOf w'' u - countOf w' u) = countOf w'' u - countOf w u from fun u => by ring] at hs
  linarith [h.2.2.2, h'.2.2.2]

variable {b : Bool} {k : Fin 9} {a : Bool} {x y z : Strand}

theorem Precedes.level_le (h : Precedes b k x y) : strandLevel b x ≤ strandLevel b y :=
  h.elim le_of_lt fun h => h.1.le

theorem Precedes.trans (h : Precedes b k x y) (h' : Precedes b k y z) : Precedes b k x z := by
  rcases h with h | ⟨h₁, h₂, -, h₃⟩
  · exact Or.inl (h.trans_le h'.level_le)
  · rcases h' with h' | ⟨h₁', -, h₂', h₃'⟩
    · exact Or.inl (h₁.trans_lt h')
    · exact Or.inr ⟨h₁.trans h₁', h₂, h₂', h₃.trans h₃'⟩

theorem not_precedes_self (b : Bool) (k : Fin 9) (x : Strand) : ¬ Precedes b k x x := by
  rintro (h | ⟨-, -, -, -, -, -, h⟩)
  · exact lt_irrefl _ h
  · have : ∀ u, gapPart (isBack b k) u 0 = 0 := fun u => by cases u <;> simp [gapPart]
    simp [this] at h

theorem InnerPrecedes.trans (h : InnerPrecedes b k a x y) (h' : InnerPrecedes b k a y z) :
    InnerPrecedes b k a x z := by
  obtain ⟨e, he⟩ : ∃ e, legLevel b k e = legHome b k := by
    unfold legHome
    split
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  have hl : ∀ e, legLevel b k e = strandLevel b (legName b k e) := fun _ => rfl
  unfold InnerPrecedes at *
  by_cases hx : ∀ c, x ≠ legName b k (a, c) <;> by_cases hy : ∀ c, y ≠ legName b k (a, c) <;>
    by_cases hz : ∀ c, z ≠ legName b k (a, c) <;>
      simp only [hx, hy, hz, ne_eq, not_false_eq_true, implies_true, if_true, if_false] at h h' ⊢
  · exact h.trans h'
  · exact fun e he => (h' e he).imp h.trans h.level_le.trans_lt
  · rcases h e he with h₁ | h₁ <;> rcases h' e he with h₂ | h₂
    · exact h₁.trans h₂
    · exact Or.inl (by have := h₁.level_le; have := hl e; omega)
    · exact Or.inl (by have := h₂.level_le; have := hl e; omega)
    · exact Or.inl (by omega)
  · exact h
  · exact fun e he => (h e he).imp (·.trans h') h'.level_le.trans_lt'
  · exfalso
    rcases h e he with h₁ | h₁ <;> rcases h' e he with h₂ | h₂
    · exact not_precedes_self b k _ (h₁.trans h₂)
    · have := h₁.level_le; have := hl e; omega
    · have := h₂.level_le; have := hl e; omega
    · omega
  · exact h'
  · exact h.trans h'

/-- **The row at the ends is in order.** -/
theorem pairwise_outerRow (b : Bool) (k : Fin 9) (a : Bool) :
    (outerRow b k a).Pairwise (Precedes b k) := by
  have h : ∀ (b : Bool) (k : Fin 9) (a : Bool), (outerRow b k a).IsChain (Precedes b k) := by
    decide +kernel
  have : Trans (Precedes b k) (Precedes b k) (Precedes b k) := ⟨Precedes.trans⟩
  exact List.isChain_iff_pairwise.1 (h b k a)

/-- **The row next to the middle is in order.** -/
theorem pairwise_innerRow (b : Bool) (k : Fin 9) (a : Bool) :
    (innerRow b k a).Pairwise (InnerPrecedes b k a) := by
  have h : ∀ (b : Bool) (k : Fin 9) (a : Bool),
      (innerRow b k a).IsChain (InnerPrecedes b k a) := by
    decide +kernel
  have : Trans (InnerPrecedes b k a) (InnerPrecedes b k a) (InnerPrecedes b k a) :=
    ⟨InnerPrecedes.trans⟩
  exact List.isChain_iff_pairwise.1 (h b k a)

/-- A strand beside the leg that changes its band, in its band, is on one side of it. -/
theorem apart_oddOf : ∀ (b : Bool) (k : Fin 9), ∀ e ∈ oddOf (legLevel b k), ∀ a,
    ∀ x ∈ outerRow b k a, strandLevel b x = legLevel b k e → (∀ c, x ≠ legName b k (a, c)) →
      Precedes b k (legName b k e) x ∨ Precedes b k x (legName b k e) := by
  decide +kernel

/-- **Every strand beside a flip is on one side of all its legs in its band.** -/
theorem apart_outerRow (b : Bool) (k : Fin 9) (a : Bool) (x : Strand) (hx : x ∈ outerRow b k a)
    (hl : ∀ c, x ≠ legName b k (a, c)) :
    (∀ e, endLevel b k e = strandLevel b x → Precedes b k (legName b k e) x) ∨
      ∀ e, endLevel b k e = strandLevel b x → Precedes b k x (legName b k e) := by
  rw [endLevel_eq]
  by_cases hh : strandLevel b x = legHome b k
  · have hs : Std.Symm fun x y => InnerPrecedes b k a x y ∨ InnerPrecedes b k a y x :=
      ⟨fun _ _ => Or.symm⟩
    have hleg : ¬ ∀ c, legName b k (a, false) ≠ legName b k (a, c) := fun h => h false rfl
    refine (((pairwise_innerRow b k a).imp (S := fun x y => InnerPrecedes b k a x y ∨
      InnerPrecedes b k a y x) Or.inl).forall ((perm_innerRow b k a).mem_iff.2 (legName_mem b k a
        false)) ((perm_innerRow b k a).mem_iff.2 hx) (hl false).symm).imp (fun h e he => ?_)
        fun h e he => ?_
    · rw [InnerPrecedes, if_neg hleg, if_pos hl] at h
      exact (h e (he.trans hh)).resolve_right hh.not_gt
    · rw [InnerPrecedes, if_pos hl, if_neg hleg] at h
      exact (h e (he.trans hh)).resolve_right hh.not_lt
  · have hodd : ∀ e, legLevel b k e = strandLevel b x → oddOf (legLevel b k) = some e :=
      fun e he => by
        have := (flipEnd_levels b k e).2.1
        rw [oddEnd, endLevel_eq, homeLevel_eq] at this
        exact not_not.1 fun ho => hh (he.symm.trans (this ho))
    by_cases ho : ∃ e, legLevel b k e = strandLevel b x
    · obtain ⟨e, he⟩ := ho
      have hu : ∀ e', legLevel b k e' = strandLevel b x → e = e' := fun e' he' =>
        Option.some.inj ((hodd e he).symm.trans (hodd e' he'))
      exact (apart_oddOf b k e (hodd e he) a x hx he.symm hl).imp (fun h e' he' => hu e' he' ▸ h)
        fun h e' he' => hu e' he' ▸ h
    · exact Or.inl fun e he => absurd ⟨e, he⟩ ho

/-! ### Points for the names -/

variable {n : ℕ} (i : Fin (n - 1)) {b : Bool} {k : Fin 9} {a : Bool} {ζ : ℂ} {ε : ℝ}

/-- **A point stands for a name**: it is at the place of the strand, or, for a rest, in the band
of the block and beyond the window on the side of the rest. -/
def Fills (b : Bool) (ζ : ℂ) : Strand → ℂ → Prop
  | .rest blk r, z =>
    InBand (mid n) (peak n) ((blk.val : ℤ) - 1) z ∧
      bif r then (crossingMid i + (corners i).mean ζ (beyond true ((blk.val : ℤ) - 1))).re ≤ z.re
      else z.re ≤ (crossingMid i + (corners i).mean ζ (beyond false ((blk.val : ℤ) - 1))).re
  | x, z => z = crossingMid i + (corners i).mean ζ (strandCorners b x)

/-- Six corners with the same counts have the same mean. -/
theorem Corners.mean_congr (F : Corners) (ζ : ℂ) {w w' : Fin 6 → Local}
    (h : ∀ u, countOf w u = countOf w' u) : F.mean ζ w = F.mean ζ w' := by
  apply Complex.ext <;>
    simp [Corners.mean, Complex.re_sum, Complex.im_sum,
      Corners.sum_eq_countOf (fun u => (F.place ζ u).re),
      Corners.sum_eq_countOf (fun u => (F.place ζ u).im), h]

/-- **A triangle of the window fills its name.** -/
theorem fills_laneName (b : Bool) (k j : Fin 10) (ζ : ℂ) :
    Fills i b ζ (laneName b k j)
      (Cell.centroid (crossingCentres i ζ) (renameTri (embed i) (windowTable b k j))) := by
  have e : Cell.centroid (crossingCentres i ζ) (renameTri (embed i) (windowTable b k j)) =
      crossingMid i + (corners i).mean ζ (strandCorners b (laneName b k j)) := by
    rw [centroid_embed, Corners.mean_congr _ ζ (countOf_laneName b k j)]
  unfold Fills
  split
  · exact absurd ‹_› (windowName_ne_rest _ _ _ _)
  · exact e

/-- **A slot of the window fills its name.** -/
theorem fills_slot (b r : Bool) (ζ : ℂ) :
    Fills i b ζ (.slot (xor b r))
      (crossingCentres i ζ ⟨i.val + r.toNat, by cases r <;> simp <;> omega⟩) := by
  rw [crossingCentres_eq_mean, Corners.mean_congr _ ζ (countOf_slot b r)]
  rfl

/-- **A triangle of the row outside the window fills the rest of its block and side.** -/
theorem fills_row (b : Bool) (ζ : ℂ) (x : Index n) (hx : ∀ j, windowIndex i j ≠ x) (r : Bool) :
    Fills i b ζ
      (.rest (bif isUpperIndex x then 2 else 0) (decide (4 * i.val + 10 < fanPlace x)))
      (Cell.centroid (crossingCentres i ζ) (row x, r)) := by
  have h := inBand_row_beyond i ζ x hx r
  cases hu : isUpperIndex x <;> simp only [hu, cond_true, cond_false] at h ⊢ <;> exact h

/-- **A slot outside the window fills the middle rest of its side.** -/
theorem fills_slot_outside (b : Bool) (ζ : ℂ) {m : Fin n} (h₁ : m.val ≠ i.val)
    (h₂ : m.val ≠ i.val + 1) :
    Fills i b ζ (.rest 1 (decide (i.val + 1 < m.val))) (crossingCentres i ζ m) :=
  inBand_slot_beyond i ζ h₁ h₂

/-- The end of a leg fills its name. -/
theorem fills_legEnd (e : Bool × Bool) :
    Fills i b ζ (legName b k e) (legEnd i b k ζ e) := by
  unfold Fills
  split
  · exact absurd ‹_› (legName_ne_rest b k e _ _)
  · rw [legEnd_eq, Corners.mean_congr _ ζ (countOf_legName b k e)]

variable {x y : Strand} {z z' : ℂ}

/-- A point that fills a name is in the band of the name. -/
theorem Fills.inBand (hζ : ‖ζ‖ ≤ 1) (h : Fills i b ζ x z) :
    InBand (mid n) (peak n) (strandLevel b x) z := by
  cases x with
  | rest blk r =>
    have : strandLevel b (.rest blk r) = (blk.val : ℤ) - 1 := by
      fin_cases blk <;> cases r <;> rfl
    exact this ▸ h.1
  | _ =>
    obtain rfl : z = crossingMid i + (corners i).mean ζ (strandCorners b _) := h
    exact inBand_crossingMid i ((corners i).inBand_mean hζ (isBanded_strandCorners b _))

/-- A point is not right of its stand-in, unless it fills a rest on the right. -/
theorem Fills.re_le (hx : ∀ blk, x ≠ .rest blk true) (h : Fills i b ζ x z) :
    z.re ≤ (crossingMid i + (corners i).mean ζ (strandCorners b x)).re := by
  cases x with
  | rest blk r =>
    cases r with
    | false => exact h.2
    | true => exact absurd rfl (hx blk)
  | _ => exact le_of_eq (congrArg Complex.re h)

/-- A point is not left of its stand-in, unless it fills a rest on the left. -/
theorem Fills.le_re (hx : ∀ blk, x ≠ .rest blk false) (h : Fills i b ζ x z) :
    (crossingMid i + (corners i).mean ζ (strandCorners b x)).re ≤ z.re := by
  cases x with
  | rest blk r =>
    cases r with
    | false => exact absurd rfl (hx blk)
    | true => exact h.2
  | _ => exact ge_of_eq (congrArg Complex.re h)

/-- **Names in order are seen in order**, with a gap when they are in one band. -/
theorem Fills.lt_of_precedes (hζ : Corners.Diagonal (isBack b k) ζ) (h : Precedes b k x y)
    (hz : Fills i b ζ x z) (hz' : Fills i b ζ y z') :
    across z < across z' ∧ (strandLevel b x = strandLevel b y → z.re + 1 / 8 ≤ z'.re) := by
  have h₁ := hz.inBand i hζ.1
  have h₂ := hz'.inBand i hζ.1
  have hpk : 1000 ≤ peak n := by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    simp only [Model.peak]
    linarith
  rcases h with h | ⟨h, hnx, hny, hgap⟩
  · exact ⟨h₁.across_lt_of_level hpk h₂ h, fun e => absurd e h.ne⟩
  · have hre : z.re + 1 / 8 ≤ z'.re := by
      have := (corners i).gap_re hζ hgap
      have := hz.re_le i hnx
      have := hz'.le_re i hny
      simp only [Complex.add_re] at *
      linarith
    exact ⟨h₁.across_lt_of_re (h ▸ h₂) hre, fun _ => hre⟩

/-- **Strands for the names of a band of a bend**: each leg for its name, spectators for all other
names, and those of one rest from left to right. -/
structure IsLaneExpansion {κ : Type*} (b : Bool) (k : Fin 9) (a : Bool) (ζ : ℂ) (p : κ → ℂ)
    (lev : κ → ℤ) (E : Strand → List (Bool ⊕ κ)) : Prop where
  leg : ∀ c, E (legName b k (a, c)) = [.inl c]
  beside : ∀ x ∈ outerRow b k a, (∀ c, x ≠ legName b k (a, c)) → ∀ u ∈ E x,
    ∃ c, u = .inr c ∧ Fills i b ζ x (p c) ∧ lev c = strandLevel b x
  sorted : ∀ x ∈ outerRow b k a, (∀ c, x ≠ legName b k (a, c)) →
    (E x).Pairwise fun u v =>
      across (Sum.elim (fun c => legEnd i b k ζ (a, c)) p u) <
        across (Sum.elim (fun c => legEnd i b k ζ (a, c)) p v)
  covers : ∀ c, ∃ x ∈ outerRow b k a, .inr c ∈ E x

namespace IsLaneExpansion

variable {κ : Type*} {p : κ → ℂ} {lev : κ → ℤ} {E : Strand → List (Bool ⊕ κ)}

/-- What stands for a name is a leg for its own or a spectator. -/
theorem eq_or (h : IsLaneExpansion i b k a ζ p lev E) (hx : x ∈ outerRow b k a)
    {u : Bool ⊕ κ} (hu : u ∈ E x) :
    (∃ c, x = legName b k (a, c) ∧ u = .inl c) ∨
      (∀ c, x ≠ legName b k (a, c)) ∧ ∃ c, u = .inr c ∧ Fills i b ζ x (p c) ∧
        lev c = strandLevel b x := by
  by_cases hl : ∀ c, x ≠ legName b k (a, c)
  · exact Or.inr ⟨hl, h.beside x hx hl u hu⟩
  · push Not at hl
    obtain ⟨c, rfl⟩ := hl
    rw [h.leg, List.mem_singleton] at hu
    exact Or.inl ⟨c, rfl, hu⟩

/-- **Every spectator is one of the bend.** -/
theorem isBend (h : IsLaneExpansion i b k a ζ p lev E) (hζ : Corners.Diagonal (isBack b k) ζ)
    (hε : 0 ≤ ε) (hε' : ε * peak n ≤ 1 / 10) (c : κ) :
    IsBend (mid n) (peak n) (bendWeight b k ε) (legEnd i b k ζ) (endLevel b k) (homeLevel b k)
      (p c) (lev c) := by
  obtain ⟨x, hx, hc⟩ := h.covers c
  rcases h.eq_or i hx hc with ⟨c', -, e⟩ | ⟨hl, c', e, hfill, hlev⟩
  · exact absurd e Sum.inr_ne_inl
  obtain rfl := Sum.inr_injective e
  have hlv := fun e => congrFun (endLevel_eq b k) e
  rw [hlev]
  refine isBend_of_apart i hζ hε hε' (abs_levelOf (isBanded_strandCorners b x))
    (hfill.inBand i hζ.1) ((apart_outerRow b k a x hx hl).imp (fun h' e he => ?_) fun h' e he => ?_)
  · exact ((fills_legEnd i e).lt_of_precedes i hζ (h' e he) hfill).2 ((hlv e).symm.trans he)
  · exact (hfill.lt_of_precedes i hζ (h' e he) (fills_legEnd i e)).2 (he.symm.trans (hlv e))

/-- The point of a leg or a spectator at its end. -/
theorem fills_elim (h : IsLaneExpansion i b k a ζ p lev E) (hx : x ∈ outerRow b k a)
    {u : Bool ⊕ κ} (hu : u ∈ E x) :
    Fills i b ζ x (Sum.elim (fun c => legEnd i b k ζ (a, c)) p u) := by
  rcases h.eq_or i hx hu with ⟨c, rfl, rfl⟩ | ⟨-, c, rfl, hf, -⟩
  · exact fills_legEnd i (a, c)
  · exact hf

/-- **At the ends the strands stand in the row.** -/
theorem pairwise_outer (h : IsLaneExpansion i b k a ζ p lev E)
    (hζ : Corners.Diagonal (isBack b k) ζ) :
    (flatMap' E (outerRow b k a)).Pairwise fun u v =>
      across (Sum.elim (fun c => legEnd i b k ζ (a, c)) p u) <
        across (Sum.elim (fun c => legEnd i b k ζ (a, c)) p v) := by
  refine List.pairwise_flatMap.2 ⟨fun x hx => ?_, (pairwise_outerRow b k a).imp_of_mem
    fun {x y} hx hy hxy u hu v hv => ?_⟩
  · by_cases hl : ∀ c, x ≠ legName b k (a, c)
    · exact h.sorted x hx hl
    · push Not at hl
      obtain ⟨c, rfl⟩ := hl
      rw [h.leg]
      exact List.pairwise_singleton _ _
  · exact ((h.fills_elim i hx hu).lt_of_precedes i hζ hxy (h.fills_elim i hy hv)).1

/-- **Next to the middle the strands stand in the inner row.** -/
theorem pairwise_inner (h : IsLaneExpansion i b k a ζ p lev E)
    (hζ : Corners.Diagonal (isBack b k) ζ) (hε : 0 ≤ ε) (hε' : ε * peak n ≤ 1 / 10) :
    (flatMap' E (innerRow b k a)).Pairwise fun u v =>
      BendTransfer.innerPlace (∑ e, bendWeight b k ε e • legEnd i b k ζ e)
          (fun c => legEnd i b k ζ (a, c)) p u <
        BendTransfer.innerPlace (∑ e, bendWeight b k ε e • legEnd i b k ζ e)
          (fun c => legEnd i b k ζ (a, c)) p v := by
  have hmem : ∀ {x}, x ∈ innerRow b k a → x ∈ outerRow b k a :=
    fun hx => (perm_innerRow b k a).mem_iff.1 hx
  refine List.pairwise_flatMap.2 ⟨fun x hx => ?_, (pairwise_innerRow b k a).imp_of_mem
    fun {x y} hx hy hxy u hu v hv => ?_⟩
  · by_cases hl : ∀ c, x ≠ legName b k (a, c)
    · refine (h.sorted x (hmem hx) hl).imp_of_mem fun {u v} hu hv huv => ?_
      obtain ⟨c, rfl, -, -⟩ := h.beside x (hmem hx) hl u hu
      obtain ⟨c', rfl, -, -⟩ := h.beside x (hmem hx) hl v hv
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inl huv)
    · push Not at hl
      obtain ⟨c, rfl⟩ := hl
      rw [h.leg]
      exact List.pairwise_singleton _ _
  · rcases h.eq_or i (hmem hx) hu with ⟨c, rfl, rfl⟩ | ⟨hlx, c, rfl, hfx, hlevx⟩ <;>
      rcases h.eq_or i (hmem hy) hv with ⟨c', rfl, rfl⟩ | ⟨hly, c', rfl, hfy, hlevy⟩
    · simp only [InnerPrecedes, ne_eq] at hxy
      rw [if_neg (fun h' => h' c rfl), if_neg (fun h' => h' c' rfl)] at hxy
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl,
        ((fills_legEnd i (a, c)).lt_of_precedes i hζ hxy (fills_legEnd i (a, c'))).1⟩)
    · rw [InnerPrecedes, if_neg (fun h' => h' c rfl), if_pos hly] at hxy
      refine Prod.Lex.toLex_lt_toLex.2 (Or.inl
        ((h.isBend i hζ hε hε' c').across_mean_lt fun e he => ?_))
      rw [endLevel_eq, homeLevel_eq] at he
      rw [homeLevel_eq, hlevy]
      rcases hxy e he with (hp | hp) | hp
      · exact Or.inr (he ▸ hp)
      · exact Or.inl ⟨((fills_legEnd i e).lt_of_precedes i hζ (Or.inr hp) hfy).2 hp.1,
          hp.1.symm.trans he⟩
      · exact Or.inr hp
    · rw [InnerPrecedes, if_pos hlx, if_neg (fun h' => h' c' rfl)] at hxy
      refine Prod.Lex.toLex_lt_toLex.2 (Or.inl
        ((h.isBend i hζ hε hε' c).lt_across_mean fun e he => ?_))
      rw [endLevel_eq, homeLevel_eq] at he
      rw [homeLevel_eq, hlevx]
      rcases hxy e he with (hp | hp) | hp
      · exact Or.inr (he ▸ hp)
      · exact Or.inl ⟨(hfx.lt_of_precedes i hζ (Or.inr hp) (fills_legEnd i e)).2 hp.1,
          hp.1.trans he⟩
      · exact Or.inr hp
    · rw [InnerPrecedes, if_pos hlx, if_pos hly] at hxy
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (hfx.lt_of_precedes i hζ hxy hfy).1)

/-- The depths of the strands of a band: those of their names. -/
def depth (b : Bool) (k : Fin 9) (a : Bool) (lev : κ → ℤ) : Bool ⊕ κ → ℕ :=
  Sum.elim (fun c => (homeLevel b k + endLevel b k (a, c) + 2).toNat)
    fun c => (2 * lev c + 2).toNat

/-- **The word of the transfer carries one row of strands to the other.** -/
theorem braidList_transfer (E : Strand → List (Bool ⊕ κ)) :
    braidList (expandWord E (transferWord b k a) (bandBottom b k a))
      (flatMap' E (bandBottom b k a)) = flatMap' E (bandTop b k a) := by
  rw [braidList_expandWord, (transferWord_braidList b k a).1]

/-- **The word of the transfer is layered.** -/
theorem isLayered_transfer (h : IsLaneExpansion i b k a ζ p lev E) :
    IsLayered (depth b k a lev) (expandWord E (transferWord b k a) (bandBottom b k a))
      (flatMap' E (bandBottom b k a)) = true := by
  refine isLayered_expandWord E (bendDepth b k a) _ _
    (transferWord_braidList b k a).2 fun x hx u hu => ?_
  have hx' : x ∈ outerRow b k a := by
    cases a
    · exact (perm_innerRow b k false).mem_iff.1 hx
    · exact hx
  rcases h.eq_or i hx' hu with ⟨c, rfl, rfl⟩ | ⟨hl, c, rfl, -, hlev⟩
  · rw [bendDepth_legName, ← homeLevel_eq, ← endLevel_eq]
    rfl
  · simp [bendDepth, depth, hl false, hl true, hlev]

/-- **The orders and depths of a band of a bend** of a letter, for paths near the segments, the
two legs at one time except next to their ends. -/
theorem exists_pos_band [Finite κ] (h : IsLaneExpansion i b k a ζ p lev E)
    (hζ : Corners.Diagonal (isBack b k) ζ) (hε : 0 ≤ ε) (hε' : ε * peak n ≤ 1 / 10) (O : ℂ) :
    ∃ δ > 0, ∀ (τ : Bool → ℝ) (q : ℝ),
      (∀ c, τ c ∈ Set.Ioc (0 : ℝ) 1 ∧ |q - (1 - τ c)| ≤ δ) →
      (∀ c c', τ c = τ c' ∨ 1 - δ ≤ τ c) → ∀ P : Bool ⊕ κ → ℂ,
      P = BendTransfer.bendRow O (∑ e, bendWeight b k ε e • legEnd i b k ζ e)
          (fun c => legEnd i b k ζ (a, c)) p τ q →
      (∀ u v, across (P u) = across (P v) → (P u).im < (P v).im →
        depth b k a lev u < depth b k a lev v) ∧
      ((∀ c, τ c ≤ δ) →
        (flatMap' E (innerRow b k a)).Pairwise fun u v => across (P u) < across (P v)) ∧
      ((∀ c, 1 - δ ≤ τ c) →
        (flatMap' E (outerRow b k a)).Pairwise fun u v => across (P u) < across (P v)) := by
  have hout := h.pairwise_outer i hζ
  have hin := h.pairwise_inner i hζ hε hε'
  have hall : ∀ u : Bool ⊕ κ, u ∈ flatMap' E (outerRow b k a) := by
    rintro (c | c) <;> simp only [flatMap', List.mem_flatMap]
    · exact ⟨_, legName_mem b k a c, by rw [h.leg]; exact List.mem_singleton_self _⟩
    · exact h.covers c
  have hinj : Injective fun u => across (Sum.elim (fun c => legEnd i b k ζ (a, c)) p u) := by
    intro u v e
    by_contra hne
    have hsym : Std.Symm fun u v : Bool ⊕ κ =>
        across (Sum.elim (fun c => legEnd i b k ζ (a, c)) p u) ≠
          across (Sum.elim (fun c => legEnd i b k ζ (a, c)) p v) := ⟨fun _ _ h => h.symm⟩
    exact ((hout.imp (S := fun u v => across (Sum.elim (fun c => legEnd i b k ζ (a, c)) p u) ≠
      across (Sum.elim (fun c => legEnd i b k ζ (a, c)) p v)) fun h => ne_of_lt h).forall
        (hall u) (hall v) hne) e
  have hnext : ∀ c, endLevel b k (a, c) = homeLevel b k ∨
      |endLevel b k (a, c) - homeLevel b k| = 1 := fun c => by
    by_cases ho : oddEnd b k = some (a, c)
    · exact Or.inr ((flipEnd_levels b k _).2.2 ho)
    · exact Or.inl ((flipEnd_levels b k _).2.1 ho)
  obtain ⟨δ, hδ, hrow⟩ := BendTransfer.exists_pos_bendRow (J := Bool) O (fun c => (a, c))
    (h.isBend i hζ hε hε') hnext (hinj.comp Sum.inl_injective) (hinj.comp Sum.inr_injective)
  refine ⟨δ, hδ, fun τ q hτ hpair => ?_⟩
  obtain ⟨hfront, hinner, houter⟩ := hrow τ q hτ hpair
  rintro P rfl
  refine ⟨hfront (depth b k a lev) fun j c hj => ?_, fun ht => ?_, fun ht => ?_⟩
  · have hk := abs_le.1 (h.isBend i hζ hε hε' c).spectator_level
    have hl := abs_le.1 (abs_levelOf (flipEnd_levels b k (a, j)).1)
    have hh : |homeLevel b k| ≤ 1 := by
      rw [homeLevel_eq, legHome]
      split <;> exact abs_levelOf (isBanded_strandCorners b _)
    rw [abs_le] at hh
    have hd : |endLevel b k (a, j) - homeLevel b k| = 1 := (hnext j).resolve_left hj
    simp only [depth, Sum.elim_inl, Sum.elim_inr]
    rcases abs_eq_abs.1 (hd.trans abs_one.symm) with hd | hd <;>
      constructor <;> intro _ <;> simp only [endLevel] at * <;> omega
  · have := hinner ht (fun j => (flatMap' E (innerRow b k a)).get j)
      fun j j' hjj => List.pairwise_iff_getElem.1 hin _ _ j.2 j'.2 hjj
    exact List.pairwise_iff_getElem.2 fun j j' hj hj' hjj =>
      this (a := ⟨j, hj⟩) (b := ⟨j', hj'⟩) hjj
  · have := houter ht (fun j => (flatMap' E (outerRow b k a)).get j)
      fun j j' hjj => List.pairwise_iff_getElem.1 hout _ _ j.2 j'.2 hjj
    exact List.pairwise_iff_getElem.2 fun j j' hj hj' hjj =>
      this (a := ⟨j, hj⟩) (b := ⟨j', hj'⟩) hjj

end IsLaneExpansion

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
