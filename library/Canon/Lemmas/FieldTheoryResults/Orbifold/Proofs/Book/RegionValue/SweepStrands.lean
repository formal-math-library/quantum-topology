/-
The strands of the row in the order of the sweep.
-/
import Canon.Lemmas.Autonomous.ListTensorCongr
import Canon.Lemmas.RibbonGraph.EvalLaws.FreeColours
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.FanRow
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.RowLayers
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.LetterSweep

/-!
# The order of the sweep on the strands

The strands of the row, read by their places in the fan coordinate, stand in the order of the
sweep; those of a region are one interval of it, in an order that depends on the number of slots
of the region alone.  So the reordering of the row at rest to the sweep is a layered reordering of
strands.

## Main definitions

* `FieldTheoryResults.Orbifold.regionOrder`, `FieldTheoryResults.Orbifold.regionEmb`: the strands of a region.
* `FieldTheoryResults.Orbifold.sweepStrands`: the strands of the row in the order of the sweep.

## Main results

* `FieldTheoryResults.Orbifold.map_sweepStrands`: their letters are the word of the sweep.
* `FieldTheoryResults.Orbifold.pairwise_sweepStrands`: their places increase.
* `FieldTheoryResults.Orbifold.sweepStrands_eq_append`: a region is an interval.
* `FieldTheoryResults.Orbifold.sweepMap_eq`: the reordering of the row at rest.
-/

open Set CategoryTheory MonoidalCategory Autonomous RibbonGraphB
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (PageStrand Index number rowTable rowClockwise isUpperIndex fanList)
open DefectTQFT.BookPage (pictureStrands)
open DefectTQFT.BookPicture (signedIso)
open TangleB.RibbonCat (signedObj)

universe w v u

noncomputable section

namespace Autonomous

variable {L : Type w} {L' : Type*} {D : Type u} [Category.{v} D] [MonoidalCategory D]
  [BraidedCategory D]

/-- **A layered reordering of labels** is that of what they stand for. -/
theorem layerMap_map (o : L → D) (f : L' → L) (d : L → ℕ) {l m : List L'}
    (h : LayerPath (fun x => d (f x)) l m) (h' : LayerPath d (l.map f) (m.map f)) :
    layerMap (fun x => o (f x)) h = eqToHom (listObj_map o f l) ≫ layerMap o h' ≫
      eqToHom (listObj_map o f m).symm := by
  obtain ⟨w, hw, e⟩ := id h
  have e' : braidList w (l.map f) = m.map f := by rw [braidList_map, e]
  rw [layerMap_eq _ h hw e, layerMap_eq o h' ((isLayered_map d f w l).trans hw) e']
  exact braidTo_map o f e e'

end Autonomous

namespace FieldTheoryResults.Orbifold

variable {n g a : ℕ} {C : Type u}

/-- The strands of a region: its triangles and its slots. -/
abbrev RegionStrand (g : ℕ) : Type :=
  RegionIndex g ⊕ Fin g

/-- The two strands of a gap of a region, in the order of the sweep. -/
abbrev regionGap (k : Fin (g + 1)) : List (RegionStrand g) :=
  [.inl (.inr (k, false)), .inl (.inr (k, true))]

/-- The three strands of a slot of a region, in the order of the sweep. -/
abbrev regionSlot (k : Fin g) : List (RegionStrand g) :=
  [.inl (.inl (k, true)), .inr k, .inl (.inl (k, false))]

/-- **The strands of a region in the order of the sweep.** -/
def regionOrder (g : ℕ) : List (RegionStrand g) :=
  regionGap 0 ++ (List.finRange g).flatMap fun k => regionSlot k ++ regionGap k.succ

/-- The strand of the row at a strand of the region from the slot `a`. -/
def regionEmb (h : a + g ≤ n) : RegionStrand g → PageStrand n :=
  Sum.map (regionTri h) fun k => ⟨a + k, by omega⟩

/-- **The strands of the row in the order of the sweep.** -/
def sweepStrands (n : ℕ) : List (PageStrand n) :=
  .inl (number n (.inr (.inr false))) ::
    ((regionOrder n).map (regionEmb (zero_add n).le) ++ [.inl (number n (.inr (.inr true)))])

/-- The block of a strand: below the line of the slots `0`, on it `1`, above it `2`. -/
def sweepBlock (x : PageStrand n) : Fin 3 :=
  ⟨2 - segDepth n x, by omega⟩

/-- The letter of a strand with its block. -/
def strandLetter (X : C) (sl : Fin n → C) (x : PageStrand n) : SweepLetter C :=
  (sweepBlock x, pageFactor X sl x)

/-- The letters of a region in the order of the sweep. -/
def regionWord (X : C) (sl : Fin g → C) : List (SweepLetter C) :=
  gapWord X ++ (List.finRange g).flatMap fun s => slotWord X (sl s) ++ gapWord X

/-- The order of the sweep after the first gap, slot by slot. -/
theorem gapsTail_eq (X : C) : ∀ {n : ℕ} (sl : Fin n → C), gapsTail X sl =
    (List.finRange n).flatMap (fun s => slotWord X (sl s) ++ gapWord X) ++ [(2, (X, true))]
  | 0, _ => rfl
  | n + 1, sl => by
    simp [gapsTail, gapsTail_eq X fun s => sl s.succ, List.finRange_succ, List.flatMap_map]

/-- The letters of the strands of a region. -/
theorem map_regionOrder (X : C) (sl : Fin n → C) (h : a + g ≤ n) :
    (regionOrder g).map (strandLetter X sl ∘ regionEmb h) =
      regionWord X fun k : Fin g => sl ⟨a + k, by omega⟩ := by
  simp [regionOrder, regionWord, regionEmb, regionTri, List.map_flatMap, strandLetter, sweepBlock,
    segDepth, pageFactor, rowTable, rowClockwise, isUpperIndex]

/-- **The letters of the strands are the word of the sweep.** -/
theorem map_sweepStrands (X : C) (sl : Fin n → C) :
    (sweepStrands n).map (strandLetter X sl) = sweepWord X sl := by
  have e := map_regionOrder X sl (zero_add n).le
  simp only [zero_add, Fin.eta] at e
  simp only [sweepStrands, List.map_cons, List.map_append, List.map_map, e]
  simp [sweepWord, gapsWord, gapsTail_eq, regionWord, strandLetter, sweepBlock, segDepth,
    pageFactor, rowTable, rowClockwise, isUpperIndex]

/-- All strands of a region stand in its order. -/
theorem mem_regionOrder (x : RegionStrand g) : x ∈ regionOrder g := by
  rcases x with (⟨k, b⟩ | ⟨k, b⟩) | k
  · simp [regionOrder]; cases b <;> simp
  · induction k using Fin.cases with
    | zero => cases b <;> simp [regionOrder]
    | succ k => cases b <;> simp [regionOrder]
  · simp [regionOrder]

/-- All strands of the row stand in the order of the sweep. -/
theorem mem_sweepStrands (x : PageStrand n) : x ∈ sweepStrands n := by
  have key : ∀ y, regionEmb (zero_add n).le y ∈ sweepStrands n := fun y =>
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (mem_regionOrder y)))
  rcases x with i | k
  swap
  · simpa [regionEmb] using key (.inr k)
  obtain ⟨y, rfl⟩ := (number n).surjective i
  rcases y with ⟨k, b⟩ | ⟨k, b⟩ | b
  · simpa [regionEmb, regionTri] using key (.inl (.inl (k, b)))
  · simpa [regionEmb, regionTri] using key (.inl (.inr (k, b)))
  · cases b <;> simp [sweepStrands]

/-- The depth of a strand of a region does not depend on the place of the region. -/
theorem segDepth_regionEmb {n' a' : ℕ} (h : a + g ≤ n) (h' : a' + g ≤ n') (x : RegionStrand g) :
    segDepth n (regionEmb h x) = segDepth n' (regionEmb h' x) := by
  rcases x with (⟨k, b⟩ | ⟨k, b⟩) | k <;>
    simp [regionEmb, regionTri, segDepth, isUpperIndex]

/-- Where the strands of a gap stand. -/
theorem segPlace_gap (G : Fin (n + 1)) :
    segPlace n (.inl (number n (.inr (.inl (G, false))))) <
        segPlace n (.inl (number n (.inr (.inl (G, true))))) ∧
      ∀ b, |segPlace n (.inl (number n (.inr (.inl (G, b))))) -
          baseMiddle (n := n) (.inr (.inl (G, false)))| ≤ 1 / 40 := by
  refine ⟨?_, fun b => ?_⟩
  · have h₀ := sweepWeight_gap G false
    simp [segPlace, isUpperIndex, baseMiddle] at h₀ ⊢
    linarith
  · simpa [segPlace, isUpperIndex, baseMiddle] using abs_shift_le (n := n) b
      (baseMiddle (n := n) (.inr (.inl (G, false))))

/-- Where the strands of a slot stand. -/
theorem segPlace_slot (k : Fin n) :
    segPlace n (.inl (number n (.inl (k, true)))) < (k : ℕ) ∧ segPlace n (.inr k) = (k : ℕ) ∧
      ((k : ℕ) : ℝ) < segPlace n (.inl (number n (.inl (k, false)))) ∧
      ∀ b, |segPlace n (.inl (number n (.inl (k, b)))) - (k : ℕ)| ≤ 1 / 150 := by
  obtain ⟨w₁, w₂⟩ := sweepWeight_slot k
  refine ⟨?_, rfl, ?_, fun b => ?_⟩ <;>
    simp [segPlace, isUpperIndex, baseMiddle]
  · linarith
  · linarith
  · rw [abs_of_neg (show sweepWeight n ((k : ℕ) : ℝ) < 0 by linarith)]
    cases b <;> norm_num <;> linarith

/-- Where the two corners stand. -/
theorem segPlace_corner : segPlace n (.inl (number n (.inr (.inr false)))) ≤ -(79 / 40) ∧
    (n : ℝ) + 39 / 40 ≤ segPlace n (.inl (number n (.inr (.inr true)))) := by
  obtain ⟨l₁, l₂⟩ := abs_le.1 (abs_shift_le (n := n) false
    (baseMiddle (n := n) (.inr (.inr false))))
  obtain ⟨r₁, r₂⟩ := abs_le.1 (abs_shift_le (n := n) true
    (baseMiddle (n := n) (.inr (.inr true))))
  simp [segPlace, isUpperIndex, baseMiddle, mid, halfWide] at l₁ l₂ r₁ r₂ ⊢
  constructor <;> linarith

/-- **The places of the strands of a region increase in its order.** -/
theorem pairwise_regionOrder (h : a + g ≤ n) :
    ((regionOrder g).map (regionEmb h)).Pairwise fun x y => segPlace n x < segPlace n y := by
  set M : ℕ → ℝ := fun k => if hk : k ≤ g then
    baseMiddle (n := n) (.inr (.inl (⟨a + k, by omega⟩, false))) else 0
  have hgap : ∀ (k : Fin (g + 1)), ∀ x ∈ regionGap k,
      |segPlace n (regionEmb h x) - M k| ≤ 1 / 40 := fun k x hx => by
    obtain ⟨-, hb⟩ := segPlace_gap (n := n) ⟨a + k, by omega⟩
    simp only [regionGap, List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [M, dif_pos (Nat.lt_succ_iff.1 k.isLt)]
    rcases hx with rfl | rfl <;> exact hb _
  have hslot : ∀ (k : Fin g), ∀ x ∈ regionSlot k,
      |segPlace n (regionEmb h x) - ((a + k : ℕ) : ℝ)| ≤ 1 / 150 := fun k x hx => by
    obtain ⟨-, h₂, -, hb⟩ := segPlace_slot (n := n) ⟨a + k, by omega⟩
    simp only [regionSlot, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hb true
    · show |segPlace n (.inr ⟨a + k, _⟩) - _| ≤ _
      rw [h₂]
      norm_num
    · exact hb false
  have hM : ∀ k : ℕ, k ≤ g → (0 < k → ((a + k : ℕ) : ℝ) - 1 / 2 ≤ M k) ∧
      (k < g → M k ≤ ((a + k : ℕ) : ℝ) - 1 / 2) := fun k hk => by
    obtain ⟨-, -, h₃, h₄⟩ := baseMiddle_gap (n := n) ⟨a + k, by omega⟩ false
    simp only [M, dif_pos hk]
    exact ⟨fun h₀ => h₃ (show 0 < a + k by omega), fun h₀ => h₄ (show a + k < n by omega)⟩
  have hp₁ : ∀ k : Fin (g + 1), (regionGap k).Pairwise fun x y =>
      segPlace n (regionEmb h x) < segPlace n (regionEmb h y) := fun k => by
    obtain ⟨h₁, -⟩ := segPlace_gap (n := n) ⟨a + k, by omega⟩
    simpa [regionGap, regionEmb, regionTri] using h₁
  have hp₂ : ∀ k : Fin g, (regionSlot k).Pairwise fun x y =>
      segPlace n (regionEmb h x) < segPlace n (regionEmb h y) := fun k => by
    obtain ⟨h₁, h₂, h₃, -⟩ := segPlace_slot (n := n) ⟨a + k, by omega⟩
    simp [regionSlot, regionEmb, regionTri, h₂]
    exact ⟨⟨by simpa using h₁, by simpa using h₁.trans h₃⟩, by simpa using h₃⟩
  rw [List.pairwise_map, regionOrder, List.pairwise_append, List.pairwise_flatMap]
  refine ⟨hp₁ 0, ⟨fun k _ => List.pairwise_append.2 ⟨hp₂ k, hp₁ k.succ, fun x hx y hy => ?_⟩,
    (List.pairwise_lt_finRange g).imp fun {k k'} hk x hx y hy => ?_⟩, fun x hx y hy => ?_⟩
  · have e₁ := abs_le.1 (hslot k x hx)
    have e₂ := abs_le.1 (hgap k.succ y hy)
    have e₃ := (hM (k.succ : Fin (g + 1)) k.isLt).1 (Nat.succ_pos _)
    simp only [Fin.val_succ] at e₂ e₃
    push_cast at e₁ e₃
    linarith [e₁.2, e₂.1]
  · have hk' : (k : ℕ) + 1 ≤ k' := hk
    have hb : ((a + k : ℕ) : ℝ) + 1 ≤ ((a + k' : ℕ) : ℝ) := by exact_mod_cast by omega
    have e₃ := (hM (k.succ : Fin (g + 1)) k.isLt).2 (by simp only [Fin.val_succ]; omega)
    simp only [Fin.val_succ] at e₃
    push_cast at hb e₃
    have u : segPlace n (regionEmb h x) ≤ (a : ℝ) + k + 11 / 20 := by
      rcases List.mem_append.1 hx with hx | hx
      · have e := abs_le.1 (hslot k x hx)
        push_cast at e
        linarith [e.2]
      · have e := abs_le.1 (hgap k.succ x hx)
        simp only [Fin.val_succ] at e
        linarith [e.2]
    have l : (a : ℝ) + k' - 1 / 150 ≤ segPlace n (regionEmb h y) := by
      rcases List.mem_append.1 hy with hy | hy
      · have e := abs_le.1 (hslot k' y hy)
        push_cast at e
        linarith [e.1]
      · have e := abs_le.1 (hgap k'.succ y hy)
        have e' := (hM (k'.succ : Fin (g + 1)) k'.isLt).1 (Nat.succ_pos _)
        simp only [Fin.val_succ] at e e'
        push_cast at e'
        linarith [e.1]
    linarith
  · obtain ⟨k, -, hy⟩ := List.mem_flatMap.1 hy
    have e₁ := abs_le.1 (hgap 0 x hx)
    have e₂ := (hM 0 (Nat.zero_le g)).2 (lt_of_le_of_lt (Nat.zero_le _) k.isLt)
    simp only [Fin.val_zero, add_zero] at e₁ e₂
    have hk₀ : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    rcases List.mem_append.1 hy with hy | hy
    · have e := abs_le.1 (hslot k y hy)
      push_cast at e
      linarith [e.1, e₁.2]
    · have e := abs_le.1 (hgap k.succ y hy)
      have e' := (hM (k.succ : Fin (g + 1)) k.isLt).1 (Nat.succ_pos _)
      simp only [Fin.val_succ] at e e'
      push_cast at e'
      linarith [e.1, e₁.2]

/-- Where a strand of the row other than a corner stands. -/
theorem segPlace_regionEmb_mem (h : a + g ≤ n) (x : RegionStrand g) :
    segPlace n (regionEmb h x) ∈ Icc (-(11 / 10) : ℝ) ((n : ℝ) + 1 / 10) := by
  rcases x with (⟨k, b⟩ | ⟨k, b⟩) | k
  · have e := abs_le.1 ((segPlace_slot (n := n) ⟨a + k, by omega⟩).2.2.2 b)
    have : ((a + k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : a + k + 1 ≤ n)
    have : (0 : ℝ) ≤ ((a + k : ℕ) : ℝ) := Nat.cast_nonneg _
    constructor <;> simp only [regionEmb, regionTri, Sum.map_inl] <;> linarith [e.1, e.2]
  · have e := abs_le.1 ((segPlace_gap (n := n) ⟨a + k, by omega⟩).2 b)
    obtain ⟨h₁, h₂, -⟩ := baseMiddle_gap (n := n) ⟨a + k, by omega⟩ false
    have : ((a + k : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : a + k ≤ n)
    have : (0 : ℝ) ≤ ((a + k : ℕ) : ℝ) := Nat.cast_nonneg _
    constructor <;> simp only [regionEmb, regionTri, Sum.map_inl] at h₁ h₂ ⊢ <;>
      linarith [e.1, e.2]
  · show ((a + k : ℕ) : ℝ) ∈ _
    have : ((a + k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : a + k + 1 ≤ n)
    have : (0 : ℝ) ≤ ((a + k : ℕ) : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith

/-- **The places increase in the order of the sweep.** -/
theorem pairwise_sweepStrands :
    (sweepStrands n).Pairwise fun x y => segPlace n x < segPlace n y := by
  obtain ⟨hl, hr⟩ := segPlace_corner (n := n)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rw [sweepStrands, List.pairwise_cons, List.pairwise_append]
  refine ⟨fun x hx => ?_, pairwise_regionOrder _, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      linarith [(segPlace_regionEmb_mem (zero_add n).le y).1]
    · rw [List.mem_singleton.1 hx]
      linarith
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_singleton.1 hy]
    linarith [(segPlace_regionEmb_mem (zero_add n).le x).2]

/-- Every strand stands once in the order of the sweep. -/
theorem nodup_sweepStrands : (sweepStrands n).Nodup :=
  List.nodup_iff_pairwise_ne.2 (pairwise_sweepStrands.imp fun h e => h.ne (congrArg _ e))

/-- **A region is an interval of the order of the sweep**, with the other strands out of its
strip. -/
theorem sweepStrands_eq_append (h : a + g ≤ n) (ha : 1 ≤ a) (hn : a + g < n) :
    ∃ pre post, sweepStrands n = pre ++ ((regionOrder g).map (regionEmb h) ++ post) ∧
      (∀ x ∈ pre, segPlace n x ≤ (a : ℝ) - 1 + 1 / 100) ∧
      ∀ x ∈ post, (a : ℝ) + g - 1 / 100 ≤ segPlace n x := by
  classical
  set lo := (a : ℝ) - 1 + 1 / 100
  set hi := (a : ℝ) + g - 1 / 100
  have hlh : lo < hi := by
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    simp only [lo, hi]
    linarith
  have hmid : ∀ x, x ∈ (regionOrder g).map (regionEmb h) ↔ segPlace n x ∈ Ioo lo hi := fun x => by
    rw [segPlace_mem_strip_iff h ha hn, List.mem_map]
    constructor
    · rintro ⟨y | k, -, rfl⟩
      · exact Or.inl ⟨_, ⟨y, rfl⟩, rfl⟩
      · exact Or.inr ⟨_, rfl, by simp, by simp⟩
    · rintro (⟨_, ⟨y, rfl⟩, rfl⟩ | ⟨k, rfl, h₁, h₂⟩)
      · exact ⟨.inl y, mem_regionOrder _, rfl⟩
      · exact ⟨.inr ⟨k - a, by omega⟩, mem_regionOrder _, by simp [regionEmb, Fin.ext_iff]; omega⟩
  set pre := (sweepStrands n).filter fun x => segPlace n x ≤ lo
  set post := (sweepStrands n).filter fun x => hi ≤ segPlace n x
  have hpre : ∀ x ∈ pre, segPlace n x ≤ lo := fun x hx => by simpa using (List.mem_filter.1 hx).2
  have hpost : ∀ x ∈ post, hi ≤ segPlace n x := fun x hx => by simpa using (List.mem_filter.1 hx).2
  refine ⟨pre, post, ?_, hpre, hpost⟩
  have : Std.Irrefl fun x y : PageStrand n => segPlace n x < segPlace n y := ⟨fun x => lt_irrefl _⟩
  have : Std.Antisymm fun x y : PageStrand n => segPlace n x < segPlace n y :=
    ⟨fun x y h₁ h₂ => absurd h₂ h₁.not_gt⟩
  refine pairwise_sweepStrands.eq_of_mem_iff ?_ fun x => ?_
  · refine List.pairwise_append.2 ⟨pairwise_sweepStrands.filter _, List.pairwise_append.2
      ⟨pairwise_regionOrder h, pairwise_sweepStrands.filter _, fun x hx y hy => ?_⟩,
      fun x hx y hy => ?_⟩
    · exact lt_of_lt_of_le ((hmid x).1 hx).2 (hpost y hy)
    · rcases List.mem_append.1 hy with hy | hy
      · exact lt_of_le_of_lt (hpre x hx) ((hmid y).1 hy).1
      · exact (hpre x hx).trans_lt (hlh.trans_le (hpost y hy))
  · simp only [List.mem_append, pre, post, List.mem_filter, mem_sweepStrands, true_and,
      decide_eq_true_eq, hmid, mem_Ioo]
    rcases le_or_gt (segPlace n x) lo with e | e
    · exact iff_of_true trivial (Or.inl e)
    rcases lt_or_ge (segPlace n x) hi with e' | e'
    · exact iff_of_true trivial (Or.inr (Or.inl ⟨e, e'⟩))
    · exact iff_of_true trivial (Or.inr (Or.inr e'))

/-- **The blocks of the sweep are the row at rest.** -/
theorem pictureStrands_eq_blocks : pictureStrands n =
    (sweepStrands n).filter (fun x => (sweepBlock x).val == 0) ++
      ((sweepStrands n).filter (fun x => (sweepBlock x).val == 1) ++
        (sweepStrands n).filter (fun x => (sweepBlock x).val == 2)) := by
  have hf : ∀ b, fanList n b = .inr (.inl (0, b)) ::
      (List.finRange n).flatMap fun k => [.inl (k, b), .inr (.inl (k.succ, b))] := fun b =>
    DefectTQFT.BookPage.flatMap_step (fun g => (.inr (.inl (g, b)) : Index n)) fun k => .inl (k, b)
  simp [pictureStrands, hf, sweepStrands, regionOrder, List.filter_flatMap, List.map_flatMap,
    sweepBlock, segDepth, regionEmb, regionTri, isUpperIndex, Function.comp_def,
    ← List.map_eq_flatMap, Fin.succ]

/-- The row at rest is joined with the order of the sweep. -/
theorem layerPath_sweepStrands :
    LayerPath (fun x => (sweepBlock x).val) (pictureStrands n) (sweepStrands n) := by
  rw [pictureStrands_eq_blocks]
  simpa [DefectTQFT.BookPicture.segment] using DefectTQFT.BookPicture.layerPath_segments
    (d := fun x : PageStrand n => (sweepBlock x).val) (pre := sweepStrands n) (post := []) false
    fun x _ => (sweepBlock x).isLt

section Reordering

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] (X : C)
  (sl : Fin n → C)

/-- **The reordering of the row at rest to the sweep is a layered reordering of strands.** -/
theorem sweepMap_eq
    (h : LayerPath (fun x => (sweepBlock x).val) (pictureStrands n) (sweepStrands n))
    (e : (rowWord X sl).map signedObj =
      (pictureStrands n).map (labelLetter (pageFactor X sl))) :
    sweepMap X sl = (signedIso (labelLetter (pageFactor X sl)) e).hom ≫
      layerMap (labelLetter (pageFactor X sl)) h ≫
        eqToHom (listObj_eq_of_map_eq
          (o' := sweepObj) (a' := sweepWord X sl)
          (by rw [← map_sweepStrands, List.map_map]; rfl)) := by
  have hb : sweepBlocks (sweepWord X sl) = (pictureStrands n).map (strandLetter X sl) := by
    rw [pictureStrands_eq_blocks, ← map_sweepStrands]
    simp [sweepBlocks, List.filter_map, Function.comp_def, strandLetter]
  have h' : LayerPath sweepDepth ((pictureStrands n).map (strandLetter X sl))
      ((sweepStrands n).map (strandLetter X sl)) := by
    rw [← hb, map_sweepStrands]
    exact layerPath_sweepBlocks _
  have hl : layerMap (labelLetter (pageFactor X sl)) h = _ :=
    layerMap_map sweepObj (strandLetter X sl) sweepDepth h h'
  rw [hl]
  have key : ∀ {l m : List (SweepLetter C)} (hl : sweepBlocks (sweepWord X sl) = l)
      (hm : sweepWord X sl = m) (k : LayerPath sweepDepth l m),
      layerMap sweepObj (layerPath_sweepBlocks (sweepWord X sl)) =
        (castIso sweepObj hl).hom ≫ layerMap sweepObj k ≫ (castIso sweepObj hm.symm).hom := by
    rintro l m rfl rfl k
    simp
  simp [sweepMap, key hb (map_sweepStrands X sl).symm h', signedIso, castIso]
  have fin : ∀ {A A₁ A₂ B B₁ B₂ : C} (p : A = A₁) (p₁ : A = A₂) (p₂ : A₂ = A₁) (f : A₁ ⟶ B)
      (q : B = B₁) (q₂ : B = B₂) (q₃ : B₂ = B₁), eqToHom p ≫ f ≫ eqToHom q =
        eqToHom p₁ ≫ (eqToHom p₂ ≫ f ≫ eqToHom q₂) ≫ eqToHom q₃ := by
    intro A A₁ A₂ B B₁ B₂ p p₁ p₂ f q q₂ q₃
    subst p p₁ q q₂
    simp
  exact fin _ _ _ _ _ _ _

end Reordering

section Words

variable {ι κ : Type*}

/-- **The word of points on the middle line** is that of their labels by increasing place. -/
theorem colWord_eq_of_pairwise {X : Boundary C} (place : ι → ℝ) (pt : ι → C × Bool) (x : κ → ι)
    (hX : X.pts = range fun i => (((1 / 2 : ℝ), place (x i)), ((1 : ℝ), (0 : ℝ)), pt (x i)))
    {l : List ι} (hl : l.Pairwise fun s s' => place s < place s')
    (hmem : ∀ s, s ∈ l ↔ s ∈ range x) : X.colWord = l.map pt := by
  rw [Boundary.colWord, ← Boundary.eq_pointList X
    (l := l.map fun s => (((1 / 2 : ℝ), place s), ((1 : ℝ), (0 : ℝ)), pt s))
    (List.pairwise_map.2 (hl.imp fun h => Or.inl h)) fun p => ?_, List.map_map]
  · rfl
  · rw [hX, List.mem_map]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨i, rfl⟩ := (hmem s).1 hs
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨x i, (hmem _).2 ⟨i, rfl⟩, rfl⟩

end Words

end FieldTheoryResults.Orbifold

end
