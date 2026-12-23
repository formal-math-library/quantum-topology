/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.RestBands
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.RestStrands
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.RestWindows

/-!
# The value of the windows at rest of a book

The windows at rest stand one under another, the first flip on top.  Each has a germ with a band
on either side, and between two windows nothing crosses.  The bands at the outer ends of an
excursion pass nobody, those between a flip and its inverse undo each other, and at a corner
through which an excursion runs they carry the output of the corner to the inner flip and back.
So from rows, germs and bands the part of the picture above the letters has as value the static
picture of the first row: the upper end of the chain of the value of a book.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.bandSlabWord`, `sideStrands`: the word of a band and the
  strands beside a germ.
* `DefectTQFT.BookPage.IsRestChain`: the rows, bands and stretches of the windows at rest.
* `DefectTQFT.BookPage.IsRestGerms`: their germs.

## Main results

* `DefectTQFT.BookPage.hasSignedValue_rest_nil`, `hasSignedValue_rest_single`,
  `hasSignedValue_rest_cons`: the static picture, for no, one and more slots.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous

noncomputable section

universe w w' v u

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open _root_.DefectTQFT.SurgeryHQFT.BendTransfer (blockPoints bendList bendWord bandWord bendDepth)
open Stages (Index number PageStrand fanList)

variable {n : ℕ}

/-- The word on the strands of the band of a side of a flip at rest, upwards. -/
def bandSlabWord (s : RestKind n) (back a : Bool) : List (ℕ × Bool) :=
  expandWord (blockPoints (spectatorRun s)) (restBandWord s back a)
    (restBandBlocks s back a false)

/-- The strands beside the two legs near their mean, those on the left or, for `right`, on the
right. -/
def sideStrands (s : RestKind n) (right : Bool) : List (PageStrand n) :=
  ((List.finRange 3).flatMap fun k =>
    if k = levelBand s.home then restRun s k right
    else if xor right (decide (k < levelBand s.home)) then restRun s k false ++ restRun s k true
    else []).map (Sum.map (number n) id)

/-- The outer bands of the flips of one slit or none that need no preparation have no crossing. -/
theorem bandSlabWord_outer (s : RestKind n) (hs : s.prep = []) :
    ∀ back, bandSlabWord s back back = [] := by
  intro back
  cases s
  case cornerLeft =>
    have : restBandWord (RestKind.cornerLeft n) back back = [] := by
      change restBandWord (RestKind.cornerLeft 0) back back = []
      revert back; decide +kernel
    rw [bandSlabWord, this]
    rfl
  case cornerRight =>
    have : restBandWord (RestKind.cornerRight n) back back = [] := by
      change restBandWord (RestKind.cornerRight 0) back back = []
      revert back; decide +kernel
    rw [bandSlabWord, this]
    rfl
  case middle | lowRight | highLeft => revert back; decide +kernel
  all_goals simp [RestKind.prep] at hs

theorem bandSlabWord_middle : ∀ back a, bandSlabWord RestKind.middle back a = [] := by
  decide +kernel

/-- The bands of a leg towards the mean and away from it undo each other. -/
theorem isLayered_bendWord_back : ∀ (h : Fin 3) (l : Bool → Fin 3) (first : Bool),
    (∀ j, (l j : ℕ) ≤ h + 1 ∧ (h : ℕ) ≤ l j + 1) → l first ≤ l (!first) →
      IsLayered (bendDepth h l) (bendWord h l first ++ bandWord h l first true)
          (bendList (fun _ => h) first) = true ∧
        braidList (bendWord h l first ++ bandWord h l first true) (bendList (fun _ => h) first) =
          bendList (fun _ => h) first ∧ (bendList (fun _ => h) first).Nodup := by
  decide +kernel

/-- A page with one slot has nine strands beside and at a flip. -/
theorem length_bandBlocks (s : RestKind 1) (back a : Bool) :
    (flatMap' (blockPoints (spectatorRun s)) (restBandBlocks s back a false)).length = 9 := by
  cases s <;> revert back a <;> decide +kernel

/-- The crossing of the germ of a corner and the bands between it and the inner flip of an
excursion through it, upwards, on the way in or, for `up`, back to the corner above. -/
def cornerStretch (right up : Bool) (s : RestKind 1) : List (ℕ × Bool) :=
  let c₀ : RestKind 1 := bif right then .cornerRight 1 else .cornerLeft 1
  let i : ℕ := bif right then 7 else 0
  bif up then bandSlabWord s false false ++ [] ++ bandSlabWord c₀ false true ++ [(i, true)]
  else [(i, false)] ++ bandSlabWord c₀ true false ++ [] ++ bandSlabWord s true true

/-- The word `v` of a picture does what the bands through a corner do. -/
def IsStretchWord (right up : Bool) (s : RestKind 1) (v : List (ℕ × Bool))
    (l : List (Fin 11)) : Prop :=
  let d : Fin 11 → ℕ := bif right then BookRest.rightDepth else BookRest.leftDepth
  l.Nodup ∧ l.length = 9 ∧ IsLayered d (cornerStretch right up s) l = true ∧
    IsLayered d v l = true ∧ braidList (cornerStretch right up s) l = braidList v l

instance (right up : Bool) (s : RestKind 1) (v : List (ℕ × Bool)) (l : List (Fin 11)) :
    Decidable (IsStretchWord right up s v l) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

theorem isStretchWord_sideLeft :
    IsStretchWord false false .sideLeft [(0, false), (1, false), (2, false), (3, false)]
        [9, 10, 5, 6, 4, 2, 3, 7, 8] ∧
      IsStretchWord false true .sideLeft [(3, true), (2, true), (1, true), (0, true)]
        [10, 5, 6, 4, 9, 2, 3, 7, 8] := by
  decide +kernel

theorem isStretchWord_lowLeft :
    IsStretchWord false false .lowLeft [(0, false), (1, false), (2, false)]
        [9, 10, 5, 6, 4, 2, 3, 7, 8] ∧
      IsStretchWord false true .lowLeft [(2, true), (1, true), (0, true)]
        [10, 5, 6, 9, 4, 2, 3, 7, 8] := by
  decide +kernel

theorem isStretchWord_sideRight :
    IsStretchWord true false .sideRight [(7, false), (6, false), (5, false), (4, false)]
        [0, 1, 5, 6, 4, 2, 3, 9, 10] ∧
      IsStretchWord true true .sideRight [(4, true), (5, true), (6, true), (7, true)]
        [0, 1, 5, 6, 10, 4, 2, 3, 9] := by
  decide +kernel

theorem isStretchWord_highRight :
    IsStretchWord true false .highRight [(7, false), (6, false), (5, false)]
        [0, 1, 5, 6, 4, 2, 3, 9, 10] ∧
      IsStretchWord true true .highRight [(5, true), (6, true), (7, true)]
        [0, 1, 5, 6, 4, 10, 2, 3, 9] := by
  decide +kernel

theorem sideStrands_middle :
    sideStrands RestKind.middle false = [Sum.inl (number 0 (.inr (.inr false)))] ∧
      sideStrands RestKind.middle true = [Sum.inl (number 0 (.inr (.inr true)))] :=
  ⟨rfl, rfl⟩

theorem sideStrands_one (s : RestKind 1) :
    let f : Bool × List (Fin 11) × List (Fin 11) := match s with
      | .cornerLeft _ => (false, [], [5, 6, 4, 2, 3, 7, 8])
      | .cornerRight _ => (true, [0, 1, 5, 6, 4, 2, 3], [])
      | .lowRight => (false, [0, 1], [4, 2, 3, 7, 8])
      | .highLeft => (false, [0, 1, 5, 6, 4], [7, 8])
      | .sideLeft => (false, [10, 5, 6, 4], [3, 7, 8])
      | .lowLeft => (false, [], [6, 9, 4, 2, 3, 7, 8])
      | .sideRight => (true, [0, 1, 5], [4, 2, 3, 9])
      | .highRight => (true, [0, 1, 5, 6, 4, 10, 2], [])
    sideStrands s false = f.2.1.map (DefectTQFT.BookPage.oneSlotStrand f.1) ∧
      sideStrands s true = f.2.2.map (DefectTQFT.BookPage.oneSlotStrand f.1) := by
  cases s <;> exact ⟨rfl, rfl⟩

theorem sideStrands_cornerLeft :
    sideStrands (RestKind.cornerLeft n) false = [] ∧
      sideStrands (RestKind.cornerLeft n) true = (DefectTQFT.BookPage.pictureStrands n).drop 2 := by
  have hf : fanList n false = (.inr (.inl (0, false)) : Index n) :: (fanList n false).tail := by
    rw [fanList, List.finRange_succ, List.flatMap_cons, List.cons_append, List.tail_cons]
  refine ⟨rfl, ?_⟩
  conv_rhs => rw [DefectTQFT.BookPage.pictureStrands, hf]
  show ((fanList n false).tail.map Sum.inl ++ (([] ++ (List.finRange n).map Sum.inr) ++
    (([] ++ (fanList n true ++ [(.inr (.inr true) : Index n)]).map Sum.inl) ++ []))).map
      (Sum.map (number n) id) = _
  simp [Function.comp_def]

theorem sideStrands_cornerRight :
    sideStrands (RestKind.cornerRight n) false =
        (DefectTQFT.BookPage.pictureStrands n).dropLast.dropLast ∧
      sideStrands (RestKind.cornerRight n) true = [] := by
  have hf : ∃ t, fanList n true = t ++ [(.inr (.inl (Fin.last n, true)) : Index n)] :=
    ⟨_, by rw [fanList, List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton,
      dif_neg (by simp)]⟩
  obtain ⟨t, hf⟩ := hf
  refine ⟨?_, rfl⟩
  conv_rhs => rw [DefectTQFT.BookPage.pictureStrands, hf]
  show ((((.inr (.inr false) : Index n) :: fanList n false).map Sum.inl ++ []) ++
    (((List.finRange n).map Sum.inr ++ []) ++ ((fanList n true).dropLast.map Sum.inl ++ []))).map
      (Sum.map (number n) id) = _
  have two : ∀ (X : List (PageStrand n)) a b, (X ++ [a, b]).dropLast.dropLast = X := by simp
  have e : ∀ (z : PageStrand n) A B D a b, z :: (A ++ (B ++ (D ++ [a, b]))) =
      (z :: (A ++ (B ++ D))) ++ [a, b] := by simp
  simp only [hf, List.dropLast_concat, List.map_cons, List.map_append, List.map_map,
    List.append_nil, List.map_nil, List.cons_append, List.append_assoc, List.nil_append]
  rw [e, two]
  rfl

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (RestKind restFlip bandSlabWord sideStrands)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (staticFlips PageStrand Index)
open TangleB.RibbonCat (signedObj)
open RibbonGraphB RibbonGraphB.Diagram

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {A B : Boundary C} {D : Diagram A B} {W : Finset (ℝ × ℝ)}
  {L : Set ℝ} {n : ℕ}

/-- **The band of a side of a flip at rest**: as many strands as its row of blocks, and its
word. -/
def HasRestBand (hθ : TensorCat.IsRibbon θ) (D : Diagram A B) (W : Finset (ℝ × ℝ)) (L : Set ℝ)
    (s : RestKind n) (back a : Bool) (P Q : D.Row) : Prop :=
  P.word.length = (flatMap' (DefectTQFT.SurgeryHQFT.BendTransfer.blockPoints
      (Cell.spectatorRun s)) (Cell.restBandBlocks s back a false)).length ∧
    HasBraidValue hθ D W L (bandSlabWord s back a) P Q

/-- **A band of a transfer at rest has its word.** -/
theorem HasBlockValue.hasRestBand {s : RestKind n} {back a : Bool} {P Q : D.Row}
    {β : Bool ⊕ Cell.RestSpectator s → Branch D}
    (h : HasBlockValue hθ D W L
      (branchFactors β (DefectTQFT.SurgeryHQFT.BendTransfer.blockPoints (Cell.spectatorRun s))) P Q
      (braidTo (fun y => listObj signedObj (branchFactors β
        (DefectTQFT.SurgeryHQFT.BendTransfer.blockPoints (Cell.spectatorRun s)) y))
        (Cell.restBandWord s back a) (Cell.braidList_restBandWord s back a))) :
    HasRestBand hθ D W L s back a P Q := by
  refine ⟨?_, ?_⟩
  swap
  · rw [bandSlabWord, ← expandWord_congr (branchFactors β _) _ (fun y => List.length_map _)]
    exact h.hasBraidValue
  rw [h.fst]
  simp [flatMap', List.length_flatMap]

/-- **A band of the middle flip** has no word. -/
theorem HasBlockValue.hasRestBand_middle {back a : Bool} {P Q : D.Row}
    {β : Bool ⊕ Cell.RestSpectator RestKind.middle → Branch D}
    (h : HasBlockValue hθ D W L (branchFactors β
        (DefectTQFT.SurgeryHQFT.BendTransfer.blockPoints (Cell.spectatorRun RestKind.middle))) P Q
      (braidTo (fun y => listObj signedObj (branchFactors β
        (DefectTQFT.SurgeryHQFT.BendTransfer.blockPoints (Cell.spectatorRun RestKind.middle)) y))
        [] (rfl : braidList [] Cell.middleBlocks = Cell.middleBlocks))) :
    HasRestBand hθ D W L RestKind.middle back a P Q := by
  refine ⟨?_, Cell.bandSlabWord_middle back a ▸ h.hasBraidValue⟩
  have e : ∀ back a, (flatMap' (DefectTQFT.SurgeryHQFT.BendTransfer.blockPoints
      (Cell.spectatorRun RestKind.middle)) Cell.middleBlocks).length =
      (flatMap' (DefectTQFT.SurgeryHQFT.BendTransfer.blockPoints
        (Cell.spectatorRun RestKind.middle))
          (Cell.restBandBlocks RestKind.middle back a false)).length := by
    decide +kernel
  rw [h.fst, ← e back a]
  simp [flatMap', List.length_flatMap]

end RibbonGraphB.Diagram

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell.IsWindowCut

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {A B : Boundary C} {D : Diagram A B} {W : Finset (ℝ × ℝ)}
  {L : Set ℝ} {G : StagedGerm D} {n : ℕ} {s : RestKind n} {P Q : D.Row}

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The row of a corner on the inner side of its crossing. -/
theorem isRow_corner (hs : s = .cornerLeft n ∨ s = .cornerRight n) {back : Bool}
    (hS : IsWindowCut G (restPlan s back) W L) :
    G.toGerm.IsRow (G.rowHeight back 1)
      (([(0, 0), (3, 2)] : List (Fin 4 × Fin 3)).map (branchIndex G)) := by
  have h : ∀ b, (restPlan s b).IsRowList b 1 [(0, 0), (3, 2)] := by
    rcases hs with rfl | rfl
    · change ∀ b, (restPlan (.cornerLeft 0) b).IsRowList b 1 [(0, 0), (3, 2)]
      decide +kernel
    · change ∀ b, (restPlan (.cornerRight 0) b).IsRowList b 1 [(0, 0), (3, 2)]
      decide +kernel
  exact hS.planned.isRow (h back)

/-- **The crossing of a corner** as the word of the outer slab of its germ, above on the way back
and below on the way out. -/
theorem hasBraidValue_corner (hs : s = .cornerLeft n ∨ s = .cornerRight n) {back : Bool}
    (hS : IsWindowCut G (restPlan s back) W L) {i : ℕ} (hi : G.toGerm.leftWord.length = i)
    (hP : P.height = G.rowHeight back (bif back then 1 else 0))
    (hQ : Q.height = G.rowHeight back (bif back then 0 else 1)) :
    HasBraidValue hθ D W L [(i, !back)] P Q := by
  subst hi
  have hX := crossesOnly_corner hs back
  cases back
  · simp only [cond_false, Bool.false_eq_true, if_false] at hP hQ hX
    have hP' := hS.planned.isRow hX.2
    have hQ' := (hS.isRow_corner hs)
    obtain rfl : P = hP'.isRowOf.row := Row.eq_of_height hP
    obtain rfl : Q = hQ'.isRowOf.row := Row.eq_of_height hQ
    have hc := hS.planned.crossOnce hX.1 (slab_below (by omega) (by omega)) hS.plaque
    have h := Germ.hasSlabValue_crossing (hθ := hθ) (W := W) (L := L) (l := []) (r := []) hP' hQ'
      (rowHeight_lt G (Nat.zero_lt_one) (by omega)).1 hc.plaques hc.ends hc.ordered_left
      hc.ordered_right _ hc.front
    exact HasBraidValue.of_crossing (List.append_nil _) h
  · simp only [cond_true, if_true] at hP hQ hX
    have hP' := (hS.isRow_corner hs)
    have hQ' := hS.planned.isRow hX.2
    obtain rfl : P = hP'.isRowOf.row := Row.eq_of_height hP
    obtain rfl : Q = hQ'.isRowOf.row := Row.eq_of_height hQ
    have hc := hS.planned.crossOnce hX.1 (slab_above (by omega) (by omega)) hS.plaque
    have h := Germ.hasSlabValue_crossing (hθ := hθ) (W := W) (L := L) (l := []) (r := []) hP' hQ'
      (rowHeight_lt G (Nat.zero_lt_one) (by omega)).2 hc.plaques hc.ends hc.ordered_left
      hc.ordered_right _ hc.front
    exact HasBraidValue.of_crossing (List.append_nil _) h

end DefectTQFT.SurgeryHQFT.OpenBook.Cell.IsWindowCut

namespace DefectTQFT.BookPage

open DefectTQFT.BookCells DefectTQFT.NeutralBraiding DefectTQFT.BookRest
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

attribute [local instance] GModular.neutralBraided TensorCat.Grading.componentRigid

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type}
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : BraidedGCrossed k G C}

local instance : PivotalCategoryB (S.grading.component 1).FullSubcategory :=
  (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h

variable {A B : Boundary (S.grading.component 1).FullSubcategory} {D : Diagram A B}

/-- **The rows, bands and stretches of the windows at rest**: the window `k` is between `R (k + 1)`
below and `R k` above, its germ between `P k 0` and `P k 1`, and `P k 2` is its upper end. -/
structure IsRestChain (hθ : TensorCat.IsRibbon
      (pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality))
    (W : Finset (ℝ × ℝ)) (L : Set ℝ) (n : ℕ) (germ : ℕ → StagedGerm D) (P : ℕ → Fin 3 → D.Row)
    (R : ℕ → D.Row) : Prop where
  subset : L ⊆ Set.Ioo 0 1
  germ_bottom : ∀ m < (staticFlips n).length, (P m 0).height = (germ m).rowHeight false 0
  germ_top : ∀ m < (staticFlips n).length, (P m 1).height = (germ m).rowHeight true 0
  lower : ∀ m (s : RestKind n) back, (staticFlips n)[m]? = some (restFlip s back) →
    HasRestBand hθ D W L s back true (R (m + 1)) (P m 0)
  upper : ∀ m (s : RestKind n) back, (staticFlips n)[m]? = some (restFlip s back) →
    HasRestBand hθ D W L s back false (P m 1) (P m 2)
  gap : ∀ m < (staticFlips n).length, HasBraidValue hθ D W L [] (P m 2) (R m)
  mem : ∀ m < (staticFlips n).length, ∀ i, (P m i).height ∈ L
  mem_between : ∀ m, 0 < m → m < (staticFlips n).length → (R m).height ∈ L
  top_mem : (R 0).height ∈ insert 1 L
  bottom_mem : (R (staticFlips n).length).height ∈ insert 0 L
  lt_lower : ∀ m < (staticFlips n).length, (R (m + 1)).height < (P m 0).height
  lt_upper : ∀ m < (staticFlips n).length, (P m 1).height < (P m 2).height
  lt_gap : ∀ m < (staticFlips n).length, (P m 2).height < (R m).height

variable (c : ∀ g, (S.grading.component g).FullSubcategory) {d : ι → G} {obj : ι → C}
  {hobj : ∀ a, S.grading.component 1 (obj a)} {n : ℕ} {lab : Fin n → ι}
  {E : Index n → Fin 3 → Fin 3 → G}

/-- **The germs of the windows at rest** over a row: they follow the plans, show the coupons of
the tetrahedra of their flips and have beside them the strands of their stage, with the objects
`Φ`; without preparation these are the objects of the row. -/
structure IsRestGerms (h : IsEdgeDegree d lab E) (obj : ι → C)
    (hobj : ∀ a, S.grading.component 1 (obj a)) (W : Finset (ℝ × ℝ)) (L : Set ℝ)
    (germ : ℕ → StagedGerm D)
    (Φ : ℕ → Bool → PageStrand n → (S.grading.component 1).FullSubcategory) : Prop where
  cut : ∀ m (s : RestKind n) back, (staticFlips n)[m]? = some (restFlip s back) →
    Cell.IsWindowCut (germ m) (Cell.restPlan s back) W L
  coupon : ∀ m (s : RestKind n) back, (staticFlips n)[m]? = some (restFlip s back) →
    ∀ (f : (restTetra d lab E s).g02 = (restTetra d lab E s).g01 * (restTetra d lab E s).g12)
      (f' : (restTetra d lab E s).g03 = (restTetra d lab E s).g02 * (restTetra d lab E s).g23 ∧
        (restTetra d lab E s).g13 = (restTetra d lab E s).g12 * (restTetra d lab E s).g23),
    IsTetraCoupon c (restTetra d lab E s) f f' (restFlip s back).positive (germ m)
  left : ∀ m (s : RestKind n) back, (staticFlips n)[m]? = some (restFlip s back) →
    (germ m).toGerm.leftWord.map signedObj = (sideStrands s false).map (Φ m back)
  right : ∀ m (s : RestKind n) back, (staticFlips n)[m]? = some (restFlip s back) →
    (germ m).toGerm.rightWord.map signedObj = (sideStrands s true).map (Φ m back)
  row : ∀ m (s : RestKind n) back, (staticFlips n)[m]? = some (restFlip s back) → s.prep = [] →
    ∀ y, Φ m back y = rowObject S c hobj h y

variable {c} {h : IsEdgeDegree d lab E} {W : Finset (ℝ × ℝ)} {L : Set ℝ}
  {germ : ℕ → StagedGerm D}
  {Φ : ℕ → Bool → PageStrand n → (S.grading.component 1).FullSubcategory}

/-- The germ of a window shows its flip among given labels. -/
theorem IsRestGerms.window (hG : IsRestGerms c h obj hobj W L germ Φ) {m : ℕ} {s : RestKind n}
    {back : Bool} (hm : (staticFlips n)[m]? = some (restFlip s back))
    {pre post : List (PageLabel S)}
    (el : (sideStrands s false).map (Φ m back) = pre.map (labelObj S))
    (er : (sideStrands s true).map (Φ m back) = post.map (labelObj S))
    (f : (restTetra d lab E s).g02 = (restTetra d lab E s).g01 * (restTetra d lab E s).g12)
    (f' : (restTetra d lab E s).g03 = (restTetra d lab E s).g02 * (restTetra d lab E s).g23 ∧
      (restTetra d lab E s).g13 = (restTetra d lab E s).g12 * (restTetra d lab E s).g23) :
    IsRestWindow c (restTetra d lab E s) f f' (restFlip s back).positive (Cell.restPlan s back)
      W L pre post (germ m) :=
  ⟨hG.cut m s back hm, hG.coupon m s back hm f f', (hG.left m s back hm).trans el,
    (hG.right m s back hm).trans er⟩

variable {hθ : TensorCat.IsRibbon
    (pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality)}
  {P : ℕ → Fin 3 → D.Row} {R : ℕ → D.Row}

namespace IsRestChain

variable (hC : IsRestChain hθ W L n germ P R)
include hC

theorem lt_germ {m : ℕ} (hm : m < (staticFlips n).length) :
    (P m 0).height < (P m 1).height := by
  rw [hC.germ_bottom m hm, hC.germ_top m hm]
  exact Cell.rowHeight_false_lt_true _ 0 0

/-- A window is below its upper row. -/
theorem lt_window {m : ℕ} (hm : m < (staticFlips n).length) :
    (P m 0).height < (R m).height :=
  ((hC.lt_germ hm).trans (hC.lt_upper m hm)).trans (hC.lt_gap m hm)

/-- Later windows are lower. -/
theorem lt_between {i j : ℕ} (hij : i < j) :
    j ≤ (staticFlips n).length → (R j).height < (R i).height := by
  induction j, hij using Nat.le_induction with
  | base => exact fun h => (hC.lt_lower i h).trans (hC.lt_window h)
  | succ j _ ih =>
    exact fun h => ((hC.lt_lower j h).trans (hC.lt_window h)).trans (ih (by omega))

theorem mem_bottom {m : ℕ} (hm : m ≤ (staticFlips n).length) (h₀ : 0 < m) :
    (R m).height ∈ insert 0 L := by
  rcases hm.lt_or_eq with h | rfl
  exacts [Or.inr (hC.mem_between m h₀ h), hC.bottom_mem]

theorem mem_top {m : ℕ} (hm : m < (staticFlips n).length) : (R m).height ∈ insert 1 L := by
  rcases m.eq_zero_or_pos with rfl | h
  exacts [hC.top_mem, Or.inr (hC.mem_between m h hm)]

theorem le_between {i j : ℕ} (hij : i ≤ j) (hj : j ≤ (staticFlips n).length) :
    (R j).height ≤ (R i).height := by
  rcases hij.lt_or_eq with h | rfl
  exacts [(hC.lt_between h hj).le, le_rfl]

/-- **The outer bands of an excursion** keep its value. -/
theorem wrap {M : Type*} {o : M → (S.grading.component 1).FullSubcategory} {i j : ℕ}
    {s : RestKind n} (hij : i ≤ j) (hi : (staticFlips n)[i]? = some (restFlip s false))
    (hj : (staticFlips n)[j]? = some (restFlip s true)) (hs : s.prep = []) {l m : List M}
    {f : listObj o l ⟶ listObj o m} (hf : HasSignedValue hθ D W L o (P j 0) (P i 1) f) :
    HasSignedValue hθ D W L o (R (j + 1)) (R i) f := by
  obtain ⟨ki, -⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨kj, -⟩ := List.getElem?_eq_some_iff.1 hj
  have hlt : (P j 0).height < (P i 1).height := by
    rcases hij.lt_or_eq with h | rfl
    · exact (hC.lt_window kj).trans
        (lt_of_le_of_lt (hC.le_between h kj.le) ((hC.lt_lower i ki).trans (hC.lt_germ ki)))
    · exact hC.lt_germ ki
  have u₁ := (hC.upper i s false hi).2
  have l₁ := (hC.lower j s true hj).2
  rw [Cell.bandSlabWord_outer s hs] at u₁ l₁
  have v₁ := u₁.trans_nil hf (hC.mem i ki 1) (Or.inr (hC.mem j kj 0)) (Or.inr (hC.mem i ki 2))
    hC.subset hlt (hC.lt_upper i ki)
  have v₂ := (hC.gap i ki).trans_nil v₁ (hC.mem i ki 2) (Or.inr (hC.mem j kj 0)) (hC.mem_top ki)
    hC.subset (hlt.trans (hC.lt_upper i ki)) (hC.lt_gap i ki)
  exact l₁.nil_trans v₂ (hC.mem j kj 0) (hC.mem_bottom kj (by omega)) (hC.mem_top ki) hC.subset
    (hC.lt_lower j kj) (hlt.trans ((hC.lt_upper i ki).trans (hC.lt_gap i ki)))

/-- **The bands between a flip and its inverse undo each other.** -/
theorem inner {i : ℕ} {s : RestKind n} (hi : (staticFlips n)[i]? = some (restFlip s false))
    (hj : (staticFlips n)[i + 1]? = some (restFlip s true)) :
    HasBraidValue hθ D W L [] (P (i + 1) 1) (P i 0) := by
  obtain ⟨ki, -⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨kj, -⟩ := List.getElem?_eq_some_iff.1 hj
  have hl := hC.lower i s false hi
  have hu := hC.upper (i + 1) s true hj
  have hm := hC.mem_between (i + 1) i.succ_pos kj
  have h := ((hu.2.trans (hC.gap (i + 1) kj) (hC.mem _ kj 2) (Or.inr (hC.mem _ kj 1))
      (Or.inr hm) hC.subset (hC.lt_upper _ kj) (hC.lt_gap _ kj)).trans hl.2 hm
      (Or.inr (hC.mem _ kj 1)) (Or.inr (hC.mem _ ki 0)) hC.subset
      ((hC.lt_upper _ kj).trans (hC.lt_gap _ kj)) (hC.lt_lower i ki))
  rw [List.append_nil] at h
  obtain ⟨-, -, hnext, hfirst⟩ := Cell.restBand_spec s true false
  obtain ⟨hd, e, hnd⟩ := Cell.isLayered_bendWord_back _ _ _ hnext hfirst
  refine HasBraidValue.undo (DefectTQFT.SurgeryHQFT.BendTransfer.blockPoints
    (Cell.spectatorRun s)) hnd _ hd e hu.1 ?_
  have e' : Cell.restBandBlocks s false true false =
      braidList (Cell.restBandWord s true false) (Cell.restBandBlocks s true false false) :=
    (Cell.braidList_restBandWord s true false).symm
  simp only [bandSlabWord, e'] at h
  exact h

/-- The rows about the two germs of an excursion. -/
theorem isExcursion {i : ℕ} (hi : i + 1 < (staticFlips n).length) :
    IsExcursion (germ (i + 1)) (germ i) L
      fun j => [P (i + 1) 0, P (i + 1) 1, P i 0, P i 1].getD j (P i 1) := by
  have hi₀ : i < (staticFlips n).length := by omega
  refine ⟨hC.germ_bottom _ hi, hC.germ_top _ hi, hC.germ_bottom _ hi₀, hC.germ_top _ hi₀,
    hC.subset, Or.inr (hC.mem _ hi 0), Or.inr (hC.mem _ hi₀ 1), fun j hj hj' => ?_, fun j hj => ?_⟩
  · interval_cases j
    exacts [hC.mem _ hi 1, hC.mem _ hi₀ 0]
  · interval_cases j
    exacts [hC.lt_germ hi,
      ((hC.lt_upper _ hi).trans (hC.lt_gap _ hi)).trans (hC.lt_lower i hi₀), hC.lt_germ hi₀]

end IsRestChain

/-! ### The excursions -/

/-- The germs at the left corner of a row have the other strands of the row beside them. -/
theorem IsRestGerms.labels_cornerLeft (hG : IsRestGerms c h obj hobj W L germ Φ) {m : ℕ}
    {back : Bool} (hm : (staticFlips n)[m]? = some (restFlip (RestKind.cornerLeft n) back)) :
    (sideStrands (RestKind.cornerLeft n) false).map (Φ m back) =
        ([] : List (PageLabel S)).map (labelObj S) ∧
      (sideStrands (RestKind.cornerLeft n) true).map (Φ m back) =
        (((pictureStrands n).drop 2).map (rowLabel S c hobj h)).map (labelObj S) := by
  rw [Cell.sideStrands_cornerLeft.1, Cell.sideStrands_cornerLeft.2, List.map_map]
  exact ⟨rfl, List.map_congr_left fun y _ => hG.row m _ back hm rfl y⟩

/-- The germs at the right corner of a row have the other strands of the row beside them. -/
theorem IsRestGerms.labels_cornerRight (hG : IsRestGerms c h obj hobj W L germ Φ) {m : ℕ}
    {back : Bool} (hm : (staticFlips n)[m]? = some (restFlip (RestKind.cornerRight n) back)) :
    (sideStrands (RestKind.cornerRight n) false).map (Φ m back) =
        ((pictureStrands n).dropLast.dropLast.map (rowLabel S c hobj h)).map (labelObj S) ∧
      (sideStrands (RestKind.cornerRight n) true).map (Φ m back) =
        ([] : List (PageLabel S)).map (labelObj S) := by
  rw [Cell.sideStrands_cornerRight.1, Cell.sideStrands_cornerRight.2, List.map_map]
  exact ⟨List.map_congr_left fun y _ => hG.row m _ back hm rfl y, rfl⟩

/-- **The two corners**, the left one on top, are between the rows `R 4` and `R 0`. -/
theorem hasSignedValue_corners (hC : IsRestChain hθ W L n germ P R)
    (hG : IsRestGerms c h obj hobj W L germ Φ)
    (hr : IsRow d (rimOf E) (rowOf lab E))
    (h₀ : (staticFlips n)[0]? = some (restFlip (RestKind.cornerLeft n) false))
    (h₁ : (staticFlips n)[1]? = some (restFlip (RestKind.cornerLeft n) true))
    (h₂ : (staticFlips n)[2]? = some (restFlip (RestKind.cornerRight n) false))
    (h₃ : (staticFlips n)[3]? = some (restFlip (RestKind.cornerRight n) true)) :
    HasSignedValue hθ D W L (labelObj S) (R 4) (R 2)
        (rightCornerPicture S c d obj hobj (rimOf E) (rowOf lab E) hr) ∧
      HasSignedValue hθ D W L (labelObj S) (R 2) (R 0)
        (leftCornerPicture S c d obj hobj (rimOf E) (rowOf lab E) hr) := by
  obtain ⟨l₀, r₀⟩ := hG.labels_cornerLeft h₀
  obtain ⟨l₁, r₁⟩ := hG.labels_cornerLeft h₁
  obtain ⟨l₂, r₂⟩ := hG.labels_cornerRight h₂
  obtain ⟨l₃, r₃⟩ := hG.labels_cornerRight h₃
  have fl := h.restTetra_faces (RestKind.cornerLeft n)
  have fr := h.restTetra_faces (RestKind.cornerRight n)
  obtain ⟨k₁, -⟩ := List.getElem?_eq_some_iff.1 h₁
  obtain ⟨k₃, -⟩ := List.getElem?_eq_some_iff.1 h₃
  exact ⟨hC.wrap (by omega) h₂ h₃ rfl (hasSignedValue_rightCornerPicture_windows c obj hobj
      (rowOf lab E) hr fr (h.blockList_pageLabels_right hr) (hG.window h₃ l₃ r₃ fr.1 fr.2)
      (hG.window h₂ l₂ r₂ fr.1 fr.2) (hC.isExcursion k₃) (hC.inner h₂ h₃)),
    hC.wrap (by omega) h₀ h₁ rfl (hasSignedValue_leftCornerPicture_windows c obj hobj
      (rowOf lab E) hr fl (h.blockList_pageLabels_left hr) (hG.window h₁ l₁ r₁ fl.1 fl.2)
      (hG.window h₀ l₀ r₀ fl.1 fl.2) (hC.isExcursion k₁) (hC.inner h₀ h₁))⟩

/-- A picture of two corners. -/
theorem hasSignedValue_staticPicture_of_two_le {r : Rim G} : ∀ (Z : Row G ι) (hr : IsRow d r Z)
    {P Q T : D.Row}, 2 ≤ Z.blocks.length →
    HasSignedValue hθ D W L (labelObj S) P Q (rightCornerPicture S c d obj hobj r Z hr) →
    HasSignedValue hθ D W L (labelObj S) Q T (leftCornerPicture S c d obj hobj r Z hr) →
    L ⊆ Set.Ioo 0 1 → P.height ∈ insert 0 L → Q.height ∈ L → T.height ∈ insert 1 L →
    P.height < Q.height → Q.height < T.height →
    HasSignedValue hθ D W L (labelObj S) P T (staticPicture S c d obj hobj r Z hr)
  | ⟨_ :: _ :: _, _⟩, hr, _, _, _, _ => hasSignedValue_staticPicture_cons c obj hobj hr
  | ⟨[], _⟩, _, _, _, _, h2 => absurd h2 (by simp)
  | ⟨[_], _⟩, _, _, _, _, h2 => absurd h2 (by simp)

/-- **The windows at rest with more slots** show the static picture of their row. -/
theorem hasSignedValue_rest_cons {n : ℕ} {lab : Fin (n + 2) → ι}
    {E : Index (n + 2) → Fin 3 → Fin 3 → G} {h : IsEdgeDegree d lab E}
    {Φ : ℕ → Bool → PageStrand (n + 2) → (S.grading.component 1).FullSubcategory}
    (hC : IsRestChain hθ W L (n + 2) germ P R) (hG : IsRestGerms c h obj hobj W L germ Φ)
    (hr : IsRow d (rimOf E) (rowOf lab E)) :
    HasSignedValue hθ D W L (labelObj S) (R (staticFlips (n + 2)).length) (R 0)
      (staticPicture S c d obj hobj (rimOf E) (rowOf lab E) hr) := by
  obtain ⟨hright, hleft⟩ := hasSignedValue_corners hC hG hr rfl rfl rfl rfl
  have h4 : (staticFlips (n + 2)).length = 4 := rfl
  rw [h4]
  exact hasSignedValue_staticPicture_of_two_le (rowOf lab E) hr (by simp [rowOf]) hright hleft
    hC.subset (hC.mem_bottom (by omega) (by omega)) (hC.mem_between 2 (by omega) (by omega))
    hC.top_mem (hC.lt_between (by omega) (by omega)) (hC.lt_between (by omega) (by omega))

/-- **The windows at rest without slots** show the static picture of their row. -/
theorem hasSignedValue_rest_nil {lab : Fin 0 → ι} {E : Index 0 → Fin 3 → Fin 3 → G}
    {h : IsEdgeDegree d lab E}
    {Φ : ℕ → Bool → PageStrand 0 → (S.grading.component 1).FullSubcategory}
    (hC : IsRestChain hθ W L 0 germ P R) (hG : IsRestGerms c h obj hobj W L germ Φ)
    (hr : IsRow d (rimOf E) (⟨[], (rowOf lab E).last⟩ : Row G ι)) :
    HasSignedValue hθ D W L (labelObj S) (R (staticFlips 0).length) (R 0)
      (staticPicture S c d obj hobj (rimOf E) ⟨[], (rowOf lab E).last⟩ hr) := by
  obtain ⟨hright, hleft⟩ := hasSignedValue_corners hC hG hr rfl rfl rfl rfl
  have h₄ : (staticFlips 0)[4]? = some (restFlip RestKind.middle false) := rfl
  have h₅ : (staticFlips 0)[5]? = some (restFlip RestKind.middle true) := rfl
  have f := h.restTetra_faces RestKind.middle
  have hlab : ∀ {m back}, (staticFlips 0)[m]? = some (restFlip RestKind.middle back) →
      (sideStrands RestKind.middle false).map (Φ m back) =
          ([((0 : Fin 3), riseColour S c hr.1)] : List (PageLabel S)).map (labelObj S) ∧
        (sideStrands RestKind.middle true).map (Φ m back) =
          ([((2 : Fin 3), fallColour S c hr.2.2.2)] : List (PageLabel S)).map (labelObj S) := by
    intro m back hm
    rw [Cell.sideStrands_middle.1, Cell.sideStrands_middle.2]
    simp only [List.map_cons, List.map_nil, hG.row m _ back hm rfl, List.cons.injEq, and_true]
    simp only [rowObject, Equiv.symm_apply_apply]
    exact ⟨(riseColour_eq_signedObj hr.1 (h.trans (.inr (.inr false)))
        (b := Stages.rowClockwise (.inr (.inr false) : Index 0)) rfl rfl rfl rfl).symm,
      (fallColour_eq_signedObj hr.2.2.2 (h.trans (.inr (.inr true)))
        (b := Stages.rowClockwise (.inr (.inr true) : Index 0)) rfl rfl rfl rfl).symm⟩
  obtain ⟨l₄, r₄⟩ := hlab h₄
  obtain ⟨l₅, r₅⟩ := hlab h₅
  have h6 : (staticFlips 0).length = 6 := rfl
  have hmiddle := hC.wrap (by omega) h₄ h₅ rfl (hasSignedValue_middlePicture_windows c obj hobj hr
    f (hG.window h₅ l₅ r₅ f.1 f.2) (hG.window h₄ l₄ r₄ f.1 f.2) (hC.isExcursion (by omega))
    (hC.inner h₄ h₅))
  rw [h6]
  exact hasSignedValue_staticPicture_nil c obj hobj hr hmiddle hright hleft hC.subset
    (hC.mem_bottom (by omega) (by omega)) (hC.mem_between 4 (by omega) (by omega))
    (hC.mem_between 2 (by omega) (by omega)) hC.top_mem (hC.lt_between (by omega) (by omega))
    (hC.lt_between (by omega) (by omega)) (hC.lt_between (by omega) (by omega))

/-! ### One slot -/

namespace IsRestChain

variable {germ : ℕ → StagedGerm D} {P : ℕ → Fin 3 → D.Row} {R : ℕ → D.Row}

/-- **The rows of an excursion through a corner** with the words of a picture between the corner
and the inner flip. -/
theorem exists_throughCorner (hC : IsRestChain hθ W L 1 germ P R) {m : ℕ} {right : Bool}
    {c₀ s : RestKind 1} (hc₀ : c₀ = bif right then .cornerRight 1 else .cornerLeft 1)
    (h₀ : (staticFlips 1)[m]? = some (restFlip c₀ false))
    (h₁ : (staticFlips 1)[m + 1]? = some (restFlip s false))
    (h₂ : (staticFlips 1)[m + 2]? = some (restFlip s true))
    (h₃ : (staticFlips 1)[m + 3]? = some (restFlip c₀ true))
    (hS₀ : Cell.IsWindowCut (germ m) (Cell.restPlan c₀ false) W L)
    (hS₃ : Cell.IsWindowCut (germ (m + 3)) (Cell.restPlan c₀ true) W L)
    (hi₀ : (germ m).toGerm.leftWord.length = bif right then 7 else 0)
    (hi₃ : (germ (m + 3)).toGerm.leftWord.length = bif right then 7 else 0)
    {v v' : List (ℕ × Bool)} {l l' : List (Fin 11)}
    (hv : Cell.IsStretchWord right false s v l) (hv' : Cell.IsStretchWord right true s v' l') :
    ∃ X : ℕ → D.Row, X 0 = P (m + 3) 0 ∧ X 7 = P m 1 ∧
      IsThroughCorner (germ (m + 3)) (germ (m + 2)) (germ (m + 1)) (germ m) L X ∧
      HasBraidValue hθ D W L v (X 1) (X 2) ∧ HasBraidValue hθ D W L [] (X 3) (X 4) ∧
      HasBraidValue hθ D W L v' (X 5) (X 6) := by
  obtain ⟨k₀, -⟩ := List.getElem?_eq_some_iff.1 h₀
  obtain ⟨k₁, -⟩ := List.getElem?_eq_some_iff.1 h₁
  obtain ⟨k₂, -⟩ := List.getElem?_eq_some_iff.1 h₂
  obtain ⟨k₃, -⟩ := List.getElem?_eq_some_iff.1 h₃
  have hcs : c₀ = .cornerLeft 1 ∨ c₀ = .cornerRight 1 := by cases right <;> simp [hc₀]
  let Q₃ : D.Row := (hS₃.isRow_corner hcs).isRowOf.row
  let Q₀ : D.Row := (hS₀.isRow_corner hcs).isRowOf.row
  have eQ₃ : Q₃.height = (germ (m + 3)).rowHeight true 1 := rfl
  have eQ₀ : Q₀.height = (germ m).rowHeight false 1 := rfl
  have m₃ : Q₃.height ∈ L := eQ₃ ▸ hS₃.level_mem true 1 (by omega)
  have m₀ : Q₀.height ∈ L := eQ₀ ▸ hS₀.level_mem false 1 (by omega)
  have b₃ : (P (m + 3) 0).height < Q₃.height := by
    rw [hC.germ_bottom _ k₃, eQ₃]
    exact Cell.rowHeight_false_lt_true _ 0 1
  have t₃ : Q₃.height < (P (m + 3) 1).height := by
    rw [hC.germ_top _ k₃, eQ₃]
    exact (Cell.rowHeight_lt _ Nat.zero_lt_one (by omega)).2
  have b₀ : (P m 0).height < Q₀.height := by
    rw [hC.germ_bottom _ k₀, eQ₀]
    exact (Cell.rowHeight_lt _ Nat.zero_lt_one (by omega)).1
  have t₀ : Q₀.height < (P m 1).height := by
    rw [hC.germ_top _ k₀, eQ₀]
    exact Cell.rowHeight_false_lt_true _ 1 0
  have u₃ := (hC.lt_upper _ k₃).trans (hC.lt_gap _ k₃)
  have u₁ := (hC.lt_upper _ k₁).trans (hC.lt_gap _ k₁)
  have n₃ := hC.mem_between (m + 3) (by omega) (by omega)
  have n₁ := hC.mem_between (m + 1) (by omega) (by omega)
  have c₃ : HasBraidValue hθ D W L [(bif right then 7 else 0, false)] Q₃ (P (m + 3) 1) :=
    hS₃.hasBraidValue_corner hcs hi₃ eQ₃ (hC.germ_top _ k₃)
  have c₀' : HasBraidValue hθ D W L [(bif right then 7 else 0, true)] (P m 0) Q₀ :=
    hS₀.hasBraidValue_corner hcs hi₀ (hC.germ_bottom _ k₀) eQ₀
  have a₃ := hC.upper (m + 3) c₀ true h₃
  have a₂ := hC.lower (m + 2) s true h₂
  have a₁ := hC.upper (m + 1) s false h₁
  have a₀ := hC.lower m c₀ false h₀
  have down := ((c₃.trans a₃.2 (hC.mem _ k₃ 1) (Or.inr m₃) (Or.inr (hC.mem _ k₃ 2)) hC.subset t₃
      (hC.lt_upper _ k₃)).trans (hC.gap _ k₃) (hC.mem _ k₃ 2) (Or.inr m₃) (Or.inr n₃) hC.subset
      (t₃.trans (hC.lt_upper _ k₃)) (hC.lt_gap _ k₃)).trans a₂.2 n₃ (Or.inr m₃)
      (Or.inr (hC.mem _ k₂ 0)) hC.subset (t₃.trans u₃) (hC.lt_lower _ k₂)
  have up := ((a₁.2.trans (hC.gap _ k₁) (hC.mem _ k₁ 2) (Or.inr (hC.mem _ k₁ 1)) (Or.inr n₁)
      hC.subset (hC.lt_upper _ k₁) (hC.lt_gap _ k₁)).trans a₀.2 n₁ (Or.inr (hC.mem _ k₁ 1))
      (Or.inr (hC.mem _ k₀ 0)) hC.subset u₁ (hC.lt_lower _ k₀)).trans c₀' (hC.mem _ k₀ 0)
      (Or.inr (hC.mem _ k₁ 1)) (Or.inr m₀) hC.subset (u₁.trans (hC.lt_lower _ k₀)) b₀
  obtain ⟨hnd, hlen, hu, hw, e⟩ := hv
  obtain ⟨hnd', hlen', hu', hw', e'⟩ := hv'
  have e₃ : Q₃.word.length = l.length := by
    rw [hlen, ← c₃.length_word, a₃.1, Cell.length_bandBlocks]
  have e₁ : (P (m + 1) 1).word.length = l'.length := by
    rw [hlen', a₁.1, Cell.length_bandBlocks]
  subst hc₀
  refine ⟨fun j => [P (m + 3) 0, Q₃, P (m + 2) 0, P (m + 2) 1, P (m + 1) 0, P (m + 1) 1, Q₀,
      P m 1].getD j (P m 1), rfl, rfl, ⟨⟨hC.germ_bottom _ k₃, eQ₃⟩,
      ⟨hC.germ_bottom _ k₂, hC.germ_top _ k₂, hC.germ_bottom _ k₁, hC.germ_top _ k₁, hC.subset,
        Or.inr (hC.mem _ k₂ 0), Or.inr (hC.mem _ k₁ 1), fun j hj hj' => ?_, fun j hj => ?_⟩,
      ⟨eQ₀, hC.germ_top _ k₀⟩, Or.inr (hC.mem _ k₃ 0), Or.inr (hC.mem _ k₀ 1),
      fun j hj hj' => ?_, fun j hj => ?_⟩,
    down.congr hnd e₃ _ hu hw e, hC.inner h₁ h₂, up.congr hnd' e₁ _ hu' hw' e'⟩
  · interval_cases j
    exacts [hC.mem _ k₂ 1, hC.mem _ k₁ 0]
  · interval_cases j
    exacts [hC.lt_germ k₂, ((hC.lt_upper _ k₂).trans (hC.lt_gap _ k₂)).trans (hC.lt_lower _ k₁),
      hC.lt_germ k₁]
  · interval_cases j
    exacts [m₃, hC.mem _ k₂ 0, hC.mem _ k₂ 1, hC.mem _ k₁ 0, hC.mem _ k₁ 1, m₀]
  · interval_cases j
    exacts [b₃, (t₃.trans u₃).trans (hC.lt_lower _ k₂), hC.lt_germ k₂,
      ((hC.lt_upper _ k₂).trans (hC.lt_gap _ k₂)).trans (hC.lt_lower _ k₁), hC.lt_germ k₁,
      (u₁.trans (hC.lt_lower _ k₀)).trans b₀, t₀]

end IsRestChain

/-- **The windows at rest with one slot** show the static picture of their row, when behind a
corner the strands have the objects of the excursions through it. -/
theorem hasSignedValue_rest_single {lab : Fin 1 → ι} {E : Index 1 → Fin 3 → Fin 3 → G}
    {h : IsEdgeDegree d lab E}
    {Φ : ℕ → Bool → PageStrand 1 → (S.grading.component 1).FullSubcategory}
    (hC : IsRestChain hθ W L 1 germ P R) (hG : IsRestGerms c h obj hobj W L germ Φ)
    (hr : IsRow d (rimOf E) ⟨[blockOf lab E 0], (rowOf lab E).last⟩)
    (hΦleft : ∀ m (s : RestKind 1) back, (staticFlips 1)[m]? = some (restFlip s back) →
      s.prep = [(RestKind.cornerLeft 1).flip] → ∀ i : Fin 11, i ≠ 0 → i ≠ 1 →
        Φ m back (oneSlotStrand false i) = leftColour S c obj hobj hr i)
    (hΦright : ∀ m (s : RestKind 1) back, (staticFlips 1)[m]? = some (restFlip s back) →
      s.prep = [(RestKind.cornerRight 1).flip] → ∀ i : Fin 11, i ≠ 7 → i ≠ 8 →
        Φ m back (oneSlotStrand true i) = rightColour S c obj hobj hr i) :
    HasSignedValue hθ D W L (labelObj S) (R (staticFlips 1).length) (R 0)
      (staticPicture S c d obj hobj (rimOf E) ⟨[blockOf lab E 0], (rowOf lab E).last⟩ hr) := by
  obtain ⟨hright, hleft⟩ := hasSignedValue_corners hC hG hr rfl rfl rfl rfl
  have hrow : ∀ (b : Bool) p q (i : Fin 11), i.val < 9 →
      rowObject S c hobj h (oneSlotStrand b i) = restColour S c obj hobj hr p q i :=
    fun b p q i hi => h.rowObject_oneSlot hr b p q hi
  -- the strands beside the germs, with their labels
  have rowL : ∀ {m} {s : RestKind 1} {back} (_ : (staticFlips 1)[m]? = some (restFlip s back))
      (_ : s.prep = []) {b right : Bool} {idx : List (Fin 11)},
      sideStrands s b = idx.map (oneSlotStrand right) → (∀ i ∈ idx, i.val < 9) →
      (sideStrands s b).map (Φ m back) =
          (idx.map (leftLabel c obj hobj hr)).map (labelObj S) ∧
        (sideStrands s b).map (Φ m back) =
          (idx.map (rightLabel c obj hobj hr)).map (labelObj S) := by
    intro m s back hm hp b right idx e hidx
    simp only [e, List.map_map]
    constructor <;> refine List.map_congr_left fun i hi => ?_
    · exact (hG.row m s back hm hp _).trans (hrow right _ _ i (hidx i hi))
    · exact (hG.row m s back hm hp _).trans (hrow right _ _ i (hidx i hi))
  have prepL : ∀ {m} {s : RestKind 1} {back} (_ : (staticFlips 1)[m]? = some (restFlip s back))
      (_ : s.prep = [(RestKind.cornerLeft 1).flip]) {b : Bool} {idx : List (Fin 11)},
      sideStrands s b = idx.map (oneSlotStrand false) → (∀ i ∈ idx, i ≠ 0 ∧ i ≠ 1) →
      (sideStrands s b).map (Φ m back) =
        (idx.map (leftLabel c obj hobj hr)).map (labelObj S) := by
    intro m s back hm hp b idx e hidx
    simp only [e, List.map_map]
    exact List.map_congr_left fun i hi => hΦleft m s back hm hp i (hidx i hi).1 (hidx i hi).2
  have prepR : ∀ {m} {s : RestKind 1} {back} (_ : (staticFlips 1)[m]? = some (restFlip s back))
      (_ : s.prep = [(RestKind.cornerRight 1).flip]) {b : Bool} {idx : List (Fin 11)},
      sideStrands s b = idx.map (oneSlotStrand true) → (∀ i ∈ idx, i ≠ 7 ∧ i ≠ 8) →
      (sideStrands s b).map (Φ m back) =
        (idx.map (rightLabel c obj hobj hr)).map (labelObj S) := by
    intro m s back hm hp b idx e hidx
    simp only [e, List.map_map]
    exact List.map_congr_left fun i hi => hΦright m s back hm hp i (hidx i hi).1 (hidx i hi).2
  have hlen : ∀ {m} {s : RestKind 1} {back}, (staticFlips 1)[m]? = some (restFlip s back) →
      (germ m).toGerm.leftWord.length = (sideStrands s false).length := fun hm => by
    simpa using congrArg List.length (hG.left _ _ _ hm)
  have eL := Cell.sideStrands_one (RestKind.cornerLeft 1)
  have eR := Cell.sideStrands_one (RestKind.cornerRight 1)
  have fL := h.restTetra_faces (RestKind.cornerLeft 1)
  have fR := h.restTetra_faces (RestKind.cornerRight 1)
  have winL : ∀ {m back},
      (hm : (staticFlips 1)[m]? = some (restFlip (RestKind.cornerLeft 1) back)) →
      IsRestWindow c _ fL.1 fL.2 (restFlip (RestKind.cornerLeft 1) back).positive
        (Cell.restPlan (RestKind.cornerLeft 1) back) W L
        (([] : List (Fin 11)).map (leftLabel c obj hobj hr))
        (([5, 6, 4, 2, 3, 7, 8] : List (Fin 11)).map (leftLabel c obj hobj hr)) (germ m) :=
    fun hm => hG.window hm (rowL hm rfl eL.1 (by decide)).1 (rowL hm rfl eL.2 (by decide)).1 _ _
  have winR : ∀ {m back},
      (hm : (staticFlips 1)[m]? = some (restFlip (RestKind.cornerRight 1) back)) →
      IsRestWindow c _ fR.1 fR.2 (restFlip (RestKind.cornerRight 1) back).positive
        (Cell.restPlan (RestKind.cornerRight 1) back) W L
        (([0, 1, 5, 6, 4, 2, 3] : List (Fin 11)).map (rightLabel c obj hobj hr))
        (([] : List (Fin 11)).map (rightLabel c obj hobj hr)) (germ m) :=
    fun hm => hG.window hm (rowL hm rfl eR.1 (by decide)).2 (rowL hm rfl eR.2 (by decide)).2 _ _
  have iL : ∀ {m back}, (staticFlips 1)[m]? = some (restFlip (RestKind.cornerLeft 1) back) →
      (germ m).toGerm.leftWord.length = 0 := fun hm => by rw [hlen hm, eL.1]; rfl
  have iR : ∀ {m back}, (staticFlips 1)[m]? = some (restFlip (RestKind.cornerRight 1) back) →
      (germ m).toGerm.leftWord.length = 7 := fun hm => by rw [hlen hm, eR.1]; rfl
  -- the excursions
  have hN : (staticFlips 1).length = 24 := rfl
  have h6 : HasSignedValue hθ D W L (labelObj S) (R 8) (R 6)
      (highLeftRest S c obj hobj hr) := by
    have a : (staticFlips 1)[6]? = some (restFlip RestKind.highLeft false) := rfl
    have b : (staticFlips 1)[7]? = some (restFlip RestKind.highLeft true) := rfl
    have e := Cell.sideStrands_one RestKind.highLeft
    have f := h.restTetra_faces RestKind.highLeft
    exact hC.wrap (by omega) a b rfl (hasSignedValue_highLeftRest_windows c obj hobj hr f
      (hG.window b (rowL b rfl e.1 (by decide)).1 (rowL b rfl e.2 (by decide)).1 f.1 f.2)
      (hG.window a (rowL a rfl e.1 (by decide)).1 (rowL a rfl e.2 (by decide)).1 f.1 f.2)
      (hC.isExcursion (by omega)) (hC.inner a b))
  have h4 : HasSignedValue hθ D W L (labelObj S) (R 6) (R 4)
      (lowRightRest S c obj hobj hr) := by
    have a : (staticFlips 1)[4]? = some (restFlip RestKind.lowRight false) := rfl
    have b : (staticFlips 1)[5]? = some (restFlip RestKind.lowRight true) := rfl
    have e := Cell.sideStrands_one RestKind.lowRight
    have f := h.restTetra_faces RestKind.lowRight
    exact hC.wrap (by omega) a b rfl (hasSignedValue_lowRightRest_windows c obj hobj hr f
      (hG.window b (rowL b rfl e.1 (by decide)).1 (rowL b rfl e.2 (by decide)).1 f.1 f.2)
      (hG.window a (rowL a rfl e.1 (by decide)).1 (rowL a rfl e.2 (by decide)).1 f.1 f.2)
      (hC.isExcursion (by omega)) (hC.inner a b))
  have h8 : HasSignedValue hθ D W L (labelObj S) (R 12) (R 8)
      (sideLeftRest S c obj hobj hr) := by
    have a₀ : (staticFlips 1)[8]? = some (restFlip (RestKind.cornerLeft 1) false) := rfl
    have a : (staticFlips 1)[9]? = some (restFlip RestKind.sideLeft false) := rfl
    have b : (staticFlips 1)[10]? = some (restFlip RestKind.sideLeft true) := rfl
    have b₀ : (staticFlips 1)[11]? = some (restFlip (RestKind.cornerLeft 1) true) := rfl
    obtain ⟨X, e₀, e₇, hX, hd, hm, hu⟩ := hC.exists_throughCorner (right := false) rfl a₀ a b b₀
      (hG.cut _ _ _ a₀) (hG.cut _ _ _ b₀) (iL a₀) (iL b₀) Cell.isStretchWord_sideLeft.1
      Cell.isStretchWord_sideLeft.2
    have e := Cell.sideStrands_one RestKind.sideLeft
    have g := h.restTetra_faces RestKind.sideLeft
    refine hC.wrap (by omega) a₀ b₀ rfl (e₀ ▸ e₇ ▸ hasSignedValue_sideLeftRest_windows c obj hobj
      hr fL g (winL b₀)
      (hG.window b (prepL b rfl e.1 (by decide)) (prepL b rfl e.2 (by decide)) g.1 g.2)
      (hG.window a (prepL a rfl e.1 (by decide)) (prepL a rfl e.2 (by decide)) g.1 g.2)
      (winL a₀) hX hd hm hu)
  have h12 : HasSignedValue hθ D W L (labelObj S) (R 16) (R 12)
      (lowLeftRest S c obj hobj hr) := by
    have a₀ : (staticFlips 1)[12]? = some (restFlip (RestKind.cornerLeft 1) false) := rfl
    have a : (staticFlips 1)[13]? = some (restFlip RestKind.lowLeft false) := rfl
    have b : (staticFlips 1)[14]? = some (restFlip RestKind.lowLeft true) := rfl
    have b₀ : (staticFlips 1)[15]? = some (restFlip (RestKind.cornerLeft 1) true) := rfl
    obtain ⟨X, e₀, e₇, hX, hd, hm, hu⟩ := hC.exists_throughCorner (right := false) rfl a₀ a b b₀
      (hG.cut _ _ _ a₀) (hG.cut _ _ _ b₀) (iL a₀) (iL b₀) Cell.isStretchWord_lowLeft.1
      Cell.isStretchWord_lowLeft.2
    have e := Cell.sideStrands_one RestKind.lowLeft
    have g := h.restTetra_faces RestKind.lowLeft
    refine hC.wrap (by omega) a₀ b₀ rfl (e₀ ▸ e₇ ▸ hasSignedValue_lowLeftRest_windows c obj hobj
      hr fL g (winL b₀)
      (hG.window b (prepL b rfl e.1 (by decide)) (prepL b rfl e.2 (by decide)) g.1 g.2)
      (hG.window a (prepL a rfl e.1 (by decide)) (prepL a rfl e.2 (by decide)) g.1 g.2)
      (winL a₀) hX hd hm hu)
  have h16 : HasSignedValue hθ D W L (labelObj S) (R 20) (R 16)
      (sideRightRest S c obj hobj hr) := by
    have a₀ : (staticFlips 1)[16]? = some (restFlip (RestKind.cornerRight 1) false) := rfl
    have a : (staticFlips 1)[17]? = some (restFlip RestKind.sideRight false) := rfl
    have b : (staticFlips 1)[18]? = some (restFlip RestKind.sideRight true) := rfl
    have b₀ : (staticFlips 1)[19]? = some (restFlip (RestKind.cornerRight 1) true) := rfl
    obtain ⟨X, e₀, e₇, hX, hd, hm, hu⟩ := hC.exists_throughCorner (right := true) rfl a₀ a b b₀
      (hG.cut _ _ _ a₀) (hG.cut _ _ _ b₀) (iR a₀) (iR b₀) Cell.isStretchWord_sideRight.1
      Cell.isStretchWord_sideRight.2
    have e := Cell.sideStrands_one RestKind.sideRight
    have g := h.restTetra_faces RestKind.sideRight
    refine hC.wrap (by omega) a₀ b₀ rfl (e₀ ▸ e₇ ▸ hasSignedValue_sideRightRest_windows c obj hobj
      hr fR g (winR b₀)
      (hG.window b (prepR b rfl e.1 (by decide)) (prepR b rfl e.2 (by decide)) g.1 g.2)
      (hG.window a (prepR a rfl e.1 (by decide)) (prepR a rfl e.2 (by decide)) g.1 g.2)
      (winR a₀) hX hd hm hu)
  have h20 : HasSignedValue hθ D W L (labelObj S) (R 24) (R 20)
      (highRightRest S c obj hobj hr) := by
    have a₀ : (staticFlips 1)[20]? = some (restFlip (RestKind.cornerRight 1) false) := rfl
    have a : (staticFlips 1)[21]? = some (restFlip RestKind.highRight false) := rfl
    have b : (staticFlips 1)[22]? = some (restFlip RestKind.highRight true) := rfl
    have b₀ : (staticFlips 1)[23]? = some (restFlip (RestKind.cornerRight 1) true) := rfl
    obtain ⟨X, e₀, e₇, hX, hd, hm, hu⟩ := hC.exists_throughCorner (right := true) rfl a₀ a b b₀
      (hG.cut _ _ _ a₀) (hG.cut _ _ _ b₀) (iR a₀) (iR b₀) Cell.isStretchWord_highRight.1
      Cell.isStretchWord_highRight.2
    have e := Cell.sideStrands_one RestKind.highRight
    have g := h.restTetra_faces RestKind.highRight
    refine hC.wrap (by omega) a₀ b₀ rfl (e₀ ▸ e₇ ▸ hasSignedValue_highRightRest_windows c obj hobj
      hr fR g (winR b₀)
      (hG.window b (prepR b rfl e.1 (by decide)) (prepR b rfl e.2 (by decide)) g.1 g.2)
      (hG.window a (prepR a rfl e.1 (by decide)) (prepR a rfl e.2 (by decide)) g.1 g.2)
      (winR a₀) hX hd hm hu)
  let Q : ℕ → D.Row := fun j => R ([24, 20, 16, 12, 8, 6, 4, 2, 0].getD j 0)
  rw [hN]
  refine hasSignedValue_staticPicture_single c obj hobj hr (P := Q) h20 h16 h12 h8 h6 h4 hright
    hleft hC.subset (hC.mem_bottom (by simp [hN]) (by simp)) hC.top_mem (fun j hj hj' => ?_)
    fun j hj => ?_
  · interval_cases j <;> exact hC.mem_between _ (by simp) (by simp [hN])
  · interval_cases j <;> exact hC.lt_between (by simp) (by simp [hN])

end DefectTQFT.BookPage

end
