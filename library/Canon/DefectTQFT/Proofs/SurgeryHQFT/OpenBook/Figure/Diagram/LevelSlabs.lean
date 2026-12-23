/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LetterPage
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.BlockBand

/-!
# The slabs between the windows of a letter

Between two windows the branches of the front picture of a book show the triangles and slits of a
page at their places.  So the rows there are the rows of the picture of a letter with the rests
expanded, a band in which the window does not turn is the identity, and the band of the turn is
the braid of the crossings of the turn.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.pageScreen`: the page seen on the screen of a book.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.turnWordBack`: the crossings of the turn read upwards
  in a letter run backwards.

## Main results

* `RibbonGraphB.Diagram.isRowOf_pageRow`: the rows.
* `RibbonGraphB.Diagram.hasBlockValue_plain`, `hasBlockValue_turn`, `hasBlockValue_turnBack`: the
  slabs.
* `RibbonGraphB.Diagram.exists_turnWindow`: the double points of a band.
-/

open CategoryTheory MonoidalCategory Autonomous Set Filter
open scoped Topology
open DefectTQFT.BookPicture (Strand flipDepth)
open DefectTQFT.SurgeryHQFT.BendTransfer (PageScreen)

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

variable {n : ℕ}

/-- The crossings of the turn of a letter run backwards, read upwards. -/
def turnWordBack : List (ℕ × Bool) :=
  [(7, true), (8, true), (7, true), (9, true), (8, true), (7, true)]

/-- It leads back from the row before the turn to the row after it. -/
theorem braidList_turnWordBack :
    braidList turnWordBack (braidList turnWord (pictureRow 4)) = pictureRow 4 := by
  decide +kernel

/-- **The page seen on the screen of a book**, the depth moved by `f` of the place on the
screen. -/
def pageScreen (n : ℕ) (f : ℝ × ℝ → ℝ) : PageScreen where
  width := 4 / 3 * Coordinates.straightScale n
  depth := Coordinates.straightScale n
  shift := 4 / 3 * ((Coordinates.straightPos n 0).re - Model.mid n) + 1 / 2
  warp y := 1 / 2 + f y
  width_pos := mul_pos (by norm_num) (Coordinates.straightScale_pos n)
  depth_pos := Coordinates.straightScale_pos n

/-- A corrected screen shows the page so. -/
theorem pageScreen_point (n : ℕ) (f : ℝ × ℝ → ℝ) (ε : ℝ) (z : ℂ) (t : ℝ) :
    let x := Coordinates.screen n ε (Cell.toSpace z t)
    (x.1 + f x.2, x.2) = (pageScreen n f).point z x.2.2 := by
  simp [PageScreen.point, pageScreen, Coordinates.screen, Cell.toSpace, Cell.straightPoint,
    Coordinates.slant, Coordinates.straightPos, BendTransfer.across]
  ring_nf
  simp

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

namespace RibbonGraphB.Diagram

open TangleB.RibbonCat
open DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Stages

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B} {n : ℕ}

/-- The factors of an entry of a window: the colours and directions of its branches. -/
def entryFactors (β : PageStrand n → Branch D) (a : Fin (n - 1) × Bool) (k : Fin 10) (y : Strand) :
    List (C × Bool) :=
  branchFactors β (expandStrand a k) y

variable {β : PageStrand n → Branch D} {lo hi : ℝ} {S : PageScreen} (a : Fin (n - 1) × Bool)
  (k : Fin 10) (τ : ℝ → ℝ)

theorem word_pageRow {z : ℝ} {W : List Strand} (hP : D.IsRowOf z (β ∘ (pageRow a k W).get)) :
    hP.row.word = flatMap' (entryFactors β a k) W :=
  hP.word_blocks (expandStrand a k)

/-- A row of branches in the order of a row of the window. -/
theorem isRowOf_of_pairwise (h : D.IsCoveredBy lo hi β)
    (hS : ∀ x, ∀ s ∈ Icc (β x).start (β x).stop, (β x).height s ∈ Icc lo hi →
      D.strand (β x).ribbon s =
        S.point (pagePath a k (τ ((β x).height s)) x) ((β x).height s))
    (hspan : ∀ x, (β x).bottom < lo ∧ hi < (β x).top) {z : ℝ} (hz : z ∈ Icc lo hi)
    {W : List Strand} (hW : W.Perm (pictureRow (windowStep a.2 k)))
    (hord : (pageRow a k W).Pairwise fun x y => (Coordinates.slant (pagePath a k (τ z) x)).re <
      (Coordinates.slant (pagePath a k (τ z) y)).re) :
    ∃ hP : D.IsRowOf z (β ∘ (pageRow a k W).get),
      hP.row.word = flatMap' (entryFactors β a k) W := by
  refine ⟨h.isRowOf_of_page (path := fun x H => pagePath a k (τ H) x) hS hspan hz (fun x => ?_)
    fun i j hij => ?_, word_pageRow a k _⟩
  · obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 (mem_pageRow a k hW x)
    exact ⟨⟨i, hi⟩, e⟩
  · have := List.pairwise_iff_getElem.1 hord i j i.2 j.2 hij
    simpa [BendTransfer.across, Coordinates.slant_re] using this

/-- **A row between two windows of a letter.** -/
theorem isRowOf_pageRow (h : D.IsCoveredBy lo hi β)
    (hS : ∀ x, ∀ s ∈ Icc (β x).start (β x).stop, (β x).height s ∈ Icc lo hi →
      D.strand (β x).ribbon s =
        S.point (pagePath a k (τ ((β x).height s)) x) ((β x).height s))
    (hspan : ∀ x, (β x).bottom < lo ∧ hi < (β x).top)
    {z : ℝ} (hz : z ∈ Icc lo hi)
    (hτ : τ z ∈ Icc (Stages.turnTime a.2 k) (Stages.turnTime a.2 (k + 1)))
    (hturn : windowStep a.2 k = 4 → (direction (share a.2 (τ z))).re ≤ -(7 / 10)) :
    ∃ hP : D.IsRowOf z (β ∘ (pageRow a k (pictureRow (windowStep a.2 k))).get),
      hP.row.word = flatMap' (entryFactors β a k) (pictureRow (windowStep a.2 k)) :=
  isRowOf_of_pairwise a k τ h hS hspan hz (List.Perm.refl _) (pairwise_pageRow a k hτ hturn)

/-- **The row before the turn.** -/
theorem isRowOf_pageRow_turned (h : D.IsCoveredBy lo hi β)
    (hS : ∀ x, ∀ s ∈ Icc (β x).start (β x).stop, (β x).height s ∈ Icc lo hi →
      D.strand (β x).ribbon s =
        S.point (pagePath a k (τ ((β x).height s)) x) ((β x).height s))
    (hspan : ∀ x, (β x).bottom < lo ∧ hi < (β x).top) (h4 : windowStep a.2 k = 4)
    {z : ℝ} (hz : z ∈ Icc lo hi)
    (hτ : τ z ∈ Icc (Stages.turnTime a.2 k) (Stages.turnTime a.2 (k + 1)))
    (hR : 7 / 10 ≤ (direction (share a.2 (τ z))).re) :
    ∃ hP : D.IsRowOf z (β ∘ (pageRow a k (braidList turnWord (pictureRow 4))).get),
      hP.row.word = flatMap' (entryFactors β a k) (braidList turnWord (pictureRow 4)) :=
  isRowOf_of_pairwise a k τ h hS hspan hz (h4 ▸ perm_braidList _ _)
    (pairwise_pageRow_turned a k hτ h4 hR)

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {W : Finset (ℝ × ℝ)} {L : Set ℝ}

/-- **A band between two rows of a window**: a word on the entries that is layered for their
depths, by which of two strands seen at one point the lower has the smaller. -/
theorem hasBlockValue_band (h : D.IsCoveredBy lo hi β)
    (hS : ∀ x, ∀ s ∈ Icc (β x).start (β x).stop, (β x).height s ∈ Icc lo hi →
      D.strand (β x).ribbon s =
        S.point (pagePath a k (τ ((β x).height s)) x) ((β x).height s))
    (hspan : ∀ x, (β x).bottom < lo ∧ hi < (β x).top) (hlt : lo < hi)
    (hc : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc lo hi)
    {V V' : List Strand} {w : List (ℕ × Bool)} (hw : braidList w V = V')
    (hl : IsLayered flipDepth w V = true)
    (hP : D.IsRowOf lo (β ∘ (pageRow a k V).get)) (hQ : D.IsRowOf hi (β ∘ (pageRow a k V').get))
    (hfront : ∀ z ∈ Icc lo hi, ∀ x y, (Coordinates.slant (pagePath a k (τ z) x)).re =
        (Coordinates.slant (pagePath a k (τ z) y)).re →
      (pagePath a k (τ z) x).im < (pagePath a k (τ z) y).im →
        flipDepth (strandEntry a k x) < flipDepth (strandEntry a k y)) :
    HasBlockValue hθ D W L (entryFactors β a k) hP.row hQ.row
      (braidTo (fun y => listObj signedObj (entryFactors β a k y)) w hw) := by
  refine hasBlockValue_braid_of_page (path := fun x H => pagePath a k (τ H) x)
    (d := fun x => flipDepth (strandEntry a k x)) (expandStrand a k) hS h hspan hlt hc hw
    (isLayered_expandWord _ flipDepth w V hl fun y _ x hx => by rw [strandEntry_of_mem a k hx])
    hP hQ fun z hz x y e => hfront z hz x y ?_
  simpa [BendTransfer.across, Coordinates.slant_re] using e

/-- **A band between two windows of a letter without the turn is the identity.** -/
theorem hasBlockValue_plain (h : D.IsCoveredBy lo hi β)
    (hS : ∀ x, ∀ s ∈ Icc (β x).start (β x).stop, (β x).height s ∈ Icc lo hi →
      D.strand (β x).ribbon s =
        S.point (pagePath a k (τ ((β x).height s)) x) ((β x).height s))
    (hspan : ∀ x, (β x).bottom < lo ∧ hi < (β x).top) (hlt : lo < hi)
    (hc : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc lo hi)
    (hτ : ∀ z ∈ Icc lo hi, τ z ∈ Icc (Stages.turnTime a.2 k) (Stages.turnTime a.2 (k + 1)))
    (hP : D.IsRowOf lo (β ∘ (pageRow a k (pictureRow (windowStep a.2 k))).get))
    (hQ : D.IsRowOf hi (β ∘ (pageRow a k (pictureRow (windowStep a.2 k))).get)) :
    HasBlockValue hθ D W L (entryFactors β a k) hP.row hQ.row
      (𝟙 (listObj (fun y => listObj signedObj (entryFactors β a k y))
        (pictureRow (windowStep a.2 k)))) := by
  have hv := hasBlockValue_band (hθ := hθ) (W := W) (L := L) a k τ h hS hspan hlt hc (w := [])
    rfl rfl hP hQ fun z hz x y e him => ?_
  · simpa [braidTo, braidMap, braidList] using hv
  by_cases hxy : x = y
  · exact absurd him (by rw [hxy]; exact lt_irrefl _)
  obtain ⟨h4, -, -, hiff⟩ := turn_of_pagePath_eq a k (hτ z hz) hxy e
  exact hiff.1 him

/-- **The band of the turn of a letter**, read upwards. -/
theorem hasBlockValue_turn (i : Fin (n - 1)) (h : D.IsCoveredBy lo hi β)
    (hS : ∀ x, ∀ s ∈ Icc (β x).start (β x).stop, (β x).height s ∈ Icc lo hi →
      D.strand (β x).ribbon s =
        S.point (pagePath (i, false) 4 (τ ((β x).height s)) x) ((β x).height s))
    (hspan : ∀ x, (β x).bottom < lo ∧ hi < (β x).top) (hlt : lo < hi)
    (hc : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc lo hi)
    (hτ : ∀ z ∈ Icc lo hi, τ z ∈ Icc (Stages.turnTime false 4) (Stages.turnTime false 5))
    (hP : D.IsRowOf lo (β ∘ (pageRow (i, false) 4 (pictureRow 4)).get))
    (hQ : D.IsRowOf hi
      (β ∘ (pageRow (i, false) 4 (braidList turnWord (pictureRow 4))).get)) :
    HasBlockValue hθ D W L (entryFactors β (i, false) 4) hP.row hQ.row
      (braidTo (fun y => listObj signedObj (entryFactors β (i, false) 4 y)) turnWord
        (l := pictureRow 4) (m := braidList turnWord (pictureRow 4)) rfl) := by
  refine hasBlockValue_band (i, false) 4 τ h hS hspan hlt hc rfl isLayered_turnWord hP hQ
    fun z hz x y e him => ?_
  have hxy : x ≠ y := fun hxy => lt_irrefl _ (hxy ▸ him)
  exact (turn_of_pagePath_eq (i, false) 4 (hτ z hz) hxy e).2.2.2.1 him

/-- **The band of the turn of a letter run backwards.** -/
theorem hasBlockValue_turnBack (i : Fin (n - 1)) (h : D.IsCoveredBy lo hi β)
    (hS : ∀ x, ∀ s ∈ Icc (β x).start (β x).stop, (β x).height s ∈ Icc lo hi →
      D.strand (β x).ribbon s =
        S.point (pagePath (i, true) 5 (τ ((β x).height s)) x) ((β x).height s))
    (hspan : ∀ x, (β x).bottom < lo ∧ hi < (β x).top) (hlt : lo < hi)
    (hc : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc lo hi)
    (hτ : ∀ z ∈ Icc lo hi, τ z ∈ Icc (Stages.turnTime true 5) (Stages.turnTime true 6))
    (hP : D.IsRowOf lo (β ∘ (pageRow (i, true) 5 (braidList turnWord (pictureRow 4))).get))
    (hQ : D.IsRowOf hi (β ∘ (pageRow (i, true) 5 (pictureRow 4)).get)) :
    HasBlockValue hθ D W L (entryFactors β (i, true) 5) hP.row hQ.row
      (braidTo (fun y => listObj signedObj (entryFactors β (i, true) 5 y)) turnWordBack
        braidList_turnWordBack) := by
  refine hasBlockValue_band (i, true) 5 τ h hS hspan hlt hc braidList_turnWordBack
    (by decide +kernel) hP hQ
    fun z hz x y e him => ?_
  have hxy : x ≠ y := fun hxy => lt_irrefl _ (hxy ▸ him)
  exact (turn_of_pagePath_eq (i, true) 5 (hτ z hz) hxy e).2.2.2.1 him

/-- **All double points of a band lie strictly inside it** when its two ends are rows. -/
theorem exists_turnWindow {X : Type*} [Finite X] {path : X → ℝ → ℂ} (hlt : lo < hi)
    (hpath : ∀ x, ContinuousOn (path x) (Icc lo hi))
    (hlo : Function.Injective fun x => BendTransfer.across (path x lo))
    (hhi : Function.Injective fun x => BendTransfer.across (path x hi)) :
    ∃ w : ℝ × ℝ, lo < w.1 ∧ w.1 < w.2 ∧ w.2 < hi ∧ ∀ z ∈ Icc lo hi, ∀ x y, x ≠ y →
      BendTransfer.across (path x z) = BendTransfer.across (path y z) → z ∈ Ioo w.1 w.2 := by
  set M := {z ∈ Icc lo hi | ∃ x y, x ≠ y ∧
    BendTransfer.across (path x z) = BendTransfer.across (path y z)}
  have hM : IsClosed M := by
    have hcont : ∀ x, ContinuousOn (fun z => BendTransfer.across (path x z)) (Icc lo hi) :=
      fun x => (Complex.continuous_re.comp_continuousOn (hpath x)).add
        ((Complex.continuous_im.comp_continuousOn (hpath x)).div_const 20)
    have e : M = ⋃ p : X × X, {z ∈ Icc lo hi | p.1 ≠ p.2 ∧
        BendTransfer.across (path p.1 z) = BendTransfer.across (path p.2 z)} := by
      ext z
      simp [M]
    rw [e]
    refine isClosed_iUnion_of_finite fun p => ?_
    by_cases hp : p.1 = p.2
    · simp [hp]
    · simpa [hp] using isClosed_Icc.isClosed_eq (hcont p.1) (hcont p.2)
  have hlo' : Mᶜ ∈ 𝓝 lo := hM.isOpen_compl.mem_nhds fun ⟨_, x, y, hne, e⟩ => hne (hlo e)
  have hhi' : Mᶜ ∈ 𝓝 hi := hM.isOpen_compl.mem_nhds fun ⟨_, x, y, hne, e⟩ => hne (hhi e)
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 hlo'
  obtain ⟨δ', hδ', hb'⟩ := Metric.mem_nhds_iff.1 hhi'
  set r := min (min δ δ' / 2) ((hi - lo) / 3)
  have hr : 0 < r := lt_min (half_pos (lt_min hδ hδ')) (by linarith)
  have hr₁ : r ≤ min δ δ' / 2 := min_le_left _ _
  have hr₂ : r ≤ (hi - lo) / 3 := min_le_right _ _
  have hrδ : r < δ ∧ r < δ' := ⟨by linarith [min_le_left δ δ'], by linarith [min_le_right δ δ']⟩
  refine ⟨(lo + r, hi - r), by dsimp only; linarith, by dsimp only; linarith,
    by dsimp only; linarith, fun z hz x y hne e => ?_⟩
  have hzM : z ∈ M := ⟨hz, x, y, hne, e⟩
  by_contra hcon
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hcon
  dsimp only at hcon
  rcases hcon with h' | h'
  · exact hb (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1]) hzM
  · exact hb' (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz.2]) hzM

end RibbonGraphB.Diagram

end
