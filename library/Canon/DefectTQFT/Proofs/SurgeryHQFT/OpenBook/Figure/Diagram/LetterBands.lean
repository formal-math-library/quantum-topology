/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BandBranches
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LetterBand
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LetterGaps

/-!
# The bands of a letter in the picture of a book

Beside each flip of a letter the picture of a book has, from the edge of the stages to the outer
level, the band of the transfer on the entries of the window of the letter.  With the stretches
between the flips these are the bands between the germs of two neighbouring flips.  All this
holds for one bound on the slack of the moves, for all flips of the letter and both sides.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.BookScene.IsLetterBand`: a band beside a flip of a letter.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.exists_letterBandSlack`: the bands, for a small slack.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.BookScene.hasBlockValue_letterBetween`: between two
  germs of a letter.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.BookScene.IsLetterBand.value_end`: the first and the last
  band of a letter.
-/

open CategoryTheory MonoidalCategory Autonomous Set
open TangleB.RibbonCat (signedObj)
open DefectTQFT.BookPicture (Strand)

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open RibbonGraphB RibbonGraphB.Diagram
open Coordinates (screen screenTime)
open Stages (bookFlips bookWord bookSchedule PageStrand rowTable staticFlips letterStrand
  flipStage windowStep outerRow bandBottom bandTop transferWord transferWord_braidList
  pageExpansion pagePath turnTime letterDirection turnWord)

variable {C' : Type u} [Category.{v} C'] [MonoidalCategory C'] [RightRigidCategory C'] {n : ℕ}
  {w u v : List (Fin (n - 1) × Bool)} {a : Fin (n - 1) × Bool}

/-- The strands of a page beside the legs of a flip of a letter. -/
abbrev LetterOther (a : Fin (n - 1) × Bool) (j : Fin 9) : Type :=
  {x : PageStrand n // x ∉ Set.range (Stages.legStrand a j)}

/-- The flip `j` of the letter after `u` among those of the book. -/
abbrev letterWindow (hW : bookWord w = u ++ a :: v) (j : Fin 9) : Fin (bookFlips w).length :=
  ⟨(staticFlips n).length + (9 * u.length + j.1),
    lt_of_lt_of_le (by simp [Fin.val_succ]) (Stages.letterFlip_le hW j.succ)⟩

/-- The strands that a flip of a letter moves are the legs of the letter. -/
theorem letterStrand_pair (hW : bookWord w = u ++ a :: v) (j : Fin 9) (c : Bool) :
    letterStrand u (.inl ((bookFlips w)[(letterWindow hW j).1].pair c)) =
      Stages.legStrand a j c := by
  obtain ⟨hf, -⟩ := letterWindow_eq (k := letterWindow hW j) (j := j) hW rfl
  rw [hf]
  simp [letterStrand, Stages.Flip.map, Stages.legStrand, Stages.letterFlips, Stages.windowFlip]

/-- The bystanders of a flip of a letter as strands of its page. -/
def bystanderStrand (hW : bookWord w = u ++ a :: v) (j : Fin 9) :
    Bystander w (letterWindow hW j) ≃ LetterOther a j :=
  Equiv.subtypeEquiv (letterStrand u) fun x => by
    refine ⟨fun h ⟨c, e⟩ => h c ((letterStrand u).injective
      (e.symm.trans (letterStrand_pair hW j c).symm)), fun h c e => h ⟨c, ?_⟩⟩
    rw [e, letterStrand_pair hW j c]

/-- **The place of a bystander of a flip of a letter** is that of its strand on the page of
either side. -/
theorem windowPlace_letter (hW : bookWord w = u ++ a :: v) (j : Fin 9) (side : Bool)
    {x : PageStrand n} (hx : IsBystander w (letterWindow hW j) x) :
    windowPlace w (letterWindow hW j) x =
      pagePath a (flipStage j side) (turnTime a.2 (j.1 + 1)) (letterStrand u x) := by
  set k := letterWindow hW j with hkdef
  set t := ((k.1 : ℝ) + 1 / 2) / (bookFlips w).length with htdef
  have ht : |((bookFlips w).length : ℝ) * t - (k.1 + 1 / 2)| ≤ 1 / 10 := by
    rw [htdef, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 k.pos.ne'), sub_self, abs_zero]
    norm_num
  have hτ := Stages.time_window hW j ht
  have hmem : (bookSchedule w).time t ∈ Icc (u.length : ℝ) (u.length + 1) := by
    rw [sub_eq_iff_eq_add'.1 hτ]
    exact ⟨le_add_of_nonneg_right (Stages.turnTime_nonneg _ _),
      add_le_add_right (Stages.turnTime_le_one _ _) _⟩
  have hk : stagePlace (bookSchedule w)
      ((staticFlips n).length + (9 * u.length + (flipStage j side).1)) x t =
      windowPlace w k x := by
    cases side with
    | false => exact stagePlace_of_window k x ht
    | true =>
      rw [← stagePlace_of_window k x ht]
      rcases x with i | i
      · refine congrArg (centroid _) ?_
        refine after_take_eq (k := k.1) (by simp [k]) ?_ fun q hq h₁ h₂ b e => hx b ?_
        · exact Stages.letterFlip_le hW (flipStage j true)
        · have hqk : q = k.1 := by
            simp [k] at h₁ h₂ ⊢
            omega
          subst hqk
          rw [e]
      · rfl
  rw [← hk, Stages.stagePlace_letter hW _ hmem, hτ]

namespace BookScene

variable [Preadditive C'] [MonoidalPreadditive C'] [BraidedCategory C'] {θ : 𝟭 C' ≅ 𝟭 C'}
  {s : BookShears w} {slack : ℝ} {M : BookChoices s slack} (E : BookScene M)

/-- The height of the edge of the stages on a side of a flip of a letter. -/
abbrev edgeLevel (hW : bookWord w = u ++ a :: v) (j : Fin 9) (side : Bool) : ℝ :=
  timeHeight E.margin (((letterWindow hW j).1 + 1 / 2) / (bookFlips w).length +
    outward side * (M.edge (letterWindow hW j) * M.range))

/-- The outer level on a side of a flip of a letter. -/
abbrev outerLevel (hW : bookWord w = u ++ a :: v) (j : Fin 9) (side : Bool) : ℝ :=
  timeHeight E.margin (((letterWindow hW j).1 + 1 / 2) / (bookFlips w).length +
    outward side * (1 / (20 * (bookFlips w).length)))

variable {A B : Boundary C'} {D : Diagram A B}

omit [Preadditive C'] [MonoidalPreadditive C'] [BraidedCategory C'] in
/-- The edge of the stages on a side of a flip is the outer height of its germ on that side. -/
theorem edgeLevel_eq_rowHeight (hW : bookWord w = u ++ a :: v) (j : Fin 9) (side : Bool)
    {G : StagedPlaces D}
    (hcentre : G.centre.2 =
      timeHeight E.margin (((letterWindow hW j).1 + 1 / 2) / (bookFlips w).length))
    (hscale : G.scale.2 = 1 / (1 - 2 * E.margin))
    (hedge : G.edge = M.edge (letterWindow hW j) * M.range) :
    E.edgeLevel hW j side = G.rowHeight (!side) 0 := by
  rw [edgeLevel, timeHeight_add]
  cases side <;>
    simp [StagedPlaces.rowHeight, StagedPlaces.levelHeight, StagedPlaces.level, outward, hcentre,
      hscale, hedge, neg_div] <;> ring

/-- **A band beside a flip of a letter**: its branches, with the legs on their pieces and the others
along the strands of their stage, pass it, have the factors of the window of the letter and at the
two levels the rows of the transfer, whose word is the value of the band, and its double points
are inside it. -/
structure IsLetterBand (hθ : TensorCat.IsRibbon θ) (Q : D.ShowsPieces E.curve)
    (Ew : Strand → List (C' × Bool)) (hW : bookWord w = u ++ a :: v) (j : Fin 9) (side : Bool)
    (β : Bool ⊕ LetterOther a j → D.Branch) : Prop where
  lt : (bif side then E.outerLevel hW j side else E.edgeLevel hW j side) <
    bif side then E.edgeLevel hW j side else E.outerLevel hW j side
  leg : ∀ c, let p := Sum.inl (letterWindow hW j,
      flipFace (bookFlips w)[(letterWindow hW j).1].order (side, c))
    (β (.inl c)).ribbon = Q.ribbon p ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      (E.curve p t).2.2 ∈ Icc (bif side then E.outerLevel hW j side else E.edgeLevel hW j side)
          (bif side then E.edgeLevel hW j side else E.outerLevel hW j side) →
        Q.time p t ∈ Icc (β (.inl c)).start (β (.inl c)).stop
  span : ∀ x, (β x).bottom < (bif side then E.outerLevel hW j side else E.edgeLevel hW j side) ∧
    (bif side then E.edgeLevel hW j side else E.outerLevel hW j side) < (β x).top
  follows : ∀ x : LetterOther a j, ∃ p q, (β (.inr x)).Follows (stagePath (bookSchedule w) E.margin
    (M.correct E.margin E.seamTime E.seamRoom E.saturation) (letterWindow hW j).1
      ((letterStrand u).symm x.1)) p q
  factors : ∀ y ∈ outerRow a.2 j side, branchFactors β (pageExpansion a j side) y = Ew y
  bottom : D.IsRowOf (bif side then E.outerLevel hW j side else E.edgeLevel hW j side)
    (β ∘ (flatMap' (pageExpansion a j side) (bandBottom a.2 j side)).get)
  top : D.IsRowOf (bif side then E.edgeLevel hW j side else E.outerLevel hW j side)
    (β ∘ (flatMap' (pageExpansion a j side) (bandTop a.2 j side)).get)
  value : ∀ (W : Finset (ℝ × ℝ)) (L : Set ℝ) (P R : D.Row),
    P.height = (bif side then E.outerLevel hW j side else E.edgeLevel hW j side) →
    R.height = (bif side then E.edgeLevel hW j side else E.outerLevel hW j side) →
    HasBlockValue hθ D W L Ew P R (braidTo (blockObj Ew) (transferWord a.2 j side)
      (transferWord_braidList a.2 j side).1)
  window : ∃ x : ℝ × ℝ,
    (bif side then E.outerLevel hW j side else E.edgeLevel hW j side) < x.1 ∧ x.1 < x.2 ∧
      x.2 < (bif side then E.edgeLevel hW j side else E.outerLevel hW j side) ∧
      ∀ r r', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
        (D.strand r t).2 = (D.strand r' t').2 → (r, t) ≠ (r', t') →
        (D.strand r t).2.2 ∈ Icc (bif side then E.outerLevel hW j side else E.edgeLevel hW j side)
          (bif side then E.edgeLevel hW j side else E.outerLevel hW j side) →
        (D.strand r t).2.2 ∈ Ioo x.1 x.2

theorem end_words : ∀ (b : Bool) (j : Fin 9) (side : Bool),
    (j = 0 ∧ side = false) ∨ (j = 8 ∧ side = true) →
      transferWord b j side = [] ∧ bandBottom b j side = outerRow b j side ∧
        bandTop b j side = outerRow b j side := by
  decide +kernel

theorem perm_band (b : Bool) (j : Fin 9) (side : Bool) :
    (bandBottom b j side).Perm (outerRow b j side) := by
  cases side
  exacts [Stages.perm_innerRow b j false, .refl _]

/-- **The first and the last band of a letter have no crossings.** -/
theorem IsLetterBand.value_end {hθ : TensorCat.IsRibbon θ} {Q : D.ShowsPieces E.curve}
    {Ew : Strand → List (C' × Bool)} {hW : bookWord w = u ++ a :: v} {j : Fin 9} {side : Bool}
    {β : Bool ⊕ LetterOther a j → D.Branch} (h : E.IsLetterBand hθ Q Ew hW j side β)
    (hend : (j = 0 ∧ side = false) ∨ (j = 8 ∧ side = true)) (W : Finset (ℝ × ℝ)) (L : Set ℝ)
    (P R : D.Row)
    (hP : P.height = bif side then E.outerLevel hW j side else E.edgeLevel hW j side)
    (hR : R.height = bif side then E.edgeLevel hW j side else E.outerLevel hW j side) :
    HasBlockValue hθ D W L Ew P R
      (braidTo (blockObj Ew) [] (m := outerRow a.2 j side) rfl) := by
  obtain ⟨e, e₀, e₁⟩ := end_words a.2 j side hend
  exact (h.value W L P R hP hR).braid_cast e e₀ e₁ _

variable (Q : D.ShowsPieces E.curve) (hann : ∀ r, D.graph.annular r = false)
  {K : Fin (bookFlips w).length → Fin D.graph.coupons} (hK : Function.Surjective K)
  (hplaque : ∀ m, D.plaque (K m) = shownPlaque (Model.centres (bookWord w) ∘ (bookSchedule w).time)
    (bookFlips w) M.straighten E.map m)
  (col : ℕ → Fin (4 * (n + 1)) → C') (obj : Fin (bookFlips w).length → Fin 4 → C')
  (hloCol : ∀ (k : ℕ) (m : Fin (bookFlips w).length) b, k ≤ m.1 →
    (∀ p (hp : p < (bookFlips w).length) b', k ≤ p → p < m.1 →
      (bookFlips w)[p].pair b' ≠ (bookFlips w)[m.1].pair b) →
    obj m (lowerFace (bookFlips w)[m.1].order b) = col k ((bookFlips w)[m.1].pair b))
  (hhiCol : ∀ (k : ℕ) (m : Fin (bookFlips w).length) b, m.1 < k → k ≤ (bookFlips w).length →
    (∀ p (hp : p < (bookFlips w).length) b', m.1 < p → p < k →
      (bookFlips w)[p].pair b' ≠ (bookFlips w)[m.1].pair b) →
    obj m (upperFace (bookFlips w)[m.1].order b) = col k ((bookFlips w)[m.1].pair b))
  (slotCol : Fin n → C') (up : Fin n → Bool)
  (hlabel : ∀ p, D.graph.dir (Q.ribbon p) =
      (Sum.elim (fun a => leaves (bookFlips w)[a.1.1] a.2) up p == Q.forward p) ∧
    D.colouring.ribbon (Q.ribbon p) = Sum.elim (fun a => obj a.1 a.2) slotCol p)

omit [Preadditive C'] [MonoidalPreadditive C'] [BraidedCategory C'] in
include hK hplaque in
/-- **No coupon is in a stretch between two windows.** -/
theorem plaque_notMem_stretch {K' : ℕ} {lo hi tl th : ℝ}
    (hlo : lo = timeHeight E.margin tl) (hhi : hi = timeHeight E.margin th)
    (hl : ((bookFlips w).length : ℝ) * tl ≤ K' + 9 / 20)
    (hh : (K' : ℝ) - 9 / 20 ≤ (bookFlips w).length * th) :
    ∀ c, ∀ y ∈ unitSquare, (D.plaque c y).2.2 ∉ Icc lo hi := by
  intro c y hy hz
  obtain ⟨m, rfl⟩ := hK c
  rw [hplaque] at hz
  obtain ⟨-, hT⟩ := E.plaque_time m hy
  generalize (shownPlaque (Model.centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w)
    M.straighten E.map m y).2.2 = z at hz hT
  have el : screenTime E.margin (axisPoint lo) = tl :=
    screenTime_of_height E.one_sub_pos.ne' (p := axisPoint lo) hlo
  have eh : screenTime E.margin (axisPoint hi) = th :=
    screenTime_of_height E.one_sub_pos.ne' (p := axisPoint hi) hhi
  refine not_stretch_and_window (k := K') ?_ hT
  have hF : (0 : ℝ) ≤ (bookFlips w).length := Nat.cast_nonneg _
  simp only [screenTime, axisPoint] at el eh ⊢
  have := mul_le_mul_of_nonneg_left hz.1 E.one_sub_pos.le
  have := mul_le_mul_of_nonneg_left hz.2 E.one_sub_pos.le
  rw [abs_le]
  constructor <;> nlinarith

include hann hK hplaque hloCol hhiCol hlabel

variable {hθ : TensorCat.IsRibbon θ} (hW : bookWord w = u ++ a :: v)
  {Ew : Strand → List (C' × Bool)}
  (hE : ∀ (m : Fin 10), ∀ y ∈ Stages.pictureRow (windowStep a.2 m),
    (Stages.expandStrand a m y).map (fun x => stageLabel w col slotCol up
      ((staticFlips n).length + (9 * u.length + m.1)) ((letterStrand u).symm x)) = Ew y)
include hE

/-- **The band between the germs of two neighbouring flips of a letter**: the transfer above the
later one, the stretch and the transfer below the earlier one. -/
theorem hasBlockValue_letterBetween (k : Fin 8)
    {β : Bool ⊕ LetterOther a k.succ → D.Branch}
    {β' : Bool ⊕ LetterOther a k.castSucc → D.Branch}
    (hf : E.IsLetterBand hθ Q Ew hW k.succ false β)
    (hk : E.IsLetterBand hθ Q Ew hW k.castSucc true β')
    {W : Finset (ℝ × ℝ)} {L : Set ℝ} (hL : L ⊆ Ioo 0 1)
    (hlow : E.outerLevel hW k.succ false ∈ L) (hhigh : E.outerLevel hW k.castSucc true ∈ L)
    {P R : D.Row} (hP : P.height = E.edgeLevel hW k.succ false)
    (hR : R.height = E.edgeLevel hW k.castSucc true) (hP' : P.height ∈ insert 0 L)
    (hR' : R.height ∈ insert 1 L) :
    (a.2 = false → HasBlockValue hθ D W L Ew P R
      (braidTo (blockObj Ew) _ (Stages.between_braidList k))) ∧
    (a.2 = true → HasBlockValue hθ D W L Ew P R
      (braidTo (blockObj Ew) _ (Stages.betweenBack_braidList k))) := by
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 (bookFlips_pos w)
  have hnot := E.plaque_notMem_stretch hK hplaque
    (K' := (staticFlips n).length + (9 * u.length + k.1 + 1))
    (lo := E.outerLevel hW k.succ false) (hi := E.outerLevel hW k.castSucc true) rfl rfl
    (by simp [outward, Fin.val_succ]; field_simp; linarith)
    (by simp [outward]; field_simp; linarith)
  obtain ⟨hlt, hg, -⟩ := E.hasBlockValue_gap (hθ := hθ) Q hann col _ hloCol hhiCol slotCol up
    hlabel hW hE k (Nat.succ_le_of_lt (by omega))
    (by
      have := Stages.letterFlip_le hW k.succ.succ
      simp only [Fin.val_succ] at this
      omega)
    (lo := E.outerLevel hW k.succ false) (hi := E.outerLevel hW k.castSucc true) rfl rfl hnot
  have hf' := hf.value W L P hf.top.row hP rfl
  have hk' := hk.value W L hk.bottom.row R rfl hR
  have hg' := hg W L hf.top.row hk.bottom.row rfl rfl
  have h₁ : P.height < hf.top.row.height := hP ▸ hf.lt
  have h₃ : hk.bottom.row.height < R.height := hR ▸ hk.lt
  have e₁ : hf.top.row.height = E.outerLevel hW k.succ false := rfl
  have e₂ : hk.bottom.row.height = E.outerLevel hW k.castSucc true := rfl
  rw [← e₁] at hlow hlt
  rw [← e₂] at hhigh hlt
  constructor <;> intro hb
  · revert hf' hg' hk'
    generalize hf.top.row = T₁ at *
    generalize hk.bottom.row = T₂ at *
    generalize a.2 = b at hb ⊢
    subst hb
    intro hf' hk' hg'
    exact hasBlockValue_between k hf' (h₂ := (gapWord_data false k).1) hg' hk' rfl hlow hhigh hP'
      hR' hL h₁ hlt h₃
  · revert hf' hg' hk'
    generalize hf.top.row = T₁ at *
    generalize hk.bottom.row = T₂ at *
    generalize a.2 = b at hb ⊢
    subst hb
    intro hf' hk' hg'
    exact hasBlockValue_betweenBack k hf' (h₂ := (gapWord_data true k).1) hg' hk' rfl hlow hhigh
      hP' hR' hL h₁ hlt h₃

end BookScene

section Slack

variable [Preadditive C'] [MonoidalPreadditive C'] [BraidedCategory C'] {θ : 𝟭 C' ≅ 𝟭 C'}
  {hθ : TensorCat.IsRibbon θ}

/-- **The bands beside the flips of a letter**, for one bound on the slack. -/
theorem exists_letterBandSlack (hW : bookWord w = u ++ a :: v) :
    ∃ δ > 0, ∀ {s : BookShears w} {slack : ℝ} (M : BookChoices s slack), slack ≤ δ →
      ∀ (E : BookScene M) {A B : Boundary C'} {D : Diagram A B} (Q : D.ShowsPieces E.curve),
        (∀ r, D.graph.annular r = false) →
        (∀ k, ∃ P : WindowPlan, HasPlannedLines (s.forms k) (s.line k) P) →
        ∀ {K : Fin (bookFlips w).length → Fin D.graph.coupons}, Function.Surjective K →
        (∀ m, D.plaque (K m) = shownPlaque (Model.centres (bookWord w) ∘ (bookSchedule w).time)
          (bookFlips w) M.straighten E.map m) →
        ∀ (col : ℕ → Fin (4 * (n + 1)) → C') (obj : Fin (bookFlips w).length → Fin 4 → C'),
        (∀ (k : ℕ) (m : Fin (bookFlips w).length) b, k ≤ m.1 →
          (∀ p (hp : p < (bookFlips w).length) b', k ≤ p → p < m.1 →
            (bookFlips w)[p].pair b' ≠ (bookFlips w)[m.1].pair b) →
          obj m (lowerFace (bookFlips w)[m.1].order b) = col k ((bookFlips w)[m.1].pair b)) →
        (∀ (k : ℕ) (m : Fin (bookFlips w).length) b, m.1 < k → k ≤ (bookFlips w).length →
          (∀ p (hp : p < (bookFlips w).length) b', m.1 < p → p < k →
            (bookFlips w)[p].pair b' ≠ (bookFlips w)[m.1].pair b) →
          obj m (upperFace (bookFlips w)[m.1].order b) = col k ((bookFlips w)[m.1].pair b)) →
        ∀ (slotCol : Fin n → C') (up : Fin n → Bool),
        (∀ p, D.graph.dir (Q.ribbon p) =
            (Sum.elim (fun a => leaves (bookFlips w)[a.1.1] a.2) up p == Q.forward p) ∧
          D.colouring.ribbon (Q.ribbon p) = Sum.elim (fun a => obj a.1 a.2) slotCol p) →
        ∀ {Ew : Strand → List (C' × Bool)},
        (∀ (m : Fin 10), ∀ y ∈ Stages.pictureRow (windowStep a.2 m),
          (Stages.expandStrand a m y).map (fun x => stageLabel w col slotCol up
            ((staticFlips n).length + (9 * u.length + m.1)) ((letterStrand u).symm x)) = Ew y) →
        ∀ j side, ∃ β, E.IsLetterBand hθ Q Ew hW j side β := by
  have he : ∀ j : Fin 9, Stages.letterPath a (turnTime a.2 (j.1 + 1)) =
      Stages.crossingCentres a.1 (letterDirection a.2 j) := fun j =>
    Stages.centres_letter a.1 a.2 _
  choose δ hδ hband using fun p : Fin 9 × Bool =>
    exists_pos_letterBand (hθ := hθ) (k := letterWindow hW p.1) hW (j := p.1) rfl
      (Stages.isLaneExpansion_page (k := p.1) (s := p.2) (he p.1))
  refine ⟨Finset.univ.inf' Finset.univ_nonempty δ, (Finset.lt_inf'_iff _).2 fun p _ => hδ p,
    fun {s slack} M hslack E A B D Q hann hP K hK hplaque col obj hlo hhi slotCol up hlabel Ew hE
      j side => ?_⟩
  set k := letterWindow hW j
  obtain ⟨P, hP⟩ := hP k
  set lo := bif side then E.outerLevel hW j side else E.edgeLevel hW j side with hlo'
  set hi := bif side then E.edgeLevel hW j side else E.outerLevel hW j side with hhi'
  have hinner : (bif side then hi else lo) = E.edgeLevel hW j side := by
    cases side <;> rfl
  have houter : (bif side then lo else hi) = E.outerLevel hW j side := by
    cases side <;> rfl
  obtain ⟨β₀, hcov, hspan, hleg, hfollow, hlegs, hothers⟩ :=
    E.exists_bandBranches (k := k) (side := side) (lo := lo) (hi := hi) hP Q hann hinner houter
  set e := bystanderStrand hW j
  set β : Bool ⊕ LetterOther a j → D.Branch := fun x => β₀ (x.map id e.symm) with hβ
  have hcov' : D.IsCoveredBy lo hi β := fun r t ht hz => by
    obtain ⟨x, hx⟩ := hcov r t ht hz
    refine ⟨x.map id e, ?_⟩
    rcases x with c | x <;> simpa [hβ] using hx
  obtain ⟨hR₀, hR₁, hval, hwin⟩ := hband (j, side) M
    (hslack.trans (Finset.inf'_le _ (Finset.mem_univ _))) (D := D) (β := β) E.margin E.depthShift
    E.margin_lt_half hinner houter hcov' (fun x => hspan _)
    (E.plaque_notMem_band hK hplaque hinner houter)
    (fun c t ht hz => hlegs c t ht hz)
    (fun x t ht hz => by
      obtain ⟨r, e'⟩ := hothers (e.symm x) t ht hz
      refine ⟨r, e'.trans (congrArg (fun z => E.windowShown (toSpace z r)) ?_)⟩
      rw [windowPlace_letter hW j side (e.symm x).2]
      congr 1
      exact (letterStrand u).apply_symm_apply x.1)
  obtain ⟨⟨P', hP', hw⟩⟩ : Nonempty {P' : D.Row //
      P'.height = E.outerLevel hW j side ∧ P'.word = flatMap' Ew (outerRow a.2 j side)} :=
    nonempty_subtype.2
      (E.exists_outerRow Q hann col obj hlo hhi slotCol up hlabel hW hE j side rfl)
  have hlen : ∀ y ∈ outerRow a.2 j side,
      (branchFactors β (pageExpansion a j side) y).length = (Ew y).length := fun y hy => by
    rw [← hE (flipStage j side) y ((Stages.perm_outerRow a.2 j side).mem_iff.1 hy)]
    simp [pageExpansion]
  have hfac : ∀ y ∈ outerRow a.2 j side, branchFactors β (pageExpansion a j side) y = Ew y := by
    refine eq_of_flatMap'_eq hlen (Eq.trans ?_ hw)
    cases side
    · rw [Row.eq_of_height (P := P') (Q := hR₁.row) hP']
      exact (hR₁.word_blocks _).symm
    · rw [Row.eq_of_height (P := P') (Q := hR₀.row) hP']
      exact (hR₀.word_blocks _).symm
  refine ⟨β, ?_, fun c => hleg c, fun x => hspan _, fun x => hfollow (e.symm x), hfac, hR₀, hR₁,
    fun W L P R eP eR => ?_, hwin⟩
  · exact (E.band_time hinner houter).1
  · rw [Row.eq_of_height (P := P) (Q := hR₀.row) eP, Row.eq_of_height (P := R) (Q := hR₁.row) eR]
    exact (hval W L).congr_factors fun y hy =>
      (hfac y ((BookScene.perm_band a.2 j side).mem_iff.1 hy)).symm

end Slack

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
