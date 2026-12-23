/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.RestTransfers
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.BendBand

/-!
# The slabs of the transfers at rest

Between the middle of a spider at rest and the level beside its flip the legs of one side are near
the straight segments from the mean of the ends to the ends and every other strand of the stage
stands still.  So this band has the rows and the word of the transfer of the kind; at the middle
flip nobody is passed.

## Main results

* `RibbonGraphB.Diagram.exists_pos_restBand`: the band of a side of a flip with a leg that
  changes its band.
* `RibbonGraphB.Diagram.exists_pos_middleBand`: the band of a side of the middle flip.
-/

open CategoryTheory MonoidalCategory Autonomous Set
open TangleB.RibbonCat
open DefectTQFT.SurgeryHQFT
open DefectTQFT.SurgeryHQFT.BendTransfer (PageScreen bendPath across bandBlocks bandWord
  blockPoints bendList HasBandRows)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (RestKind RestSpectator restFlip restEnd restPoint
  restBand levelBand spectatorRun flipLevel)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (classWeight)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (peak)

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

variable {n : ℕ}

/-- The blocks at the lower or, for `top`, the upper end of the band of a side, the middle being
on top for the side after the flip. -/
def restBandBlocks (s : RestKind n) (back a top : Bool) : List BendTransfer.BendBlock :=
  bandBlocks (levelBand s.home) (restBand s back a) (s.first (xor back a)) a top

/-- The word of the band of a side, upwards. -/
def restBandWord (s : RestKind n) (back a : Bool) : List (ℕ × Bool) :=
  bandWord (levelBand s.home) (restBand s back a) (s.first (xor back a)) a

theorem braidList_restBandWord (s : RestKind n) (back a : Bool) :
    braidList (restBandWord s back a) (restBandBlocks s back a false) =
      restBandBlocks s back a true :=
  (BendTransfer.isLayered_bandWord _ _ _ a (restBand_spec s back a).2.2.1
    (restBand_spec s back a).2.2.2).1

/-- The blocks of the middle flip, at both ends of a band. -/
def middleBlocks : List BendTransfer.BendBlock :=
  bendList (fun _ => 1) false

/-- **At the middle flip a band has the rows of the middle blocks.** -/
theorem exists_pos_hasBandRows_middle (back a : Bool) {μ : Bool × Bool → ℝ} (h₀ : ∀ e, 0 ≤ μ e)
    (h₁ : ∑ e, μ e = 1) (O : ℂ) :
    ∃ δ > 0, HasBandRows O (∑ e, μ e • restEnd RestKind.middle back e)
      (fun c => restEnd RestKind.middle back (a, c))
      (fun c : RestSpectator RestKind.middle => restPoint RestKind.middle c.1) (fun _ => 0)
      (flatMap' (blockPoints (spectatorRun RestKind.middle)) middleBlocks)
      (flatMap' (blockPoints (spectatorRun RestKind.middle)) middleBlocks) δ := by
  have hO := across_middle_mean back μ h₀ h₁
  have hlist : flatMap' (blockPoints (spectatorRun RestKind.middle)) middleBlocks =
      (spectatorRun RestKind.middle 0 false).map Sum.inr ++ Sum.inl false ::
        Sum.inl (!false) :: (spectatorRun RestKind.middle 2 true).map Sum.inr := rfl
  rw [hlist]
  have hrun : ∀ {k r} {c : RestSpectator RestKind.middle}, c ∈ spectatorRun RestKind.middle k r →
      c.1 ∈ restRun RestKind.middle k r := fun {k r c} hc =>
    map_val_spectatorRun RestKind.middle k r ▸ List.mem_map_of_mem hc
  refine BendTransfer.exists_pos_hasBandRows_of_between O _ _ _ _ (fun c => ?_)
    (List.pairwise_singleton _ _) (List.pairwise_singleton _ _) ?_ (fun c hc => ?_) fun c hc => ?_
  · obtain ⟨k, r, hc⟩ := (exists_mem_restRun RestKind.middle c.1).2 c.2
    have hmem : ∀ {k' r'}, c.1 ∈ restRun RestKind.middle k' r' →
        c ∈ spectatorRun RestKind.middle k' r' := fun h =>
      List.mem_map.2 ⟨⟨c.1, h⟩, List.mem_attach _ _, rfl⟩
    fin_cases k <;> cases r <;> simp [restRun] at hc
    · exact .inl (hmem (by simp [restRun, hc]))
    · exact .inr (hmem (by simp [restRun, hc]))
  · simpa [RestKind.first] using across_restEnd_lt RestKind.middle back a
  · have e : c.1 = .inl (.inr (.inr false)) := by simpa [restRun] using hrun hc
    rw [e]
    exact ⟨hO.1, fun j => (across_middle back (a, j)).1⟩
  · have e : c.1 = .inl (.inr (.inr true)) := by simpa [restRun] using hrun hc
    rw [e]
    exact ⟨hO.2, fun j => (across_middle back (a, j)).2⟩

/-- **A band of a side of a flip at rest has the rows of its blocks.** -/
theorem exists_pos_hasBandRows_rest (s : RestKind n) (back a : Bool) (hs : s.home ≠ 0) {ε : ℝ}
    (hε : 0 ≤ ε) (hε' : ε * peak n ≤ 1 / 10) (O : ℂ) :
    ∃ δ > 0, HasBandRows O (∑ e, classWeight (flipLevel (restFlip s back)) ε e • restEnd s back e)
      (fun c => restEnd s back (a, c)) (fun c : RestSpectator s => restPoint s c.1)
      (restDepth s back a)
      (flatMap' (blockPoints (spectatorRun s))
        (bif a then restBandBlocks s back a true else restBandBlocks s back a false))
      (flatMap' (blockPoints (spectatorRun s))
        (bif a then restBandBlocks s back a false else restBandBlocks s back a true)) δ := by
  obtain ⟨hh, hl, hnext, hfirst⟩ := restBand_spec s back a
  have hbend := fun c => isBend_rest s back hs hε hε' c
  rw [← hh] at hbend
  have h := (isRuns_rest s back).exists_pos_hasBandRows (leg := fun j => (a, j)) hbend
    (fun j => (hl j).symm) hnext hfirst (across_restEnd_lt s back a) O
  cases a <;> exact h

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

namespace RibbonGraphB.Diagram

open DefectTQFT.SurgeryHQFT.OpenBook.Cell (restBandBlocks restBandWord braidList_restBandWord
  middleBlocks)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {n : ℕ}

/-- **A band of a transfer at rest**, for paths near enough the segments.  The share along the
legs is `σ` except within `δ` of the ends, where each has its own, and `q` is the share of the
shift of the middle; the middle is at `O`. -/
theorem exists_pos_restBand (s : RestKind n) (back a : Bool) (hs : s.home ≠ 0) {ε : ℝ}
    (hε : 0 ≤ ε) (hε' : ε * peak n ≤ 1 / 10) (O : ℂ) :
    ∃ δ > 0, ∀ {A B : Boundary C} {D : Diagram A B} {lo hi : ℝ}
      {β : Bool ⊕ RestSpectator s → Branch D} {S : PageScreen} (σ q : ℝ → ℝ),
      D.IsCoveredBy lo hi β → lo < hi → (∀ x, (β x).bottom < lo ∧ hi < (β x).top) →
      (∀ c, ∀ y ∈ unitSquare, (D.plaque c y).2.2 ∉ Icc lo hi) →
      (∀ c, ∀ t ∈ Icc (β (.inl c)).start (β (.inl c)).stop,
        (β (.inl c)).height t ∈ Icc lo hi → ∃ τ ∈ Ioc (0 : ℝ) 1,
          (τ = σ ((β (.inl c)).height t) ∨
            1 - δ ≤ τ ∧ 1 - δ ≤ σ ((β (.inl c)).height t)) ∧
          |q ((β (.inl c)).height t) - (1 - τ)| ≤ δ ∧
          D.strand (β (.inl c)).ribbon t =
            S.point (bendPath O
              (∑ e, classWeight (flipLevel (restFlip s back)) ε e • restEnd s back e)
              (restEnd s back (a, c)) τ (q ((β (.inl c)).height t))) ((β (.inl c)).height t)) →
      (∀ c, ∀ t ∈ Icc (β (.inr c)).start (β (.inr c)).stop,
        (β (.inr c)).height t ∈ Icc lo hi →
          D.strand (β (.inr c)).ribbon t = S.point (restPoint s c.1) ((β (.inr c)).height t)) →
      σ (bif a then hi else lo) ≤ δ → 1 - δ ≤ σ (bif a then lo else hi) →
      ∃ (hP : D.IsRowOf lo
          (β ∘ (flatMap' (blockPoints (spectatorRun s)) (restBandBlocks s back a false)).get))
        (hQ : D.IsRowOf hi
          (β ∘ (flatMap' (blockPoints (spectatorRun s)) (restBandBlocks s back a true)).get)),
        (∀ W L, HasBlockValue hθ D W L (branchFactors β (blockPoints (spectatorRun s))) hP.row
          hQ.row (braidTo (fun y => listObj signedObj
            (branchFactors β (blockPoints (spectatorRun s)) y)) (restBandWord s back a)
            (braidList_restBandWord s back a))) ∧
        ∃ g : ℝ × ℝ, lo < g.1 ∧ g.1 < g.2 ∧ g.2 < hi ∧ ∀ r r', ∀ t ∈ Icc (0 : ℝ) 1,
          ∀ t' ∈ Icc (0 : ℝ) 1, (D.strand r t).2 = (D.strand r' t').2 → (r, t) ≠ (r', t') →
            (D.strand r t).2.2 ∈ Icc lo hi → (D.strand r t).2.2 ∈ Ioo g.1 g.2 := by
  obtain ⟨δ₀, hδ₀, h⟩ :=
    OpenBook.Cell.exists_pos_hasBandRows_rest s back a hs hε hε' O
  refine ⟨min δ₀ (1 / 3), lt_min hδ₀ (by norm_num), ?_⟩
  intro A B D lo hi β S σ q hcov hlt hspan hc hleg hrest hin hout
  obtain ⟨-, -, hnext, hfirst⟩ := OpenBook.Cell.restBand_spec s back a
  refine exists_slab_of_bandRows a ?_ (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
    ((OpenBook.Cell.isRuns_rest s back).mem_points _ _) (braidList_restBandWord s back a)
    ((OpenBook.Cell.isRuns_rest s back).isLayered_bandWord a hnext hfirst) σ q hcov hlt hspan hc
    hleg hrest hin hout
  have h' := h.mono (min_le_left δ₀ (1 / 3 : ℝ))
  cases a <;> exact h'

/-- **A band of the middle flip**, for paths near enough the segments, has no crossing. -/
theorem exists_pos_middleBand (back a : Bool) {μ : Bool × Bool → ℝ} (h₀ : ∀ e, 0 ≤ μ e)
    (h₁ : ∑ e, μ e = 1) (O : ℂ) :
    ∃ δ > 0, ∀ {A B : Boundary C} {D : Diagram A B} {lo hi : ℝ}
      {β : Bool ⊕ RestSpectator RestKind.middle → Branch D} {S : PageScreen} (σ q : ℝ → ℝ),
      D.IsCoveredBy lo hi β → lo < hi → (∀ x, (β x).bottom < lo ∧ hi < (β x).top) →
      (∀ c, ∀ y ∈ unitSquare, (D.plaque c y).2.2 ∉ Icc lo hi) →
      (∀ c, ∀ t ∈ Icc (β (.inl c)).start (β (.inl c)).stop,
        (β (.inl c)).height t ∈ Icc lo hi → ∃ τ ∈ Ioc (0 : ℝ) 1,
          (τ = σ ((β (.inl c)).height t) ∨
            1 - δ ≤ τ ∧ 1 - δ ≤ σ ((β (.inl c)).height t)) ∧
          |q ((β (.inl c)).height t) - (1 - τ)| ≤ δ ∧
          D.strand (β (.inl c)).ribbon t =
            S.point (bendPath O (∑ e, μ e • restEnd RestKind.middle back e)
              (restEnd RestKind.middle back (a, c)) τ (q ((β (.inl c)).height t)))
              ((β (.inl c)).height t)) →
      (∀ c, ∀ t ∈ Icc (β (.inr c)).start (β (.inr c)).stop,
        (β (.inr c)).height t ∈ Icc lo hi →
          D.strand (β (.inr c)).ribbon t =
            S.point (restPoint RestKind.middle c.1) ((β (.inr c)).height t)) →
      σ (bif a then hi else lo) ≤ δ → 1 - δ ≤ σ (bif a then lo else hi) →
      ∃ (hP : D.IsRowOf lo
          (β ∘ (flatMap' (blockPoints (spectatorRun RestKind.middle)) middleBlocks).get))
        (hQ : D.IsRowOf hi
          (β ∘ (flatMap' (blockPoints (spectatorRun RestKind.middle)) middleBlocks).get)),
        (∀ W L, HasBlockValue hθ D W L (branchFactors β (blockPoints (spectatorRun RestKind.middle)))
          hP.row hQ.row (braidTo (fun y => listObj signedObj
            (branchFactors β (blockPoints (spectatorRun RestKind.middle)) y)) []
            (rfl : braidList [] middleBlocks = middleBlocks))) ∧
        ∃ g : ℝ × ℝ, lo < g.1 ∧ g.1 < g.2 ∧ g.2 < hi ∧ ∀ r r', ∀ t ∈ Icc (0 : ℝ) 1,
          ∀ t' ∈ Icc (0 : ℝ) 1, (D.strand r t).2 = (D.strand r' t').2 → (r, t) ≠ (r', t') →
            (D.strand r t).2.2 ∈ Icc lo hi → (D.strand r t).2.2 ∈ Ioo g.1 g.2 := by
  obtain ⟨δ₀, hδ₀, h⟩ := OpenBook.Cell.exists_pos_hasBandRows_middle back a h₀ h₁ O
  refine ⟨min δ₀ (1 / 3), lt_min hδ₀ (by norm_num), ?_⟩
  intro A B D lo hi β S σ q hcov hlt hspan hc hleg hrest hin hout
  refine exists_slab_of_bandRows (d := fun _ => 0) (w := []) (Vlo := middleBlocks)
    (Vhi := middleBlocks) a ?_ (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
    ((OpenBook.Cell.isRuns_rest RestKind.middle back).mem_points _ _) rfl rfl σ q hcov hlt hspan
    hc hleg hrest hin hout
  have h' := h.mono (min_le_left δ₀ (1 / 3 : ℝ))
  cases a <;> exact h'

end RibbonGraphB.Diagram

end
