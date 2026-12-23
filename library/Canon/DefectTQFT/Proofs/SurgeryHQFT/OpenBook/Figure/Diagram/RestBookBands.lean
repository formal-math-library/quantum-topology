/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BandBranches
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookBand
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.RestBands
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.RestTetra
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.BraidSlabs

/-!
# The bands and stretches of the windows at rest of a book

When the moves of a book are chosen within a small enough slack, the band on either side of a
window at rest has the rows and the word of the transfer of its kind, and a window with its
double points.  Between two windows at rest all stands still, so this stretch is the empty word
and has no double point.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.restWindow_spec`: the ends and bystanders at rest.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.centres_restStretch`: at rest the slots stand still.
* `RibbonGraphB.Diagram.exists_pos_restBookBand`, `exists_pos_middleBookBand`: the bands.
* `RibbonGraphB.Diagram.exists_restBookStretch`: the stretches.
-/

open CategoryTheory MonoidalCategory Autonomous Set Function
open TangleB.RibbonCat
open DefectTQFT.SurgeryHQFT
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.BendTransfer (across bendPath blockPoints)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookFlips bookWord bookSchedule staticFlips number
  after rowTable classWeight bendShare bendShare_pos bendShare_mul_peak pageScreen)

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell


variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Fin (bookFlips w).length} {s : RestKind n}
  {back : Bool}

/-- The strand of a spectator of a flip at rest. -/
abbrev restStrandIndex (c : RestStrand n) : Fin (4 * (n + 1)) ⊕ Fin n :=
  Sum.map (number n) id c

/-- **A window at rest**: its legs end at the ends of its kind, its middle moves to their mean,
and its bystanders are the spectators of the kind, each at its point. -/
theorem restWindow_spec (hm : (staticFlips n)[k.1]? = some (restFlip s back)) :
    (bookFlips w)[k.1] = restFlip s back ∧
      (∀ e, legEnd (bookSchedule w) k (flipFace (bookFlips w)[k.1].order e) = restEnd s back e) ∧
      windowMean w k =
        ∑ e, classWeight (flipLevel (restFlip s back)) (bendShare n) e • restEnd s back e ∧
      ∃ g : RestSpectator s → Bystander w k, Surjective g ∧
        ∀ c, (g c).1 = restStrandIndex c.1 ∧ windowPlace w k (g c).1 = restPoint s c.1 := by
  obtain ⟨hk, hf⟩ := List.getElem?_eq_some_iff.1 hm
  obtain ⟨s', back', hf', hx⟩ := exists_restStage hk
  obtain ⟨rfl, rfl⟩ := DefectTQFT.BookPage.restFlip_injective (hf.symm.trans hf')
  have hget : (bookFlips w)[k.1] = restFlip s back := (List.getElem_append_left hk).trans hf
  have hc := depth_restWindow (w := w) hk
  have hend : ∀ e, legEnd (bookSchedule w) k (flipFace (bookFlips w)[k.1].order e) =
      restEnd s back e := fun e => by
    rw [legEnd_flipFace, hc, hget]
    rfl
  refine ⟨hget, hend, ?_, ?_⟩
  · rw [windowMean, bookWeight, sum_faceWeight_smul, hget]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← hget, hend, hget]
  · have hpair : ∀ b, (bookFlips w)[k.1].pair b = s.flip.pair b := fun b => by
      rw [hget]
      cases back <;> rfl
    refine ⟨fun c => ⟨restStrandIndex c.1, fun b e => ?_⟩, ?_, fun c => ⟨rfl, ?_⟩⟩
    · obtain ⟨x | i, hc⟩ := c
      · exact hc b x rfl ((hpair b).symm.trans (Sum.inl_injective e).symm)
      · exact Sum.inr_ne_inl e
    · rintro ⟨i | i, hi⟩
      · obtain ⟨x, rfl⟩ := (number n).surjective i
        exact ⟨⟨.inl x, fun b y hy e => hi b (by
          rw [hpair, e, Sum.inl_injective hy])⟩, rfl⟩
      · exact ⟨⟨.inr i, fun _ _ h => by simp at h⟩, rfl⟩
    · obtain ⟨x | i, hx'⟩ := c
      · rw [windowPlace]
        show centroid _ _ = _
        rw [hc, show (bookFlips w).take k.1 = (staticFlips n).take k.1 from
          List.take_append_of_le_length hk.le, hx x fun b => hx' b x rfl]
        rfl
      · rw [windowPlace]
        show Model.centres _ _ i = _
        rw [hc]
        rfl

/-- **Between windows at rest the slots stand still.** -/
theorem centres_restStretch {j : ℕ} (hj : j < (staticFlips n).length) {t : ℝ}
    (ht : |((bookFlips w).length : ℝ) * t - j| ≤ 9 / 20) :
    (Model.centres (bookWord w) ∘ (bookSchedule w).time) t = Stages.slots n := by
  obtain ⟨h₀, h₁⟩ := abs_le.1 ht
  have hjF : j ≤ (bookFlips w).length := by
    simp only [bookFlips, List.length_append]
    omega
  show Model.centres (bookWord w) (Stages.staircase _ (bookSchedule w).depth t) = _
  rw [Stages.staircase_of_inSpan hjF ⟨Or.inr (by linarith), Or.inr (by linarith)⟩]
  show Model.centres (bookWord w) (Stages.wordDepth (bookWord w) (j - (staticFlips n).length) + _ *
    (Stages.wordDepth (bookWord w) (j + 1 - (staticFlips n).length) -
      Stages.wordDepth (bookWord w) (j - (staticFlips n).length))) = _
  rw [Nat.sub_eq_zero_of_le hj.le, Nat.sub_eq_zero_of_le hj, Stages.wordDepth_zero, sub_self,
    mul_zero, add_zero]
  exact funext fun i => Braid.strand_zero _ i

/-- The places beside a window at rest, on the side after the flip. -/
abbrev restSidePlace (s : RestKind n) (back : Bool) : Bool ⊕ RestSpectator s → ℂ :=
  Sum.elim (fun c => restEnd s back (true, c)) fun c => restPoint s c.1

/-- **After a flip at rest the strands stand apart across.** -/
theorem exists_restOrder (s : RestKind n) (back : Bool) :
    ∃ l : List (Bool ⊕ RestSpectator s), (∀ x, x ∈ l) ∧
      l.Pairwise fun x y => across (restSidePlace s back x) < across (restSidePlace s back y) := by
  have key : ∀ {O O' : ℂ} {d : Bool ⊕ RestSpectator s → ℕ} {Vin Vout} {δ : ℝ}, 0 < δ →
      BendTransfer.HasBandRows O O' (fun c => restEnd s back (true, c))
        (fun c : RestSpectator s => restPoint s c.1) d Vin Vout δ →
      Vout.Pairwise fun x y =>
        across (restSidePlace s back x) < across (restSidePlace s back y) := by
    intro O O' d Vin Vout δ hδ h
    have e : ∀ x, BendTransfer.bendRow O O' (fun c => restEnd s back (true, c))
        (fun c : RestSpectator s => restPoint s c.1) (fun _ => 1) 0 x = restSidePlace s back x := by
      rintro (c | c) <;> simp [BendTransfer.bendRow, bendPath]
    have h' := (h (fun _ => 1) 0 (fun _ => ⟨⟨one_pos, le_rfl⟩, by simp [hδ.le]⟩)
      fun _ _ => Or.inl rfl).2.2 fun _ => by linarith
    simpa only [e] using h'
  by_cases hs : s.home = 0
  · cases s with
    | middle =>
      obtain ⟨δ, hδ, h⟩ := exists_pos_hasBandRows_middle back true
        (μ := fun _ => 1 / 4) (fun _ => by norm_num) (by norm_num [Fintype.sum_prod_type]) 0
      exact ⟨_, (isRuns_rest RestKind.middle back).mem_points _ _, key hδ h⟩
    | _ => simp [RestKind.home] at hs
  · obtain ⟨δ, hδ, h⟩ := exists_pos_hasBandRows_rest s back true hs (bendShare_pos n).le
      (bendShare_mul_peak n) 0
    exact ⟨_, (isRuns_rest s back).mem_points _ _, key hδ h⟩

variable {sh : BookShears w} {slack : ℝ} {C : BookChoices sh slack}

/-- The branches of a band of a window at rest, on the paths of the bend. -/
theorem BookScene.exists_restBranches (E : BookScene C)
    (hm : (staticFlips n)[k.1]? = some (restFlip s back)) {P : WindowPlan}
    (hP : HasPlannedLines (sh.forms k) (sh.line k) P) {δ : ℝ} (hδ : 20 * slack ≤ δ)
    {C' : Type u} [Category.{v} C'] [MonoidalCategory C'] [RightRigidCategory C']
    {A B : RibbonGraphB.Boundary C'} {D : RibbonGraphB.Diagram A B} (Q : D.ShowsPieces E.curve)
    (hann : ∀ r, D.graph.annular r = false) {side : Bool} {lo hi : ℝ}
    (hinner : (bif side then hi else lo) = timeHeight E.margin
      ((k.1 + 1 / 2) / (bookFlips w).length + RibbonGraphB.outward side * (C.edge k * C.range)))
    (houter : (bif side then lo else hi) = timeHeight E.margin
      ((k.1 + 1 / 2) / (bookFlips w).length +
        RibbonGraphB.outward side * (1 / (20 * (bookFlips w).length)))) :
    let σ := screenShare E.margin (bookFlips w).length k
    let S := pageScreen n E.depthShift
    lo < hi ∧ σ (bif side then hi else lo) ≤ δ ∧ 1 - δ ≤ σ (bif side then lo else hi) ∧
    ∃ β : Bool ⊕ RestSpectator s → D.Branch,
      D.IsCoveredBy lo hi β ∧ (∀ x, (β x).bottom < lo ∧ hi < (β x).top) ∧
      (∀ c, let p := Sum.inl (k, flipFace (bookFlips w)[k.1].order (side, c))
        (β (.inl c)).ribbon = Q.ribbon p ∧
          ∀ u ∈ Icc (0 : ℝ) 1, (E.curve p u).2.2 ∈ Icc lo hi →
            Q.time p u ∈ Icc (β (.inl c)).start (β (.inl c)).stop) ∧
      (∀ c : RestSpectator s, ∃ a b, (β (.inr c)).Follows (stagePath (bookSchedule w) E.margin
        (C.correct E.margin E.seamTime E.seamRoom E.saturation) k.1 (restStrandIndex c.1)) a b) ∧
      (∀ c, ∀ t ∈ Icc (β (.inl c)).start (β (.inl c)).stop,
        (β (.inl c)).height t ∈ Icc lo hi → ∃ τ ∈ Ioc (0 : ℝ) 1,
          (τ = σ ((β (.inl c)).height t) ∨
            1 - δ ≤ τ ∧ 1 - δ ≤ σ ((β (.inl c)).height t)) ∧
          |Real.bendProfile C.corner (σ ((β (.inl c)).height t)) - (1 - τ)| ≤ δ ∧
          D.strand (β (.inl c)).ribbon t =
            S.point (bendPath (place (quadCorner (bookSchedule w) k) 0)
              (∑ e, classWeight (flipLevel (restFlip s back)) (bendShare n) e • restEnd s back e)
              (restEnd s back (side, c)) τ
              (Real.bendProfile C.corner (σ ((β (.inl c)).height t)))) ((β (.inl c)).height t)) ∧
      ∀ c : RestSpectator s, ∀ t ∈ Icc (β (.inr c)).start (β (.inr c)).stop,
        (β (.inr c)).height t ∈ Icc lo hi →
          D.strand (β (.inr c)).ribbon t = S.point (restPoint s c.1) ((β (.inr c)).height t) := by
  intro σ S
  obtain ⟨-, hend, hmean, g, hg, hgc⟩ := restWindow_spec (w := w) hm
  obtain ⟨hlt, hband⟩ := E.band_time hinner houter
  obtain ⟨hin, hout⟩ := C.screenShare_ends E.margin_lt_half hδ hinner houter
  obtain ⟨β₀, hcov, hspan, hrib, hfol, hleg, hrest⟩ :=
    E.exists_bandBranches hP Q hann hinner houter
  have hface : ∀ c, DualModel.isUpper ((bookFlips w)[k.1].order.symm
      (flipFace (bookFlips w)[k.1].order (side, c))) = side := fun c => by
    cases side <;> cases c <;> simp [flipFace, lowerFace, upperFace, DualModel.isUpper]
  refine ⟨hlt, hin, hout, β₀ ∘ Sum.map id g, fun r t ht hz => ?_, fun x => hspan _, hrib,
    fun c => ?_, fun c t ht hz => ?_, fun c t ht hz => ?_⟩
  · obtain ⟨i, hi⟩ := hcov r t ht hz
    obtain ⟨i, rfl⟩ := (surjective_id.sumMap hg) i
    exact ⟨i, hi⟩
  · obtain ⟨a, b, h⟩ := hfol (g c)
    rw [(hgc c).1] at h
    exact ⟨a, b, h⟩
  · change (β₀ (.inl c)).height t ∈ _ at hz
    obtain ⟨q, hq, hcase⟩ := hleg c t ht hz
    have hz' : (β₀ (.inl c)).height t = timeHeight E.margin ((C.move k).apply 1 q).2.2 := by
      rw [RibbonGraphB.Diagram.Branch.height, hq]
      rfl
    obtain ⟨h₁, h₂, -, -⟩ := hband _ hz
    rw [hz', screenTime_of_height (t := ((C.move k).apply 1 q).2.2) E.one_sub_pos.ne' rfl] at h₁ h₂
    obtain ⟨τ, hτ, hor, hnear, he⟩ := C.exists_bendPath_band E.margin_lt_half E.depthShift hδ _
      (hface c) hcase (h₁.trans ((le_abs_self _).trans_eq
        (by rw [abs_mul, DualModel.abs_outward, one_mul])))
    rw [hend, hmean] at he
    simp only [Function.comp_apply, Sum.map_inl, id_eq]
    rw [hz']
    exact ⟨τ, hτ, hor, hnear, hq.trans he⟩
  · obtain ⟨r, hr⟩ := hrest (g c) t ht hz
    simp only [Function.comp_apply, Sum.map_inr]
    rw [RibbonGraphB.Diagram.Branch.height, hr, (hgc c).2]
    exact Stages.pageScreen_point n _ _ _ _

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

namespace RibbonGraphB.Diagram

open DefectTQFT.SurgeryHQFT.OpenBook.Cell

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {n : ℕ}

/-- **The bands beside a window at rest of a book**, for moves within a small slack. -/
theorem exists_pos_restBookBand (w : List (Fin (n - 1) × Bool))
    {k : Fin (bookFlips w).length} {s : RestKind n} {back : Bool}
    (hm : (staticFlips n)[k.1]? = some (restFlip s back)) (hs : s.home ≠ 0) (side : Bool) :
    ∃ δ > 0, ∀ {sh : BookShears w} {slack : ℝ} {M : BookChoices sh slack} (E : BookScene M),
      slack ≤ δ → ∀ {P : WindowPlan}, HasPlannedLines (sh.forms k) (sh.line k) P →
      ∀ {A B : Boundary C} {D : Diagram A B} (Q : D.ShowsPieces E.curve)
        {K : Fin (bookFlips w).length → Fin D.graph.coupons} {lo hi : ℝ},
      (∀ r, D.graph.annular r = false) → Surjective K →
      (∀ m, D.plaque (K m) = shownPlaque (Model.centres (bookWord w) ∘ (bookSchedule w).time)
        (bookFlips w) M.straighten E.map m) →
      (bif side then hi else lo) = timeHeight E.margin
        ((k.1 + 1 / 2) / (bookFlips w).length + outward side * (M.edge k * M.range)) →
      (bif side then lo else hi) = timeHeight E.margin
        ((k.1 + 1 / 2) / (bookFlips w).length +
          outward side * (1 / (20 * (bookFlips w).length))) →
      ∃ β : Bool ⊕ RestSpectator s → Branch D,
        (∀ c, let p := Sum.inl (k, flipFace (bookFlips w)[k.1].order (side, c))
          (β (.inl c)).ribbon = Q.ribbon p ∧
            ∀ u ∈ Icc (0 : ℝ) 1, (E.curve p u).2.2 ∈ Icc lo hi →
              Q.time p u ∈ Icc (β (.inl c)).start (β (.inl c)).stop) ∧
        (∀ c : RestSpectator s, ∃ a b, (β (.inr c)).Follows (stagePath (bookSchedule w) E.margin
          (M.correct E.margin E.seamTime E.seamRoom E.saturation) k.1 (restStrandIndex c.1)) a b) ∧
        ∃ (hP : D.IsRowOf lo
            (β ∘ (flatMap' (blockPoints (spectatorRun s)) (restBandBlocks s back side false)).get))
          (hQ : D.IsRowOf hi
            (β ∘ (flatMap' (blockPoints (spectatorRun s)) (restBandBlocks s back side true)).get)),
          (∀ W L, HasBlockValue hθ D W L (branchFactors β (blockPoints (spectatorRun s))) hP.row
            hQ.row (braidTo (fun y => listObj signedObj
              (branchFactors β (blockPoints (spectatorRun s)) y)) (restBandWord s back side)
              (braidList_restBandWord s back side))) ∧
          ∃ g : ℝ × ℝ, lo < g.1 ∧ g.1 < g.2 ∧ g.2 < hi ∧ ∀ r r', ∀ t ∈ Icc (0 : ℝ) 1,
            ∀ t' ∈ Icc (0 : ℝ) 1, (D.strand r t).2 = (D.strand r' t').2 → (r, t) ≠ (r', t') →
              (D.strand r t).2.2 ∈ Icc lo hi → (D.strand r t).2.2 ∈ Ioo g.1 g.2 := by
  obtain ⟨δ, hδ, hband⟩ := exists_pos_restBand (hθ := hθ) s back side hs (bendShare_pos n).le
    (bendShare_mul_peak n) (place (quadCorner (bookSchedule w) k) 0)
  refine ⟨δ / 20, by positivity, ?_⟩
  intro sh slack M E hslack P hP A B D Q K lo hi hann hK hplaque hinner houter
  obtain ⟨hlt, hin, hout, β, hcov, hspan, hrib, hfol, hleg, hrest⟩ :=
    E.exists_restBranches hm hP (δ := δ) (by linarith) Q hann hinner houter
  exact ⟨β, hrib, hfol, hband (S := pageScreen n E.depthShift)
    (screenShare E.margin (bookFlips w).length k)
    (fun z => Real.bendProfile M.corner (screenShare E.margin (bookFlips w).length k z))
    hcov hlt hspan (E.plaque_notMem_band hK hplaque hinner houter) hleg hrest hin hout⟩

/-- **The bands beside the middle window of a book without slots**, for moves within a small
slack, have no crossing. -/
theorem exists_pos_middleBookBand (w : List (Fin (0 - 1) × Bool))
    {k : Fin (bookFlips w).length} {back : Bool}
    (hm : (staticFlips 0)[k.1]? = some (restFlip RestKind.middle back)) (side : Bool) :
    ∃ δ > 0, ∀ {sh : BookShears w} {slack : ℝ} {M : BookChoices sh slack} (E : BookScene M),
      slack ≤ δ → ∀ {P : WindowPlan}, HasPlannedLines (sh.forms k) (sh.line k) P →
      ∀ {A B : Boundary C} {D : Diagram A B} (Q : D.ShowsPieces E.curve)
        {K : Fin (bookFlips w).length → Fin D.graph.coupons} {lo hi : ℝ},
      (∀ r, D.graph.annular r = false) → Surjective K →
      (∀ m, D.plaque (K m) = shownPlaque (Model.centres (bookWord w) ∘ (bookSchedule w).time)
        (bookFlips w) M.straighten E.map m) →
      (bif side then hi else lo) = timeHeight E.margin
        ((k.1 + 1 / 2) / (bookFlips w).length + outward side * (M.edge k * M.range)) →
      (bif side then lo else hi) = timeHeight E.margin
        ((k.1 + 1 / 2) / (bookFlips w).length +
          outward side * (1 / (20 * (bookFlips w).length))) →
      ∃ β : Bool ⊕ RestSpectator RestKind.middle → Branch D,
        (∀ c, let p := Sum.inl (k, flipFace (bookFlips w)[k.1].order (side, c))
          (β (.inl c)).ribbon = Q.ribbon p ∧
            ∀ u ∈ Icc (0 : ℝ) 1, (E.curve p u).2.2 ∈ Icc lo hi →
              Q.time p u ∈ Icc (β (.inl c)).start (β (.inl c)).stop) ∧
        (∀ c : RestSpectator RestKind.middle, ∃ a b, (β (.inr c)).Follows
          (stagePath (bookSchedule w) E.margin
            (M.correct E.margin E.seamTime E.seamRoom E.saturation) k.1 (restStrandIndex c.1))
            a b) ∧
        ∃ (hP : D.IsRowOf lo
            (β ∘ (flatMap' (blockPoints (spectatorRun RestKind.middle)) middleBlocks).get))
          (hQ : D.IsRowOf hi
            (β ∘ (flatMap' (blockPoints (spectatorRun RestKind.middle)) middleBlocks).get)),
          (∀ W L, HasBlockValue hθ D W L
            (branchFactors β (blockPoints (spectatorRun RestKind.middle))) hP.row hQ.row
            (braidTo (fun y => listObj signedObj
              (branchFactors β (blockPoints (spectatorRun RestKind.middle)) y)) []
              (rfl : braidList [] middleBlocks = middleBlocks))) ∧
          ∃ g : ℝ × ℝ, lo < g.1 ∧ g.1 < g.2 ∧ g.2 < hi ∧ ∀ r r', ∀ t ∈ Icc (0 : ℝ) 1,
            ∀ t' ∈ Icc (0 : ℝ) 1, (D.strand r t).2 = (D.strand r' t').2 → (r, t) ≠ (r', t') →
              (D.strand r t).2.2 ∈ Icc lo hi → (D.strand r t).2.2 ∈ Ioo g.1 g.2 := by
  obtain ⟨δ, hδ, hband⟩ := exists_pos_middleBand (hθ := hθ) back side
    (Stages.classWeight_nonneg (flipLevel (restFlip RestKind.middle back)) (bendShare_pos 0).le
      (Stages.bendShare_le 0)) (Stages.sum_classWeight _ _)
    (place (quadCorner (bookSchedule w) k) 0)
  refine ⟨δ / 20, by positivity, ?_⟩
  intro sh slack M E hslack P hP A B D Q K lo hi hann hK hplaque hinner houter
  obtain ⟨hlt, hin, hout, β, hcov, hspan, hrib, hfol, hleg, hrest⟩ :=
    E.exists_restBranches hm hP (δ := δ) (by linarith) Q hann hinner houter
  exact ⟨β, hrib, hfol, hband (S := pageScreen 0 E.depthShift)
    (screenShare E.margin (bookFlips w).length k)
    (fun z => Real.bendProfile M.corner (screenShare E.margin (bookFlips w).length k z))
    hcov hlt hspan (E.plaque_notMem_band hK hplaque hinner houter) hleg hrest hin hout⟩

/-- **The stretch after a window at rest, up to the next one, shows the empty word** and has no
double point. -/
theorem exists_restBookStretch {w : List (Fin (n - 1) × Bool)} {k : Fin (bookFlips w).length}
    {s : RestKind n} {back : Bool} (hm : (staticFlips n)[k.1]? = some (restFlip s back))
    (hnext : k.1 + 1 < (staticFlips n).length)
    {sh : BookShears w} {slack : ℝ} {M : BookChoices sh slack} (E : BookScene M)
    {A B : Boundary C} {D : Diagram A B} (Q : D.ShowsPieces E.curve)
    (hann : ∀ r, D.graph.annular r = false)
    {K : Fin (bookFlips w).length → Fin D.graph.coupons} (hK : Surjective K)
    (hplaque : ∀ m, D.plaque (K m) = shownPlaque
      (Model.centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w) M.straighten E.map m)
    {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (hhi : hi < 1)
    (hband : ∀ z ∈ Icc lo hi, |((bookFlips w).length : ℝ) *
      Coordinates.screenTime E.margin (axisPoint z) - (k.1 + 1 : ℕ)| ≤ 9 / 20) :
    ∃ P R : D.Row, P.height = lo ∧ R.height = hi ∧
      P.word.length = Fintype.card (Fin (4 * (n + 1)) ⊕ Fin n) ∧
      (∀ W L, HasBraidValue hθ D W L [] P R) ∧
      ∀ r r', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
        (D.strand r t).2 = (D.strand r' t').2 → (r, t) ≠ (r', t') →
          (D.strand r t).2.2 ∉ Icc lo hi := by
  classical
  obtain ⟨hget, hend, -, g, hg, hgc⟩ := restWindow_spec (w := w) hm
  obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.1 hm
  have hkF : k.1 + 1 ≤ (bookFlips w).length := k.isLt
  obtain ⟨β, a, b, -, -, ha, hb, hfol, hcov⟩ :=
    E.isShownBook.exists_stageBranches Q hann hkF hlo.le hlt.le hhi.le hband
  set S := pageScreen n E.depthShift
  -- the strands after the flip
  set role : Bool ⊕ RestSpectator s → Fin (4 * (n + 1)) ⊕ Fin n :=
    Sum.elim (fun c => .inl ((bookFlips w)[k.1].pair c)) fun c => (g c).1 with hrole
  have hroleSurj : Surjective role := fun x => by
    by_cases hx : IsBystander w k x
    · obtain ⟨c, hc⟩ := hg ⟨x, hx⟩
      exact ⟨.inr c, congrArg Subtype.val hc⟩
    · obtain ⟨c, rfl⟩ := not_forall_not.1 hx
      exact ⟨.inl c, rfl⟩
  have hv := valid_flip (bookSchedule w) k
  have hafter := Stages.Schedule.after_take_succ (T := rowTable n) (l := bookFlips w) k.isLt
  have hplace : ∀ x, ∀ z ∈ Icc lo hi,
      stagePlace (bookSchedule w) (k.1 + 1) (role x)
        (Coordinates.screenTime E.margin (axisPoint z)) = restSidePlace s back x := by
    intro x z hz
    have hc := centres_restStretch (w := w) hnext (hband z hz)
    rcases x with c | c
    · show centroid _ (after (rowTable n) ((bookFlips w).take (k.1 + 1)) _) = restEnd s back _
      rw [hc, hafter, Stages.Flip.apply_pair hv.pair_ne, ← hend, legEnd_flipFace,
        depth_restWindow hk]
      rfl
    · show stagePlace (bookSchedule w) (k.1 + 1) (g c).1 _ = restPoint s c.1
      rw [← (hgc c).2]
      rcases hgx : (g c).1 with i | i
      · have hi : ∀ b, (bookFlips w)[k.1].pair b ≠ i := fun b e =>
          (g c).2 b (by rw [hgx, e])
        rw [windowPlace]
        show centroid _ (after (rowTable n) ((bookFlips w).take (k.1 + 1)) i) = centroid _ _
        rw [hc, hafter, Stages.Flip.apply_of_ne _ _ hi, depth_restWindow hk]
      · rw [windowPlace]
        show ((Model.centres (bookWord w) ∘ (bookSchedule w).time) _) i = _
        rw [hc]
        show _ = Model.centres (bookWord w) ((bookSchedule w).depth (k.1 + 1)) i
        rw [depth_restWindow hk]
  -- only the correction of the depth is seen
  have hshown : ∀ x, ∀ t ∈ Icc (β (role x)).start (β (role x)).stop,
      (β (role x)).height t ∈ Icc lo hi →
        D.strand (β (role x)).ribbon t =
          S.point (restSidePlace s back x) ((β (role x)).height t) := by
    intro x t ht hz
    obtain ⟨h₀, h₁⟩ := abs_le.1 (hband _ hz)
    push_cast at h₀ h₁
    rw [(hfol (role x)).strand_eq t ht, stagePath, hplace x _ hz]
    set z := (β (role x)).height t
    set T := Coordinates.screenTime E.margin (axisPoint z) with hT
    refine (Coordinates.flatScreen_of_still n E.margin _ _ _ _ _ _ _ _ _ _ E.seamRoom_pos
      E.seamTime_pos E.seamTime_le_quarter (Or.inl ?_)).trans ?_
    · rw [Coordinates.screenTime_screen n E.one_sub_pos.ne']
      show T ∈ _
      have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 k.pos
      have hε := E.seamTime_le
      rw [le_div_iff₀ (by positivity)] at hε
      have : ((k.1 : ℝ) + 1) + 1 ≤ (bookFlips w).length := by
        have : k.1 + 1 + 1 ≤ (bookFlips w).length := by
          simp only [bookFlips, List.length_append]
          omega
        exact_mod_cast this
      refine ⟨le_of_mul_le_mul_left ?_ hF, le_of_mul_le_mul_left ?_ hF⟩ <;>
        linarith [(Nat.cast_nonneg k.1 : (0 : ℝ) ≤ k.1)]
    · have e := Stages.pageScreen_point n E.depthShift E.margin (restSidePlace s back x) T
      have hzT : (Coordinates.screen n E.margin (toSpace (restSidePlace s back x) T)).2.2 = z := by
        show timeHeight E.margin T = z
        rw [timeHeight, div_eq_iff E.one_sub_pos.ne', hT]
        simp only [Coordinates.screenTime, axisPoint]
        ring
      rw [← hzT]
      exact e
  set β' : Bool ⊕ RestSpectator s → Branch D := β ∘ role
  have hcov' : D.IsCoveredBy lo hi β' := fun r t ht hz => by
    obtain ⟨i, hi⟩ := hcov r t ht hz
    obtain ⟨i, rfl⟩ := hroleSurj i
    exact ⟨i, hi⟩
  have hspan : ∀ x, (β' x).bottom < lo ∧ hi < (β' x).top := fun x => by
    simp only [β', Function.comp_apply, (hfol _).bottom_eq, (hfol _).top_eq]
    exact ⟨ha hlo, hb hhi⟩
  obtain ⟨l, hl, hord⟩ := exists_restOrder s back
  have hinj : ∀ x y, across (restSidePlace s back x) = across (restSidePlace s back y) → x = y :=
    fun x y e => by
      by_contra hne
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (hl x)
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (hl y)
      rcases lt_trichotomy i j with h | rfl | h
      · exact (List.pairwise_iff_getElem.1 hord i j hi hj h).ne e
      · exact hne rfl
      · exact (List.pairwise_iff_getElem.1 hord j i hj hi h).ne e.symm
  have hmem : ∀ x, x ∈ flatMap' (fun x => [x]) l := fun x => List.mem_flatMap.2 ⟨x, hl x, by simp⟩
  have hflat : flatMap' (fun x : Bool ⊕ RestSpectator s => [x]) l = l := by simp [flatMap']
  have hord' : (flatMap' (fun x => [x]) l).Pairwise fun x y =>
      across (restSidePlace s back x) < across (restSidePlace s back y) := by rwa [hflat]
  have hrow : ∀ z ∈ Icc lo hi, D.IsRowOf z (β' ∘ (flatMap' (fun x => [x]) l).get) := fun z hz =>
    IsCoveredBy.isRowOf_blocks (fun x => [x]) (path := fun x _ => restSidePlace s back x)
      (fun x => hshown x) hcov' hspan hz hmem hord'
  have hc : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc lo hi := by
    intro c q hq hz
    obtain ⟨m, rfl⟩ := hK c
    refine not_stretch_and_window (j := m.1) (hband _ hz) ?_
    rw [hplaque] at hz ⊢
    exact (E.plaque_time m hq).2
  refine ⟨(hrow lo (left_mem_Icc.2 hlt.le)).row, (hrow hi (right_mem_Icc.2 hlt.le)).row, rfl, rfl,
    ?_, fun W L => ?_, fun r r' t ht t' ht' e hne hz => ?_⟩
  · rw [IsRowOf.word_blocks]
    simp only [flatMap', List.length_flatMap, branchFactors, List.length_map,
      List.length_singleton, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
    rw [← Fintype.card_congr (Equiv.ofBijective role ⟨?_, hroleSurj⟩),
      ← List.toFinset_card_of_nodup (hord.imp fun h => fun e =>
        h.ne (congrArg (fun x => across (restSidePlace s back x)) e)),
      show l.toFinset = Finset.univ from Finset.eq_univ_of_forall fun x =>
        List.mem_toFinset.2 (hl x), Finset.card_univ]
    intro x y e
    refine hinj x y ?_
    have hz := left_mem_Icc.2 hlt.le
    rw [← hplace x lo hz, ← hplace y lo hz, e]
  · have h := (hasBlockValue_braid_of_page (hθ := hθ) (W := W) (L := L) (fun x => [x])
      (path := fun x _ => restSidePlace s back x) (fun x => hshown x) hcov' hspan hlt hc
      (w := []) (V := l) (V' := l) rfl (d := fun _ => 0) rfl (hrow lo (left_mem_Icc.2 hlt.le))
      (hrow hi (right_mem_Icc.2 hlt.le)) fun z _ x y e him => ?_).hasBraidValue
    · simpa [expandWord] using h
    · rw [hinj x y e] at him
      exact absurd him (lt_irrefl _)
  · obtain ⟨i, rfl, hti⟩ := hcov' r t ht hz
    obtain ⟨j, rfl, htj⟩ := hcov' r' t' ht' (by rw [← e]; exact hz)
    have hz' : (β' j).height t' ∈ Icc lo hi := by rw [Branch.height, ← e]; exact hz
    obtain ⟨hx, hh⟩ := (S.point_snd_eq_iff (z := restSidePlace s back i)
      (z' := restSidePlace s back j)).1 ((congrArg Prod.snd (hshown i t hti hz)).symm.trans
        (e.trans (congrArg Prod.snd (hshown j t' htj hz'))))
    obtain rfl := hinj i j hx
    exact hne (Prod.ext rfl ((β' i).injOn hti htj hh))

end RibbonGraphB.Diagram

end
