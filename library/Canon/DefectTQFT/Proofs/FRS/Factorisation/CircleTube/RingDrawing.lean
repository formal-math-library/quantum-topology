/-
The drawing of the picture of the ring in the column.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.RingBoxes
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.RingSegments
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.RingCore
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.RingMiddle
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.RingMiddleCore
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.RingStrands
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.PictureDiagram

/-!
# The drawing of the ring

The pull takes the picture of the sheet in the new tube, cut to the slab of the column, to eight
curves and five rectangles.  They are a picture of the ring, so they make a diagram on the graph
of the ring column, whose value is the cap with the coupon inside the ring, and this diagram draws
the picture.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.isRingPicture_ringPulled`: the curves are a picture of the ring.
* `DefectTQFT.FRS.exists_ringDrawing`: the drawing and its value.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Real Filter
open RibbonDiagramB (boundary)
open DefectTQFT.FrobeniusNetwork.Standard (up)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

open RibbonDiagramB (isCentred_boundary rowEval)

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C]

open Horseshoe in
/-- The picture of the ring read off from the curves of the drawing. -/
theorem isRingPicture_ringPulled {ε R l w : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R)
    (hRl : 32 * R ≤ l) (hlε : l ≤ ε / 64) (hw : 0 < w) (hwR : w < 3 / 5 * R) :
    IsRingPicture (ringPulled ε R l) (ringPulledSquare ε l w) (ringBoxPlace l w)
      (ringBoxLevel ε l) (columnAcross (π - 1 / 10)) (columnLevel ε (ε / 4 + 12 * R))
      (columnLevel ε (ε / 4)) := by
  obtain ⟨hbox, -, hlev, ⟨hP₀, hside⟩, -⟩ := ring_boxes hε hε1 hR hRl hlε hw hwR
  obtain ⟨hseg, hplace, hends, houter, -⟩ := ring_segments (w := w) hε hε1 hR hRl hlε
  obtain ⟨-, hline, ⟨-, -, hline1, -, -, -⟩, hend, htop, hzone, hanti, hturn, -⟩ :=
    ring_core hε hε1 hR hRl hlε hw
  obtain ⟨hm0, -⟩ := ringMiddle_ends hε hε1 hR hRl hlε
  have hcases : ∀ r : Fin 8, r ≠ 1 → r ≠ 3 → r = 0 ∨ r ∈ ([2, 4, 5, 6, 7] : List (Fin 8)) := by
    decide
  refine ⟨hbox, hP₀, hlev, hside, fun r h1 h3 s hs => ?_, fun r h1 h3 s hs => ?_,
    ⟨fun s hs => (hline s hs).2.2, hline1⟩, hplace,
    ⟨hends.1, (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hm0), hends.2⟩,
    fun s hs => ⟨(houter s hs).1, (houter s hs).2.1, (houter s hs).2.2.1, (houter s hs).2.2.2.1⟩,
    fun s hs => (houter s hs).2.2.2.2, hend, htop, hzone, hanti, hturn,
    ringMiddle_mem hε hε1 hR hRl hlε, ringMiddle_zone hε hε1 hR hRl hlε,
    ringMiddle_turn hε hε1 hR hRl hlε,
    ringMiddle_below_core hε1 hR hRl hlε, fun s hs t ht he =>
      ringMiddle_apart_core hε1 hR hRl hlε hs ht he⟩
  · rcases hcases r h1 h3 with rfl | h
    exacts [(hline s hs).1, ((hseg r h).2.2 s hs).1]
  · rcases hcases r h1 h3 with rfl | h
    exacts [(hline s hs).2.1, ((hseg r h).2.2 s hs).2.1]

open Horseshoe in
/-- **The drawing of the picture of the ring in the column, and its value.** -/
theorem exists_ringDrawing {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {A : C} [FrobeniusObj A]
    {ε R l ρ s w : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRl : 32 * R ≤ l)
    (hlε : l ≤ ε / 64) (hRρ : R ≤ ρ) (hρl : ρ ≤ l) (hs : s ∈ Ioo (0 : ℝ) (1 / 4)) (hw : 0 < w)
    (hwR : w < 3 / 5 * R) {V V' : C} (h : V ⟶ (V'ᘁ : C)) :
    ∃ d : Diagram (boundary (up V ⊗ up V')) (boundary (up A ⊗ up A)),
      (∀ c, ∀ q ∈ unitSquare, (d.plaque c q).1 = 1 / 2 ∧
        ∃ t : ℝ, 0 < t ∧ fderiv ℝ (d.plaque c) q (0, 1) = (0, 0, t)) ∧
      d.presentedVal hθ (isCentred_boundary _) (isCentred_boundary _) =
        (rowEval (up V ⊗ up V')).hom ≫ ringArch A (h ▷ V' ≫ ε_ V' (V'ᘁ : C)) ≫
          (rowEval (up A ⊗ up A)).inv ∧
      IsColumnDrawing ε (risingPull ε R)
        (ringPicture A h l R ρ s w (π + 12 * ε) (π + 16 * ε)) d := by
  have hpic := isRingPicture_ringPulled hε hε1 hR hRl hlε hw hwR
  obtain ⟨hbox, hboxcube, -, -, hlegs⟩ := ring_boxes hε hε1 hR hRl hlε hw hwR
  obtain ⟨hseg, -, -, -, h61, h6ν⟩ := ring_segments (w := w) hε hε1 hR hRl hlε
  obtain ⟨hcore, hline, ⟨h00, h10, -, h0ν, h1ν, h1still⟩, -, -, -, -, -, hlegs4⟩ :=
    ring_core hε hε1 hR hRl hlε hw
  obtain ⟨hmγ, hmν, hmind, k, hmomit⟩ := ringMiddle_curve hε hε1 hR hRl hlε
  obtain ⟨-, h31, -, -, h3ν, h3still⟩ := ringMiddle_ends hε hε1 hR hRl hlε
  have hcases : ∀ r : Fin 8, r ∈ ([0, 1] : List (Fin 8)) ∨ r = 3 ∨
      r ∈ ([2, 4, 5, 6, 7] : List (Fin 8)) := by decide
  have hγ : ∀ r, ContDiff ℝ ∞ (ringPulled ε R l r) := fun r => by
    rcases hcases r with h | rfl | h
    exacts [(hcore r h).1, hmγ, (hseg r h).1]
  have hlegs' : ∀ c top, ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (LegData ε R l w c top) (ringColumnLegs c top) xs := fun c => by
    rcases eq_or_ne c 4 with rfl | h
    exacts [hlegs4, hlegs c h]
  obtain ⟨d, hd, hval⟩ := exists_ringPictureDiagram A hθ h hpic hγ
    (ν := ringPulledFraming ε R l) (fun r => by
      rcases hcases r with h | rfl | h
      exacts [(hcore r h).2.1, hmν, (hseg r h).2.1])
    (fun r s hs => by
      rcases hcases r with h | rfl | h
      exacts [((hcore r h).2.2 s hs).1, (hmind s hs).1, ((hseg r h).2.2 s hs).2.2.1])
    ⟨h00, h10, h31, h61⟩
    (fun b hb => by
      have h4 : b = (0, false) ∨ b = (1, false) ∨ b = (3, true) ∨ b = (6, true) := by
        simpa [ringFreeEnds] using hb
      rcases h4 with rfl | rfl | rfl | rfl
      · refine ⟨by simpa [level] using h0ν 0, eventually_nhdsWithin_of_forall fun s hs =>
          ⟨(hline s hs).2.1, ?_, h0ν s⟩⟩
        rw [(hline s hs).2.2, show (level false : ℝ) = 0 from rfl, h00]
      · exact ⟨h1ν, h1still.mono fun s hs => ⟨hs.1,
          hs.2.1.trans (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h10).symm, hs.2.2⟩⟩
      · exact ⟨h3ν, h3still.mono fun s hs => ⟨hs.1,
          hs.2.1.trans (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h31).symm, hs.2.2⟩⟩
      · refine ⟨h6ν _, eventually_nhdsWithin_of_forall fun s hs =>
          ⟨((hseg 6 (by decide)).2.2 s hs).2.1, ?_, h6ν s⟩⟩
        rw [(hpic.ring_places s hs).2.2.2, show (level true : ℝ) = 1 from rfl, h61])
    (fun r s hs hf => by
      rcases hcases r with h | rfl | h
      · refine (((hcore r h).2.2 s hs).2.2).resolve_left ?_
        rcases List.mem_pair.1 h with rfl | rfl <;> exact hf false (by decide)
      · exact (hmind s hs).2.resolve_left (hf true (by decide))
      · refine ((hseg r h).2.2 s hs).2.2.2.2.resolve_left ?_
        rintro ⟨rfl, hs1⟩
        exact hf true (by decide) hs1)
    hboxcube
    (fun c top => (hlegs' c top).imp fun xs hxs =>
      ⟨hxs.1, hxs.2.1, hxs.2.2.imp fun _ _ hp => hp.1⟩)
    (fun c top b hb => by
      obtain ⟨xs, -, -, h3⟩ := hlegs' c top
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
      exact ((List.forall₂_iff_get.1 h3).2 i hi ((List.forall₂_iff_get.1 h3).1 ▸ hi)).2)
    (fun r => by
      rcases hcases r with h | rfl | h
      · refine ⟨-1, fun s hs e => ?_⟩
        obtain ⟨hind, hsign, -⟩ := (hcore r h).2.2 s hs
        have hne := depthCoord_ne_zero
          (sq_add_sq_pos_of_independent (hpic.steep hγ r hs).independent) hind
        refine lt_of_le_of_ne (hsign.elim id fun h => by linarith) fun h => hne ?_
        exact Complex.ext h.symm (by rw [e, ← h, mul_zero, Complex.zero_im])
      · exact ⟨k, hmomit⟩
      · exact ⟨0, fun s hs _ => ((hseg r h).2.2 s hs).2.2.2.1⟩)
  refine ⟨d, ?_, hval, isColumnDrawing_ringPulled hε hε1 hR hRl hlε hw hwR h hRρ hρl hs d hd⟩
  rw [← Diagram.ofShape_eq d _ hd]
  intro c q hq
  refine ⟨congrArg Prod.fst ((hbox c).eq q), _, (hbox c).climbing q.2 hq.2, ?_⟩
  erw [(hbox c).fderiv_apply]
  simp

end DefectTQFT.FRS

end
