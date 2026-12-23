/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookSlabs
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LetterBands
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.RestBookBands

/-!
# The outer rows of the windows of a book

For moves within a small slack, one bound for all scenes of a book, both outer levels of every
window have rows.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_pos_outerRows`: the rows at the outer levels.
-/

open CategoryTheory MonoidalCategory Autonomous Set Function RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT.SurgeryHQFT
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Cell
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookFlips bookWord bookSchedule staticFlips)

universe v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable (C' : Type u) [Category.{v} C'] [MonoidalCategory C'] [RightRigidCategory C']
  [Preadditive C'] [MonoidalPreadditive C'] [BraidedCategory C'] {θ : 𝟭 C' ≅ 𝟭 C'}
  (hθ : TensorCat.IsRibbon θ) {n : ℕ}

/-- There are rows at the two ends of the band on the given side of a window, in every scene
whose moves are within the slack `δ`. -/
def HasBandEnds (w : List (Fin (n - 1) × Bool)) (k : Fin (bookFlips w).length) (side : Bool)
    (δ : ℝ) : Prop :=
  ∀ {s : BookShears w} {slack : ℝ} {M : BookChoices s slack} (E : BookScene M), slack ≤ δ →
    ∀ {P : WindowPlan}, HasPlannedLines (s.forms k) (s.line k) P →
    ∀ {A B : Boundary C'} {D : Diagram A B} (_ : D.ShowsPieces E.curve)
      {K : Fin (bookFlips w).length → Fin D.graph.coupons} {lo hi : ℝ},
    (∀ r, D.graph.annular r = false) → Surjective K →
    (∀ m, D.plaque (K m) = shownPlaque (Model.centres (bookWord w) ∘ (bookSchedule w).time)
      (bookFlips w) M.straighten E.map m) →
    (bif side then hi else lo) = timeHeight E.margin
      ((k.1 + 1 / 2) / (bookFlips w).length + outward side * (M.edge k * M.range)) →
    (bif side then lo else hi) = timeHeight E.margin
      ((k.1 + 1 / 2) / (bookFlips w).length +
        outward side * (1 / (20 * (bookFlips w).length))) →
    ∃ R : D.Row, R.height = bif side then lo else hi

variable {C'}

include hθ

/-- Both sides of a window at rest have rows at the ends of their bands. -/
theorem exists_pos_restBandEnds (w : List (Fin (n - 1) × Bool))
    {k : Fin (bookFlips w).length} (hk : k.1 < (staticFlips n).length) (side : Bool) :
    ∃ δ > 0, HasBandEnds C' w k side δ := by
  obtain ⟨s, back, hf, -⟩ := exists_restStage hk
  have hm : (staticFlips n)[k.1]? = some (restFlip s back) := List.getElem?_eq_some_iff.2 ⟨hk, hf⟩
  by_cases hs : s.home = 0
  · cases s with
    | middle =>
      obtain ⟨δ, hδ, h⟩ := exists_pos_middleBookBand (hθ := hθ) w hm side
      refine ⟨δ, hδ, fun {_ _ _} E hslack {_} hP {_ _ _} Q {_ lo hi} hann hK hpl hin hout => ?_⟩
      obtain ⟨β, -, -, hR₀, hR₁, -⟩ := h E hslack hP Q hann hK hpl hin hout
      cases side
      exacts [⟨hR₁.row, rfl⟩, ⟨hR₀.row, rfl⟩]
    | _ => simp [RestKind.home] at hs
  · obtain ⟨δ, hδ, h⟩ := exists_pos_restBookBand (hθ := hθ) w hm hs side
    refine ⟨δ, hδ, fun {_ _ _} E hslack {_} hP {_ _ _} Q {_ lo hi} hann hK hpl hin hout => ?_⟩
    obtain ⟨β, -, -, hR₀, hR₁, -⟩ := h E hslack hP Q hann hK hpl hin hout
    cases side
    exacts [⟨hR₁.row, rfl⟩, ⟨hR₀.row, rfl⟩]

/-- Both sides of a flip of a letter have rows at the ends of their bands. -/
theorem exists_pos_letterBandEnds {w u v : List (Fin (n - 1) × Bool)} {a : Fin (n - 1) × Bool}
    (hW : bookWord w = u ++ a :: v) (j : Fin 9) (side : Bool) :
    ∃ δ > 0, HasBandEnds C' w (letterWindow hW j) side δ := by
  have he : Stages.letterPath a (Stages.turnTime a.2 (j.1 + 1)) =
      Stages.crossingCentres a.1 (Stages.letterDirection a.2 j) := Stages.centres_letter a.1 a.2 _
  obtain ⟨δ, hδ, hband⟩ := exists_pos_letterBand (hθ := hθ) (k := letterWindow hW j) hW (j := j)
    rfl (Stages.isLaneExpansion_page (k := j) (s := side) he)
  refine ⟨δ, hδ, fun {_ _ M} E hslack {P} hP {A B D} Q {K lo hi} hann hK hplaque hinner houter =>
    ?_⟩
  set e := bystanderStrand hW j
  obtain ⟨β₀, hcov, hspan, -, -, hlegs, hothers⟩ :=
    E.exists_bandBranches (k := letterWindow hW j) (side := side) (lo := lo) (hi := hi) hP Q hann
      hinner houter
  set β : Bool ⊕ LetterOther a j → D.Branch := fun x => β₀ (x.map id e.symm) with hβ
  have hcov' : D.IsCoveredBy lo hi β := fun r t ht hz => by
    obtain ⟨x, hx⟩ := hcov r t ht hz
    refine ⟨x.map id e, ?_⟩
    rcases x with c | x <;> simpa [hβ] using hx
  obtain ⟨hR₀, hR₁, -⟩ := hband M hslack (D := D) (β := β) E.margin E.depthShift
    E.margin_lt_half hinner houter hcov' (fun x => hspan _)
    (E.plaque_notMem_band hK hplaque hinner houter) (fun c t ht hz => hlegs c t ht hz)
    (fun x t ht hz => by
      obtain ⟨r, e'⟩ := hothers (e.symm x) t ht hz
      refine ⟨r, e'.trans (congrArg (fun z => E.windowShown (toSpace z r)) ?_)⟩
      rw [windowPlace_letter hW j side (e.symm x).2]
      congr 1
      exact (Stages.letterStrand u).apply_symm_apply x.1)
  cases side
  exacts [⟨hR₁.row, rfl⟩, ⟨hR₀.row, rfl⟩]

/-- Every window of a book has rows at the ends of its bands, for a small slack. -/
theorem exists_pos_bandEnds (w : List (Fin (n - 1) × Bool)) (k : Fin (bookFlips w).length)
    (side : Bool) : ∃ δ > 0, HasBandEnds C' w k side δ := by
  rcases lt_or_ge k.1 (staticFlips n).length with hk | hk
  · exact exists_pos_restBandEnds hθ w hk side
  · obtain ⟨u, a, v, j, hW, hj⟩ := exists_letterWindow k hk
    obtain rfl : k = letterWindow hW j := Fin.ext hj
    exact exists_pos_letterBandEnds hθ hW j side

/-- **Rows at the two outer levels of every window**, for one bound on the slack. -/
theorem exists_pos_outerRows (w : List (Fin (n - 1) × Bool)) :
    ∃ δ > 0, ∀ {s : BookShears w} {slack : ℝ} {M : BookChoices s slack}, slack ≤ δ →
      ∀ {E : BookScene M} {A B : Boundary C'} {D : Diagram A B} (_ : D.ShowsPieces E.curve),
      (∀ r, D.graph.annular r = false) →
      (∀ k, ∃ P : WindowPlan, HasPlannedLines (s.forms k) (s.line k) P) →
      ∀ {K : Fin (bookFlips w).length → Fin D.graph.coupons}, Surjective K →
      (∀ m, D.plaque (K m) = shownPlaque (Model.centres (bookWord w) ∘ (bookSchedule w).time)
        (bookFlips w) M.straighten E.map m) →
      ∀ (k : Fin (bookFlips w).length) (side : Bool), ∃ R : D.Row, R.height =
        timeHeight E.margin ((k.1 + 1 / 2) / (bookFlips w).length +
          outward side * (1 / (20 * (bookFlips w).length))) := by
  have : Nonempty (Fin (bookFlips w).length × Bool) := ⟨(⟨0, bookFlips_pos w⟩, false)⟩
  choose δ hδ h using
    fun p : Fin (bookFlips w).length × Bool => exists_pos_bandEnds hθ w p.1 p.2
  refine ⟨Finset.univ.inf' Finset.univ_nonempty δ, (Finset.lt_inf'_iff _).2 fun p _ => hδ p,
    fun {s slack M} hslack {E A B D} Q hann hP {K} hK hplaque k side => ?_⟩
  obtain ⟨P, hP⟩ := hP k
  set inner := timeHeight E.margin ((k.1 + 1 / 2) / (bookFlips w).length +
    outward side * (M.edge k * M.range))
  set outer := timeHeight E.margin ((k.1 + 1 / 2) / (bookFlips w).length +
    outward side * (1 / (20 * (bookFlips w).length)))
  obtain ⟨R, hR⟩ := h (k, side) E (hslack.trans (Finset.inf'_le _ (Finset.mem_univ _))) hP Q hann
    hK hplaque (lo := bif side then outer else inner) (hi := bif side then inner else outer)
    (by cases side <;> rfl) (by cases side <;> rfl)
  exact ⟨R, hR.trans (by cases side <;> rfl)⟩

end FieldTheoryResults.SurgeryHQFT

end
