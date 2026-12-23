/-
Drawings of the splices of a band layout with figures inside its band.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleNetworks
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BandFillSplice
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapFill
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingFill

/-!
# Figures inside a band with their drawings

A figure inside the band of a band layout whose pieces have columns and twists gives a drawing of
the spliced layout at the new places: the edge on the arc is interior and has neither.

## Main results

* `DefectTQFT.FRS.BandFill.exists_newDrawing`: columns and twists at the figure give a drawing.
* `DefectTQFT.FRS.BandLayout.exists_ringNewDrawing`: the figure round the circle has one.
* `DefectTQFT.FRS.BandLayout.exists_capNewDrawing`: the figures in the caps have one.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X Y : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ} {hf : IsCircleCollar X f ε} {D : Double X}

/-- **Columns and twists at a figure inside the band give a drawing at the new places.** -/
theorem BandFill.exists_newDrawing {B : BandLayout hf D} {P : SheetPart X Y}
    {hc : range B.collar.map ⊆ P.toPart.source} (F : BandFill B P hc) {D' : Double Y}
    {Φ₁ : Y.Bulk → ℝ × ℝ → Y.carrier} {O₁ : Y.Bulk → Set (ℝ × ℝ)}
    (hΦ : ∀ b ∉ range P.bulk, IsFieldChart b (Φ₁ b) (O₁ b))
    (hap : ∀ b ∉ range P.bulk, ∀ b' ∉ range P.bulk, b ≠ b' →
      Disjoint (Φ₁ b '' O₁ b) (Φ₁ b' '' O₁ b'))
    (hout : ∀ b ∉ range P.bulk, Disjoint (Φ₁ b '' O₁ b) P.toPart.target)
    (hcols : ∀ n, ∀ b ∈ F.marks n, (F.piece n).part.HasColumns D' b (Φ₁ b) (O₁ b))
    (htw : ∀ n, (F.piece n).part.HasTwists) :
    ∃ N : F.splice.NewDrawing D', N.chart = Φ₁ ∧ N.domain = O₁ := by
  refine F.splice.exists_newDrawing hΦ hap hout (fun n b hb => ?_) fun n => ?_
  · rcases n with _ | n
    · exact absurd hb (by simp [BandFill.splice, BandFill.newMarks])
    · exact hcols n b hb
  · rcases n with _ | n
    · refine (F.splice.piece none).hasTwists fun b h => ?_
      have hm : B.edge.disc.centrePt ∈ B.edge.disc.carrier :=
        B.edge.disc.openPart_subset_carrier B.edge.disc.centrePt_mem_openPart
      obtain ⟨q, hq, e⟩ := B.edge.carrier_subset hm
      obtain ⟨hl, hu⟩ := abs_le.1 (show |q.2 - -1 / 2| ≤ 1 / 8 from hq.2)
      have hint : B.edge.disc.centrePt ∈ (𝓡∂ 2).interior X.carrier :=
        e ▸ hf.bandMap_mem_interior B.width_pos (IsCircleCollar.mul_abs_lt B.width_pos B.width_mul
          (abs_le.2 ⟨by linarith, by linarith⟩))
      have hs : B.edge.disc.centrePt ∈ P.toPart.source :=
        F.mem_source (edge_carrier_subset hm).1
      exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hint
        ((P.boundary_iff _ hs).1 ((show Y.bdryPt b = P.toPart _ from h) ▸ Y.bdryPt_boundary b))
    · exact htw n

/-- **The figure round the circle with its drawing.** -/
theorem BandLayout.exists_ringNewDrawing (B : BandLayout hf D) {l : ℝ} (hl : 0 < l)
    (hl' : l ≤ 1 / 32) :
    ∃ (hc : range B.collar.map ⊆ B.outsidePart.toPart.source)
      (F : BandFill B B.outsidePart hc) (_ : F.splice.NewDrawing D) (e : F.Inner ≃ Fin 4),
      F.IsRing l e := by
  have hc : range B.collar.map ⊆ B.outsidePart.toPart.source := fun x hx =>
    B.source_outsidePart.symm.subset fun ⟨q, hq, e⟩ => disjoint_left.1 B.collar_free hx
      ⟨q, ⟨hq.1, hq.2.trans (by norm_num)⟩, e⟩
  obtain ⟨F, e, hF⟩ := B.exists_ringFill hl hl' hc
  have hno : ∀ b, b ∈ range B.outsidePart.bulk := fun b =>
    (F.bulk_iff b).2 fun n => by simp [hF.marks_eq n]
  obtain ⟨T, -⟩ := F.exists_newDrawing (D' := D) (Φ₁ := B.chart) (O₁ := B.domain)
    (fun b hb => absurd (hno b) hb) (fun b hb => absurd (hno b) hb)
    (fun b hb => absurd (hno b) hb) (fun n b hb => absurd hb (by simp [hF.marks_eq n]))
    hF.twists
  exact ⟨hc, F, T, e, hF⟩

variable {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}

/-- **The figures in the caps with their drawing.** -/
theorem BandLayout.exists_capNewDrawing (B : BandLayout hf D)
    (Y : CircleCut X f ε i j i' j' φ φ') (D' : Double Y.sheet) {l : ℝ} (hl : 0 < l)
    (hl' : l ≤ 1 / 32) :
    ∃ (hc : range B.collar.map ⊆ (B.cutPart Y).toPart.source)
      (F : BandFill B (B.cutPart Y) hc) (T : F.splice.NewDrawing D')
      (e : F.Inner ≃ Bool × Fin 4), F.IsCap l e ∧
      ∀ c, T.chart (Y.bulkEquiv (Sum.inr c)) = Y.capFrame l c ∘ CapPiece.fieldMap := by
  have hc : range B.collar.map ⊆ (B.cutPart Y).toPart.source := fun x hx =>
    (B.source_cutPart Y).symm.subset fun ⟨q, hq, e⟩ => disjoint_left.1 B.collar_free hx
      ⟨q, ⟨hq.1, hq.2.trans (by norm_num)⟩, e⟩
  obtain ⟨F, e, Φ, O, hF, hΦ, hap, hout, hcol, hΦc⟩ := B.exists_capFill Y D' hl hl' hc
  obtain ⟨T, hT, -⟩ := F.exists_newDrawing hΦ hap hout hcol hF.twists
  exact ⟨hc, F, T, e, hF, fun c => hT ▸ hΦc c⟩

end DefectTQFT.FRS

end
