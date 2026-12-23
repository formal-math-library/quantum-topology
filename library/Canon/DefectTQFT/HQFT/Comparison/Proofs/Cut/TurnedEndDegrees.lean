/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.PresentationLayout
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.PageRow
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.StageEnds
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookRowLabels
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.RowTranspose

/-!
# The two turned ends of a cut book

A side of the turned first stage that runs as a side of the row has the degree of this side at the
start of the cut book, and the corresponding side of the turned last stage its degree at the end.
The slits of labelled rows at the two ends are those of the surgery rows of a presentation.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.stageDegree_turned_front`, `stageDegree_turned_back`: the
  degrees of the turned ends.
* `SurgeryPresentation.dualRow_layerTop_eq_rowSlots`, `dualRow_layerBottom_eq_rowSlots`: the slits.
-/

open Set Function CategoryTheory
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.SurgeryHQFT (PathDegree)

universe w' w v' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {R : Set (page n)} {d : C(page n, ℝ)}
  {S : Set (Fin (turnedLayering w).size)}
  {G : Type w'} [Group G] (ρ : PathDegree (CutBook w R) G)
  (hg : (turnedLayering w).IsCutMap S (turnedBook w) (cutBookMap w R d (bookSchedule w).isotopy))

/-- A vertex of the turned first stage on a side of the row is on the boundary. -/
theorem tri_vertex_notMem_of_side {y y₁ : Index n} {a b a₁ b₁ : Fin 3}
    (h : ∀ s, (turnedLayering w).tri 0 (number n y) (edgeCurve a b s) =
      (bookSchedule w).tri 0 (number n y₁) (edgeCurve a₁ b₁ s)) :
    (turnedLayering w).tri 0 (number n y) (stdSimplex.vertex a) ∉ innerPage n ∧
      (turnedLayering w).tri 0 (number n y) (stdSimplex.vertex b) ∉ innerPage n := by
  have h₀ := h 0
  have h₁ := h 1
  rw [(edgeCurve a b).source, (edgeCurve a₁ b₁).source] at h₀
  rw [(edgeCurve a b).target, (edgeCurve a₁ b₁).target] at h₁
  exact ⟨h₀ ▸ (exists_tri_vertex w (Nat.zero_le _) _ a₁).choose_spec.2,
    h₁ ▸ (exists_tri_vertex w (Nat.zero_le _) _ b₁).choose_spec.2⟩

/-- **A side of the turned first stage that is a side of the row** has its degree at the start. -/
theorem stageDegree_turned_front {y y₁ : Index n} {a b a₁ b₁ : Fin 3}
    (h : ∀ s, (turnedLayering w).tri 0 (number n y) (edgeCurve a b s) =
      (bookSchedule w).tri 0 (number n y₁) (edgeCurve a₁ b₁ s)) :
    hg.stageDegree (isBookMap_turnedBook w)
        (ρ.comap (squeezedIncl w R d (bookSchedule w).isotopy)) 0 (number n y) a b =
      pageEdge w (ρ.comap (pageFront w R)) y₁ a₁ b₁ := by
  obtain ⟨hx, hy⟩ := tri_vertex_notMem_of_side h
  refine hg.stageDegree_front ρ _ (bookSchedule w).isFixedIsotopy_isotopy.apply_zero hx hy
    (rowPath w y₁ a₁ b₁) fun s => ?_
  rw [h]
  rfl

/-- **A side of the turned last stage that is a side of the row** has its degree at the end. -/
theorem stageDegree_turned_back {y y₁ : Index n} {a b a₁ b₁ : Fin 3}
    (h : ∀ s, (turnedLayering w).tri 0 (number n y) (edgeCurve a b s) =
      (bookSchedule w).tri 0 (number n y₁) (edgeCurve a₁ b₁ s)) :
    hg.stageDegree (isBookMap_turnedBook w)
        (ρ.comap (squeezedIncl w R d (bookSchedule w).isotopy)) (turnedLayering w).flips
        ((turnedLayering w).closing.symm (number n y)) a b =
      pageEdge w (ρ.comap (pageBack w R)) y₁ a₁ b₁ := by
  obtain ⟨hx, hy⟩ := tri_vertex_notMem_of_side h
  have hfix := (bookSchedule w).isFixedIsotopy_isotopy.fixed
  have he : ∀ q, pageMonodromy w ((bookSchedule w).isotopy (1, (turnedLayering w).tri
      (turnedLayering w).flips ((turnedLayering w).closing.symm (number n y)) q)) =
      (turnedLayering w).tri 0 (number n y) q := fun q =>
    ((turnedLayering w).tri_closing _ q).trans (congrArg
      (fun j => (turnedLayering w).tri 0 j q) ((turnedLayering w).closing.apply_symm_apply _))
  have hout : ∀ l, (turnedLayering w).tri 0 (number n y) (stdSimplex.vertex l) ∉ innerPage n →
      (turnedLayering w).tri (turnedLayering w).flips
        ((turnedLayering w).closing.symm (number n y)) (stdSimplex.vertex l) ∉ innerPage n := by
    intro l hl hin
    refine hl ?_
    rw [← he]
    exact (Model.pageMonodromy_mem_innerPage_iff w _).2
      (((bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff 1 _).2 hin)
  refine hg.stageDegree_back ρ _ hfix (hout a hx) (hout b hy) (rowPath w y₁ a₁ b₁) fun s => ?_
  rw [he, h]
  rfl

/-- The slit degree of a labelled row is inverse to the label of its leg. -/
theorem IsRowLabelledAt.pageEdge_slit {η : PathDegree (punctured n) G} {t e : Fin n → G}
    (h : IsRowLabelledAt w η t e) (k : Fin n) :
    pageEdge w η (.inl (k, false)) 2 0 = (t k)⁻¹ := by
  have h₁ := pageEdge_trans (w := w) (η := η) (.inl (k, false)) 2 2 2
  have h₂ := pageEdge_trans (w := w) (η := η) (.inl (k, false)) 2 0 2
  have h₃ := pageEdge_trans (w := w) (η := η) (.inl (k, false)) 0 1 2
  rw [show pageEdge w η (.inl (k, false)) 0 1 = t k from h.leg k,
    show pageEdge w η (.inl (k, false)) 1 2 = 1 from h.lower k, mul_one] at h₃
  rw [left_eq_mul] at h₁
  rw [h₁, h₃] at h₂
  exact eq_inv_of_mul_eq_one_left h₂.symm

end DefectTQFT.SurgeryHQFT.OpenBook

namespace FieldTheoryResults.SurgeryHQFT.SurgeryPresentation

open HQFT TensorCat FieldTheoryResults.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P) {J : Type*} (hi lo : P.graph.Arc ⊕ Fin Q.components → J)

/-- **The slits of a labelled row above the word** are dual to the surgery row there. -/
theorem dualRow_layerTop_eq_rowSlots {η : PathDegree (punctured Q.slots) G}
    (h : IsRowLabelledAt Q.word η (fun k => (Q.topAt k).1) Q.slotDegree) :
    dualRow hi lo (layerTop P.drawnInputs Q.shift Q.segments) =
      rowSlots (pageEdge Q.word η)
        (slitPair id fun c => bif c.2 then hi (Q.topAt c.1).2 else lo (Q.topAt c.1).2) := by
  refine List.ext_getElem (by simp [rowSlots, Q.length_eq]) fun j _ hj => ?_
  simp [rowSlots, slitPair, h.pageEdge_slit, topAt]

/-- **The slits of a labelled row below the word** are dual to the surgery row there. -/
theorem dualRow_layerBottom_eq_rowSlots {η : PathDegree (punctured Q.slots) G}
    (h : IsRowLabelledAt Q.word η (fun k => (Q.bottomAt k).1)
      (Q.slotDegree ∘ (Braid.strandPerm Q.word).symm)) :
    dualRow hi lo (layerBottom P.drawnOutputs Q.shift Q.segments) =
      rowSlots (pageEdge Q.word η)
        (slitPair id fun c => bif c.2 then hi (Q.bottomAt c.1).2 else lo (Q.bottomAt c.1).2) := by
  refine List.ext_getElem (by simp [rowSlots, Q.length_layerBottom]) fun j _ hj => ?_
  simp [rowSlots, slitPair, h.pageEdge_slit, bottomAt]

end FieldTheoryResults.SurgeryHQFT.SurgeryPresentation

end
