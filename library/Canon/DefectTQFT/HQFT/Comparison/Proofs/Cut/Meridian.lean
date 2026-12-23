/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.LayoutBook
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.PresentationLayout
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.RowLabels

/-!
# The rows of the cut book of a presentation

In the book of a presentation cut along its rectangles, a degree that is one on the intervals over
the base point and has on the meridians at some time the degrees of the row above the word gets,
by a gauge, the labels of the two rows of the presentation at the two ends.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.deg_slotPath_time`: a meridian at any time.
* `FieldTheoryResults.SurgeryHQFT.SurgeryPresentation.exists_gauge_cutBook`: the gauge.
-/

open Complex (I)
open Set CategoryTheory TensorCat DefectTQFT HQFT
open DefectTQFT.SurgeryHQFT (PathDegree)
open DefectTQFT.SurgeryHQFT.OpenBook

universe w w' v' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {R : Set (page n)} {G : Type w'} [Group G]
  (ρ : PathDegree (CutBook w R) G)

/-- **A meridian has one degree at all times** if the intervals over the base point have the
degree one. -/
theorem deg_slotPath_time (a : Fin n) (t : Icc (0 : ℝ) 1)
    (hcol : ∀ {u v : CutBook w R} (col : Path u v) (τ : C(unitInterval, Icc (0 : ℝ) 1)),
      (∀ s, col s = cutQuot w R (⟨-I, neg_I_mem_page a⟩, τ s)) → ρ.deg col = 1)
    {u v : CutBook w R} (p : Path u v)
    (hp : ∀ s, p s = cutQuot w R (toPage n (slotPath a (1 / 4) (by norm_num) le_rfl s), t)) :
    ρ.deg p = (ρ.comap (pageFront w R)).deg (slotPath a (1 / 4) (by norm_num) le_rfl) := by
  let c : C(unitInterval, page n) :=
    ⟨fun s => toPage n (slotPath a (1 / 4) (by norm_num) le_rfl s), by fun_prop⟩
  let τ : C(unitInterval, Icc (0 : ℝ) 1) :=
    ⟨fun r => projIcc 0 1 zero_le_one ((r : ℝ) * t), by fun_prop⟩
  let K : C(unitInterval × unitInterval, CutBook w R) :=
    (cutQuot w R).comp ⟨fun y => (c y.1, τ y.2), by fun_prop⟩
  let left : Path (K (0, 0)) (K (0, 1)) := ⟨⟨fun r => K (0, r), by fun_prop⟩, rfl, rfl⟩
  let right : Path (K (1, 0)) (K (1, 1)) := ⟨⟨fun r => K (1, r), by fun_prop⟩, rfl, rfl⟩
  let bot : Path (K (0, 0)) (K (1, 0)) := ⟨⟨fun s => K (s, 0), by fun_prop⟩, rfl, rfl⟩
  let top : Path (K (0, 1)) (K (1, 1)) := ⟨⟨fun s => K (s, 1), by fun_prop⟩, rfl, rfl⟩
  have key := ρ.deg_square K bot right left top (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    fun _ => rfl
  have hbase : ∀ s : unitInterval, (s = 0 ∨ s = 1) → c s = ⟨-I, neg_I_mem_page a⟩ := fun s hs =>
    Subtype.ext (by
      show (toPage n (slotPath a (1 / 4) (by norm_num) le_rfl s) : ℂ) = -I
      have e : slotPath a (1 / 4) (by norm_num) le_rfl s = basePt n := by
        rcases hs with rfl | rfl <;> simp
      rw [e, toPage_of_mem (show (basePt n : ℂ) ∈ page n from neg_I_mem_page a)]
      rfl)
  rw [hcol left τ fun r => congrArg (fun z => cutQuot w R (z, τ r)) (hbase 0 (Or.inl rfl)),
    hcol right τ fun r => congrArg (fun z => cutQuot w R (z, τ r)) (hbase 1 (Or.inr rfl)),
    mul_one, one_mul] at key
  rw [PathDegree.comap_deg]
  refine ((ρ.deg_eq_of_apply_eq p top fun s => ?_).trans key.symm).trans
    (ρ.deg_eq_of_apply_eq bot _ fun s => ?_)
  · refine (hp s).trans (congrArg (fun z => cutQuot w R (c s, z)) ?_)
    simp [τ, projIcc_val]
  · refine congrArg (fun z => cutQuot w R (c s, z)) ?_
    simp [τ]
    rfl

end DefectTQFT.SurgeryHQFT.OpenBook

namespace FieldTheoryResults.SurgeryHQFT.SurgeryPresentation

open Braid (strandPerm)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P) (ρ : PathDegree (CutBook Q.word Q.layout.rects) G)

/-- **A gauge gives the two ends of the cut book of a presentation the labels of its rows**; at the
bottom it is the degree of the path to the base point. -/
theorem exists_gauge_cutBook
    (hcol : ∀ a {u v : CutBook Q.word Q.layout.rects} (col : Path u v)
      (τ : C(unitInterval, Icc (0 : ℝ) 1)),
      (∀ s, col s = cutQuot Q.word Q.layout.rects (⟨-I, neg_I_mem_page a⟩, τ s)) → ρ.deg col = 1)
    (hmer : ∀ a, ∃ (t : Icc (0 : ℝ) 1) (u v : CutBook Q.word Q.layout.rects) (p : Path u v),
      (∀ s, p s = cutQuot Q.word Q.layout.rects
        (toPage Q.slots (slotPath a (1 / 4) (by norm_num) le_rfl s), t)) ∧
      ρ.deg p = strandDegree (Sum.elim P.colouring.degree Q.linkDegree) (Q.topAt a)) :
    ∃ m : CutBook Q.word Q.layout.rects → G,
      IsRowLabelledAt Q.word ((ρ.gauge m).comap (pageFront Q.word Q.layout.rects))
        (fun i => (Q.topAt i).1) Q.slotDegree ∧
      (IsRowLabelledAt Q.word ((ρ.gauge m).comap (pageBack Q.word Q.layout.rects))
        (fun i => (Q.bottomAt i).1) fun j => Q.slotDegree ((strandPerm Q.word).symm j)) ∧
      m (pageFront Q.word Q.layout.rects (vertexPt .bottom)) =
        (ρ.comap (pageFront Q.word Q.layout.rects)).deg (bottomPath Q.slots) := by
  refine exists_gauge_isRowLabelledAt ρ Q.layout.inBand_rects Q.layout.holesInCut_rects
    (fun a => ?_) Q.wordRow_bottomAt fun j hj => congrArg Prod.fst (Q.bottomAt_eq_topAt hj)
  obtain ⟨t, u, v, p, hp, e⟩ := hmer a
  rw [← deg_slotPath_time ρ a t (fun col τ h => hcol a col τ h) p hp, e]
  rfl

end FieldTheoryResults.SurgeryHQFT.SurgeryPresentation

end
