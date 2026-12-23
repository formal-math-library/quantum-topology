/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.BookSlabValues
import Canon.DefectTQFT.HQFT.Surgery.Proofs.RestStretch

/-!
# The diagrams of a labelled book have the values of its picture

The letters of a labelled book and its part at rest have their values between the cuts, for moves
within a small slack, so the diagrams on its screens have the value of the picture of the book.

## Main results

* `FieldTheoryResults.SurgeryHQFT.hasLetterSlabs`: the letters.
* `FieldTheoryResults.SurgeryHQFT.hasRestSlab`: the part at rest.
* `FieldTheoryResults.SurgeryHQFT.hasBookValues`: the diagrams.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB RibbonGraphB.Diagram DGGPR
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open DefectTQFT DefectTQFT.GModular DefectTQFT.SurgeryHQFT
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.BookPage
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookFlips bookWord letterStart staticFlips)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears WindowPlan)
open TangleB.RibbonCat (signedObj)
open ReshetikhinTuraev (Component)
open scoped Manifold ContDiff

universe w' v' v

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {k : Type v} [Field k] {G : Type w'} [Group G] {C : Type (v + 1)}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {g : C(V.carrier, X)}
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}
  (S : BraidedGCrossed k G C) (hS : S.IsGModular)
  (c : ∀ g, (S.grading.component g).FullSubcategory)
  (P : OpenBook.Presentation φ w t d V.orientation g)
  (hB : (𝓡∂ (2 + 1)).boundary V.carrier = ∅) {ρ : PathDegree V.carrier G}
  (hρ : P.IsRowLabelled ρ t d) (s : BookShears w)
  (plan : Fin (bookFlips w).length → WindowPlan)

/-- **The letters of a labelled book have their values.** -/
theorem hasLetterSlabs : HasLetterSlabs S hS c P hB hρ s plan := by
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  obtain ⟨δ, hδ, hval⟩ := exists_letterSlack (φ := φ) (o := V.orientation) (g := g) S c
    (isModular_neutral hS).1.2 w
  refine ⟨δ, hδ, fun K hK j hj R R' hR hR' hc => ?_⟩
  choose row hrow using K.exists_cutRow
  rw [Row.eq_of_height (hR.trans (hrow (j + 1)).symm), Row.eq_of_height (hR'.trans (hrow j).symm)]
  exact hval P K.isHeights hB K.move_boundary K.move_fix hρ (fun a => (K.col a).out) K.obj
    K.obj_mem (fun _ => rfl) K.choices hK K.scene K.drawing.shows K.drawing.front K.drawing.dir
    (K := K.drawing.couponEquiv) (fun p => ⟨K.drawing.forward p, K.drawing.colour p⟩)
    (fun m => ⟨K.drawing.plaque m, K.drawing.coupon_eq m, K.drawing.legs m⟩) K.drawing.isGerm
    K.drawing.plannedLines K.isWindowCut row ((hrow _).trans (cutHeight_length _))
    (fun i hi => (hrow i).trans (dif_pos hi)) j hj hc

/-- **The part at rest of a labelled book has its value.** -/
theorem hasRestSlab : HasRestSlab S hS c P hB hρ s plan := by
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  obtain ⟨δ, hδ, hval⟩ := exists_pos_restPartValue (φ := φ) (o := V.orientation) (g := g) S
    (isModular_neutral hS).1.2 w
  refine ⟨δ, hδ, fun K hK R T hR hT => ?_⟩
  have hlen : (bookFlips w).length = (staticFlips n).length + 9 * (bookWord w).length := by
    simp [bookFlips, Stages.length_wordFlips]
  exact hval hK P K.isHeights hB K.move_boundary c ρ hρ K.move_fix (fun a => (K.col a).out)
    K.drawing K.windows K.isWindowCut K.exists_row
    (fun h => by rw [hR, cutHeight, dif_neg (by simp [h])])
    (fun h => by
      have h0 : 0 < (bookWord w).length := by omega
      rw [hR, cutHeight, dif_pos h0]
      rfl) hT

/-- **The diagrams on the screens of a labelled book have the values of its picture.** -/
theorem hasBookValues : HasBookValues S hS c P hB hρ s plan :=
  hasBookValues_of_slabs S hS c P hB hρ s plan (hasLetterSlabs S hS c P hB hρ s plan)
    (hasRestSlab S hS c P hB hρ s plan)

end FieldTheoryResults.SurgeryHQFT

end
