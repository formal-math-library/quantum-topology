/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.RowValue
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Algebra.LayerSegments
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Algebra.StrandAbsorption

/-!
# The trace of a word and a morphism of the rows summed over the rim

A word of crossings on a row of slits, followed by a morphism between the two rows it joins, acts
on the slits by the mates of the braiding and of the morphism.  Summed over the labels of the rim
with their dimensions, the traces of postcomposition give the fifth power of the dimension of the
neutral component times the trace of the closure in the centre.

## Main results

* `FieldTheoryResults.SurgeryHQFT.sum_trace_rightComp_wordMap_comp`: the sum over the rim.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat CategoryTheory.Semisimple
open CenterInduction Pivotal StateSum TensorCat.Grading TensorCat.Grading.GCentre
open CategoryTheory.PivotalCategoryB (scalarDim)
open StateSum.Graded (IsLabelFamily Covers)
open DefectTQFT DefectTQFT.SurgeryHQFT

universe w w' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  [IsIdempotentComplete C] {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] (an : ∀ g, Anchor k γ g)
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A)
  {J : Type*} {deg : J → G} {S S' : J → C} {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}
  (D : ∀ j, TraceDual tr (S j) (S' j)) {ι : Type} (hi lo : ι → J)

omit [Group G] [MonoidalPreadditive C] [PivotalCategoryB C] [IsSpherical C]
  [IsIdempotentComplete C] in
/-- In front of the unit object the row is the unit times itself. -/
theorem slotsObjIso_unit : ∀ ts : List (G × J × J),
    slotsObjIso R S S' ts (𝟙_ C) = (λ_ (slotsObj S S' R ts (𝟙_ C))).symm
  | [] => Iso.ext unitors_inv_equal.symm
  | t :: ts => by
    ext
    simp [slotsObjIso, slotsObjIso_unit ts, StateSum.slotsObj]

omit [Group G] [MonoidalPreadditive C] [PivotalCategoryB C] [IsSpherical C]
  [IsIdempotentComplete C] in
/-- On the unit object the moved morphism is the morphism. -/
theorem slotsHom_unit {ts ts' : List (G × J × J)}
    (m : slotsObj S S' R ts (𝟙_ C) ⟶ slotsObj S S' R ts' (𝟙_ C)) :
    slotsHom R S S' m (𝟙_ C) = m := by
  simp [slotsHom, slotsObjIso_unit]

variable (hγ : γ.IsGFusion k) (hS : IsLabelFamily k γ deg S) {d : ι → G}
  (hd : ∀ c, deg (hi c) * (deg (lo c))⁻¹ = (d c)⁻¹)
  (hV : ∀ c, (Crossing.structure' an cr).grading.component (d c) (slitColour hR S S' hi lo c))
  {w : ∀ g, Fin (n g) → k}
  (hw : ∀ g i, rightTrace (R g i) ((R g i)ᘁ : C) (𝟙 _) = w g i • 𝟙 _) (hw0 : ∀ g i, w g i ≠ 0)

include hγ hd hw in
/-- **A word followed by a morphism of the rows, summed over the rim.** -/
theorem sum_trace_rightComp_wordMap_comp {N : ℕ} {I : Fin N → C}
    (hI : γ.IsRepresentativeSimples k 1 I) {m : ℕ} (l : List (Fin (m - 1) × Bool))
    {bot top : List (G × ι)} (h : wordRow d l bot = top)
    (hs : wordLetters deg l (dualRow hi lo top) = dualRow hi lo bot)
    (g : rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) top ⟶
      rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) bot)
    (e : Fin 6 → G) (hcov : ∀ p, Covers γ deg S (e p))
    (he : e 5 * e 4 * e 3 * ((dualRow hi lo top).map (slotDegree deg)).reverse.prod *
      ((e 2)⁻¹ * (e 1)⁻¹) = e 0)
    (col : Fin 6 → Finset J) (hcol : ∀ p j, j ∈ col p ↔ deg j = e p) :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    letI := rowPairing hR an cr D hi lo hw0 top
    letI := rowPairing hR an cr D hi lo hw0 bot
    ∑ r ∈ Fintype.piFinset col, (∏ p, scalarDim k (S (r p))) *
        LinearMap.trace k _ (Linear.rightComp k (S (r 0))
          ((wordMap deg hR D hS.mem l (dualRow hi lo top) ((S (r 5) ⊗ S (r 4)) ⊗ S (r 3)) ≫
            eqToHom (congrArg (fun q => slotsObj S S' R q
              ((S (r 5) ⊗ S (r 4)) ⊗ S (r 3))) hs) ≫
            slotsHom R S S' (rightMate
              (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) top).1
              (slotsObj S S' R (dualRow hi lo top) (𝟙_ C))
              (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) bot).1
              (slotsObj S S' R (dualRow hi lo bot) (𝟙_ C)) g.f)
              ((S (r 5) ⊗ S (r 4)) ⊗ S (r 3))) ▷ (S' (r 2) ⊗ S' (r 1)))) =
      (∑ i, scalarDim k (I i) ^ 2) ^ 5 * PivotalCategoryB.scalarTrace k
        (wordHom (Crossing.structure' an cr) d (slitColour hR S S' hi lo) hV l bot ≫
          eqToHom (congrArg (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo)) h) ≫
          g) := by
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  subst h
  let _ := rowPairing hR an cr D hi lo hw0 (wordRow d l bot)
  let _ := rowPairing hR an cr D hi lo hw0 bot
  refine (sum_trace_rightComp_rim D hR hγ hS hI (dualRow hi lo (wordRow d l bot))
    (fun X => wordMap deg hR D hS.mem l (dualRow hi lo (wordRow d l bot)) X ≫
      eqToHom (congrArg (fun q => slotsObj S S' R q X) hs) ≫ slotsHom R S S' (rightMate
        (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (wordRow d l bot)).1
        (slotsObj S S' R (dualRow hi lo (wordRow d l bot)) (𝟙_ C))
        (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) bot).1
        (slotsObj S S' R (dualRow hi lo bot) (𝟙_ C)) g.f) X)
    (fun X => ?_) e hcov he col hcol).trans (congrArg (_ * ·) ?_)
  · simp only [slotsHom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [reassoc_of% StateSum.eqToHom_slotsObj S S' hs X,
      reassoc_of% StateSum.wordMap_eq deg hR D hS.mem l _ X]
    simp only [← MonoidalCategory.whiskerLeft_comp]
    simp [slotsObjIso_unit]
  · rw [slotsHom_unit, ← Category.assoc, PivotalCategoryB.scalarTrace_comp_comm,
      scalarTrace_gCentre_eq hγ, eqToHom_refl, Category.id_comp]
    refine Eq.trans ?_
      (scalarTrace_rightMate k (X' := slotsObj S S' R (dualRow hi lo bot) (𝟙_ C)) _)
    refine congrArg _ ?_
    erw [rightMate_comp (Y' := slotsObj S S' R (dualRow hi lo (wordRow d l bot)) (𝟙_ C))]
    rw [rightMate_wordHom hR an cr D hS.mem hi lo hw hw0 hd hV l bot]

end FieldTheoryResults.SurgeryHQFT

end
