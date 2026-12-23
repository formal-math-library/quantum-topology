/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.CentreRank
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.RowTranspose
import Canon.Lemmas.Pivotal.RigidDuals
import Canon.Lemmas.TensorCat.PivotalTrace

/-!
# The trace of a word on the slits is the coloured braid trace

The morphism of a word on a row of slits is the mate of that of the closed braid on the coloured
strands, and in a spherical category a morphism and its mate have the same trace.

## Main results

* `DefectTQFT.SurgeryHQFT.scalarTrace_rightMate`: a morphism and its mate have the same trace.
* `DefectTQFT.SurgeryHQFT.scalarTrace_wordMap_eq_colouredBraidTrace`: the trace of the morphism
  of a word on the slits.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat CategoryTheory.Semisimple
open CenterInduction Pivotal StateSum TensorCat.Grading TensorCat.Grading.GCentre

universe w w' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

section Mate

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]

attribute [local instance] PivotalCategoryB.leftDualPairing

variable (k) in
/-- In a spherical category an endomorphism and its mate, for any right dual, have the same
trace. -/
theorem scalarTrace_rightMate {X X' : C} [ExactPairing X X'] (f : X ⟶ X) :
    PivotalCategoryB.scalarTrace k (rightMate X X' X X' f) =
      PivotalCategoryB.scalarTrace k f := by
  refine congrArg (endScalar k) ?_
  have hv : rightMate X X' X X' f = (rightMate X (Xᘁ : C) X X' (𝟙 X) ≫ rightMate X (Xᘁ : C) X (Xᘁ : C) f) ≫
      rightMate X X' X (Xᘁ : C) (𝟙 X) := by
    rw [← rightMate_comp, ← rightMate_comp, Category.comp_id, Category.id_comp]
  have hc : rightMate X X' X (Xᘁ : C) (𝟙 X) ≫ rightMate X (Xᘁ : C) X X' (𝟙 X) = 𝟙 _ := by
    rw [← rightMate_comp, Category.comp_id, rightMate_id]
  rw [hv, PivotalCategoryB.leftTrace_comp_comm, ← Category.assoc, hc, Category.id_comp,
    PivotalCategoryB.leftTrace_eq, IsSpherical.leftTrace_eq_rightTrace,
    PivotalCategoryB.rightTrace_eq]
  exact Pivotal.RigidDuals.leftTrace_rightAdjointMate (fun g => PivotalCategoryB.matesAgree g)
    (fun A B => by
      rw [PivotalCategoryB.leftDualPairing_tensor_evaluation]) f

end Mate

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  [IsIdempotentComplete C] {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] (an : ∀ g, Anchor k γ g)
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A)
  {J : Type*} {S S' : J → C} {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}
  (D : ∀ j, TraceDual tr (S j) (S' j)) {deg : J → G} (hS : ∀ j, γ.component (deg j) (S j))

/-- **The trace of a word on the slits** is the invariant of the closed braid coloured by the
inductions of the products of two labels, with the weights of the families any right dimensions. -/
theorem scalarTrace_wordMap_eq_colouredBraidTrace (hγ : γ.IsGFusion k) {m : ℕ}
    (l : List (Fin (m - 1) × Bool)) (t : Fin m → G)
    {d : ReshetikhinTuraev.Component l → G} (hi lo : ReshetikhinTuraev.Component l → J)
    (hd : ∀ c, deg (hi c) * (deg (lo c))⁻¹ = (d c)⁻¹)
    (hV : ∀ c, (Crossing.structure' an cr).grading.component (d c) (slitColour hR S S' hi lo c))
    (ht : wordRow d l (slotRow l t) = slotRow l t)
    (hfix : wordLetters deg l (dualRow hi lo (slotRow l t)) = dualRow hi lo (slotRow l t)) :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    PivotalCategoryB.scalarTrace k (wordMap deg hR D hS l (dualRow hi lo (slotRow l t)) (𝟙_ C) ≫
        eqToHom (congrArg (fun q => slotsObj S S' R q (𝟙_ C)) hfix)) =
      colouredBraidTrace (Crossing.structure' an cr) l t d (slitColour hR S S' hi lo) hV ht := by
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  let _ := fun X : C => PivotalCategoryB.leftDualPairing X
  choose w hw using fun g i => hγ.unit_end.2 (rightTrace (R g i) ((R g i)ᘁ : C) (𝟙 (R g i)))
  have hw' : ∀ g i, rightTrace (R g i) ((R g i)ᘁ : C) (𝟙 _) = w g i • 𝟙 _ := fun g i => by
    rw [← hw g i, Algebra.algebraMap_eq_smul_one]; rfl
  have hw0 : ∀ g i, w g i ≠ 0 := fun g i h => by
    refine hγ.rightTrace_id_ne_zero (R g i) ((R g i)ᘁ : C) (fun he => ?_)
      (exists_eq_smul (hR g) i) (by rw [hw' g i, h, zero_smul])
    refine one_ne_zero (α := k) (((hR g).end_scalar i).1 ?_)
    rw [map_one, map_zero]
    exact he
  let _ := rowPairing hR an cr D hi lo hw0 (slotRow l t)
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := fun he => one_ne_zero (α := k) (hγ.unit_end.1 (by
    rw [map_one, map_zero]; exact he))
  refine Eq.trans ?_ ((congrArg (endScalar k) (smul_scalarTrace_gCentre hγ
    (wordHom (Crossing.structure' an cr) d (slitColour hR S S' hi lo) hV l (slotRow l t) ≫
      eqToHom (congrArg (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo)) ht))).symm).trans
    (endScalar_smul_id k h1 _))
  refine Eq.trans ?_ (scalarTrace_rightMate k
    (X' := slotsObj S S' R (dualRow hi lo (slotRow l t)) (𝟙_ C)) _)
  refine congrArg _ ?_
  let _ := rowPairing hR an cr D hi lo hw0 (wordRow d l (slotRow l t))
  have key : ∀ (r : List (G × ReshetikhinTuraev.Component l))
      (h : wordRow d l (slotRow l t) = r)
      (hf : wordLetters deg l (dualRow hi lo r) = dualRow hi lo (slotRow l t)),
      letI := rowPairing hR an cr D hi lo hw0 r
      wordMap deg hR D hS l (dualRow hi lo r) (𝟙_ C) ≫
          eqToHom (congrArg (fun q => slotsObj S S' R q (𝟙_ C)) hf) =
        rightMate (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (slotRow l t)).1
          (slotsObj S S' R (dualRow hi lo (slotRow l t)) (𝟙_ C))
          (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) r).1
          (slotsObj S S' R (dualRow hi lo r) (𝟙_ C))
          (wordHom (Crossing.structure' an cr) d (slitColour hR S S' hi lo) hV l (slotRow l t) ≫
            eqToHom (congrArg (rowObj (Crossing.structure' an cr)
              (slitColour hR S S' hi lo)) h)).f := by
    rintro _ rfl hf
    rw [eqToHom_refl, Category.comp_id]
    exact (rightMate_wordHom hR an cr D hS hi lo hw' hw0 hd hV l (slotRow l t)).symm
  exact key _ ht hfix

end DefectTQFT.SurgeryHQFT

end
