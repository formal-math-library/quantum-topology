/-
The image of the contraction between two bimodules.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Balanced
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Actions
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Linear
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# The tensor product over `A` of two bimodules

In an idempotent complete category the contraction between two bimodules over a Δ-separable
Frobenius algebra splits; its image carries the outer actions.

## Main definitions

* `DefectTQFT.tensorOverObj`, `tensorOverProj`, `tensorOverIncl`: the image and its splitting.
* `DefectTQFT.tensorOverBimodule`: its bimodule structure.

## Main results

* `DefectTQFT.tensorOverProj_isBalanced`, `tensorOverProj_incl_comp`: balanced morphisms factor.
-/

universe v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A M N : C} [FrobeniusObj A]
  (P : BimoduleStructure A A M) (Q : BimoduleStructure A A N)

/-- The contraction respects the outer left action. -/
theorem contraction_actFirstLeft_comm :
    A ◁ contraction P.actRight Q.actLeft ≫ actFirstLeft P.actLeft N =
      actFirstLeft P.actLeft N ≫ contraction P.actRight Q.actLeft := by
  simp only [actFirstLeft, contraction_eq]
  calc
    _ = 𝟙 _ ⊗≫ ((A ⊗ M) ◁ (η[A] ≫ Δ[A])) ▷ N ⊗≫
        ((α_ A M A).hom ≫ A ◁ P.actRight) ▷ (A ⊗ N) ⊗≫
          ((A ⊗ M) ◁ Q.actLeft ≫ P.actLeft ▷ N) := by monoidal
    _ = 𝟙 _ ⊗≫ ((A ⊗ M) ◁ (η[A] ≫ Δ[A])) ▷ N ⊗≫
        ((α_ A M A).hom ≫ A ◁ P.actRight ≫ P.actLeft) ▷ (A ⊗ N) ⊗≫ M ◁ Q.actLeft := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((A ⊗ M) ◁ (η[A] ≫ Δ[A]) ≫ P.actLeft ▷ (A ⊗ A)) ▷ N ⊗≫
          P.actRight ▷ (A ⊗ N) ⊗≫ M ◁ Q.actLeft := by
      rw [← P.actLeft_actRight]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The contraction respects the outer right action. -/
theorem contraction_actSecondRight_comm :
    contraction P.actRight Q.actLeft ▷ A ≫ actSecondRight Q.actRight M =
      actSecondRight Q.actRight M ≫ contraction P.actRight Q.actLeft := by
  simp only [actSecondRight, contraction_eq]
  calc
    _ = 𝟙 _ ⊗≫ M ◁ (η[A] ≫ Δ[A]) ▷ (N ⊗ A) ⊗≫ P.actRight ▷ (A ⊗ (N ⊗ A)) ⊗≫
        M ◁ (Q.actLeft ▷ A ≫ Q.actRight) := by monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (η[A] ≫ Δ[A]) ▷ (N ⊗ A) ⊗≫
        (P.actRight ▷ (A ⊗ (N ⊗ A)) ≫ M ◁ (A ◁ Q.actRight)) ⊗≫ M ◁ Q.actLeft := by
      rw [Q.actLeft_actRight]; monoidal
    _ = 𝟙 _ ⊗≫ M ◁ ((η[A] ≫ Δ[A]) ▷ (N ⊗ A) ≫ (A ⊗ A) ◁ Q.actRight) ⊗≫
        P.actRight ▷ (A ⊗ N) ⊗≫ M ◁ Q.actLeft := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

variable [IsIdempotentComplete C] (hA : Δ[A] ≫ μ[A] = 𝟙 A)

include hA in
/-- The contraction splits. -/
theorem exists_contraction_splitting :
    ∃ (Z : C) (i : Z ⟶ M ⊗ N) (e : M ⊗ N ⟶ Z),
      i ≫ e = 𝟙 Z ∧ e ≫ i = contraction P.actRight Q.actLeft :=
  IsIdempotentComplete.idempotents_split _ _
    (contraction_comp hA P.actRight_one P.actRight_mul
      (contraction_balanced P.actRight_mul Q.mul_actLeft))

/-- The image of the contraction. -/
def tensorOverObj : C := (exists_contraction_splitting P Q hA).choose

/-- The inclusion of the image. -/
def tensorOverIncl : tensorOverObj P Q hA ⟶ M ⊗ N :=
  (exists_contraction_splitting P Q hA).choose_spec.choose

/-- The projection onto the image. -/
def tensorOverProj : M ⊗ N ⟶ tensorOverObj P Q hA :=
  (exists_contraction_splitting P Q hA).choose_spec.choose_spec.choose

/-- The inclusion is a section of the projection. -/
@[reassoc (attr := simp)]
theorem tensorOverIncl_proj : tensorOverIncl P Q hA ≫ tensorOverProj P Q hA = 𝟙 _ :=
  (exists_contraction_splitting P Q hA).choose_spec.choose_spec.choose_spec.1

/-- The projection followed by the inclusion is the contraction. -/
@[reassoc]
theorem tensorOverProj_incl :
    tensorOverProj P Q hA ≫ tensorOverIncl P Q hA = contraction P.actRight Q.actLeft :=
  (exists_contraction_splitting P Q hA).choose_spec.choose_spec.choose_spec.2

instance isSplitEpi_tensorOverProj : IsSplitEpi (tensorOverProj P Q hA) :=
  IsSplitEpi.mk' ⟨tensorOverIncl P Q hA, tensorOverIncl_proj P Q hA⟩

instance epi_tensorOverProj_whiskerRight (Z : C) : Epi (tensorOverProj P Q hA ▷ Z) :=
  inferInstanceAs (Epi ((tensorRight Z).map (tensorOverProj P Q hA)))

instance epi_whiskerLeft_tensorOverProj (Z : C) : Epi (Z ◁ tensorOverProj P Q hA) :=
  inferInstanceAs (Epi ((tensorLeft Z).map (tensorOverProj P Q hA)))

/-- The contraction followed by the projection is the projection. -/
@[reassoc]
theorem contraction_tensorOverProj :
    contraction P.actRight Q.actLeft ≫ tensorOverProj P Q hA = tensorOverProj P Q hA := by
  rw [← tensorOverProj_incl P Q hA, Category.assoc, tensorOverIncl_proj, Category.comp_id]

/-- The inclusion followed by the contraction is the inclusion. -/
@[reassoc]
theorem tensorOverIncl_contraction :
    tensorOverIncl P Q hA ≫ contraction P.actRight Q.actLeft = tensorOverIncl P Q hA := by
  rw [← tensorOverProj_incl P Q hA, tensorOverIncl_proj_assoc]

/-- The projection is balanced. -/
theorem tensorOverProj_isBalanced :
    IsBalancedPairing P.actRight Q.actLeft (tensorOverProj P Q hA) := by
  rw [← contraction_tensorOverProj P Q hA]
  exact (contraction_isBalanced P.actRight_mul Q.mul_actLeft).comp _

/-- A balanced morphism factors through the projection. -/
@[reassoc]
theorem tensorOverProj_incl_comp {Z : C} {h : M ⊗ N ⟶ Z}
    (hh : IsBalancedPairing P.actRight Q.actLeft h) :
    tensorOverProj P Q hA ≫ tensorOverIncl P Q hA ≫ h = h := by
  rw [tensorOverProj_incl_assoc, contraction_comp hA P.actRight_one P.actRight_mul hh]

/-- The left action of the image. -/
def tensorOverLeft : A ⊗ tensorOverObj P Q hA ⟶ tensorOverObj P Q hA :=
  A ◁ tensorOverIncl P Q hA ≫ actFirstLeft P.actLeft N ≫ tensorOverProj P Q hA

/-- The right action of the image. -/
def tensorOverRight : tensorOverObj P Q hA ⊗ A ⟶ tensorOverObj P Q hA :=
  tensorOverIncl P Q hA ▷ A ≫ actSecondRight Q.actRight M ≫ tensorOverProj P Q hA

/-- The projection respects the left action. -/
@[reassoc]
theorem tensorOverProj_left : A ◁ tensorOverProj P Q hA ≫ tensorOverLeft P Q hA =
    actFirstLeft P.actLeft N ≫ tensorOverProj P Q hA := by
  rw [tensorOverLeft, ← whiskerLeft_comp_assoc, tensorOverProj_incl,
    reassoc_of% (contraction_actFirstLeft_comm P Q), contraction_tensorOverProj]

/-- The inclusion respects the left action. -/
@[reassoc]
theorem tensorOverIncl_left : A ◁ tensorOverIncl P Q hA ≫ actFirstLeft P.actLeft N =
    tensorOverLeft P Q hA ≫ tensorOverIncl P Q hA := by
  simp only [tensorOverLeft, Category.assoc, tensorOverProj_incl]
  rw [← contraction_actFirstLeft_comm, ← whiskerLeft_comp_assoc, tensorOverIncl_contraction]

/-- The projection respects the right action. -/
@[reassoc]
theorem tensorOverProj_right : tensorOverProj P Q hA ▷ A ≫ tensorOverRight P Q hA =
    actSecondRight Q.actRight M ≫ tensorOverProj P Q hA := by
  rw [tensorOverRight, ← comp_whiskerRight_assoc, tensorOverProj_incl,
    reassoc_of% (contraction_actSecondRight_comm P Q), contraction_tensorOverProj]

/-- The inclusion respects the right action. -/
@[reassoc]
theorem tensorOverIncl_right : tensorOverIncl P Q hA ▷ A ≫ actSecondRight Q.actRight M =
    tensorOverRight P Q hA ≫ tensorOverIncl P Q hA := by
  simp only [tensorOverRight, Category.assoc, tensorOverProj_incl]
  rw [← contraction_actSecondRight_comm, ← comp_whiskerRight_assoc, tensorOverIncl_contraction]

/-- The image is a bimodule by the outer actions. -/
def tensorOverBimodule : BimoduleStructure A A (tensorOverObj P Q hA) where
  actLeft := tensorOverLeft P Q hA
  actRight := tensorOverRight P Q hA
  one_actLeft := by
    have h := (pairBimodule P Q).one_actLeft
    simp only [pairBimodule] at h
    rw [tensorOverLeft, ← whisker_exchange_assoc, reassoc_of% h, leftUnitor_naturality_assoc,
      tensorOverIncl_proj, Category.comp_id]
  mul_actLeft := by
    have h := (pairBimodule P Q).mul_actLeft
    simp only [pairBimodule] at h
    have := mono_of_mono_fac (tensorOverIncl_proj P Q hA)
    rw [← cancel_mono (tensorOverIncl P Q hA)]
    simp only [Category.assoc]
    rw [← tensorOverIncl_left, ← whiskerLeft_comp_assoc A (tensorOverLeft P Q hA),
      ← tensorOverIncl_left, ← whisker_exchange_assoc, h, MonoidalCategory.whiskerLeft_comp_assoc,
      associator_naturality_right_assoc]
  actRight_one := by
    have h := (pairBimodule P Q).actRight_one
    simp only [pairBimodule] at h
    rw [tensorOverRight, whisker_exchange_assoc, reassoc_of% h, rightUnitor_naturality_assoc,
      tensorOverIncl_proj, Category.comp_id]
  actRight_mul := by
    have h := (pairBimodule P Q).actRight_mul
    simp only [pairBimodule] at h
    have := mono_of_mono_fac (tensorOverIncl_proj P Q hA)
    rw [← cancel_mono (tensorOverIncl P Q hA)]
    simp only [Category.assoc]
    rw [← tensorOverIncl_right, ← comp_whiskerRight_assoc (tensorOverRight P Q hA),
      ← tensorOverIncl_right, whisker_exchange_assoc, h, comp_whiskerRight_assoc,
      associator_inv_naturality_left_assoc]
  actLeft_actRight := by
    have h := (pairBimodule P Q).actLeft_actRight
    simp only [pairBimodule] at h
    have := mono_of_mono_fac (tensorOverIncl_proj P Q hA)
    rw [← cancel_mono (tensorOverIncl P Q hA)]
    simp only [Category.assoc]
    rw [← tensorOverIncl_right, ← comp_whiskerRight_assoc (tensorOverLeft P Q hA),
      ← tensorOverIncl_left, comp_whiskerRight_assoc, h, associator_naturality_middle_assoc,
      ← whiskerLeft_comp_assoc A (tensorOverIncl P Q hA ▷ A), tensorOverIncl_right,
      whiskerLeft_comp_assoc, tensorOverIncl_left]

end DefectTQFT

end
