/-
A complex of two summands in neighbouring degrees as an extension of two complexes of one summand.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.OneSummand
import Canon.Lemmas.BarNatan.JonesWenzl.Extension
import Mathlib.Algebra.Homology.Double

/-!
# The extension carried by a morphism of summands

For a morphism `φ : X₀ ⟶ X₁` of summands the two-term complex of the matrix `φ` contains its
target and has its source as quotient, split in every degree.

## Main results

* `BarNatan.nonempty_doubleSplitting`.
* `BarNatan.singleIsoOneSummand`: a complex concentrated in one degree with one summand.
-/

open CategoryTheory Limits

noncomputable section

namespace BarNatan

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] {c : ComplexShape ℤ}

open TwistedSum

/-- The formal sum with one summand as the chain object of a complex of one summand. -/
def embeddingIsoSummand (r : ℤ) (X : C) :
    (Mat_.embedding C).obj X ≅ (oneSummand c r X).X r where
  hom := fun _ _ => 𝟙 X
  inv := fun _ _ => 𝟙 X
  hom_inv_id := by
    ext x y
    rw [show x = y from Subsingleton.elim (α := PUnit) _ _, Mat_.id_apply_self]
    exact (Fintype.sum_subsingleton (fun _ : PLift (r = r) => 𝟙 X ≫ 𝟙 X) ⟨rfl⟩).trans
      (Category.id_comp (𝟙 X))
  inv_hom_id := by
    ext x y
    rw [show x = y from Subsingleton.elim (α := PLift (r = r)) _ _, Mat_.id_apply_self]
    exact (Fintype.sum_subsingleton (fun _ : PUnit => 𝟙 X ≫ 𝟙 X) PUnit.unit).trans
      (Category.id_comp (𝟙 X))

/-- A complex with one summand in its only degree is the complex of that summand. -/
def singleIsoOneSummand (r : ℤ) (X : C) :
    (HomologicalComplex.single (Mat_ C) c r).obj ((Mat_.embedding C).obj X) ≅ oneSummand c r X :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => if h : i = r then
      HomologicalComplex.singleObjXIsoOfEq c r _ i h ≪≫ embeddingIsoSummand r X ≪≫
        (oneSummand c r X).XIsoOfEq h.symm
      else (HomologicalComplex.isZero_single_obj_X c r _ i h).iso (isZero_oneSummand X h))
    fun i j _ => by
      rw [show ((HomologicalComplex.single (Mat_ C) c r).obj ((Mat_.embedding C).obj X)).d i j = 0
          from HomologicalComplex.single_obj_d _ _ _ _ _,
        show (oneSummand c r X).d i j = 0 from rfl, comp_zero, zero_comp]

variable {p q : ℤ} {X₀ X₁ : C} (φ : X₀ ⟶ X₁) (h : c.Rel p q)

/-- In its target degree the two-term complex is the complex of the target. -/
def doubleTargetIso (hpq : p ≠ q) {i : ℤ} (hi : i = q) :
    (HomologicalComplex.double ((Mat_.embedding C).map φ) h).X i ≅ (oneSummand c q X₁).X i :=
  (HomologicalComplex.double _ h).XIsoOfEq hi ≪≫ HomologicalComplex.doubleXIso₁ _ h hpq ≪≫
    embeddingIsoSummand q X₁ ≪≫ ((oneSummand c q X₁).XIsoOfEq hi).symm

/-- In its source degree the two-term complex is the complex of the source. -/
def doubleSourceIso {i : ℤ} (hi : i = p) :
    (HomologicalComplex.double ((Mat_.embedding C).map φ) h).X i ≅ (oneSummand c p X₀).X i :=
  (HomologicalComplex.double _ h).XIsoOfEq hi ≪≫ HomologicalComplex.doubleXIso₀ _ h ≪≫
    embeddingIsoSummand p X₀ ≪≫ ((oneSummand c p X₀).XIsoOfEq hi).symm

/-- **The two-term complex of a morphism of summands is an extension** of its source by its
target. -/
theorem nonempty_doubleSplitting (hpq : p ≠ q) :
    Nonempty (Splitting (oneSummand c q X₁) (oneSummand c p X₀)
      (HomologicalComplex.double ((Mat_.embedding C).map φ) h)) := by
  classical
  refine ⟨{
    incl :=
      { f := fun i => if hi : i = q then (doubleTargetIso φ h hpq hi).inv else 0
        comm' := fun i j _ => ?_ }
    proj :=
      { f := fun i => if hi : i = p then (doubleSourceIso φ h hi).hom else 0
        comm' := fun i j _ => ?_ }
    ret := fun i => if hi : i = q then (doubleTargetIso φ h hpq hi).hom else 0
    sec := fun i => if hi : i = p then (doubleSourceIso φ h hi).inv else 0
    incl_ret := fun i => ?_
    sec_proj := fun i => ?_
    total := fun i => ?_
    incl_proj := fun i => ?_ }⟩
  · rw [show (oneSummand c q X₁).d i j = 0 from rfl, zero_comp]
    by_cases hi : i = q
    · rw [HomologicalComplex.double_d_eq_zero₀ _ h i j (fun hp => hpq (hp.symm.trans hi)),
        comp_zero]
    · exact (isZero_oneSummand X₁ hi).eq_of_src _ _
  · rw [show (oneSummand c p X₀).d i j = 0 from rfl, comp_zero]
    by_cases hj : j = p
    · rw [HomologicalComplex.double_d_eq_zero₁ _ h i j (fun hq => hpq (hj.symm.trans hq)),
        zero_comp]
    · exact (isZero_oneSummand X₀ hj).eq_of_tgt _ _
  · by_cases hi : i = q
    · simp only [dif_pos hi]
      exact (doubleTargetIso φ h hpq hi).inv_hom_id
    · exact (isZero_oneSummand X₁ hi).eq_of_src _ _
  · by_cases hi : i = p
    · simp only [dif_pos hi]
      exact (doubleSourceIso φ h hi).inv_hom_id
    · exact (isZero_oneSummand X₀ hi).eq_of_src _ _
  · by_cases hq : i = q
    · have hp : i ≠ p := fun hp => hpq (hp.symm.trans hq)
      simp only [dif_pos hq, dif_neg hp, zero_comp, add_zero]
      exact (doubleTargetIso φ h hpq hq).hom_inv_id
    · by_cases hp : i = p
      · simp only [dif_pos hp, dif_neg hq, zero_comp, zero_add]
        exact (doubleSourceIso φ h hp).hom_inv_id
      · exact (HomologicalComplex.isZero_double_X _ h i hp hq).eq_of_src _ _
  · by_cases hq : i = q
    · simp only [dif_neg fun hp : i = p => hpq (hp.symm.trans hq), comp_zero]
    · exact (isZero_oneSummand X₁ hq).eq_of_src _ _

end BarNatan

end
