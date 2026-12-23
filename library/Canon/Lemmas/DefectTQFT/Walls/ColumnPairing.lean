/-
Objects of a column whose evaluation has a section.
-/
import Canon.Lemmas.TensorCat.Column.Indecomposable
import Canon.Lemmas.TensorCat.SemisimpleSplitEpi
import Canon.Lemmas.TensorCat.UnitComponentFamily

/-!
# Objects whose evaluation has a section

Let `U` be a simple direct summand of the unit object of an indecomposable multifusion category.
A direct sum of nonzero objects of the column of `U`, one or more for each component of the unit,
has an evaluation with a section.

* `DefectTQFT.Walls.exists_section_evaluation`: the statement for a given family.
* `DefectTQFT.Walls.exists_pairing_column`: such an object with its left dual exists.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TensorCat (componentSubcategory componentSubcategory_iff_unitor IsMultifusion IsLocallyFinite
  IsMultitensor UnitComponent)

namespace DefectTQFT.Walls

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A component contains the biproduct of a family of its objects. -/
theorem componentSubcategory_biproduct [HasZeroMorphisms C] {p q : 𝟙_ C ⟶ 𝟙_ C} {ι : Type}
    [Fintype ι] {X : ι → C} [HasBiproduct X] (h : ∀ i, componentSubcategory p q (X i)) :
    componentSubcategory p q (⨁ X) := by
  rw [componentSubcategory_iff_unitor]
  constructor <;> refine biproduct.hom_ext' _ _ fun i => ?_
  · rw [← TensorCat.leftUnitor_conj_naturality, ((componentSubcategory_iff_unitor _).1 (h i)).1,
      Category.id_comp, Category.comp_id]
  · rw [← TensorCat.rightUnitor_conj_naturality, ((componentSubcategory_iff_unitor _).1 (h i)).2,
      Category.id_comp, Category.comp_id]

/-- Every object lies in the component of the identity on either side. -/
theorem componentSubcategory_id (X : C) :
    componentSubcategory (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) X := by
  rw [componentSubcategory_iff_unitor]; simp

/-- An evaluation factors through the component of the left end of the object. -/
theorem evaluation_comp_idem {p q : 𝟙_ C ⟶ 𝟙_ C} {X Y : C} [ExactPairing Y X]
    (h : componentSubcategory p q X) : ε_ Y X ≫ p = ε_ Y X := by
  have hl := ((componentSubcategory_iff_unitor _).1
    (TensorCat.componentSubcategory_tensor h
      (TensorCat.componentSubcategory_of_exactPairing_right Y X h))).1
  have hp : (λ_ (𝟙_ C)).inv ≫ p ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = p := by
    simp [unitors_equal, unitors_inv_equal]
  conv_lhs => rw [← hp, ← TensorCat.leftUnitor_conj_naturality, hl, Category.id_comp]

/-- The evaluation of a nonzero object is not zero. -/
theorem evaluation_ne_zero [Preadditive C] [MonoidalPreadditive C] {X Y : C} [ExactPairing Y X]
    (hX : ¬ IsZero X) : ε_ Y X ≠ 0 := by
  intro h
  refine hX ((IsZero.iff_id_eq_zero _).2 ?_)
  have h' := ExactPairing.coevaluation_evaluation Y X
  rw [h, MonoidalPreadditive.zero_whiskerRight, comp_zero, comp_zero] at h'
  have : 𝟙 X = (ρ_ X).inv ≫ ((ρ_ X).hom ≫ (λ_ X).inv) ≫ (λ_ X).hom := by simp
  rw [this, ← h', zero_comp, comp_zero]

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsMultifusion k C] [LeftRigidCategory C]

omit [MonoidalLinear k C] in
include k in
/-- A biproduct of nonzero objects meeting every component of the unit on the left has an
evaluation with a section. -/
theorem exists_section_evaluation {n : ℕ} (c : Fin n → UnitComponent C)
    (hsum : ∑ a, (c a).idem = 𝟙 (𝟙_ C)) {ι : Type} [Fintype ι] (X : ι → C) [HasBiproduct X]
    (hX : ∀ a, ∃ i, componentSubcategory (c a).idem (𝟙 (𝟙_ C)) (X i) ∧ ¬ IsZero (X i)) :
    ∃ s : 𝟙_ C ⟶ (⨁ X) ⊗ (ᘁ(⨁ X) : C), s ≫ ε_ (ᘁ(⨁ X) : C) (⨁ X) = 𝟙 _ := by
  classical
  let := IsLocallyFinite.toAbelian k C
  have hepi : Epi (ε_ (ᘁ(⨁ X) : C) (⨁ X)) := by
    refine Preadditive.epi_of_cancel_zero _ fun {W} f hf => ?_
    suffices h : ∀ a, (c a).idem ≫ f = 0 by
      rw [← Category.id_comp f, ← hsum, Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun a _ => h a
    intro a
    obtain ⟨i, hi, hi0⟩ := hX a
    have hε : ε_ (ᘁ(X i) : C) (X i) ≫ f = 0 := by
      have hsplit : (ᘁ(biproduct.π X i)) ≫ (ᘁ(biproduct.ι X i)) = 𝟙 (ᘁ(X i) : C) := by
        rw [← comp_leftAdjointMate, biproduct.ι_π_self, leftAdjointMate_id]
      have : IsSplitEpi (ᘁ(biproduct.ι X i)) := ⟨⟨⟨_, hsplit⟩⟩⟩
      have : Epi (X i ◁ (ᘁ(biproduct.ι X i))) :=
        inferInstanceAs (Epi ((tensorLeft (X i)).map (ᘁ(biproduct.ι X i))))
      rw [← cancel_epi (X i ◁ (ᘁ(biproduct.ι X i))), comp_zero, ← Category.assoc,
        leftAdjointMate_comp_evaluation, Category.assoc, hf, comp_zero]
    have : Simple (c a).obj := (c a).simple_obj k
    have hπ : ε_ (ᘁ(X i) : C) (X i) ≫ (c a).π ≠ 0 := by
      intro h
      refine evaluation_ne_zero (Y := (ᘁ(X i) : C)) hi0 ?_
      rw [← evaluation_comp_idem (Y := (ᘁ(X i) : C)) hi, ← (c a).π_comp_ι, ← Category.assoc, h,
        zero_comp]
    have := epi_of_nonzero_to_simple hπ
    have h2 : (ε_ (ᘁ(X i) : C) (X i) ≫ (c a).π) ≫ (c a).ι ≫ f = 0 := by
      rw [Category.assoc, ← Category.assoc (c a).π, (c a).π_comp_ι, ← Category.assoc,
        evaluation_comp_idem hi, hε]
    rw [← (c a).π_comp_ι, Category.assoc, zero_of_epi_comp _ h2, comp_zero]
  obtain ⟨s, hs⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k
    (ε_ (ᘁ(⨁ X) : C) (⨁ X))
  exact ⟨s, (cancel_epi (ε_ (ᘁ(⨁ X) : C) (⨁ X))).1 (hs.trans (Category.comp_id _).symm)⟩

include k in
/-- In an indecomposable multifusion category there is an object in the column of a simple
summand of the unit whose evaluation with a left dual has a section. -/
theorem exists_pairing_column {U : C} (R : Retract U (𝟙_ C)) [Simple U]
    (hC : MonoidalCategory.IsIndecomposable C) :
    ∃ (V V' : C) (_ : ExactPairing V V'),
      componentSubcategory (R.r ≫ R.i) (𝟙 (𝟙_ C)) V ∧
      componentSubcategory (𝟙 (𝟙_ C)) (R.r ≫ R.i) V' ∧
      ∃ s : 𝟙_ C ⟶ V' ⊗ V, s ≫ ε_ V V' = 𝟙 _ := by
  classical
  obtain ⟨n, c, -, hsum, -⟩ := TensorCat.exists_fin_unitComponent k (C := C)
  choose X hX hX0 using fun a => TensorCat.Column.exists_mem_of_isIndecomposable k R hC (c a)
  have : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  obtain ⟨s, hs⟩ := exists_section_evaluation k c hsum X fun a => ⟨a,
    (componentSubcategory_iff_unitor _).2
      ⟨((componentSubcategory_iff_unitor _).1 (hX a)).1, by simp⟩, hX0 a⟩
  have hV : componentSubcategory (𝟙 (𝟙_ C)) (R.r ≫ R.i) (⨁ X) :=
    componentSubcategory_biproduct fun a => (hX a).toColumn
  exact ⟨(ᘁ(⨁ X) : C), ⨁ X, inferInstance,
    TensorCat.componentSubcategory_of_exactPairing_right _ _ hV, hV, s, hs⟩

end DefectTQFT.Walls
