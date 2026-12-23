import Canon.CategoryTheory.Bicategory.Linear.Completion
import Mathlib.CategoryTheory.Monoidal.Functor

universe v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory

namespace Mat_

section Entries

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A composite of matrices through an object with a single index `j` has entries
`f i j ≫ g j k`.
See more: Müger, From subfactors to categories and topology I, §2.1, prose, pdf p. 6.

Catalogue: qt-con-additive-biproduct-completion. -/
theorem comp_apply_of_forall_eq {M N K : Mat_ C} (f : M ⟶ N) (g : N ⟶ K) (i : M.ι) (k : K.ι)
    (j : N.ι) (hj : ∀ j', j' = j) : (f ≫ g) i k = f i j ≫ g j k := by
  rw [Mat_.comp_apply]
  exact Fintype.sum_eq_single j fun j' h => absurd (hj j') h

/-- The identity matrix of an object with at most one index has entries `eqToHom`.
See more: Müger, From subfactors to categories and topology I, §2.1, prose, pdf p. 6.

Catalogue: qt-con-additive-biproduct-completion. -/
theorem id_apply_of_forall_eq (M : Mat_ C) (h : ∀ a b : M.ι, a = b) (i j : M.ι) :
    (𝟙 M : Mat_.Hom M M) i j = eqToHom (congrArg M.X (h i j)) := by
  obtain rfl := h i j
  simp [Mat_.id_apply_self]

/-- The identity of the one-by-one matrix `[X]` has entry `𝟙 X`.
See more: Müger, From subfactors to categories and topology I, §2.1, prose, pdf p. 6.

Catalogue: qt-con-additive-biproduct-completion. -/
theorem embedding_id_apply (X : C) (i j : PUnit) :
    (𝟙 ((embedding C).obj X) : Mat_.Hom _ _) i j = 𝟙 X := by
  cases i; cases j; exact Mat_.id_apply_self _ _

end Entries

section Monoidal

variable (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

variable {C} in
/-- Right whiskering by a one-by-one matrix `[Y]` in `Mat_ C`: `(f ▷ [Y])_{(i, *), (j, *)}` is
`f i j ▷ Y`.
See more: Müger, From subfactors to categories and topology I, §2.1, prose, pdf p. 6.

Catalogue: qt-con-additive-biproduct-completion. -/
theorem whiskerRight_embedding_apply {M N : Mat_ C} (f : M ⟶ N) (Y : C) (i : M.ι × PUnit)
    (j : N.ι × PUnit) : (f ▷ (embedding C).obj Y : Mat_.Hom _ _) i j = f i.1 j.1 ▷ Y := by
  change f i.1 j.1 ▷ Y ≫ N.X j.1 ◁ (𝟙 ((embedding C).obj Y) : Mat_.Hom _ _) i.2 j.2 = _
  rw [embedding_id_apply]
  exact (by simp : f i.1 j.1 ▷ Y ≫ N.X j.1 ◁ 𝟙 Y = f i.1 j.1 ▷ Y)

variable {C} in
/-- Left whiskering by a one-by-one matrix `[X]` in `Mat_ C`: `([X] ◁ g)_{(*, i), (*, j)}` is
`X ◁ g i j`.
See more: Müger, From subfactors to categories and topology I, §2.1, prose, pdf p. 6.

Catalogue: qt-con-additive-biproduct-completion. -/
theorem embedding_whiskerLeft_apply (X : C) {M N : Mat_ C} (g : M ⟶ N) (i : PUnit × M.ι)
    (j : PUnit × N.ι) : ((embedding C).obj X ◁ g : Mat_.Hom _ _) i j = X ◁ g i.2 j.2 := by
  change (𝟙 ((embedding C).obj X) : Mat_.Hom _ _) i.1 j.1 ▷ M.X i.2 ≫ X ◁ g i.2 j.2 = _
  rw [embedding_id_apply]
  exact (by simp : 𝟙 X ▷ M.X i.2 ≫ X ◁ g i.2 j.2 = X ◁ g i.2 j.2)

variable {C} in
/-- The associator of `Mat_ C` at one-by-one matrices `[X]`, `[Y]`, `[Z]` has entry `α_ X Y Z`.
See more: Müger, From subfactors to categories and topology I, §2.1, prose, pdf p. 6.

Catalogue: qt-con-additive-biproduct-completion. -/
theorem embedding_associator_hom_apply (X Y Z : C) (i : (PUnit × PUnit) × PUnit)
    (j : PUnit × (PUnit × PUnit)) :
    ((α_ ((embedding C).obj X) ((embedding C).obj Y) ((embedding C).obj Z)).hom :
      Mat_.Hom _ _) i j = (α_ X Y Z).hom := by
  change (((𝟙 ((embedding C).obj X) : Mat_.Hom _ _) i.1.1 j.1 ▷ Y ≫
      X ◁ (𝟙 ((embedding C).obj Y) : Mat_.Hom _ _) i.1.2 j.2.1) ▷ Z ≫
      (X ⊗ Y) ◁ (𝟙 ((embedding C).obj Z) : Mat_.Hom _ _) i.2 j.2.2) ≫ (α_ X Y Z).hom = _
  simp only [embedding_id_apply]
  exact (by simp : ((𝟙 X ▷ Y ≫ X ◁ 𝟙 Y) ▷ Z ≫ (X ⊗ Y) ◁ 𝟙 Z) ≫ (α_ X Y Z).hom =
    (α_ X Y Z).hom)

variable {C} in
/-- The left unitor of `Mat_ C` at a one-by-one matrix `[X]` has entry `λ_ X`.
See more: Müger, From subfactors to categories and topology I, §2.1, prose, pdf p. 6.

Catalogue: qt-con-additive-biproduct-completion. -/
theorem embedding_leftUnitor_hom_apply (X : C) (i : Unit × PUnit) (j : PUnit) :
    ((λ_ ((embedding C).obj X)).hom : Mat_.Hom _ _) i j = (λ_ X).hom := by
  change (λ_ X).hom ≫ (𝟙 ((embedding C).obj X) : Mat_.Hom _ _) i.2 j = _
  rw [embedding_id_apply]
  exact Category.comp_id _

variable {C} in
/-- The right unitor of `Mat_ C` at a one-by-one matrix `[X]` has entry `ρ_ X`.
See more: Müger, From subfactors to categories and topology I, §2.1, prose, pdf p. 6.

Catalogue: qt-con-additive-biproduct-completion. -/
theorem embedding_rightUnitor_hom_apply (X : C) (i : PUnit × Unit) (j : PUnit) :
    ((ρ_ ((embedding C).obj X)).hom : Mat_.Hom _ _) i j = (ρ_ X).hom := by
  change (ρ_ X).hom ≫ (𝟙 ((embedding C).obj X) : Mat_.Hom _ _) i.1 j = _
  rw [embedding_id_apply]
  exact Category.comp_id _

/-- The compatibility of the additive completion `A^(+) = Mat_ A` with the monoidal structure of
`A`, on the embedding: `Mat_.embedding : A ⥤ Mat_ A` is monoidal for `Mat_.monoidalCategory`, with
`ε : 𝟙_ (Mat_ A) ≅ [𝟙_ A]` and `μ : [X] ⊗ [Y] ≅ [X ⊗ Y]` the one-by-one matrices whose entry is
the identity (`[X] ⊗ [Y]` is the one-term sum `X ⊗ Y` indexed by `PUnit × PUnit`).
See more: Müger, From subfactors to categories and topology I, §2.1, prose, pdf p. 6.
Catalogue: qt-con-additive-biproduct-completion. -/
noncomputable def embeddingCoreMonoidal : (embedding C).CoreMonoidal where
  εIso :=
    { hom := fun _ _ => 𝟙 (𝟙_ C)
      inv := fun _ _ => 𝟙 (𝟙_ C)
      hom_inv_id := Mat_.hom_ext _ _ fun (i j : Unit) => by
        erw [comp_apply_of_forall_eq _ _ _ _ PUnit.unit (fun _ => rfl),
          id_apply_of_forall_eq _ (fun (_ _ : Unit) => rfl)]
        exact Category.comp_id _
      inv_hom_id := Mat_.hom_ext _ _ fun (i j : PUnit) => by
        erw [comp_apply_of_forall_eq _ _ _ _ () (fun _ => rfl), embedding_id_apply]
        exact Category.comp_id _ }
  μIso X Y :=
    { hom := fun _ _ => 𝟙 (X ⊗ Y)
      inv := fun _ _ => 𝟙 (X ⊗ Y)
      hom_inv_id := Mat_.hom_ext _ _ fun (i j : PUnit × PUnit) => by
        erw [comp_apply_of_forall_eq _ _ _ _ PUnit.unit (fun _ => rfl),
          id_apply_of_forall_eq ((embedding C).obj X ⊗ (embedding C).obj Y)
            (fun (a b : PUnit × PUnit) => Prod.ext rfl rfl)]
        exact Category.comp_id _
      inv_hom_id := Mat_.hom_ext _ _ fun (i j : PUnit) => by
        erw [comp_apply_of_forall_eq _ _ _ _ (PUnit.unit, PUnit.unit) (fun _ => rfl),
          embedding_id_apply]
        exact Category.comp_id _ }
  μIso_hom_natural_left {X Y} f X' :=
    Mat_.hom_ext _ _ fun (i : PUnit × PUnit) (j : PUnit) => by
      erw [comp_apply_of_forall_eq _ _ _ _ (PUnit.unit, PUnit.unit) (fun _ => rfl),
        comp_apply_of_forall_eq _ _ _ _ PUnit.unit (fun _ => rfl), whiskerRight_embedding_apply]
      change f ▷ X' ≫ 𝟙 (Y ⊗ X') = 𝟙 (X ⊗ X') ≫ f ▷ X'
      simp
  μIso_hom_natural_right {X Y} X' f :=
    Mat_.hom_ext _ _ fun (i : PUnit × PUnit) (j : PUnit) => by
      erw [comp_apply_of_forall_eq _ _ _ _ (PUnit.unit, PUnit.unit) (fun _ => rfl),
        comp_apply_of_forall_eq _ _ _ _ PUnit.unit (fun _ => rfl), embedding_whiskerLeft_apply]
      change X' ◁ f ≫ 𝟙 (X' ⊗ Y) = 𝟙 (X' ⊗ X) ≫ X' ◁ f
      simp
  associativity X Y Z :=
    Mat_.hom_ext _ _ fun (i : (PUnit × PUnit) × PUnit) (j : PUnit) => by
      erw [comp_apply_of_forall_eq _ _ _ _ (PUnit.unit, PUnit.unit) (fun _ => rfl),
        comp_apply_of_forall_eq _ _ _ _ PUnit.unit (fun _ => rfl),
        comp_apply_of_forall_eq _ _ _ _ (PUnit.unit, PUnit.unit, PUnit.unit) (fun _ => rfl),
        comp_apply_of_forall_eq _ _ _ _ (PUnit.unit, PUnit.unit) (fun _ => rfl),
        whiskerRight_embedding_apply, embedding_whiskerLeft_apply,
        embedding_associator_hom_apply]
      change 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ (α_ X Y Z).hom =
        (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 (X ⊗ (Y ⊗ Z))
      simp
  left_unitality X :=
    Mat_.hom_ext _ _ fun (i : Unit × PUnit) (j : PUnit) => by
      erw [comp_apply_of_forall_eq _ _ _ _ (PUnit.unit, PUnit.unit) (fun _ => rfl),
        comp_apply_of_forall_eq _ _ _ _ PUnit.unit (fun _ => rfl),
        embedding_leftUnitor_hom_apply, whiskerRight_embedding_apply]
      change (λ_ X).hom = 𝟙 (𝟙_ C) ▷ X ≫ 𝟙 (𝟙_ C ⊗ X) ≫ (λ_ X).hom
      simp
  right_unitality X :=
    Mat_.hom_ext _ _ fun (i : PUnit × Unit) (j : PUnit) => by
      erw [comp_apply_of_forall_eq _ _ _ _ (PUnit.unit, PUnit.unit) (fun _ => rfl),
        comp_apply_of_forall_eq _ _ _ _ PUnit.unit (fun _ => rfl),
        embedding_rightUnitor_hom_apply, embedding_whiskerLeft_apply]
      change (ρ_ X).hom = X ◁ 𝟙 (𝟙_ C) ≫ 𝟙 (X ⊗ 𝟙_ C) ≫ (ρ_ X).hom
      simp

/-- The embedding `A ⥤ A^(+) = Mat_ A` of a monoidal preadditive category into its additive
completion is a monoidal functor (the structure `embeddingCoreMonoidal`).
See more: Müger, From subfactors to categories and topology I, §2.1, prose, pdf p. 6.
Catalogue: qt-con-additive-biproduct-completion. -/
noncomputable instance embeddingMonoidal : (embedding C).Monoidal :=
  (embeddingCoreMonoidal C).toMonoidal

variable {C}

/-- The unit morphism `ε : 𝟙_ (Mat_ C) ⟶ [𝟙_ C]` of the embedding has entry `𝟙 (𝟙_ C)`.
See more: Müger, From subfactors to categories and topology I, §2.1, prose, pdf p. 6.
Catalogue: qt-con-additive-biproduct-completion. -/
theorem embedding_ε_apply (i : Unit) (j : PUnit) :
    (Functor.LaxMonoidal.ε (embedding C) : Mat_.Hom _ _) i j = 𝟙 (𝟙_ C) :=
  rfl

/-- The tensorator `μ : [X] ⊗ [Y] ⟶ [X ⊗ Y]` of the embedding has entry `𝟙 (X ⊗ Y)`.
See more: Müger, From subfactors to categories and topology I, §2.1, prose, pdf p. 6.
Catalogue: qt-con-additive-biproduct-completion. -/
theorem embedding_μ_apply (X Y : C) (i : PUnit × PUnit) (j : PUnit) :
    (Functor.LaxMonoidal.μ (embedding C) X Y : Mat_.Hom _ _) i j = 𝟙 (X ⊗ Y) :=
  rfl

/-- The inverse unit morphism `η : [𝟙_ C] ⟶ 𝟙_ (Mat_ C)` of the embedding has entry `𝟙 (𝟙_ C)`.
See more: Müger, From subfactors to categories and topology I, §2.1, prose, pdf p. 6.
Catalogue: qt-con-additive-biproduct-completion. -/
theorem embedding_η_apply (i : PUnit) (j : Unit) :
    (Functor.OplaxMonoidal.η (embedding C) : Mat_.Hom _ _) i j = 𝟙 (𝟙_ C) :=
  rfl

/-- The inverse tensorator `δ : [X ⊗ Y] ⟶ [X] ⊗ [Y]` of the embedding has entry `𝟙 (X ⊗ Y)`.
See more: Müger, From subfactors to categories and topology I, §2.1, prose, pdf p. 6.
Catalogue: qt-con-additive-biproduct-completion. -/
theorem embedding_δ_apply (X Y : C) (i : PUnit) (j : PUnit × PUnit) :
    (Functor.OplaxMonoidal.δ (embedding C) X Y : Mat_.Hom _ _) i j = 𝟙 (X ⊗ Y) :=
  rfl

end Monoidal

end Mat_

end CategoryTheory
