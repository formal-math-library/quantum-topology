/-
A braided monoidal category as the data of a dicategory object with one 0-cell and one 1-cell.
-/
import Canon.Lemmas.FieldTheoryResults.BraidedDicategory.Categories
import Canon.FieldTheoryResults.Dicategory.Data
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# A braided monoidal category as dicategory data

A braided monoidal category gives dicategory data in the 2-category of categories with one 0-cell
and one 1-cell: the 2-cells are its objects, vertical composition is the tensor product, whiskers
are trivial and the switch is the braiding.
-/

noncomputable section

namespace FieldTheoryResults.BraidedDicategory

open CategoryTheory MonoidalCategory ConcreteTwoCategory Dicategory

variable (M : Type) [Category.{0} M]

/-- The cells: one 0-cell, one 1-cell and the objects of the category as 2-cells. -/
abbrev cells : Cells ConcreteTwoCategory.cat.{0, 0} where
  C₀ := point
  C₁ := point
  C₂ := category M
  s₀ := toPoint _
  t₀ := toPoint _
  s₁ := toPoint _
  t₁ := toPoint _
  target_source := toPoint_ext _ _
  target_target := toPoint_ext _ _
  isIso₀ := isIso_point
  isIso₁ := isIso_point
  fibration₁ D _ _ _ _ := ⟨D, Iso.refl D, Subsingleton.elim _ _, Subsingleton.elim _ _,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  fibration₂ h _ _ _ _ _ _ := ⟨h, Iso.refl h, Subsingleton.elim _ _, Subsingleton.elim _ _,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩

variable [MonoidalCategory M]

/-- The tensor product of two objects, on the pairs of objects over any category. -/
@[simps]
def tensorPairs {P : Type} [Category.{0} P] (F G : M ⥤ P) : StrictPullback F G ⥤ M where
  obj x := x.fst ⊗ x.snd
  map f := f.fst ⊗ₘ f.snd
  map_id _ := id_tensorHom_id _ _
  map_comp _ _ := (tensorHom_comp_tensorHom _ _ _ _).symm

/-- Vertical composition is the tensor product, whiskers are projections and identities units. -/
abbrev operations : Operations ConcreteTwoCategory.cat.{0, 0} where
  toCells := cells M
  id₁ := toPoint _
  id₁_source := toPoint_ext _ _
  id₁_target := toPoint_ext _ _
  hcomp := toPoint _
  hcomp_source := toPoint_ext _ _
  hcomp_target := toPoint_ext _ _
  id₂ := ⟨(Functor.const _).obj (𝟙_ M), ⟨⟩⟩
  id₂_source := toPoint_ext _ _
  id₂_target := toPoint_ext _ _
  vcomp := ⟨tensorPairs M (cells M).t₁.toFunctor (cells M).s₁.toFunctor, ⟨⟩⟩
  vcomp_source := toPoint_ext _ _
  vcomp_target := toPoint_ext _ _
  whiskerR := ⟨StrictPullback.π₁ _ _, ⟨⟩⟩
  whiskerR_source := toPoint_ext _ _
  whiskerR_target := toPoint_ext _ _
  whiskerL := ⟨StrictPullback.π₂ _ _, ⟨⟩⟩
  whiskerL_source := toPoint_ext _ _
  whiskerL_target := toPoint_ext _ _
  leftId := ⟨(Functor.const _).obj (𝟙_ M), ⟨⟩⟩
  leftId_source := toPoint_ext _ _
  leftId_target := toPoint_ext _ _
  rightId := ⟨(Functor.const _).obj (𝟙_ M), ⟨⟩⟩
  rightId_source := toPoint_ext _ _
  rightId_target := toPoint_ext _ _

/-- A morphism of the point is an identity. -/
theorem isEqToHom_point {a b : point.carrier} (f : a ⟶ b) : IsEqToHom f :=
  ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- Two morphisms of the point are equal up to equalities of their ends. -/
theorem isEqUpTo_point {a b a' b' : point.carrier} (f : a ⟶ b) (g : a' ⟶ b') : IsEqUpTo f g :=
  ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

variable [BraidedCategory M]

/-- The structure isomorphisms: unitors, associator and braiding of the category. -/
abbrev transformations : Transformations ConcreteTwoCategory.cat.{0, 0} where
  toOperations := operations M
  topId h := leftUnitor (C := M) h
  bottomId h := rightUnitor (C := M) h
  vassoc h k l _ _ := associator (C := M) h k l
  expandR _ _ _ := Iso.refl (C := M) (𝟙_ M)
  expandL _ _ _ := Iso.refl (C := M) (𝟙_ M)
  topId_source _ := isEqToHom_point _
  topId_target _ := isEqToHom_point _
  bottomId_source _ := isEqToHom_point _
  bottomId_target _ := isEqToHom_point _
  vassoc_source _ _ _ _ _ := isEqToHom_point _
  vassoc_target _ _ _ _ _ := isEqToHom_point _
  expandR_source _ _ _ := isEqToHom_point _
  expandR_target _ _ _ := isEqToHom_point _
  expandL_source _ _ _ := isEqToHom_point _
  expandL_target _ _ _ := isEqToHom_point _
  topId_isTwoIso := isTwoIso_of_natural fun {x y} m => by
    change (𝟙 (𝟙_ M) ⊗ₘ m) ≫ (leftUnitor _).hom = (leftUnitor _).hom ≫ m
    simp
  bottomId_isTwoIso := isTwoIso_of_natural fun {x y} m => by
    change (m ⊗ₘ 𝟙 (𝟙_ M)) ≫ (rightUnitor _).hom = (rightUnitor _).hom ≫ m
    simp
  vassoc_isTwoIso := isTwoIso_of_natural fun m =>
    associator_naturality (C := M) m.fst.fst m.fst.snd m.snd
  expandR_isTwoIso := isTwoIso_of_natural fun m =>
    (Category.comp_id _).trans (Category.id_comp _).symm
  expandL_isTwoIso := isTwoIso_of_natural fun m =>
    (Category.comp_id _).trans (Category.id_comp _).symm
  dewhiskerR h k _ _ _ := Iso.refl (C := M) (tensorObj (C := M) h k)
  dewhiskerL _ h k _ _ := Iso.refl (C := M) (tensorObj (C := M) h k)
  switch h k _ := BraidedCategory.braiding (C := M) h k
  dewhiskerR_source _ _ _ _ _ := isEqToHom_point _
  dewhiskerR_target _ _ _ _ _ := isEqToHom_point _
  dewhiskerL_source _ _ _ _ _ := isEqToHom_point _
  dewhiskerL_target _ _ _ _ _ := isEqToHom_point _
  switch_source _ _ _ := isEqToHom_point _
  switch_target _ _ _ := isEqToHom_point _
  dewhiskerR_isTwoIso := isTwoIso_of_natural fun m =>
    (Category.comp_id _).trans (Category.id_comp _).symm
  dewhiskerL_isTwoIso := isTwoIso_of_natural fun m =>
    (Category.comp_id _).trans (Category.id_comp _).symm
  switch_isTwoIso := isTwoIso_of_natural fun m =>
    BraidedCategory.braiding_naturality (C := M) m.fst m.snd
  whiskerAssocR h _ _ _ _ := Iso.refl (C := M) h
  whiskerAssocL _ _ k _ _ := Iso.refl (C := M) k
  whiskerAssocM _ h _ _ _ := Iso.refl (C := M) h
  hassoc _ _ _ _ _ := Iso.refl _
  hassoc_source _ _ _ _ _ := isEqToHom_point _
  hassoc_target _ _ _ _ _ := isEqToHom_point _
  whiskerAssocR_source _ _ _ _ _ := isEqUpTo_point _ _
  whiskerAssocL_source _ _ _ _ _ := isEqUpTo_point _ _
  whiskerAssocM_source _ _ _ _ _ := isEqUpTo_point _ _
  whiskerAssocR_target _ _ _ _ _ := isEqUpTo_point _ _
  whiskerAssocL_target _ _ _ _ _ := isEqUpTo_point _ _
  whiskerAssocM_target _ _ _ _ _ := isEqUpTo_point _ _
  whiskerAssocR_isTwoIso := isTwoIso_of_natural fun m =>
    (Category.comp_id _).trans (Category.id_comp _).symm
  whiskerAssocL_isTwoIso := isTwoIso_of_natural fun m =>
    (Category.comp_id _).trans (Category.id_comp _).symm
  whiskerAssocM_isTwoIso := isTwoIso_of_natural fun m =>
    (Category.comp_id _).trans (Category.id_comp _).symm
  hassoc_isTwoIso := isTwoIso_of_natural fun m =>
    (Category.comp_id _).trans (Category.id_comp _).symm
  passL h := rightUnitor (C := M) h ≪≫ (leftUnitor (C := M) h).symm
  passR h := rightUnitor (C := M) h ≪≫ (leftUnitor (C := M) h).symm
  swap _ := Iso.refl (C := M) (𝟙_ M)
  idExpandL _ _ _ := Iso.refl (C := M) (𝟙_ M)
  idExpandR _ _ _ := Iso.refl (C := M) (𝟙_ M)
  flip _ _ _ := Iso.refl (C := M) (𝟙_ M)
  passL_source _ := isEqToHom_point _
  passL_target _ := isEqToHom_point _
  passR_source _ := isEqToHom_point _
  passR_target _ := isEqToHom_point _
  swap_source _ := isEqToHom_point _
  swap_target _ := isEqToHom_point _
  idExpandL_source _ _ _ := isEqUpTo_point _ _
  idExpandL_target _ _ _ := isEqToHom_point _
  idExpandR_source _ _ _ := isEqUpTo_point _ _
  idExpandR_target _ _ _ := isEqToHom_point _
  flip_source _ _ _ := isEqUpTo_point _ _
  flip_target _ _ _ := isEqToHom_point _
  passL_isTwoIso := isTwoIso_of_natural fun m => by
    change (m ⊗ₘ 𝟙 (𝟙_ M)) ≫ (rightUnitor _).hom ≫ (leftUnitor _).inv =
      ((rightUnitor _).hom ≫ (leftUnitor _).inv) ≫ (𝟙 (𝟙_ M) ⊗ₘ m)
    simp
  passR_isTwoIso := isTwoIso_of_natural fun m => by
    change (m ⊗ₘ 𝟙 (𝟙_ M)) ≫ (rightUnitor _).hom ≫ (leftUnitor _).inv =
      ((rightUnitor _).hom ≫ (leftUnitor _).inv) ≫ (𝟙 (𝟙_ M) ⊗ₘ m)
    simp
  swap_isTwoIso := isTwoIso_of_natural fun m => (Category.comp_id _).trans (Category.id_comp _).symm
  idExpandL_isTwoIso := isTwoIso_of_natural fun m =>
    (Category.comp_id _).trans (Category.id_comp _).symm
  idExpandR_isTwoIso := isTwoIso_of_natural fun m =>
    (Category.comp_id _).trans (Category.id_comp _).symm
  flip_isTwoIso := isTwoIso_of_natural fun m => (Category.comp_id _).trans (Category.id_comp _).symm

end FieldTheoryResults.BraidedDicategory

end
