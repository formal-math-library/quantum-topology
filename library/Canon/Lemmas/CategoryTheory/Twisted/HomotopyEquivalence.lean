/-
Homotopy equivalences in a differential graded category.
-/
import Canon.Lemmas.CategoryTheory.Twisted.ClosedMorphisms
import Canon.Lemmas.ChainFactorization.ClosedSector.Filtration

/-!
# Composition with homotopy equivalences

A closed morphism of degree `0` of a differential graded category that has an inverse up to
boundaries induces quasi-isomorphisms on complexes of morphisms.

## Main definitions

* `CategoryTheory.ChainDGCategory.homotopyEquivalences`

## Main results

* `CategoryTheory.ChainDGCategory.isHomologyIso_leftComp`,
  `CategoryTheory.ChainDGCategory.isHomologyIso_rightComp`
-/

universe w v u

namespace CategoryTheory.ChainDGCategory

open ChainFactorization DGSymmetricMonoidalCategory

variable {R : Type w} [CommRing R] (C : Type u) [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C]

/-- The closed morphisms of degree `0` that have an inverse up to boundaries. -/
def homotopyEquivalences : MorphismProperty C := fun X Y f =>
  ∃ h : closedDegZero C f, quasiIso C (⟨f, h⟩ : (⟨X⟩ : ZeroCycleCategory C) ⟶ ⟨Y⟩)

variable {C} {X Y Z : C}

theorem homotopyEquivalences_of_inverse {f : X ⟶ Y} {g : Y ⟶ X} (hf : closedDegZero C f)
    (hg : closedDegZero C g) {h : X ⟶ X} (hh : h ∈ homDeg X X 1) (h₁ : d X X h = f ≫ g - 𝟙 X)
    {k : Y ⟶ Y} (hk : k ∈ homDeg Y Y 1) (h₂ : d Y Y k = g ≫ f - 𝟙 Y) :
    homotopyEquivalences C f :=
  ⟨hf, (Quotient.functor (zeroBoundaryRel C)).map (⟨g, hg⟩ : (⟨Y⟩ : ZeroCycleCategory C) ⟶ ⟨X⟩),
    (Functor.map_comp _ _ _).symm.trans ((Quotient.sound _ ⟨h, hh, h₁⟩).trans (Functor.map_id _ _)),
    (Functor.map_comp _ _ _).symm.trans ((Quotient.sound _ ⟨k, hk, h₂⟩).trans (Functor.map_id _ _))⟩

theorem homotopyEquivalences_of_isIso (f : X ⟶ Y) [IsIso f] (hf : closedDegZero C f) :
    homotopyEquivalences C f :=
  homotopyEquivalences_of_inverse hf (closedDegZero_inv f hf) (zero_mem _)
    (by rw [map_zero, IsIso.hom_inv_id, sub_self]) (zero_mem _)
    (by rw [map_zero, IsIso.inv_hom_id, sub_self])

theorem homotopyEquivalences_tensorHom [DGSymmetricMonoidalCategory R C] {X' Y' : C} {f : X ⟶ X'}
    {g : Y ⟶ Y'} (hf : homotopyEquivalences C f) (hg : homotopyEquivalences C g) :
    homotopyEquivalences C (tensorHom f g) :=
  ⟨closedDegZero_tensorHom hf.1 hg.1, quasiIso_tensorHom hf.1 hg.1 hf.2 hg.2⟩

/-- The composite of a boundary and a closed morphism is a boundary. -/
theorem exists_d_eq_comp (h : X ⟶ Y) {g : Y ⟶ Z} (hg : d Y Z g = 0) :
    ∃ h', d X Z h' = d X Y h ≫ g := by
  let a : (⟨X⟩ : WideSubcategory (closed C)) ⟶ ⟨Y⟩ := ⟨d X Y h, d_d h⟩
  let b : (⟨Y⟩ : WideSubcategory (closed C)) ⟶ ⟨Z⟩ := ⟨g, hg⟩
  obtain ⟨h', e⟩ := HomRel.comp_right (r := boundaryRel C) (f := a) (f' := ⟨0, map_zero _⟩) b
    ⟨h, (sub_zero _).symm⟩
  exact ⟨h', e.trans ((congrArg _ Limits.zero_comp).trans (sub_zero _))⟩

theorem isHomologyIso_leftComp {f : X ⟶ Y} (hf : homotopyEquivalences C f) (Z : C) :
    IsHomologyIso (d Y Z) (d X Z) (Linear.leftComp R Z f) := by
  obtain ⟨g, hg, ⟨h, -, h₁⟩, k, -, h₂⟩ := exists_inverse_of_quasiIso hf.1 hf.2
  refine ⟨LinearMap.ext fun x => (d_comp_of_left hf.1 x).symm, fun x hx => ?_, fun z hz => ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨t, ht⟩ := exists_d_eq_comp k hx
    refine ⟨g ≫ y - t, ?_⟩
    rw [map_sub, ht, d_comp_of_left hg, hy, h₂, Preadditive.sub_comp, Category.id_comp,
      Category.assoc, Linear.leftComp_apply, sub_sub_cancel]
  · obtain ⟨t, ht⟩ := exists_d_eq_comp h hz
    refine ⟨g ≫ z, by rw [d_comp_of_left hg, hz, Limits.comp_zero], -t, ?_⟩
    rw [map_neg, ht, h₁, Preadditive.sub_comp, Category.id_comp, Category.assoc,
      Linear.leftComp_apply, neg_sub]

theorem isHomologyIso_rightComp (X : C) {f : Y ⟶ Z} (hf : homotopyEquivalences C f) :
    IsHomologyIso (d X Y) (d X Z) (Linear.rightComp R X f) := by
  obtain ⟨g, hg, ⟨h, hh, h₁⟩, k, hk, h₂⟩ := exists_inverse_of_quasiIso hf.1 hf.2
  have key {W : C} {x : X ⟶ W} (hx : d X W x = 0) {t : W ⟶ W} (ht : t ∈ homDeg W W 1) :
      d X W (x ≫ t) = x ≫ d W W t := by
    rw [d_comp x ht, hx, Limits.zero_comp, smul_zero, add_zero]
  refine ⟨LinearMap.ext fun x => (d_comp_of_right x hf.1).symm, fun x hx => ?_, fun z hz => ?_⟩
  · rintro ⟨y, hy⟩
    refine ⟨y ≫ g - x ≫ h, ?_⟩
    rw [map_sub, key hx hh, d_comp_of_right _ hg, hy, h₁, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc, Linear.rightComp_apply, sub_sub_cancel]
  · refine ⟨z ≫ g, by rw [d_comp_of_right _ hg, hz, Limits.zero_comp], -(z ≫ k), ?_⟩
    rw [map_neg, key hz hk, h₂, Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
      Linear.rightComp_apply, neg_sub]

end CategoryTheory.ChainDGCategory
