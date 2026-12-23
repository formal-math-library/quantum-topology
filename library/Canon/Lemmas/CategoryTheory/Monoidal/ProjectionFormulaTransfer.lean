import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionOfCounit

/-!
# The projection formula from universal counits

An invertible map `R ⊗ B ⟶ R'` whose adjunct is a universal counit tensored with `F B` makes the
projection map invertible for every adjunction of `F`.  With the invariance of this under
isomorphisms of the two objects and the exchange of the factors, the projection formula stated on
chosen tensor products gives the invertibility of both projection maps of the functor of homotopy
categories.

## Main results

* `CategoryTheory.Adjunction.isIso_projectionMapRight_of_universal_counit`: the criterion.
* `CategoryTheory.Adjunction.isIso_projectionMapRight_congr`: invariance under isomorphism.
* `CategoryTheory.Adjunction.isIso_projectionMap_of_right`: the exchange of the factors.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.Adjunction

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C}

/-- If universal maps stand for values of the right adjoint and the map adjunct to the tensor
product of one of them with `F B` is invertible, then so is the projection map at `A` and `B`. -/
theorem isIso_projectionMapRight_of_universal_counit (adj : F ⊣ G) {A : D} {B : C} {R R' : C}
    (c : F.obj R ⟶ A) (c' : F.obj R' ⟶ A ⊗ F.obj B)
    (hc : ∀ V, Function.Bijective fun x : V ⟶ R => F.map x ≫ c)
    (hc' : ∀ V, Function.Bijective fun x : V ⟶ R' => F.map x ≫ c') (d : R ⊗ B ⟶ R')
    (hd : F.map d ≫ c' = δ F R B ≫ c ▷ F.obj B) [IsIso d] :
    IsIso (adj.projectionMapRight A B) := by
  obtain ⟨φ, hφ⟩ := exists_iso_of_universal_counit adj c hc
  obtain ⟨φ', hφ'⟩ := exists_iso_of_universal_counit adj c' hc'
  have key : φ.hom ▷ B ≫ adj.projectionMapRight A B = d ≫ φ'.hom := by
    apply (adj.homEquiv _ _).symm.injective
    rw [Adjunction.projectionMapRight, ← adj.homEquiv_naturality_left, Equiv.symm_apply_apply,
      adj.homEquiv_counit, F.map_comp, Category.assoc, hφ', hd, ← δ_natural_left_assoc,
      ← MonoidalCategory.comp_whiskerRight, hφ]
  exact IsIso.of_isIso_fac_left key

/-- Invertibility of the projection map only depends on the two objects up to isomorphism. -/
theorem isIso_projectionMapRight_congr (adj : F ⊣ G) {A A' : D} {B B' : C} (i : A ≅ A')
    (j : B ≅ B') [IsIso (adj.projectionMapRight A B)] :
    IsIso (adj.projectionMapRight A' B') := by
  have key : (G.map i.hom ⊗ₘ j.hom) ≫ adj.projectionMapRight A' B' =
      adj.projectionMapRight A B ≫ G.map (i.hom ⊗ₘ F.map j.hom) := by
    rw [Adjunction.projectionMapRight, Adjunction.projectionMapRight,
      ← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_right]
    congr 1
    rw [Category.assoc, ← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_def', Category.assoc,
      ← comp_whiskerRight]
    have h : F.map (G.map i.hom) ≫ adj.counit.app A' = adj.counit.app A ≫ i.hom :=
      adj.counit.naturality i.hom
    rw [h, comp_whiskerRight, whisker_exchange_assoc, tensorHom_def']
    rfl
  exact IsIso.of_isIso_fac_left key

/-- In a symmetric setting the projection maps with the two orders of the factors are invertible
together. -/
theorem isIso_projectionMap_of_right [SymmetricCategory C] [SymmetricCategory D]
    {F : C ⥤ D} [F.Braided] {G : D ⥤ C} (adj : F ⊣ G) (X : C) (Y : D)
    [IsIso (adj.projectionMapRight Y X)] : IsIso (adj.projectionMap X Y) := by
  have h : IsIso ((β_ (G.obj Y) X).hom ≫ adj.projectionMap X Y ≫
      G.map (β_ (F.obj X) Y).hom) := adj.projectionMapRight_eq Y X ▸ inferInstance
  have : IsIso (adj.projectionMap X Y ≫ G.map (β_ (F.obj X) Y).hom) :=
    IsIso.of_isIso_comp_left (β_ (G.obj Y) X).hom _
  exact IsIso.of_isIso_comp_right _ (G.map (β_ (F.obj X) Y).hom)

end CategoryTheory.Adjunction
