import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionFormulaTransfer

/-!
# Universal counits from the projection formula

When the projection map at `A` and `B` is invertible, so is every map `R ⊗ B ⟶ R'` between
universal objects whose adjunct is a universal counit tensored with `F B`.

## Main results

* `CategoryTheory.Adjunction.isIso_of_isIso_projectionMapRight`.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.Adjunction

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C}

/-- A map whose adjunct is a universal counit tensored with `F B` is invertible when the
projection map is. -/
theorem isIso_of_isIso_projectionMapRight (adj : F ⊣ G) {A : D} {B : C} {R R' : C}
    (c : F.obj R ⟶ A) (c' : F.obj R' ⟶ A ⊗ F.obj B)
    (hc : ∀ V, Function.Bijective fun x : V ⟶ R => F.map x ≫ c)
    (hc' : ∀ V, Function.Bijective fun x : V ⟶ R' => F.map x ≫ c') (d : R ⊗ B ⟶ R')
    (hd : F.map d ≫ c' = δ F R B ≫ c ▷ F.obj B) [IsIso (adj.projectionMapRight A B)] :
    IsIso d := by
  obtain ⟨φ, hφ⟩ := exists_iso_of_universal_counit adj c hc
  obtain ⟨φ', hφ'⟩ := exists_iso_of_universal_counit adj c' hc'
  have key : φ.hom ▷ B ≫ adj.projectionMapRight A B = d ≫ φ'.hom := by
    apply (adj.homEquiv _ _).symm.injective
    rw [Adjunction.projectionMapRight, ← adj.homEquiv_naturality_left, Equiv.symm_apply_apply,
      adj.homEquiv_counit, F.map_comp, Category.assoc, hφ', hd, ← δ_natural_left_assoc,
      ← MonoidalCategory.comp_whiskerRight, hφ]
  exact IsIso.of_isIso_fac_right key.symm

end CategoryTheory.Adjunction
