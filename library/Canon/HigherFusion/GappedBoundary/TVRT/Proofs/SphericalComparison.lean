/-
A cocentre module over a pivotal fusion category is linearly the centre.
-/
import Canon.HigherFusion.GappedBoundary.CocentreModule
import Canon.Lemmas.HigherFusion.GappedBoundary.PivotalCocentre
import Canon.Lemmas.FieldTheoryResults.TVRT.CocentreLinear
import Canon.Lemmas.TensorCat.DoubleDualChange

/-!
# The cocentre module of a pivotal category

If `A` is the cocentre of `Φ` as a module category over `B`, and `Φ` has a pivotal structure for
some choice of right duals, then `A` is linearly equivalent to `B`.  A spherical structure is a
pivotal one, so this is the comparison of the two circle values in the spherical case.

* `FieldTheoryResults.TVRT.linear_of_comp_faithful`: a functor is linear if it is so after a faithful
  linear functor.
* `FieldTheoryResults.TVRT.nonempty_pivotal_of_rightDuals`: being pivotal does not depend on the choice of
  duals.
* `FieldTheoryResults.TVRT.exists_centre_functor_over_forget`: the centre of a pivotal category maps by an
  equivalence over the category to the twisted half-braidings for any choice of duals.
* `FieldTheoryResults.TVRT.exists_linear_equivalence_acting_of_pivotal`: the comparison.
-/

open CategoryTheory MonoidalCategory TensorCat HigherFusion

noncomputable section

namespace FieldTheoryResults.TVRT

universe v₁ v₂ v₃ u₁ u₂ u₃ v u

/-- A functor is additive and linear when a faithful linear functor makes it so. -/
theorem linear_of_comp_faithful {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D]
    {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear ℂ E]
    (K : C ⥤ D) (U : D ⥤ E) [U.Additive] [U.Linear ℂ] [U.Faithful]
    [(K ⋙ U).Additive] [(K ⋙ U).Linear ℂ] : ∃ _ : K.Additive, K.Linear ℂ := by
  refine ⟨⟨fun {X Y f g} => U.map_injective ?_⟩, ⟨fun {X Y} f r => U.map_injective ?_⟩⟩
  · simpa only [Functor.comp_map, U.map_add] using (K ⋙ U).map_add (f := f) (g := g)
  · simpa only [Functor.comp_map, U.map_smul] using (K ⋙ U).map_smul r f

/-- A pivotal structure for one choice of right duals gives one for every other. -/
theorem nonempty_pivotal_of_rightDuals {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (r : RightRigidCategory C) [d : RightRigidCategory C] [PivotalCategoryB C] :
    Nonempty (@PivotalCategoryB C _ _ r) := by
  open RightRigidCategory PivotalCategoryB in
  exact ⟨@PivotalCategoryB.mk C _ _ r
    (fun X => pivotalIso X ≪≫ doubleDualChangeIso d r X)
    (fun {X Y} f => by
      simp only [Iso.trans_hom, doubleDualChangeIso_hom]
      rw [← Category.assoc, pivotalIso_naturality, Category.assoc, Category.assoc]
      exact congrArg ((pivotalIso X).hom ≫ ·) (doubleDualChange_naturality d r f))
    (fun X Y => by
      simp only [Iso.trans_hom, doubleDualChangeIso_hom, Category.assoc]
      rw [← doubleDualChange_tensor d r, ← Category.assoc, pivotalIso_tensor,
        tensorHom_comp_tensorHom])⟩

/-- For right duals `r`, and others with a pivotal structure, the centre maps by an equivalence
to the twisted half-braidings for `r`, keeping underlying objects and morphisms. -/
theorem exists_centre_functor_over_forget {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (r : RightRigidCategory C) [RightRigidCategory C] [PivotalCategoryB C] :
    ∃ T : DrinfeldCenter C ⥤ @DrinfeldCocenter.ofRigid C _ _ r,
      T.IsEquivalence ∧ T ⋙ @DrinfeldCocenter.forget C _ _ r = DrinfeldCenter.forget C := by
  obtain ⟨P⟩ := nonempty_pivotal_of_rightDuals r
  exact ⟨@pivotalCocentre C _ _ r P, @pivotalCocentre_isEquivalence C _ _ r P, rfl⟩

/-- A cocentre module over a fusion category with a pivotal structure, for whatever choice of
right duals, is linearly equivalent to the braided category that acts on it. -/
theorem exists_linear_equivalence_acting_of_pivotal {B : Type 1} [Category.{0} B] [Preadditive B]
    [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B] {A : Type 1} [Category.{0} A]
    [Preadditive A] [Linear ℂ A] {m : MonoidalLeftAction B A} {Φ : FinTensorCat.{0, 0, 1} ℂ}
    (h : IsCocentreModule B A Φ m) [RightRigidCategory Φ.carrier] [PivotalCategoryB Φ.carrier] :
    ∃ (S : A ⥤ B) (_ : S.Additive), S.Linear ℂ ∧ S.IsEquivalence := by
  have key := fun r => exists_centre_functor_over_forget (C := Φ.carrier) r
  obtain ⟨r, e, G, _, _, ⟨he, he'⟩, ⟨hG, hG', -⟩, hGe, -⟩ := h
  obtain ⟨T, hT, hTf⟩ := key r
  -- from `B` through the centre and the twisted half-braidings to `A`
  let U := e.functor ⋙ @DrinfeldCocenter.forget Φ.carrier _ _ r
  let K : B ⥤ A := (G ⋙ T) ⋙ e.inverse
  have : U.Faithful := Functor.Faithful.comp _ _
  let i : G ⋙ DrinfeldCenter.forget Φ.carrier ≅ K ⋙ U :=
    Functor.isoWhiskerLeft G (eqToIso hTf.symm) ≪≫
      Functor.isoWhiskerLeft (G ⋙ T) (Functor.isoWhiskerRight e.counitIso.symm _)
  have := Functor.additive_of_iso i
  have := Functor.linear_of_iso ℂ i
  obtain ⟨_, _⟩ := linear_of_comp_faithful K U
  have : K.asEquivalence.functor.Additive := ‹K.Additive›
  have : K.asEquivalence.functor.Linear ℂ := ‹K.Linear ℂ›
  exact ⟨K.asEquivalence.inverse, K.asEquivalence.inverse_additive,
    K.asEquivalence.inverseLinear ℂ, inferInstance⟩

end FieldTheoryResults.TVRT

end
