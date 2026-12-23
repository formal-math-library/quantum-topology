import Canon.Lemmas.ComplementaryLemmas.Quasicategory.NerveMonoids
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.ProductCone
import Canon.Lemmas.ComplementaryLemmas.Spectral.StrictAbelianSchemes
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.NerveColimit

/-!
# Nerve maps, discrete points and finite products
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial SSet

noncomputable section

namespace ComplementaryLemmas.Spectral

/-- Restriction along the identity does nothing. -/
theorem comp_ihom_map_pre_app {A D T S : SSet.{u}} (f : S ⟶ (ihom A).obj ((ihom D).obj T))
    (φ : D ⟶ D) (hφ : φ = 𝟙 D) {n : SimplexCategoryᵒᵖ} (y : S.obj n) :
    (f ≫ (ihom A).map ((pre φ).app T)).app n y = f.app n y := by
  subst hφ
  rw [pre_id]
  exact congrArg (fun k => (f ≫ k).app n y) ((ihom A).map_id _)

variable {C J : Type (u + 1)} [Category.{u} C] [Category.{u} J]

/-- The points of a diagram of spaces are the diagram of their points. -/
theorem nerveMap_comp_discretePoints {A : Type (u + 1)} [Category.{u} A] (G : A ⥤ C)
    (F : C ⥤ J ⥤ Type u) : nerveMap G ≫ discretePoints F = discretePoints (G ⋙ F) := by
  rw [discretePoints, ← curry_natural_left]
  rfl

/-- A functor whose nerve preserves finite products preserves finite products. -/
theorem preservesFiniteProducts_of_nerveMap {A : Type (u + 1)} [Category.{u} A] {F : A ⥤ C}
    (h : SSet.PreservesFiniteProducts (nerveMap F)) : PreservesFiniteProducts F := by
  have h' := preservesProductCones_of_preservesFiniteProducts h
  have e : F = InfinityCat.nerveToHo ⋙ (hoFunctor.map (nerveMap F)).toFunctor ⋙
      NerveMonoids.ofNerve C :=
    (InfinityCat.OrdinaryMonads.nerveToHo_comp_indexFunctor_nerveMap F).symm.trans
      (congrArg (InfinityCat.nerveToHo ⋙ ·)
        (InfinityCat.mapHomotopyCategory_comp_indexFunctor (𝟙 (nerve C)) (nerveMap F)).symm)
  refine ⟨fun n => ?_⟩
  have : PreservesLimitsOfShape (Discrete (Fin n)) (hoFunctor.map (nerveMap F)).toFunctor :=
    ⟨⟨fun hc => NerveProducts.nonempty_isLimit_of_isProductCone
      (h' (Fin n) _ _ (NerveProducts.isProductCone_nerve_iff.2 ⟨hc⟩))⟩⟩
  have h₁ : PreservesLimitsOfShape (Discrete (Fin n)) (InfinityCat.nerveToHo (C := A)) :=
    inferInstance
  have h₂ : PreservesLimitsOfShape (Discrete (Fin n)) (NerveMonoids.ofNerve C) := inferInstance
  have h₃ : PreservesLimitsOfShape (Discrete (Fin n))
      ((hoFunctor.map (nerveMap F)).toFunctor ⋙ NerveMonoids.ofNerve C) :=
    comp_preservesLimitsOfShape (hoFunctor.map (nerveMap F)).toFunctor (NerveMonoids.ofNerve C)
  rw [e]
  exact @comp_preservesLimitsOfShape _ _ _ _ _ _ _ _ _ _ h₁ h₃

variable {spec : Jᵒᵖ ⥤ C} [spec.Full] [spec.Faithful] {P : Fin 5 → ObjectProperty C}
  [∀ i, (P i).IsClosedUnderIsomorphisms]

end ComplementaryLemmas.Spectral
