import Canon.Lemmas.CategoryTheory.CategoricalPullbackComparison
import Canon.Lemmas.CobordismGeneral.Nerves.GroupoidSquare
import Canon.Lemmas.FurtherTheory.RelativeMapping.NerveFibreProduct

/-!
# Categorical pullback squares of groupoids and their nerves

A strictly commutative square of categories glues exactly when its corner is, by comparison,
equivalent to the categorical pullback of the other three.  For groupoids it then gives a homotopy
pullback square of nerves; no leg has to lift isomorphisms.

## Main results

* `CobordismGeneral.Nerves.isEquivalence_comparison_iff_isGlueSquare`
* `CobordismGeneral.Nerves.IsGlueSquare.isHomotopyPullback_nerveMap`
-/

universe u

open CategoryTheory Limits HigherCat CategoricalPullback.CatCommSqOver

namespace CobordismGeneral.Nerves

/-- A strictly commutative square glues exactly when its comparison with the categorical pullback is
an equivalence. -/
theorem isEquivalence_comparison_iff_isGlueSquare {E A B C : Type u} [Category.{u} E]
    [Category.{u} A] [Category.{u} B] [Category.{u} C] {S : E ⥤ A} {T : E ⥤ B} {P : A ⥤ C}
    {Q : B ⥤ C} (w : S ⋙ P = T ⋙ Q) :
    ((toFunctorToCategoricalPullback P Q E).obj ⟨S, T, eqToIso w⟩).IsEquivalence ↔
      IsGlueSquare S T P Q := by
  have hw (x : E) : P.obj (S.obj x) = Q.obj (T.obj x) := Functor.congr_obj w x
  have hi (x : E) : (eqToIso w).hom.app x = eqToHom (hw x) := by simp [eqToHom_app]
  have hc {x y : E} (f : S.obj x ⟶ S.obj y) (g : T.obj x ⟶ T.obj y) :
      P.map f ≫ (eqToIso w).hom.app y = (eqToIso w).hom.app x ≫ Q.map g ↔
        HEq (P.map f) (Q.map g) := by
    rw [hi, hi]
    exact ⟨fun h => (comp_eqToHom_heq _ _).symm.trans ((heq_of_eq h).trans (eqToHom_comp_heq _ _)),
      fun h => eq_of_heq ((comp_eqToHom_heq _ _).trans (h.trans (eqToHom_comp_heq _ _).symm))⟩
  have he {a : A} {b : B} (φ : P.obj a ≅ Q.obj b) (z : E) (α : S.obj z ≅ a) (γ : T.obj z ≅ b) :
      P.map α.hom ≫ φ.hom = (eqToIso w).hom.app z ≫ Q.map γ.hom ↔
        HEq (P.map α.hom ≫ φ.hom) (Q.map γ.hom) := by
    rw [hi]
    exact ⟨fun h => (heq_of_eq h).trans (eqToHom_comp_heq _ _),
      fun h => eq_of_heq (h.trans (eqToHom_comp_heq _ _).symm)⟩
  rw [isEquivalence_comparison_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨w, fun {x y} f g hS hT => ?_, fun {x y} f g hfg => (h₂ x y f g ((hc f g).2 hfg)).exists,
      fun a b φ => ?_⟩
    · exact (h₂ x y (S.map g) (T.map g) ((eqToIso w).hom.naturality g)).unique ⟨hS, hT⟩ ⟨rfl, rfl⟩
    · obtain ⟨z, α, γ, hz⟩ := h₁ a b φ
      exact ⟨z, α, γ, (he φ z α γ).1 hz⟩
  · intro h
    refine ⟨fun a b φ => ?_, fun x y f g hfg => ?_⟩
    · obtain ⟨z, α, γ, hz⟩ := h.essSurj a b φ
      exact ⟨z, α, γ, (he φ z α γ).2 hz⟩
    · obtain ⟨k, hk⟩ := h.full f g ((hc f g).1 hfg)
      exact ⟨k, hk, fun k' hk' =>
        h.faithful k' k (hk'.1.trans hk.1.symm) (hk'.2.trans hk.2.symm)⟩

/-- A square of groupoids that glues gives a homotopy pullback square of nerves. -/
theorem IsGlueSquare.isHomotopyPullback_nerveMap {E A B C : Type u} [Groupoid.{u} E]
    [Groupoid.{u} A] [Groupoid.{u} B] [Groupoid.{u} C] {S : E ⥤ A} {T : E ⥤ B} {P : A ⥤ C}
    {Q : B ⥤ C} (h : IsGlueSquare S T P Q) :
    IsHomotopyPullback (nerveMap S) (nerveMap T) (nerveMap P) (nerveMap Q) := by
  have := kanComplex_nerve_of_groupoid A
  have := kanComplex_nerve_of_groupoid B
  have := kanComplex_nerve_of_groupoid C
  have := (isEquivalence_comparison_iff_isGlueSquare h.w).2 h
  have := FurtherTheory.RelativeMapping.isIso_nerveToHoPullback P Q
  refine .of_isWeakEquivalence_lift (congrArg nerveMap h.w) ?_
  rw [← FurtherTheory.RelativeMapping.nerveMap_comp_nerveToHoPullback P Q S T h.w]
  exact (isWeakEquivalence_nerveMap_of_isEquivalence _).comp (isWeakEquivalence_of_isIso _)

end CobordismGeneral.Nerves
