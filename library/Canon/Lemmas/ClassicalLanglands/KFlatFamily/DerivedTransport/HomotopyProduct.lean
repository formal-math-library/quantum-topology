import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.LocalizationDescent
import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal

/-!
# Functors of two variables on homotopy categories

The homotopy category of a product of simplicial sets is the product of the homotopy categories.
So a map of two variables `T : D × D ⟶ D` induces a functor of two variables on the homotopy
category of `D`, and where `D` receives a map from the nerve of a category with a functor of two
variables that `T` extends, so does the induced functor.

## Main results

* `MainEquivalence.DerivedTransport.nerveToHo_comp_lift`
* `MainEquivalence.DerivedTransport.nonempty_iso_of_pair`
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace MainEquivalence.DerivedTransport

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : Type (u + 1)} [Category.{u} A] {D D' : SSet.{u + 1}}

/-- The homotopy category of a product: a pair of maps out of a nerve gives a pair of functors. -/
theorem nerveToHo_comp_lift (a : nerve A ⟶ D) (b : nerve A ⟶ D') :
    nerveToHo ⋙ (hoFunctor.map (lift a b)).toFunctor =
      (nerveToHo ⋙ (hoFunctor.map a).toFunctor).prod' (nerveToHo ⋙ (hoFunctor.map b).toFunctor) ⋙
        (Functor.LaxMonoidal.μ hoFunctor D D').toFunctor := by
  have h₁ := congrArg (fun G : hoFunctor.obj (nerve A) ⟶ hoFunctor.obj (D ⊗ D') =>
    nerveToHo ⋙ G.toFunctor) ((congrArg (hoFunctor.map (lift a b) ≫ ·)
      (Functor.Monoidal.δ_μ hoFunctor D D')).trans (Category.comp_id _))
  have h₂ := congrArg (fun G : hoFunctor.obj (nerve A) ⟶ hoFunctor.obj D ⊗ hoFunctor.obj D' =>
    (nerveToHo ⋙ G.toFunctor) ⋙ (Functor.LaxMonoidal.μ hoFunctor D D').toFunctor)
    (Functor.OplaxMonoidal.lift_δ (F := hoFunctor) a b)
  exact h₁.symm.trans h₂

/-- A map of two variables that extends a functor along a map out of its nerve induces on the
homotopy category a functor of two variables that extends it. -/
theorem nonempty_iso_of_pair [Quasicategory D] {l : nerve A ⟶ D} {t : A × A ⥤ A} {T : D ⊗ D ⟶ D}
    (h : AreNaturallyEquivalent (lift (nerveMap (CategoryTheory.Prod.fst A A) ≫ l)
      (nerveMap (CategoryTheory.Prod.snd A A) ≫ l) ≫ T) (nerveMap t ≫ l)) :
    Nonempty ((nerveToHo ⋙ (hoFunctor.map l).toFunctor).prod
        (nerveToHo ⋙ (hoFunctor.map l).toFunctor) ⋙
          (Functor.LaxMonoidal.μ hoFunctor D D).toFunctor ⋙ (hoFunctor.map T).toFunctor ≅
      t ⋙ nerveToHo ⋙ (hoFunctor.map l).toFunctor) := by
  obtain ⟨θ⟩ := h.nonempty_iso_hoFunctor
  have hl (F : A × A ⥤ A) : nerveToHo ⋙ (hoFunctor.map (nerveMap F ≫ l)).toFunctor =
      F ⋙ nerveToHo ⋙ (hoFunctor.map l).toFunctor := by
    rw [hoFunctor.map_comp]
    exact congrArg (· ⋙ (hoFunctor.map l).toFunctor) (nerveToHo_comp_nerveMap F)
  have hp := nerveToHo_comp_lift (nerveMap (CategoryTheory.Prod.fst A A) ≫ l)
    (nerveMap (CategoryTheory.Prod.snd A A) ≫ l)
  rw [hl, hl] at hp
  rw [hoFunctor.map_comp] at θ
  exact ⟨eqToIso (congrArg (· ⋙ (hoFunctor.map T).toFunctor) hp).symm ≪≫
    Functor.isoWhiskerLeft nerveToHo θ ≪≫ eqToIso (hl t)⟩

end MainEquivalence.DerivedTransport
