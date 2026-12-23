/-
Functors to the centre of a monoidal category, seen in the centre of its centre.
-/
import Canon.Lemmas.TensorCat.DrinfeldCenterColimit
import Canon.TensorCat.DrinfeldCenter.Embedding
import Canon.TensorCat.ProdBraided

/-!
# Functors to the centre, seen in the centre of the centre

The centre of a monoidal category is braided, so it has a functor to its own centre.

## Main results

* `TensorCat.DrinfeldCenter.preservesFiniteColimits_comp_ofBraided`: right exact functors to the
  centre stay right exact.
* `TensorCat.isProdBraided_comp_ofBraided`: functors of two variables to the centre stay braided.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u v' u' v₁ u₁

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace DrinfeldCenter

/-- A functor to the centre whose underlying functor preserves finite colimits preserves them also
as a functor to the centre of the centre, if tensoring on the right preserves them. -/
theorem preservesFiniteColimits_comp_ofBraided {J : Type u₁} [Category.{v₁} J]
    [∀ U : C, PreservesFiniteColimits (tensorRight U)] {H : J ⥤ DrinfeldCenter C} {F : J ⥤ C}
    [PreservesFiniteColimits F] (e : F ≅ H ⋙ forget C) :
    PreservesFiniteColimits (H ⋙ ofBraided (DrinfeldCenter C)) := by
  have hF : PreservesFiniteColimits (H ⋙ forget C) := preservesFiniteColimits_of_natIso e
  have hH : PreservesFiniteColimits H := preservesFiniteColimits_of_comp_forget H
  refine ⟨fun _ _ _ => ⟨fun {K} => ⟨fun {c} hc => ?_⟩⟩⟩
  have : ∀ U, PreservesColimit ((K ⋙ H ⋙ ofBraided (DrinfeldCenter C)) ⋙
      forget (DrinfeldCenter C)) (tensorRight U) := fun U => by
    have : PreservesFiniteColimits ((H ⋙ tensorRight U) ⋙ forget C) :=
      comp_preservesFiniteColimits (H ⋙ forget C) (tensorRight ((forget C).obj U))
    have : PreservesFiniteColimits (H ⋙ tensorRight U) := preservesFiniteColimits_of_comp_forget _
    exact preservesColimit_of_preserves_colimit_cocone (isColimitOfPreserves H hc)
      (isColimitOfPreserves (H ⋙ tensorRight U) hc)
  exact ⟨isColimitOfForget (isColimitOfPreserves H hc)⟩

end DrinfeldCenter

/-- A functor of two variables to the centre that is braided for the braiding of the pairs is so
also as a functor to the centre of the centre. -/
theorem isProdBraided_comp_ofBraided {A : Type u'} [Category.{v'} A] [MonoidalCategory A]
    [BraidedCategory A] {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]
    {T : A × B ⥤ DrinfeldCenter C} [T.Monoidal] (hT : IsProdBraided T) :
    IsProdBraided (T ⋙ DrinfeldCenter.ofBraided (DrinfeldCenter C)) := fun X X' Y Y' => by
  let G := DrinfeldCenter.ofBraided (DrinfeldCenter C)
  have h := congrArg G.map (hT X X' Y Y')
  simp only [Functor.map_comp] at h
  simp only [Functor.comp_map, Functor.LaxMonoidal.comp_μ, Category.assoc]
  refine (congrArg (_ ≫ ·) h).trans ?_
  exact (reassoc_of% Functor.LaxBraided.braided (F := G) (T.obj (X, Y)) (T.obj (X', Y')))
    (G.map (Functor.LaxMonoidal.μ T (X', Y') (X, Y)))

end TensorCat
