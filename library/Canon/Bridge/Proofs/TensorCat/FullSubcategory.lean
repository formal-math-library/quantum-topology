/-
Monoidal equivalences between full subcategories.
-/
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Monoidal equivalences between full monoidal subcategories

A monoidal fully faithful `F : C ⥤ D` that carries a class `P` onto a class `Q`, up to
isomorphism, restricts to a monoidal equivalence of the full subcategories, additive and linear
when `F` is.  It is braided as
soon as `F` carries the given braiding of the first subcategory to that of the second.

## Main definitions

* `TensorCat.restrictSubcategory`: the restricted functor.

## Main results

* `TensorCat.isEquivalence_restrictSubcategory`: it is an equivalence.
* `TensorCat.restrictSubcategoryBraided`: its braided structure.
-/

universe w v v' u u'

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
  {P : ObjectProperty C} {Q : ObjectProperty D} (h : ∀ X, P X ↔ Q (F.obj X))

/-- The restriction of a functor to classes of objects that correspond under it. -/
abbrev restrictSubcategory : P.FullSubcategory ⥤ Q.FullSubcategory :=
  Q.lift (P.ι ⋙ F) fun X => (h X.obj).1 X.property

/-- The restriction of a fully faithful functor is an equivalence when every object of the second
class is isomorphic to the image of one of the first. -/
theorem isEquivalence_restrictSubcategory [F.Full] [F.Faithful]
    (hQ : ∀ Y, Q Y → ∃ X, P X ∧ Nonempty (F.obj X ≅ Y)) :
    (restrictSubcategory F h).IsEquivalence := by
  have : (restrictSubcategory F h).Faithful :=
    ⟨fun {_ _} _ _ hfg => P.ι.map_injective (F.map_injective (congrArg (fun m => m.hom) hfg))⟩
  have : (restrictSubcategory F h).Full :=
    ⟨fun {_ _} f => ⟨ObjectProperty.homMk (F.preimage f.hom), Q.ι.map_injective (F.map_preimage _)⟩⟩
  have : (restrictSubcategory F h).EssSurj := ⟨fun Y => by
    obtain ⟨X, hX, ⟨i⟩⟩ := hQ Y.obj Y.property
    exact ⟨⟨X, hX⟩, ⟨Q.isoMk i⟩⟩⟩
  exact { }

/-- The restriction of an additive functor is additive. -/
theorem additive_restrictSubcategory [Preadditive C] [Preadditive D] [F.Additive] :
    (restrictSubcategory F h).Additive :=
  ⟨fun {_ _ _ _} => Q.ι.map_injective F.map_add⟩

/-- The restriction of a linear functor is linear. -/
theorem linear_restrictSubcategory {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
    [Preadditive D] [Linear k D] [F.Additive] [F.Linear k] :
    (restrictSubcategory F h).Linear k :=
  ⟨fun f r => Q.ι.map_injective (Functor.map_smul F r f.hom)⟩

variable [MonoidalCategory C] [MonoidalCategory D] [P.IsMonoidal] [Q.IsMonoidal] [F.Monoidal]

/-- The monoidal structure of the restriction. -/
@[instance_reducible]
def restrictSubcategoryMonoidal : (restrictSubcategory F h).Monoidal :=
  liftMonoidal Q (P.ι ⋙ F) _

/-- The restriction is braided when the functor carries the one braiding to the other. -/
@[instance_reducible]
def restrictSubcategoryBraided [BraidedCategory P.FullSubcategory]
    [BraidedCategory Q.FullSubcategory]
    (hβ : ∀ X Y : P.FullSubcategory, μ F X.obj Y.obj ≫ F.map (β_ X Y).hom.hom =
      (β_ ((restrictSubcategory F h).obj X) ((restrictSubcategory F h).obj Y)).hom.hom ≫
        μ F Y.obj X.obj) : (restrictSubcategory F h).Braided :=
  letI := restrictSubcategoryMonoidal F h
  { braided := fun X Y => Q.ι.map_injective (by
      change μ (P.ι ⋙ F) X Y ≫ F.map (β_ X Y).hom.hom = _ ≫ μ (P.ι ⋙ F) Y X
      simpa using hβ X Y) }

end TensorCat

end
