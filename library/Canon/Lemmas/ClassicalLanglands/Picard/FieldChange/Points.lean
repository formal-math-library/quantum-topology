import Canon.ClassicalLanglands.Picard.Maps
import Canon.Lemmas.ClassicalLanglands.Picard.FieldChange.Product
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictFieldMap

/-!
# Points of the base change of a scheme

Let `K` be an algebra over `k`.  The points of the base change `X_K` of a scheme `X` over a
`K`-algebra are the points of `X` over it.

## Main definitions

* `ClassicalLanglands.pointFieldChange K X x`: a point of `X_K` as a point of `X`.
* `ClassicalLanglands.schemeFieldChange K X`: the morphism of prestacks.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Limits Opposite
open DerivedGeometry ClassicalPrestack CommAlgCat

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] (K : Type u) [CommRing K] [Algebra k K]
  (X : Over (Spec (CommRingCat.of k)))

/-- A point of the base change, as a point of the scheme. -/
def pointFieldChange {A : CommAlgCat.{u} K}
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ fieldChange K X) : scalarSpec k K A ⟶ X :=
  Over.homMk (x.left ≫ fieldChangeFst K X) (by
    refine (Category.assoc _ _ _).trans ((congrArg (x.left ≫ ·) pullback.condition).trans ?_)
    rw [← algSpec_hom_comp, ← Over.w x]
    exact (Category.assoc _ _ _).symm)

/-- The points of the base change, as points of the scheme. -/
def pointsFieldChange : (Scheme.schemePoints (CommRingCat.of K)).obj (fieldChange K X) ⟶
    restrictScalarsAlgebraMap k K ⋙ (Scheme.schemePoints (CommRingCat.of k)).obj X where
  app A := TypeCat.ofHom fun x => pointFieldChange K X x
  naturality _ _ _ := by
    ext x
    exact Over.OverMorphism.ext (Category.assoc _ _ _)

/-- The points of the base change of a scheme, over algebras over `K`, are points of the scheme. -/
def schemeFieldChange : (schemePrestack (fieldChange K X)).toBasedCategory ⥤ᵇ
    ((schemePrestack X).restrictField K).toBasedCategory :=
  toRestrictField (CategoryOfElements.map (pointsFieldChange K X) ⋙
    Functor.Elements.precomp (restrictScalarsAlgebraMap k K) _) rfl

end ClassicalLanglands

end
