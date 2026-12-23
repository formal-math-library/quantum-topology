import Canon.DerivedGeometry.DifferentialOperatorSheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf

/-!
# Maps of D-modules extending an isomorphism on a locally closed subscheme

For an immersion `f : Z → X`, the subscheme `Z` is closed in the open complement of its boundary
`closure Z \ Z`. The natural map `f_! L → f_* L` restricts to an isomorphism there.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite

variable {k : Type u} [CommRing k] {X Z : Over (Spec (CommRingCat.of k))}
  {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- For an immersion `f : Z → X`, the map `φ` of `D_X`-modules extends an isomorphism on `Z`:
it is bijective on the sections over every open subset of `X` avoiding the boundary
`closure Z \ Z`. This is the property of the natural map `f_! L → f_* L`.

Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Mustaţă, D-modules and singularities (lecture notes, Math 732, Winter 2023), Proposition 6.74;
Section 6.8

Convention: the natural map from `f_! L` to `f_* L` is spoken of through this property, which singles it out up to an automorphism for simple `L`; the definition is stated for every map `f` and is used for immersions only. -/
def IsExtensionMap (f : Z ⟶ X) (φ : M ⟶ N) : Prop :=
  ∀ U : X.left.Opens,
    Disjoint (U : Set X.left) (closure (Set.range f.left) \ Set.range f.left) →
      Function.Bijective (φ.val.app (op U))

end ClassicalLanglands
