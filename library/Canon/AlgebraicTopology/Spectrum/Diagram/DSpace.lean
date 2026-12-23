import Canon.Topology.Category.CompactlyGenerated.Pointed
import Canon.Topology.Homotopy.Basic
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

/-!
# Based continuous functors on a based topological category

`D`-spaces for a category `D` with zero morphisms and topologized morphism sets.
-/

universe u u₁

open CategoryTheory Limits Topology TopologicalSpace

namespace HomotopicalAlgebra.DiagramSpace

/-- A functor `X` from a based topological category `D` to based spaces is *based and continuous*
when it sends each zero morphism to the map constant at the base point, its values are k-spaces,
and each action map `D(a, b) × X a → X b`, `(φ, x) ↦ X(φ) x`, is continuous on the k-product. The
base points of the morphism spaces are the zero morphisms. This is the part of the definition of a
`D`-space without the separation axiom. -/
structure IsBasedContinuous {D : Type u₁} [Category.{u} D] [HasZeroMorphisms D]
    [∀ a b : D, TopologicalSpace (a ⟶ b)] (X : D ⥤ PointedTopCat.{u}) : Prop where
  /-- Zero morphisms go to constant maps at the base point. -/
  map_zero : ∀ (a b : D) (x : (X.obj a).right),
    (X.map (0 : a ⟶ b)).right.hom x = (X.obj b).pt
  /-- The values are compactly generated. -/
  compactlyGenerated_obj : ∀ a : D, UCompactlyGeneratedSpace.{u} (X.obj a).right
  /-- The action maps are continuous on the compactly generated product. -/
  continuous_action : ∀ a b : D,
    Continuous[compactlyGenerated.{u} ((a ⟶ b) × (X.obj a).right), _]
      fun p => (X.map p.1).right.hom p.2

/-- The property of being a `D`-space: a based continuous functor whose values, k-spaces by that
property, are weak Hausdorff. -/
def IsDSpace {D : Type u₁} [Category.{u} D] [HasZeroMorphisms D]
    [∀ a b : D, TopologicalSpace (a ⟶ b)] : ObjectProperty (D ⥤ PointedTopCat.{u}) :=
  fun X => IsBasedContinuous X ∧ ∀ d : D, WeakHausdorffSpace.{u} (X.obj d).right

/-- The category of **`D`-spaces** of a based topological category `D`: its objects are the based
continuous functors from `D` to based compactly generated spaces, that is, to weak Hausdorff
k-spaces with a base point, and its morphisms are all natural transformations. Based means that
zero morphisms go to constant maps at the base point (so a zero object goes to a point).
See more: mmss-diagram-spectra p.7
Convention: continuity on D(a, b) is in adjoint form, as continuity of the action on the k-product; D is any category with zero morphisms and a topology on each set of morphisms, the wider setting in which the definition reads the same. -/
abbrev DSpace (D : Type u₁) [Category.{u} D] [HasZeroMorphisms D]
    [∀ a b : D, TopologicalSpace (a ⟶ b)] :=
  ObjectProperty.FullSubcategory (IsDSpace (D := D))

end HomotopicalAlgebra.DiagramSpace
