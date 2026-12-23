import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.Topology.Category.TopCat.Monoidal

universe v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory

/-- An enriched diagram `X : I → Top` over a topologically enriched category `I`, in action
form: a space `X i` for each object, and for each pair `i, j` a continuous map
`I(i, j) × X i → X j` out of the product with the product topology, unital (`eId` acts as the
identity) and compatible with enriched composition: acting by the composite of `g : i → j` and
`f : j → k` is acting by `g`, then by `f`.
`I` is a type with Mathlib's `EnrichedCategory TopCat I`, and `TopCat` is the category of all
topological spaces with the cartesian product. The universe `v` is the level of the hom-spaces
`I(i, j)` and of the values `X i` (one level for both, as the action is a map of `TopCat.{v}`);
`u` is the level of the objects of `I`.
The source asks for continuous maps `I(i, j) → Map(X i, X j)` into the mapping space; each
action map curries to such a map for the compact-open topology (`curried` in the tests), and the
two forms agree in a category of spaces where `Map` is right adjoint to the product. No
morphisms of enriched diagrams are declared here.
See more: dugger-hocolim-primer p.108
Convention: the structure maps are given in action form, as jointly continuous maps `I(i, j) × X i → X j` for the product topology. -/
structure TopEnrichedDiagram (I : Type u) [EnrichedCategory TopCat.{v} I] where
  /-- The space `X i` at the object `i`. -/
  obj : I → TopCat.{v}
  /-- The action `I(i, j) × X i → X j` of the morphism space on the values. -/
  act (i j : I) : (i ⟶[TopCat.{v}] j) ⊗ obj i ⟶ obj j
  /-- The identity of `i` acts as the identity of `X i`. -/
  act_id (i : I) : (eId TopCat i ▷ obj i) ≫ act i i = (λ_ (obj i)).hom
  /-- Acting by a composite `g ≫ f` is acting by `g`, then by `f`. -/
  act_comp (i j k : I) :
    (eComp TopCat i j k ▷ obj i) ≫ act i k =
      ((β_ (i ⟶[TopCat.{v}] j) (j ⟶[TopCat.{v}] k)).hom ▷ obj i) ≫ (α_ _ _ _).hom ≫
        ((j ⟶[TopCat.{v}] k) ◁ act i j) ≫ act j k

end CategoryTheory
