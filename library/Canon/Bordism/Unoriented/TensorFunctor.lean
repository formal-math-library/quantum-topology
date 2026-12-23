/-
The disjoint union as a homomorphism of bicategories on the unoriented bordism bicategory.
-/
import Canon.Bordism.Unoriented.TensorCells
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# The disjoint union on the bordism bicategory

The disjoint union of manifolds, of bordisms and of classes of bordisms between bordisms is a
homomorphism of bicategories from the product of the bordism bicategory with itself to the
bordism bicategory: it commutes with gluings and with cylinders up to the classes of the mapping
cylinders of the canonical isomorphisms.

## Main definitions

* `Unoriented.CobBicat.tensorMap₂ η θ`: the disjoint union of two 2-morphisms.
* `Unoriented.CobBicat.tensor m`: the homomorphism of bicategories given by disjoint union.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Unoriented

noncomputable section

open Unoriented.BordismB Unoriented.BordismB.TwoBordism

namespace CobBicat

variable {m : ℕ}

/-- The disjoint union of two 2-morphisms of the bordism bicategory, as a 2-morphism between
the disjoint unions of their sources and of their targets. -/
def tensorMap₂ {X X' Y Y' : CobBicat m} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (η : f ⟶ f')
    (θ : g ⟶ g') :
    Class (BordismB.sum f g) (BordismB.sum f' g') :=
  Class.sum η θ

/-- **The disjoint union of the bordism bicategory**, a homomorphism of bicategories from
`CobBicat m × CobBicat m` to `CobBicat m`.  It sends two objects, two bordisms or two classes of
bordisms between bordisms to their disjoint union; the disjoint union of two cylinders is
compared with the cylinder over the disjoint union, and the disjoint union of two gluings with
the gluing of the disjoint unions, by the classes of the mapping cylinders of the isomorphisms
which respect the summands and the pieces.

See more: schommer-pries-thesis-2d-extended-tqft p.210
Convention: `X ⊔ Y` is the sum type `X ⊕ Y`, first factor on the left. It is the product of the symmetric monoidal structure by disjoint union; the unit `∅` and the constraints are those of `Unoriented.BordismBicat`. -/
def tensor (m : ℕ) : CobBicat m × CobBicat m ⥤ᵖ CobBicat m where
  obj p := p.1.sum p.2
  map f := BordismB.sum f.1 f.2
  map₂ η := tensorMap₂ η.1 η.2
  map₂_id f := Class.sum_id_id f.1 f.2
  map₂_comp η θ := Class.sum_vcomp η.1 θ.1 η.2 θ.2
  mapId p := tensorMapId p.1 p.2
  mapComp f g := tensorMapComp f.1 g.1 f.2 g.2
  map₂_whisker_left {_ _ _} f {g h} η := by
    refine (sum_hglue (Class.id f.1) η.1 (Class.id f.2) η.2).trans ?_
    rw [Class.sum_id_id]
    rfl
  map₂_whisker_right {_ _ _ f g} η h := by
    refine (sum_hglue η.1 (Class.id h.1) η.2 (Class.id h.2)).trans ?_
    rw [Class.sum_id_id]
    rfl
  map₂_associator f g h := sum_reassociation f.1 f.2 g.1 g.2 h.1 h.2
  map₂_left_unitor f := (sum_squeezeIn f.1 f.2).trans (by rw [← tensorMapId_hom]; rfl)
  map₂_right_unitor f := (sum_squeezeOut f.1 f.2).trans (by rw [← tensorMapId_hom]; rfl)

end CobBicat

end

end Unoriented
