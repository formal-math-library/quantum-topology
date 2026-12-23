import Canon.InfinityCat.FinPointed
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Semi-inert maps of pointed finite sets

A map of pointed finite sets is semi-inert if it is injective away from the preimage of the base
point, and null if it takes only the base point as value.  The semi-inert maps are the objects
of a full subcategory of the arrow category, whose nerve is the simplicial set that indexes
modules over commutative algebras.

## Main definitions

* `InfinityCat.FinPtd.IsSemiInert`, `InfinityCat.FinPtd.IsNull`: the two classes of maps.
* `InfinityCat.semiInertArrows`: the nerve of the category of semi-inert maps, with the maps
  `semiInertArrows.source` and `semiInertArrows.target` to the nerve of pointed finite sets.
-/

universe w

open CategoryTheory SSet Simplicial

namespace InfinityCat

namespace FinPtd

variable {m n : FinPtd.{w}}

/-- A pointed map is *semi-inert* if two points with the same image other than the base point
are equal: each point of the target other than the base point has at most one preimage.

See more: lurie-ha p.375
Convention: the base point is `none`, so only preimages of the values `some j` are counted. -/
def IsSemiInert (f : m ⟶ n) : Prop :=
  ∀ i i', f i = f i' → f i ≠ none → i = i'

/-- A pointed map is *null* if it sends every point to the base point.

See more: lurie-ha p.375 -/
def IsNull (f : m ⟶ n) : Prop :=
  ∀ i, f i = none

/-- A null map is semi-inert. -/
theorem IsNull.isSemiInert {f : m ⟶ n} (h : IsNull f) : IsSemiInert f :=
  fun i _ _ hi ↦ absurd (h i) hi

/-- An identity is semi-inert. -/
theorem isSemiInert_id (m : FinPtd.{w}) : IsSemiInert (𝟙 m) :=
  fun _ _ h _ ↦ Option.some.inj h

/-- The category of semi-inert maps of pointed finite sets, a full subcategory of the category
of all maps and commutative squares. -/
abbrev SemiInertArrow : Type w :=
  ObjectProperty.FullSubcategory fun f : Arrow FinPtd.{w} ↦ IsSemiInert f.hom

/-- A semi-inert map as an object of their category. -/
abbrev SemiInertArrow.mk (f : m ⟶ n) (hf : IsSemiInert f) : SemiInertArrow.{w} :=
  ⟨Arrow.mk f, hf⟩

end FinPtd

/-- The simplicial set `K` of *semi-inert maps*: the full simplicial subset of the arrows of
`N(Fin_*)` on the semi-inert ones, given as the nerve of the category of semi-inert maps.  A
vertex is a semi-inert map and a simplex is a chain of commutative squares between such maps.

See more: lurie-ha p.389
Convention: the source's `O` is the commutative operad `N(Fin_*)`, the case of modules over commutative algebras; arrows form the isomorphic nerve of the arrow category, and the source's condition on composites with inert maps holds there for every map. -/
def semiInertArrows : SSet.{w} := nerve FinPtd.SemiInertArrow.{w}

namespace semiInertArrows

/-- Evaluation at the source. -/
def source : semiInertArrows.{w} ⟶ NFin.{w} :=
  nerveMap (ObjectProperty.ι _ ⋙ Arrow.leftFunc)

/-- Evaluation at the target. -/
def target : semiInertArrows.{w} ⟶ NFin.{w} :=
  nerveMap (ObjectProperty.ι _ ⋙ Arrow.rightFunc)

/-- The diagonal, which sends a pointed finite set to its identity. -/
def diagonal : NFin.{w} ⟶ semiInertArrows.{w} :=
  nerveMap (ObjectProperty.lift _
    { obj := fun X ↦ Arrow.mk (𝟙 X)
      map := fun g ↦ Arrow.homMk g g }
    fun X ↦ (FinPtd.SemiInertArrow.mk (𝟙 X) (FinPtd.isSemiInert_id X)).property)

/-- The simplicial subset of the null maps. -/
def null : semiInertArrows.{w}.Subcomplex where
  obj Δ := {s | ∀ i, FinPtd.IsNull ((s : ComposableArrows FinPtd.SemiInertArrow.{w}
    Δ.unop.len).obj i).obj.hom}
  map _ _ h _ := h _

end semiInertArrows

end InfinityCat
