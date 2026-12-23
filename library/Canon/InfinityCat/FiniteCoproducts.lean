import Canon.AlgebraicTopology.Quasicategory.Colimit
import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-!
# Finite coproducts in infinity-categories

A coproduct is the colimit of a diagram indexed by a discrete simplicial set. It is finite when
the index has finitely many vertices; the empty family is allowed, and its coproduct is an
initial object.

## Main definitions

* `InfinityCat.HasFiniteCoproducts C`: every finite family of objects of `C` has a coproduct.
* `InfinityCat.PreservesFiniteCoproducts F`: the map `F` carries finite coproducts to coproducts.
-/

universe u

open CategoryTheory Simplicial

namespace InfinityCat

/-- A simplicial set `C` has finite coproducts if every diagram in it indexed by a finite
discrete simplicial set, the empty one included, has a colimit cocone.

See more: lurie-htt p.525 ; lurie-htt p.311
Convention: a discrete simplicial set is one of dimension less than one; for C not a quasicategory the same condition is used. -/
def HasFiniteCoproducts (C : SSet.{u}) : Prop :=
  ∀ (K : SSet.{u}) [K.Finite] [K.HasDimensionLT 1] (p : K ⟶ C),
    ∃ c : (SSet.coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c

/-- A map `F` preserves finite coproducts if it carries every colimit cocone of a diagram indexed
by a finite discrete simplicial set, the empty one included, to a colimit cocone.

See more: lurie-htt p.528 ; lurie-htt p.311
Convention: that the source has finite coproducts is not part of the condition. -/
def PreservesFiniteCoproducts {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
  ∀ (K : SSet.{u}) [K.Finite] [K.HasDimensionLT 1] (p : K ⟶ C)
    (c : (SSet.coconeSpace p) _⦋0⦌), SSet.IsColimitCocone c → SSet.MapsToColimit F c

end InfinityCat
