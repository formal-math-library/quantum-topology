import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Simplicial subsets cut out by edges

The simplices of a simplicial set all of whose edges lie in a given set.  For a quasicategory
and a set of edges that is a condition on the morphisms of the homotopy category, containing
the invertible ones between chosen objects and closed under composition, this is the
subcategory with those morphisms.

## Main definitions

* `InfinityCat.edgeSubcomplex X P`: the simplices all of whose edges lie in `P`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace InfinityCat

/-- The simplicial subset of `X` on the simplices all of whose edges, degenerate ones included,
lie in the set `P` of edges.  If `X` is a quasicategory and `P` the preimage of a subcategory `C'`
of its homotopy category, its mapping spaces are the homotopy fibre products of those of `X` and
the sets of morphisms of `C'`, by
`InfinityCat.exists_isHomotopyPullback_mapSpaceMap_wideSubcategory`.  Its objects are then those of
`C'` (`InfinityCat.mem_edgeSubcomplex_morphismsOf_iff`), and it is the fibre product of `X` and the
nerve of `C'` over the nerve of the homotopy category
(`InfinityCat.exists_isPullback_edgeSubcomplex_nerve`).

A vertex lies in it when its degenerate edge lies in `P`.

See more: gaitsgory-rozenblyum-vol1 p.56
Convention: `P` is any set of edges; it is the source's 1-full subcategory when `P` is the preimage of the chosen sets of morphisms of the homotopy category, whose chosen objects are those with degenerate edge in `P`. -/
def edgeSubcomplex (X : SSet.{u}) (P : Set (X _⦋1⦌)) : X.Subcomplex where
  obj Δ := {x | ∀ e : ⦋1⦌ ⟶ Δ.unop, X.map e.op x ∈ P}
  map {U V} f x hx e := by
    have h := hx (e ≫ f.unop)
    rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at h
    exact h

end InfinityCat
