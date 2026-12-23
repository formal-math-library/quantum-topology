import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Full simplicial subsets

The simplicial subset of a simplicial set spanned by a set of vertices.  For a quasicategory
this is the full subcategory spanned by a set of objects.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace InfinityCat

/-- The full simplicial subset of `X` spanned by a set `P` of vertices: a simplex of `X` lies
in it exactly when each of its vertices lies in `P`.  When `X` is a quasicategory this is the
full subcategory of `X` spanned by the objects in `P`.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.261.
See more: Lurie, Kerodon, Proposition 4.1.2.16, Definition 4.1.2.17 (tags 01CV, 01CW) ;
groth-short-course p.31 -/
def fullSubcomplex (X : SSet.{u}) (P : Set (X _⦋0⦌)) : X.Subcomplex where
  obj Δ := {x | ∀ v : ⦋0⦌ ⟶ Δ.unop, X.map v.op x ∈ P}
  map {U V} f x hx v := by
    have h := hx (v ≫ f.unop)
    rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at h
    exact h

end InfinityCat
