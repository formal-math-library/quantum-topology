import Canon.AlgebraicTopology.KTheory.Noncommutative.Presheaf

/-!
# The subcategory `Cat_∞^⋆` of `Cat_∞`

Lurie writes `Cat_∞^⋆` for the subcategory of the ∞-category `Cat_∞` of small ∞-categories on the
idempotent complete ∞-categories with finite colimits and the functors between them that preserve
finite colimits.

Here `Cat_∞` is the homotopy coherent nerve `SSet.quasicategoryOfQuasicategories` of the
simplicial category of small quasi-categories, whose mapping spaces are the Kan cores of the
simplicial sets of functors. A subcategory of an ∞-category is the simplicial subset of the
simplices whose vertices are among its objects and whose edges are among its morphisms.

## Main definitions

* `SSet.catInftyStar`: the subcategory `Cat_∞^⋆`, a subcomplex of `Cat_∞`.
-/

universe u

open CategoryTheory Simplicial

namespace SSet

/-- The subcategory `Cat_∞^⋆` of the ∞-category `Cat_∞` of small ∞-categories.

An object of `Cat_∞^⋆` is an ∞-category that is idempotent complete and has all finite colimits,
and a morphism of `Cat_∞^⋆` from one such object to another is a functor that preserves finite
colimits (`SSet.IsRightExact`). A simplex of `Cat_∞` belongs to `Cat_∞^⋆` when each of its
vertices is an object and each of its edges, degenerate or not, is a morphism: `Cat_∞^⋆` has the
higher simplices of `Cat_∞` over these, so the homotopies between the functors it keeps.

See more: lurie-ha p.1324
See more: lurie-ha p.1324
Convention: Cat_∞ is the homotopy coherent nerve of the simplicial category of small quasi-categories, with the Kan cores of the functor complexes as mapping spaces; the subcategory is the simplicial subset of the simplices whose vertices are its objects and whose edges are its morphisms. -/
def catInftyStar : quasicategoryOfQuasicategories.{u}.Subcomplex where
  obj n := {σ | (∀ i : ⦋0⦌ ⟶ n.unop,
      IsIdempotentComplete ((quasicategoryOfQuasicategories.map i.op σ).obj ⟨⟨0⟩⟩).obj ∧
        HasFiniteColimits ((quasicategoryOfQuasicategories.map i.op σ).obj ⟨⟨0⟩⟩).obj) ∧
    ∀ e : ⦋1⦌ ⟶ n.unop, IsRightExact
      (quasicategoryOfQuasicategories.edgeFunctor (quasicategoryOfQuasicategories.map e.op σ))}
  map f σ hσ := by
    refine ⟨fun i ↦ ?_, fun e ↦ ?_⟩
    · have h := hσ.1 (i ≫ f.unop)
      rwa [show (i ≫ f.unop).op = f ≫ i.op from rfl, Functor.map_comp_apply] at h
    · have h := hσ.2 (e ≫ f.unop)
      rwa [show (e ≫ f.unop).op = f ≫ e.op from rfl, Functor.map_comp_apply] at h

end SSet
