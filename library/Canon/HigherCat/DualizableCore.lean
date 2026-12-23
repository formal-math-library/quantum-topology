import Canon.HigherCat.Core
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# The space of fully dualizable objects

A symmetric monoidal `(∞, n)`-category is given by a symmetric monoidal complete n-fold Segal
space `A`.  Its fully dualizable objects span a simplicial subset of the space of objects of
`A⟨1⟩`, `HigherCat.fullyDualizableCore A hA`, where `hA` is the proof that `A` is such a space.
As `A⟨1⟩` is complete, its space of objects is the `∞`-groupoid of objects and invertible
morphisms, so this subset is the `∞`-groupoid of fully dualizable objects and the invertible
morphisms between them.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {n : ℕ}

/-- The space of fully dualizable objects of a symmetric monoidal `(∞, n)`-category `A`, that
is, of a symmetric monoidal complete n-fold Segal space: the simplicial subset of the space of
objects of `A⟨1⟩` formed by the simplices all of whose vertices are fully dualizable objects.

See more: lurie-classification-tft-cobordism-hypothesis p.44
See more: lurie-classification-tft-cobordism-hypothesis p.42
Convention: a symmetric monoidal (∞,n)-category C is a symmetric monoidal complete n-fold Segal space A, so that C∼ is the level (0, …, 0) of A⟨1⟩; C^fd is not built, and its underlying ∞-groupoid is taken to be the full simplicial subset of C∼ on the fully dualizable objects. -/
@[nolint unusedArguments]
def fullyDualizableCore (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (_hA : IsSymmetricMonoidalComplete A) : (A.obj (1 : ℕ)).core.Subcomplex where
  obj Δ := {s | ∀ v : ⦋0⦌ ⟶ Δ.unop,
    IsFullyDualizable A ((A.obj (1 : ℕ)).core.map v.op s)}
  map f s hs v := by
    have h := hs (v ≫ f.unop)
    rwa [op_comp, Functor.map_comp] at h

end HigherCat
