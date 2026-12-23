import Canon.InfinityCat.Adjunction
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration

/-!
# Adjoints relative to a base

For infinity-categories `p : C ⟶ S` and `q : D ⟶ S` over a base and a functor `G : D ⟶ C`
over it, a left adjoint relative to the base is a left adjoint `F` over the base whose unit
lies over identities of the base.

## Main definitions

* `InfinityCat.IsRelativeLeftAdjoint p q G F`: `F` is left adjoint to `G` relative to `S`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {C D : SSet.QCat.{u}} {S : SSet.{u}}

/-- Let `p : C ⟶ S` and `q : D ⟶ S` be maps and `G : D ⟶ C` a functor with `G ≫ p = q`.  A
functor `F : C ⟶ D` is a *left adjoint of `G` relative to `S`* if `F ≫ q = p` and some
adjunction between `F` and `G` has a unit whose composite with `p` is the identity
transformation of `p`.

See more: lurie-ha p.1287 ; lurie-ha p.1290
Convention: stated for any maps `p` and `q` out of quasicategories; the source takes categorical fibrations of infinity-categories. An adjunction is given by unit, counit and triangle equalities, which is equivalent to the source's form by a unit. -/
def IsRelativeLeftAdjoint (p : C.obj ⟶ S) (q : D.obj ⟶ S) (G : D ⟶ C) (F : C ⟶ D) : Prop :=
  G.hom ≫ p = q ∧ F.hom ≫ q = p ∧
    ∃ adj : Adjunction F G, adj.unit ≫ p = fst C.obj Δ[1] ≫ p

end InfinityCat
