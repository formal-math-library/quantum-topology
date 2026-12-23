import Canon.HigherCat.Core
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.HoMonoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Dualizable objects of a symmetric monoidal `(∞, 1)`-category

A symmetric monoidal `(∞, 1)`-category is presented by a symmetric monoidal complete Segal space
`C`, a functor from Segal's category `Γ`.  An object is dualizable when it has a dual in the
symmetric monoidal homotopy category of `C⟨1⟩`.  As `C⟨1⟩` is complete, its space of objects is
the `∞`-groupoid of objects and invertible morphisms, and the dualizable objects make up some of
its path components.

## Main definitions

* `CobordismLow.IsDualizable hC x`: the object `x` has a dual in the homotopy category.
* `CobordismLow.dualizableCore hC`: the part of the space of objects on the dualizable objects.
-/

universe u

namespace CobordismLow

open CategoryTheory Simplicial Opposite HigherCat

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}

/-- An object `x` of a symmetric monoidal Segal space `C` is dualizable when it has a dual in
the symmetric monoidal homotopy category of `C⟨1⟩`: there are an object `y` and morphisms
`𝟙 ⟶ x ⊗ y` and `y ⊗ x ⟶ 𝟙` of the homotopy category that satisfy the two zigzag identities.

See more: lurie-classification-tft-cobordism-hypothesis p.38
Convention: the dual y is Mathlib's right dual, the source's left dual; in a symmetric monoidal category the two agree. The monoidal structure is the one of `hoSymmMonoidal`, chosen up to braided monoidal isomorphism, which does not affect the predicate. -/
def IsDualizable (hC : IsSymmetricMonoidal C) (x : (C.obj (1 : ℕ)).Obj) : Prop :=
  let _ := (hoSymmMonoidal hC).1
  Nonempty (HasRightDual (hoCat.mk x))

/-- The space of dualizable objects of a symmetric monoidal `(∞, 1)`-category `C`, that is, of a
symmetric monoidal complete Segal space: the simplices of the space of objects of `C⟨1⟩` all of
whose vertices are dualizable.  It is the union of those path components of the space of objects
that consist of dualizable objects.

See more: lurie-classification-tft-cobordism-hypothesis p.42
See more: lurie-classification-tft-cobordism-hypothesis p.38
Convention: the space of objects is the level 0 of `C⟨1⟩`, which by completeness is the ∞-groupoid of objects and equivalences; the union of components is written as the full simplicial subset on the dualizable vertices. -/
def dualizableCore (hC : IsSymmetricMonoidalComplete C) :
    (C.obj (1 : ℕ)).core.Subcomplex where
  obj Δ := {s | ∀ v : ⦋0⦌ ⟶ Δ.unop, IsDualizable hC.1 ((C.obj (1 : ℕ)).core.map v.op s)}
  map f s hs v := by
    have h := hs (v ≫ f.unop)
    rwa [op_comp, Functor.map_comp] at h

end CobordismLow
