import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.FieldTheory.IsAlgClosed.Basic

universe v u w

open CategoryTheory Limits

namespace ComplementaryLemmas.Perverse

open AlgebraicGeometry

/-- The objects of `C` are schemes of finite type over an algebraically closed field `k`, the
morphisms are all morphisms over `k`, and the point `Spec k` is among the objects. So `C` is, up to
equivalence, a full subcategory of the schemes over `k`.
See more: bbd-faisceaux-pervers p.102 -/
structure SchemeCategory (C : Type u) [Category.{v} C] where
  /-- The ground field. -/
  k : Type w
  [field : Field k]
  [isAlgClosed : IsAlgClosed k]
  /-- The scheme over `k` that an object of `C` is. -/
  scheme : C ⥤ Over (Spec (.of k))
  [full : scheme.Full]
  [faithful : scheme.Faithful]
  locallyOfFiniteType (X : C) : LocallyOfFiniteType (scheme.obj X).hom
  quasiCompact (X : C) : QuasiCompact (scheme.obj X).hom
  /-- The point `Spec k`. -/
  point : C
  isIso_point : IsIso (scheme.obj point).hom

namespace SchemeCategory

variable {C : Type u} [Category.{v} C] (S : SchemeCategory.{v, u, w} C)

instance : Field S.k := S.field

instance : IsAlgClosed S.k := S.isAlgClosed

instance : S.scheme.Full := S.full

instance : S.scheme.Faithful := S.faithful

instance : IsIso (S.scheme.obj S.point).hom := S.isIso_point

instance (X : C) : LocallyOfFiniteType (S.scheme.obj X).hom := S.locallyOfFiniteType X

end SchemeCategory

variable {T : Type u} [Category.{v} T] [Preadditive T] [HasShift T ℤ]

/-- `E` behaves like the free module of rank one, in degree `0`, among the complexes of modules over a
ring, the ring of coefficients (the endomorphisms of `E`): it is not zero, it has no maps to its other
shifts, and an object that receives no map from any shift of `E` is zero. The shifts `E[n]` have these
properties too.
See more: bbd-faisceaux-pervers p.103 -/
structure IsLine (E : T) : Prop where
  not_isZero : ¬ IsZero E
  eq_zero (i : ℤ) (f : E ⟶ E⟦i⟧) : i ≠ 0 → f = 0
  isZero_of_eq_zero (K : T) : (∀ (i : ℤ) (f : E ⟶ K⟦i⟧), f = 0) → IsZero K

end ComplementaryLemmas.Perverse
