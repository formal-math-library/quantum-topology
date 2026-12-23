/-
Coarse moduli spaces of stacks given as categories over schemes.
-/
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Coarse moduli spaces

A scheme `M` over `B` with a map `q` from a stack `π : Y ⥤ Over B` is its coarse moduli space
when every map from the stack to a scheme factors uniquely through `q` and the geometric points of
`M` are the isomorphism classes of the objects over algebraically closed fields.

## Main definitions

* `CategoryTheory.Functor.IsCoarseModuliSpace π M q`.
-/

universe u v w

open AlgebraicGeometry

namespace CategoryTheory.Functor

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y]

/-- The scheme `M` over `B`, with a map `q` that gives every object a point of `M` on its base, is
a **coarse moduli space** of the stack `π`: the maps `q` commute with the arrows, any other such
family of maps to a scheme over `B` factors uniquely through `q`, and the points of `M` in an
algebraically closed field are the isomorphism classes of the objects over the field.

See more: standard notion (Gómez, Algebraic stacks, arXiv:math/9911199, Definitions 2.5 and 2.6; Hoskins,
Moduli problems and geometric invariant theory, Definition 2.24; Edidin, Notes on the construction
of the moduli space of curves, arXiv:math/9805101, Definition 2.7).
Convention: the functor of families up to isomorphism is given by the category of families; an object over the field `K` is a family with an isomorphism from its base to the spectrum of `K`. -/
structure IsCoarseModuliSpace (π : Y ⥤ Over B) (M : Over B) (q : ∀ y, π.obj y ⟶ M) : Prop where
  /-- The maps commute with the arrows of the stack. -/
  naturality : ∀ {a b : Y} (f : a ⟶ b), π.map f ≫ q b = q a
  /-- The space corepresents the stack. -/
  universal : ∀ (N : Over B) (r : ∀ y, π.obj y ⟶ N),
    (∀ {a b : Y} (f : a ⟶ b), π.map f ≫ r b = r a) → ∃! h : M ⟶ N, ∀ y, q y ≫ h = r y
  /-- Every geometric point comes from an object. -/
  exists_lift : ∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (CommRingCat.of K) ⟶ B)
    (p : Over.mk b ⟶ M), ∃ (y : Y) (e : π.obj y ≅ Over.mk b), e.hom ≫ p = q y
  /-- Objects with the same geometric point are isomorphic. -/
  nonempty_iso : ∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (CommRingCat.of K) ⟶ B)
    (x y : CostructuredArrow π (Over.mk b)) [IsIso x.hom] [IsIso y.hom],
    CategoryTheory.inv x.hom ≫ q x.left = CategoryTheory.inv y.hom ≫ q y.left → Nonempty (x ≅ y)

end CategoryTheory.Functor
