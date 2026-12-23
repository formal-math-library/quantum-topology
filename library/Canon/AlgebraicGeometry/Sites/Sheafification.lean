import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.CategoryTheory.Sites.LocallySurjective

universe w w' v v' u u'

open Opposite

namespace CategoryTheory

namespace Presheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {D : Type u'} [Category.{v'} D] {FD : D → D → Type*} {CD : D → Type w'}
  [∀ X Y, FunLike (FD X Y) (CD X) (CD Y)] [ConcreteCategory.{w'} D FD]

/-- Two sections `x y ∈ F(U)` of a presheaf `F` on a site `(C, J)` are *locally equal* if there is
a covering sieve `S` of `U` such that `x|_V = y|_V` for every `f : V ⟶ U` in `S`. This is
Milne's notion of locally equal sections, with the covering family replaced by the sieve it
generates. The presheaf takes values in a concrete category `D` (sets, groups, abelian groups).
If the empty sieve covers `U`, any two sections over `U` are locally equal.
Original citation: Milne, Lectures on Étale Cohomology, p. 54.
See more: Stacks Project, chapter Brauer Groups; Mustaţă, Zeta functions in algebraic geometry.
Catalogue: nt-def-locally-equal-sections. -/
def LocallyEq {F : Cᵒᵖ ⥤ D} {U : C} (x y : ToType (F.obj (op U))) : Prop :=
  ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f → F.map f.op x = F.map f.op y

end Presheaf

namespace Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- A sequence `1 → G' --α--> G --β--> G'' → 1` of sheaves of (not necessarily commutative) groups
on a site `(C, J)` is *exact* if for every object `U` the sequence of groups
`1 → G'(U) → G(U) → G''(U)` is exact (`α(U)` is injective and its image is the kernel of
`β(U)`), and `β` is locally surjective. Surjectivity of `β(U)` on sections is not required.
Milne states this on `X_et` (objects: the étale `U → X`); here the site is arbitrary. One often
writes the right-hand end as `0`; for groups written multiplicatively it is the trivial group.
Original citation: Milne, Lectures on Étale Cohomology, §11.
See more: Hoskins, Moduli problems and geometric invariant theory.
Catalogue: nt-def-exact-sequence-of-sheaves-of-groups. -/
structure GrpShortExact {G₁ G₂ G₃ : Sheaf J GrpCat.{w}} (α : G₁ ⟶ G₂) (β : G₂ ⟶ G₃) : Prop where
  /-- On every object `U`, the map `α(U) : G'(U) → G(U)` is injective. -/
  injective (U : C) : Function.Injective (α.hom.app (op U)).hom
  /-- On every object `U`, the image of `α(U)` is the kernel of `β(U)`. -/
  range_eq_ker (U : C) : (α.hom.app (op U)).hom.range = (β.hom.app (op U)).hom.ker
  /-- The morphism `β : G ⟶ G''` is locally surjective. -/
  isLocallySurjective : Sheaf.IsLocallySurjective β

end Sheaf

end CategoryTheory
