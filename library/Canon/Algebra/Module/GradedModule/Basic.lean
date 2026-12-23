/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Algebra/Module/GradedModule.lean
  Copyright (c) 2022 Jujian Zhang. Authors: Jujian Zhang
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Ring
import Mathlib.Algebra.GradedMulAction
import Mathlib.CategoryTheory.GradedObject

universe u v

namespace CategoryTheory

/-- A graded `R`-module `A_*`: a sequence `(A_n)_{n ∈ ℤ}` of `R`-modules, an object of
`GradedObject ℤ (ModuleCat R)`. The grading is by `ℤ`, so negative degrees are allowed, and
elements of different degrees are never added; `A = ⊕_n A_n` with its decomposition is the other
description. Morphisms in this category are the homomorphisms of graded `R`-modules (families of
`R`-linear maps `A_n → B_n`). For `R = ℤ` this is `GradedAddCommGrp`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 3.1.
See more: Stacks Project, Tag 0125.
See more: May, A Concise Course in Algebraic Topology, §12.1, unnumbered, prose (p. 91).
Catalogue: ht-def-graded-module. -/
abbrev GradedModuleCat (R : Type u) [Ring R] : Type max u (v + 1) :=
  GradedObject ℤ (ModuleCat.{v} R)

end CategoryTheory

namespace DirectSum

variable {ι : Type*} [AddSemigroup ι]

/-- A graded ring `R_*`, possibly without unit: a family `A : ι → Type*` of abelian groups (`ι = ℤ`
in the standard definition) with a degree-zero product `R_* ⊗ R_* → R_*`. This means biadditive maps
`A i → A j → A (i + j)`, written `a * b` on homogeneous elements `GradedMonoid A`, that are
associative: `(ab)c = a(bc)`. Equivalently, `⨁ i, A i` is an associative ring with
`A_k · A_l ⊆ A_{k+l}`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 3.1.
See more: Sharifi, Abstract Algebra, Definition 8.6.1; Boardman, Graded Algebra, p. 1, Graded groups /
Tensor products; Edixhoven–van der Geer–Moonen, Abelian Varieties.
Catalogue: ht-def-graded-ring. -/
class GNonUnitalRing (A : ι → Type*) [∀ i, AddCommGroup (A i)] extends
    GNonUnitalNonAssocSemiring A where
  /-- The product is associative on homogeneous elements: `(ab)c = a(bc)`. -/
  mul_assoc (a b c : GradedMonoid A) : a * b * c = a * (b * c)

/-- A graded module `M_*` over a graded ring `R_*` (given as `A`): a family `M : ι → Type*` of
abelian groups with biadditive products `A i → M j → M (i + j)`, written `a • m`, that are
associative: `(ab)m = a(bm)`. Equivalently, `⨁ i, M i` is a module over the ring `⨁ i, A i` with
`A_k · M_l ⊆ M_{k+l}`. The graded ring may have no unit, so there is no unit law. Over a unital
graded ring, the unital modules (Mathlib's `DirectSum.Gmodule`) are the ones with `1 • m = m`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 3.1.
See more: Stacks Project, Tag 00JL.
Catalogue: ht-def-graded-module-over-a-graded-ring. -/
class GNonUnitalModule (A M : ι → Type*) [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (M i)]
    [GNonUnitalRing A] extends GradedMonoid.GSMul A M where
  /-- The action is additive in the module variable. -/
  smul_add {i j : ι} (a : A i) (m m' : M j) : smul a (m + m') = smul a m + smul a m'
  /-- The action of any element on zero is zero. -/
  smul_zero {i j : ι} (a : A i) : smul a (0 : M j) = 0
  /-- The action is additive in the ring variable. -/
  add_smul {i j : ι} (a a' : A i) (m : M j) : smul (a + a') m = smul a m + smul a' m
  /-- Zero acts as zero. -/
  zero_smul {i j : ι} (m : M j) : smul (0 : A i) m = 0
  /-- The action is associative on homogeneous elements: `(ab)m = a(bm)`. -/
  mul_smul (a b : GradedMonoid A) (m : GradedMonoid M) : (a * b) • m = a • b • m

namespace GNonUnitalModule

variable (A M : ι → Type*) [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (M i)]
  [GNonUnitalRing A] [GNonUnitalModule A M]

/-- The action `A_k × M_l → M_{k+l}` of a graded module `M_*` over a graded ring `R_*` (given as
`A`), as a biadditive map `A i →+ M j →+ M (i + j)`. Modelled on Mathlib's `DirectSum.gsmulHom`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 3.1.
See more: Stacks Project, Tag 00JL.
Catalogue: ht-def-graded-module-over-a-graded-ring. -/
def gsmulHom {i j : ι} : A i →+ M j →+ M (i +ᵥ j) where
  toFun a :=
    { toFun := fun m => GradedMonoid.GSMul.smul a m
      map_zero' := GNonUnitalModule.smul_zero a
      map_add' := GNonUnitalModule.smul_add a }
  map_zero' := AddMonoidHom.ext fun m => GNonUnitalModule.zero_smul m
  map_add' _ _ := AddMonoidHom.ext fun m => GNonUnitalModule.add_smul _ _ m

/-- The action of the ring `⨁ i, A i` on `⨁ i, M i` of a graded module `M_*` over a graded ring
`R_*` (given as `A`), the biadditive extension of `gsmulHom`: it sends `a ∈ A_k` and `m ∈ M_l` to
`a • m ∈ M_{k+l}`. Modelled on Mathlib's `DirectSum.Gmodule.smulAddMonoidHom`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 3.1.
See more: Stacks Project, Tag 00JL.
Catalogue: ht-def-graded-module-over-a-graded-ring. -/
def smulAddMonoidHom [DecidableEq ι] : (⨁ i, A i) →+ (⨁ i, M i) →+ ⨁ i, M i :=
  toAddMonoid fun _ =>
    AddMonoidHom.flip <|
      toAddMonoid fun _ => AddMonoidHom.flip <| (of M _).compHom.comp <| gsmulHom A M

/-- The scalar multiplication of `⨁ i, A i` on `⨁ i, M i` given by `smulAddMonoidHom`: `⨁ i, M i`
is a module over the ring `⨁ i, A i` with `A_k · M_l ⊆ M_{k+l}`. Modelled on Mathlib's `SMul`
instance for `DirectSum.Gmodule`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 3.1.
See more: Stacks Project, Tag 00JL.
Catalogue: ht-def-graded-module-over-a-graded-ring. -/
instance instSMulDirectSum [DecidableEq ι] : SMul (⨁ i, A i) (⨁ i, M i) where
  smul x y := smulAddMonoidHom A M x y

end GNonUnitalModule

end DirectSum
