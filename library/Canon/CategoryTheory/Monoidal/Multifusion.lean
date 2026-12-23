/-
Multifusion algebras and the Müger centre.
-/
import Canon.AlgebraicTopology.TQFT.Extended.Duals
import Canon.RingTheory.Frobenius.Separable
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.ObjectProperty.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Multifusion algebras and the Müger centre

A monoidal `0`-category over a field `k` is a `k`-algebra, and the notions of multifusion,
fusion, trivial centre, braided multifusion and nondegenerate monoidal `n`-categories of
Johnson-Freyd become, for `n = 0`, properties of algebras.  The Müger centre of a braided
monoidal category is the full subcategory of transparent objects.

## Main definitions

* `Algebra.IsMultifusion`, `Algebra.IsFusion`, `Algebra.HasTrivialCenter`: multifusion, fusion
  and trivial centre for an algebra.
* `Algebra.IsBraidedMultifusion`, `Algebra.IsNondegenerate`: the same for a commutative algebra,
  a braided monoidal `0`-category.
* `CategoryTheory.BraidedCategory.muegerCenter`: the transparent objects.
-/

universe u v

namespace Algebra

open _root_.TensorProduct

variable (k : Type u) [Field k] (A : Type v) [Ring A] [Algebra k A]

/-- The algebra `A`, a monoidal `0`-category, is *multifusion* when it is fully dualisable in the
bicategory `Mor₁(Vect)` of algebras, bimodules and maps of bimodules, that is when it is
separable: it has a separability idempotent.

See more: johnson-freyd-classification-topological-orders p.9
See more: johnson-freyd-classification-topological-orders p.9
Convention: the case n = 0 of the definition: a monoidal 0-category is an algebra, additivity and Karoubi completeness hold of it vacuously, and full dualizability in Mor₁(Vect) is separability; any field replaces ℂ. -/
def IsMultifusion : Prop :=
  HasSeparabilityIdempotent k A

/-- A multifusion algebra is *fusion* when it is the ground field, by its unit map. -/
def IsFusion : Prop :=
  IsMultifusion k A ∧ Function.Bijective (algebraMap k A)

/-- The algebra `A`, a monoidal `0`-category, has *trivial centre* when the map from `k` to the
centre of `A` that its unit gives is bijective.

See more: johnson-freyd-classification-topological-orders p.10
See more: johnson-freyd-classification-topological-orders p.10
Convention: the case n = 0 of the definition: Σ⁰ℂ is the ground field, Z(A) is the centre of the algebra and an equivalence of 0-categories is a bijection; any field replaces ℂ. -/
def HasTrivialCenter : Prop :=
  Function.Bijective (algebraMap k (Subalgebra.center k A))

variable (B : Type v) [CommRing B] [Algebra k B]

/-- A commutative algebra, a braided monoidal `0`-category, is *braided multifusion* when it is
multifusion as an algebra. -/
def IsBraidedMultifusion : Prop :=
  IsMultifusion k B

/-- A commutative algebra `B` is *nondegenerate* when `k` is all of the module endomorphisms of
`B` over itself, by scalar multiplication. -/
def IsNondegenerate : Prop :=
  Function.Bijective (algebraMap k (Module.End B B))

end Algebra

namespace CategoryTheory.BraidedCategory

open MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The *Müger centre*: the objects whose double braiding with every object is the identity. -/
def muegerCenter : ObjectProperty C :=
  fun X => ∀ Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)

end CategoryTheory.BraidedCategory
