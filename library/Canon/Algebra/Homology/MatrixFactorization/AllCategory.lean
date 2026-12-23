import Canon.Algebra.Homology.MatrixFactorization.Duplex
import Canon.CategoryTheory.Presentable.LocallyFinitelyPresentable

/-!
# The category of all matrix factorizations of a potential

For a commutative ring `R` and `w : R`, the `R`-linear category `MF^all_w` has the matrix
factorizations of `w` as objects and the homomorphisms of factorizations as morphisms
(`MatrixFactorization.AllCategory`); `MatrixFactorization.AllCategory.duplex` is the underlying
`(R, w)`-duplex of an object.
-/

namespace MatrixFactorization

universe v u

open CategoryTheory

variable (R : Type u) [CommRing R] (w : R)

/-- The `R`-linear category `MF^all_w` of all matrix factorizations of the potential `w` over `R`.
An object is a matrix factorization of `w`: an `(R, w)`-duplex `M⁰ → M¹ → M⁰`, with both
composites equal to multiplication by `w`, whose two modules are free, of any rank. A morphism
`M ⟶ N` is a homomorphism of factorizations, an element of `Hom_MF(M, N)`: a pair of `R`-linear
maps `Mⁱ → Nⁱ` commuting with the differentials; homotopic homomorphisms are not identified. Each
`Hom_MF(M, N)` is an `R`-module, sums and scalar multiples of homomorphisms being formed in each
of the two components, and composition is `R`-bilinear: the category is bundled with this
preadditive and `R`-linear structure, as a `CategoryTheory.LinearCat R`.

Wider than the source, where `R = ℚ[[x]]` is a ring of formal power series over `ℚ`: here `R` is
any commutative ring.
See more: khovanov-rozansky-matrix-factorizations-i p.19 -/
def AllCategory : LinearCat.{u, v, max u (v + 1)} R where
  carrier := MatrixFactorization.{v} R w

variable {R w}

/-- The underlying `(R, w)`-duplex of an object of `MF^all_w`. -/
def AllCategory.duplex (M : AllCategory.{v} R w) : Duplex.{v} R w :=
  M.obj

end MatrixFactorization
