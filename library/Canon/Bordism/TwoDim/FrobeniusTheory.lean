/-
The two-dimensional topological quantum field theory of a commutative Frobenius algebra.
-/
import Canon.Bordism.TwoDim.CircleAlgebra
import Canon.Lemmas.Bordism.FrobeniusTheory

/-!
# The two-dimensional theory of a commutative Frobenius algebra

Let `R` be a commutative ring and `A` a commutative Frobenius algebra over `R`: a commutative
`R`-algebra, finitely generated and projective as a module, with a linear form `Tr : A → R`
whose pairing `(a, b) ↦ Tr (a * b)` identifies `A` with its dual.  There is a two-dimensional
topological quantum field theory `F_A` with values in `R`-modules which has `A` as its value on
the circle, the multiplication of `A` as the map of the pair of pants, the unit of `A` as the
map of the disc and `Tr` as the map of the reversed disc; it is determined by this up to
isomorphism.

## Main definitions

* `BordismB.TQFT.HasCircleAlgebra Z A Tr`: the value of the theory `Z` on the circle is the
  algebra `A`, with the trace `Tr`.
* `BordismB.TQFT.ofFrobenius R A Tr hTr`: the theory `F_A`.
-/

open scoped TensorProduct

noncomputable section

universe u

namespace BordismB

namespace TQFT

/-- `Z.HasCircleAlgebra A Tr` says that the value of the two-dimensional theory `Z` on the
circle is the commutative algebra `A` with the trace `Tr`: there is a linear isomorphism
`φ : Z(S¹) ≃ A` which carries the product that `Z` assigns to the pair of pants to the
multiplication of `A`, the vector that `Z` assigns to the disc to `1`, and the linear form that
`Z` assigns to the reversed disc to `Tr`. -/
def HasCircleAlgebra {R : Type u} [CommRing R] (Z : TQFT 1 (ModuleCat.{u} R)) (A : Type u)
    [CommRing A] [Algebra R A] (Tr : A →ₗ[R] R) : Prop :=
  ∃ φ : Z.obj circle ≃ₗ[R] A, (∀ x y, φ (Z.circleMul (x ⊗ₜ[R] y)) = φ x * φ y) ∧
    φ (Z.circleUnit 1) = 1 ∧ ∀ x, Z.circleCounit x = Tr (φ x)

/-- A commutative algebra `A` which is a finitely generated projective module, with a linear
form `Tr` such that `a ↦ Tr (a * ·)` is a bijection of `A` onto its dual, is the value on the
circle of a two-dimensional theory, with `Tr` as trace. -/
theorem exists_hasCircleAlgebra (R : Type u) [CommRing R] (A : Type u) [CommRing A]
    [Algebra R A] [Module.Finite R A] [Module.Projective R A] (Tr : A →ₗ[R] R)
    (hTr : Function.Bijective ((LinearMap.mul R A).compr₂ Tr)) :
    ∃ Z : TQFT 1 (ModuleCat.{u} R), Z.HasCircleAlgebra A Tr :=
  exists_linearEquiv_of_bijective hTr

/-- The **two-dimensional theory `F_A` of a commutative Frobenius algebra** `A` over a
commutative ring `R`.  Here `A` is a commutative `R`-algebra which is finitely generated and
projective as an `R`-module, and `Tr : A → R` is a linear form whose pairing
`(a, b) ↦ Tr (a * b)` identifies `A` with its dual `Hom_R(A, R)`, which is the hypothesis `hTr`.
The theory `F_A` is a symmetric monoidal functor from the category of closed oriented
one-manifolds and two-dimensional bordisms to the `R`-modules with `⊗_R`.  Its value on the
circle is `A`, it sends the pair of pants to the multiplication `A ⊗ A → A`, the disc to the
unit map `r ↦ r • 1` and the reversed disc to `Tr`.  Being monoidal it sends a union of `n`
circles to the `n`-th tensor power of `A` and the empty manifold to `R`, and its value on any
other surface follows from these.

See more: khovanov-functor-valued-tangles p.62
See more: khovanov-functor-valued-tangles p.62
Convention: `F_A` is one theory chosen among those with `BordismB.TQFT.HasCircleAlgebra Z A Tr`, that is, whose value on the circle is identified with `A` so that the pair of pants, the disc and the reversed disc become the multiplication, the unit and `Tr`; any two such theories are isomorphic, so `F_A` is determined up to isomorphism of theories. -/
def ofFrobenius (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
    [Module.Finite R A] [Module.Projective R A] (Tr : A →ₗ[R] R)
    (hTr : Function.Bijective ((LinearMap.mul R A).compr₂ Tr)) : TQFT 1 (ModuleCat.{u} R) :=
  Classical.choose (exists_hasCircleAlgebra R A Tr hTr)

end TQFT

end BordismB
