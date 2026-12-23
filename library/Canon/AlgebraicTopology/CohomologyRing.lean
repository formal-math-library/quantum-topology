import Canon.AlgebraicTopology.CupProduct
import Canon.AlgebraicTopology.RelativeCohomology
import Canon.Lemmas.Algebra.DirectSumGradedMul
import Canon.Lemmas.AlgebraicTopology.CohomologyRing
import Canon.Lemmas.AlgebraicTopology.RelativeCup
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.Algebra.DirectSum.Algebra

/-!
# The cohomology ring of a space and of a pair

For a topological space `X` and a commutative ring `R`, the cup product makes the direct sum of
the singular cohomology groups `H^n(X; R)` a ring with identity, and an `R`-algebra.  For a
subset `S` of `X` the cup product of two cochains that vanish on the singular simplices of `S`
vanishes on them too, so the direct sum of the relative cohomology groups `H^n(X, S; R)` is an
associative ring as well, in general without identity.

## Main definitions

* `AlgebraicTopology.singularCohomologyRing R X`: the cohomology ring `H^*(X; R)`, as an
  `R`-algebra.
* `AlgebraicTopology.relativeSingularCohomologyRing R X S`: the relative cohomology ring
  `H^*(X, S; R)`, an associative `R`-bilinear multiplication on the direct sum of the groups
  `H^n(X, S; R)`, which makes it a ring without identity
  (`AlgebraicTopology.relativeSingularCohomologyRing.instNonUnitalRing`).
-/

universe u w

open DirectSum

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] (X : Type u) [TopologicalSpace X]

/-! ### The cohomology ring of a space -/

/-- The graded multiplication of singular cohomology with coefficients in the ring `R`: the cup
product for the multiplication of `R`. -/
noncomputable instance singularCohomologyB.gMul :
    GradedMonoid.GMul (fun n : ℕ => singularCohomologyB R X R n) :=
  ⟨fun α β => cupProductB (LinearMap.mul R R) α β⟩

/-- The graded unit of singular cohomology with coefficients in the ring `R`: the class in
degree `0` of the cocycle that takes every point to `1`. -/
noncomputable instance singularCohomologyB.gOne :
    GradedMonoid.GOne (fun n : ℕ => singularCohomologyB R X R n) :=
  ⟨Submodule.Quotient.mk (constantCocycle R X (1 : R))⟩

/-- Singular cohomology with coefficients in the ring `R` is a graded ring: the cup product is
bilinear and associative, and the class of the constant cocycle `1` is a unit on both sides. -/
noncomputable instance singularCohomologyB.gRing :
    DirectSum.GRing (fun n : ℕ => singularCohomologyB R X R n) where
  mul_zero _ := map_zero _
  zero_mul b := LinearMap.map_zero₂ _ b
  mul_add _ b c := map_add _ b c
  add_mul a b c := LinearMap.map_add₂ _ a b c
  one_mul := fun ⟨_, y⟩ => gradedMonoid_mk_cupProductB_constantCocycle_left _ _ (by simp) y
  mul_one := fun ⟨p, x⟩ =>
    congrArg (GradedMonoid.mk p) (cupProductB_constantCocycle_right _ _ (by simp) x)
  mul_assoc := fun ⟨_, x⟩ ⟨_, y⟩ ⟨_, z⟩ =>
    gradedMonoid_mk_cupProductB_assoc _ _ _ _ (by simp [mul_assoc]) x y z
  natCast n := n • GradedMonoid.GOne.one
  natCast_zero := zero_smul ℕ _
  natCast_succ n := succ_nsmul _ n
  intCast n := n • GradedMonoid.GOne.one
  intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc_ofNat n := negSucc_zsmul _ n

/-- Singular cohomology with coefficients in the ring `R` is a graded `R`-algebra: a scalar `r`
goes to `r` times the unit, and scalars come out of both factors of a cup product. -/
noncomputable instance singularCohomologyB.gAlgebra :
    DirectSum.GAlgebra R (fun n : ℕ => singularCohomologyB R X R n) :=
  DirectSum.GAlgebra.ofSMulMul (fun r _ _ a b => LinearMap.map_smul₂ _ r a b)
    (fun r _ _ _ b => map_smul _ r b)

/-- The **cohomology ring** `H^*(X; R)` of a topological space `X` with coefficients in a
commutative ring `R`, as an `R`-algebra.  Its underlying abelian group is the direct sum
`⨁ n, H^n(X; R)` over `n ≥ 0` of the singular cohomology groups of `X` with coefficients in `R`:
an element is a finite sum of classes `α_i` in `H^i(X; R)`, and such sums are added
componentwise.  The product is the bilinear extension of the cup product
`H^k(X; R) × H^l(X; R) → H^(k+l)(X; R)` to these sums, `(∑ α_i) (∑ β_j) = ∑ α_i ⌣ β_j`.  The
identity is the class in `H^0(X; R)` of the cocycle that takes every point to `1`.  A scalar of
`R` multiplies each component, so that `r` goes to `r` times the identity.

See more: standard textbooks
Convention: an object of Mathlib's category `AlgCat R` of `R`-algebras with carrier the direct sum over `ℕ`; the cup product is `cupProductB` for the multiplication of `R`, given on cocycles by the front face and back face formula without sign. -/
noncomputable def singularCohomologyRing : AlgCat.{max u w} R :=
  AlgCat.of R (⨁ n : ℕ, singularCohomologyB R X R n)

/-! ### The cohomology ring of a pair -/

/-- The graded multiplication of the relative cohomology of the pair `(X, S)` with coefficients
in the ring `R`: the relative cup product for the multiplication of `R`. -/
noncomputable abbrev relativeCohomology.gMul (S : Set X) :
    GradedMonoid.GMul (fun n : ℕ => relativeCohomology R X R S n) :=
  ⟨fun α β => relativeCupProduct (LinearMap.mul R R) α β⟩

/-- The relative cup product for the multiplication of `R`, as a graded multiplication that is
additive in both factors. -/
noncomputable abbrev relativeCohomology.gNonUnitalNonAssocSemiring (S : Set X) :
    DirectSum.GNonUnitalNonAssocSemiring (fun n : ℕ => relativeCohomology R X R S n) :=
  { relativeCohomology.gMul R X S with
    mul_zero := fun _ => map_zero _
    zero_mul := fun b => LinearMap.map_zero₂ _ b
    mul_add := fun _ b c => map_add _ b c
    add_mul := fun a b c => LinearMap.map_add₂ _ a b c }

/-- The **relative cohomology ring** `H^*(X, S; R)` of the pair formed by a topological space
`X` and a subset `S`, with coefficients in a commutative ring `R`: the multiplication of the
direct sum `⨁ n, H^n(X, S; R)` over `n ≥ 0` of the relative singular cohomology groups of the
pair, as an `R`-bilinear map, together with its associativity.  The sums of the direct sum are
added componentwise, and the product is the bilinear extension to finite sums of the relative
cup product `H^k(X, S; R) × H^l(X, S; R) → H^(k+l)(X, S; R)`, so that
`(∑ α_i) (∑ β_j) = ∑ α_i ⌣ β_j`.  So the direct sum is an associative ring, in general without
identity, and with the multiplication of each component by the scalars of `R` it is an
`R`-algebra, possibly without identity: the scalars come out of both factors of a product.

See more: standard textbooks
Convention: an associative `R`-bilinear multiplication on the direct sum over `ℕ` with its `R`-module structure, from which the instance of a ring without identity is built; the relative cup product is given on relative cocycles by the front face and back face formula without sign. -/
noncomputable def relativeSingularCohomologyRing (S : Set X) :
    { μ : (⨁ n : ℕ, relativeCohomology R X R S n) →ₗ[R]
        (⨁ n : ℕ, relativeCohomology R X R S n) →ₗ[R] ⨁ n : ℕ, relativeCohomology R X R S n //
      ∀ x y z, μ (μ x y) z = μ x (μ y z) } :=
  letI := relativeCohomology.gNonUnitalNonAssocSemiring R X S
  ⟨LinearMap.mk₂ R (fun x y => x * y) add_mul
      (DirectSum.smul_mul_of_gradedMonoid fun r _ _ a b => LinearMap.map_smul₂ _ r a b) mul_add
      (DirectSum.mul_smul_of_gradedMonoid fun r _ _ _ b => map_smul _ r b),
    DirectSum.mul_assoc_of_gradedMonoid fun ⟨_, x⟩ ⟨_, y⟩ ⟨_, z⟩ =>
      gradedMonoid_mk_relativeCupProduct_assoc _ _ _ _ (by simp [mul_assoc]) x y z⟩

/-- The direct sum of the relative cohomology groups of a pair is a ring without identity, with
the multiplication of the relative cohomology ring. -/
noncomputable instance relativeSingularCohomologyRing.instNonUnitalRing (S : Set X) :
    NonUnitalRing (⨁ n : ℕ, relativeCohomology R X R S n) :=
  DirectSum.nonUnitalRingOfBilinear (A := fun n : ℕ => relativeCohomology R X R S n)
    (relativeSingularCohomologyRing R X S).1 (relativeSingularCohomologyRing R X S).2

/-- In the relative cohomology ring a scalar comes out of the first factor of a product. -/
instance relativeSingularCohomologyRing.isScalarTower (S : Set X) :
    IsScalarTower R (⨁ n : ℕ, relativeCohomology R X R S n)
      (⨁ n : ℕ, relativeCohomology R X R S n) :=
  ⟨fun r x y => LinearMap.map_smul₂ (relativeSingularCohomologyRing R X S).1 r x y⟩

/-- In the relative cohomology ring a scalar comes out of the second factor of a product. -/
instance relativeSingularCohomologyRing.smulCommClass (S : Set X) :
    SMulCommClass R (⨁ n : ℕ, relativeCohomology R X R S n)
      (⨁ n : ℕ, relativeCohomology R X R S n) :=
  ⟨fun r x y => (map_smul ((relativeSingularCohomologyRing R X S).1 x) r y).symm⟩

end AlgebraicTopology
