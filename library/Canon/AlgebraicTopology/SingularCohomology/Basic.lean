import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Singular cohomology with coefficients in an abelian group

For an object `X` of `TopCat` and an abelian group `F`, the singular cochains of `X` with values
in `F`, their coboundary, and singular cohomology as an additive group.  This is the case `R = ℤ`
of singular cohomology with coefficients in a module over a commutative ring `R`; the general
case is `AlgebraicTopology.singularCohomologyB`.

## Main definitions

* `TopCat.SimplexCochain X F n`: the `n`-cochains.
* `TopCat.singularCoboundary X F n`: the coboundary from `n`-cochains to `(n + 1)`-cochains.
* `TopCat.singularCocycles X F n`, `TopCat.singularCoboundaries X F n`: cocycles, coboundaries.
* `TopCat.singularCohomology X F n`: the group `Hⁿ(X; F)`.
* `TopCat.pullCochain f n`: the pullback of cochains along a continuous map.
-/

universe u v

open CategoryTheory Simplicial Opposite

noncomputable section

namespace TopCat

variable (X : TopCat.{u}) (F : Type v) [AddCommGroup F]

/-- The singular `n`-cochains of `X` with values in `F`: the functions from the singular
`n`-simplices of `X` to `F`.  For an abelian group `F` these form, as the group of singular chains
is free on the simplices, the group of homomorphisms from that group to `F`. -/
abbrev SimplexCochain (n : ℕ) : Type (max u v) := (toSSet.obj X) _⦋n⦌ → F

/-- The singular coboundary, the dual of the boundary of singular chains: the value of `δ c` on
an `(n + 1)`-simplex `σ` is the alternating sum `∑ i, (-1)ⁱ c (dᵢ σ)` over the faces of `σ`.

See more: lurie-htt p.707
Convention: coefficients are abelian groups; `δ c` is `c` composed with the boundary, with no further sign. -/
def singularCoboundary (n : ℕ) : X.SimplexCochain F n →+ X.SimplexCochain F (n + 1) where
  toFun c σ := ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • c ((toSSet.obj X).δ i σ)
  map_zero' := by
    ext; simp only [Int.reduceNeg, Pi.zero_apply, smul_zero, Finset.sum_const_zero]
  map_add' c d := by
    ext; simp only [Int.reduceNeg, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- The singular `n`-cocycles of `X` with values in `F`: the cochains whose coboundary is zero.

See more: lurie-htt p.707
Convention: coefficients are abelian groups; degrees are natural numbers. -/
abbrev singularCocycles (n : ℕ) : AddSubgroup (X.SimplexCochain F n) :=
  (X.singularCoboundary F n).ker

/-- The singular `n`-coboundaries of `X` with values in `F`: in degree `n + 1` the image of `δ`,
and in degree `0`, where nothing lies below, the zero group.

See more: lurie-htt p.707
Convention: coefficients are abelian groups; degrees are natural numbers, so only zero is a coboundary in degree `0`. -/
def singularCoboundaries (n : ℕ) : AddSubgroup (X.SimplexCochain F n) :=
  Nat.casesOn (motive := fun n => AddSubgroup (X.SimplexCochain F n)) n ⊥
    fun m => (X.singularCoboundary F m).range

/-- The singular cohomology group `Hⁿ(X; F)` of `X` with coefficients in the abelian group `F`:
cocycles modulo coboundaries, every coboundary being a cocycle.

See more: lurie-htt p.707
Convention: coefficients are abelian groups, so that cohomology is an abelian group; degrees are natural numbers. -/
abbrev singularCohomology (n : ℕ) : Type (max u v) :=
  X.singularCocycles F n ⧸ (X.singularCoboundaries F n).addSubgroupOf (X.singularCocycles F n)

variable {X} in
/-- The pullback `f^* c` of a cochain along a continuous map `f : X ⟶ Y`: its value on a singular
simplex `σ` of `X` is the value of `c` on `f ∘ σ`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.28.
See more: Boardman, Graded Algebra (course note), 'The dictionary', cochains paragraph; Powell,
Algebraic Topology IV lecture notes, Lemma 18.9
Convention: coefficients are abelian groups, that is, modules over `ℤ`; cochains are given by their values on the singular simplices, so pullback is composition with `σ ↦ f ∘ σ`. -/
def pullCochain {Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (c : Y.SimplexCochain F n) :
    X.SimplexCochain F n :=
  fun σ => c ((toSSet.map f).app (op ⦋n⦌) σ)

end TopCat
