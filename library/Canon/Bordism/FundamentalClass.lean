/-
The fundamental class of a closed oriented manifold in singular homology.
-/
import Canon.AlgebraicTopology.SingularChainHom
import Canon.Bordism.FundamentalCycle
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.SingularHomology.ChainHom

/-!
# The fundamental class of a closed oriented manifold

A closed oriented manifold `Y` of dimension `m` has a fundamental class `[Y]` in the singular
homology group `H_m(Y; ℤ)`.  The cycles that represent it are the fundamental cycles of `Y`, the
integral singular cycles that restrict at every point to the local orientation; there is one,
and any two differ by a boundary, so `[Y]` is the class of any of them.

Singular homology is Mathlib's, with coefficients in the `ℤ`-module `ℤ`.  A singular chain of the
library, a finitely supported integer function on the singular simplices, is read in Mathlib's
chain complex through `AlgebraicTopology.singularChainHom`.

## Main definitions

* `BordismB.ClosedOrientedManifold.fundamentalClass Y`: the fundamental class `[Y]`.

## Main results

* `BordismB.FundamentalCycle.nonempty`: a closed oriented manifold has a fundamental cycle.
-/

open CategoryTheory Simplicial Opposite

namespace BordismB

open AlgebraicTopology

variable {m : ℕ}

/-- **Every closed oriented manifold has a fundamental cycle.** -/
theorem FundamentalCycle.nonempty (Y : ClosedOrientedManifold m) :
    Nonempty (FundamentalCycle Y) := by
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace Y.orientation
    finrank_euclideanSpace_fin
  exact ⟨⟨z, hz⟩⟩

/-- The chain of a fundamental cycle of a closed oriented manifold has no boundary. -/
theorem FundamentalCycle.boundary_chain_eq_zero {Y : ClosedOrientedManifold m}
    (y : FundamentalCycle Y) : singularChainBoundary Y.carrier m y.chain = 0 :=
  Manifold.IsFundamentalCycle.boundary_eq_zero y.isFundamentalCycle

/-- The **fundamental class** `[Y] ∈ H_m(Y; ℤ)` of the closed oriented manifold `Y` of dimension
`m`: the class, in the singular homology of `Y` with integer coefficients, of a fundamental cycle
of `Y`, that is, of an integral singular cycle which at every point `x` of `Y` is homologous,
relative to the complement of `x`, to a small positively oriented simplex around `x`.  A closed
oriented manifold has a fundamental cycle, and two fundamental cycles differ by a boundary, so
the class is that of every fundamental cycle.  Reversing the orientation changes its sign, the
class of a disjoint union is the sum of the classes of the two parts, and for a triangulation
with signs that induce the orientation it is the class of the sum of the top-dimensional
simplices with their signs.

See more: turaev-hqft-dimension-2-group-algebras p.5
See more: freed-quinn-finite-gauge-group p.40
Convention: singular homology is Mathlib's, with integer coefficients; the manifold is oriented by orientations of its tangent spaces and need not be connected; the class is that of a cycle which represents these orientations at every point (`BordismB.FundamentalCycle`), one such cycle being chosen. -/
noncomputable def ClosedOrientedManifold.fundamentalClass (Y : ClosedOrientedManifold m) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of Y.carrier) :=
  (((TopCat.toSSet.obj (TopCat.of Y.carrier)).chainComplex
        (ModuleCat.of ℤ (ULift.{0} ℤ))).liftCycles
      (singularChainHom (FundamentalCycle.nonempty Y).some.chain) _ rfl
      (singularChainHom_comp_d _ (FundamentalCycle.nonempty Y).some.boundary_chain_eq_zero _) ≫
    ((TopCat.toSSet.obj (TopCat.of Y.carrier)).chainComplex
      (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ m).hom (ULift.up 1)

end BordismB
