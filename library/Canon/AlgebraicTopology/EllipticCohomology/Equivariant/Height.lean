import Canon.AlgebraicTopology.Chromatic.Height
import Canon.AlgebraicTopology.Chromatic.Landweber
import Canon.AlgebraicTopology.ComplexOriented.Periodic
import Canon.AlgebraicTopology.ComplexOriented.QuillenFormalGroup
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Cohomology theories of height at most `n`

The height of an even, weakly periodic cohomology theory is that of its formal group at the points
of the spectrum of its coefficient ring.
-/

universe u

open CategoryTheory

/-- The law `F` over a field has *height `≤ n`*: for no prime number `p` does it have height
`≥ n + 1`. In characteristic `0` every law has height `0`. In characteristic `p` the height is the
largest `n` such that `[p](t)` is a power series in `t ^ pⁿ`, if there is one; the additive law has
no finite height.
See more: Lurie, A survey of elliptic cohomology, p. 39–40, prose.
Catalogue: ht-def-cohomology-theory-of-height-n. -/
def FormalGroup.FGL.HasHeightAtMost {K : Type*} [Field K] (F : FGL K) (n : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ¬ F.HasHeightAtLeast p (n + 1)

open TopCat in
/-- `A` has *height `≤ n`*: it is even and weakly periodic, and its formal group `Spf A⁰(ℂP^∞)` has
height `≤ n` at every point of `Spec A⁰(∗)`: over the residue field of the point it has a coordinate
with a law of height `≤ n`. No coordinate over `A⁰(∗)` itself is asked for, so `A²(∗)` need not be a
free module over `A⁰(∗)`. The product `μ` of `ℂP^∞` is unique up to homotopy.
See more: Lurie, A survey of elliptic cohomology, p. 39–40, prose.
Catalogue: ht-def-cohomology-theory-of-height-n. -/
def MultiplicativeCohomologyTheory.HasHeightAtMost (T : MultiplicativeCohomologyTheory.{u})
    (n : ℕ) : Prop :=
  T.IsEven ∧ T.IsWeaklyTwoPeriodic ∧
    ∃ (μ : TopCat.of (infiniteComplexProjectiveSpace.{u} × infiniteComplexProjectiveSpace.{u}) ⟶
      infiniteComplexProjectiveSpace.{u}) (G : T.ClassicalQuillenFormalGroup μ),
      ∀ 𝔭 : PrimeSpectrum (T.coeff 0), ∃ F : FormalGroup.FGL 𝔭.asIdeal.ResidueField,
        ComplementaryLemmas.HasCoordinateLaw
            (CommRingCat.ofHom (algebraMap (T.coeff 0) 𝔭.asIdeal.ResidueField)) G.toFunctor F ∧
          F.HasHeightAtMost n
