/-
The modified quantum master equation of BF-like theories.
-/
import Canon.FieldTheory.BVBFV.LieTheory
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation.GraphFace
import Canon.FieldTheoryResults.BVBFV.BoundaryOperator
import Canon.FieldTheoryResults.BVBFV.BulkFace
import Canon.FieldTheoryResults.BVBFV.ShortLoopSum
import Canon.FieldTheoryResults.BVBFV.State
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Trace

/-!
# The modified quantum master equation of BF-like theories
-/

open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV

namespace BVBFV

/-- **Modified quantum master equation** (Cattaneo, Mnev, Reshetikhin).  Let `M` be a compact
oriented manifold of dimension `d = n + 1` with boundary split into a part in the
`A`-representation and one in the `B`-representation, with a gauge fixing and coordinates on the
residual fields, and let `V` be a BF-like theory on `M`.  Suppose that

* short loops contribute zero, as for unimodular `V`: the graphs in the equation with an edge from
  a vertex to itself add up to zero, for each number of vertices and each list of outer fields;
* hidden faces contribute zero in total: for every Feynman graph the integrals of its form over the
  faces of its compactified configuration space where more than two vertices come together at an
  interior point add up to zero;
* if `d = 1`, or `d = 3` and `V` is not unimodular, the faces of two vertices do so when they are
  summed over all graphs with the same numbers of vertices and edges and the same outer fields.

Then the state exists and satisfies `(ħ² Δ + Ω₀ + Ω_pert) ψ = 0`.

For `d = 1` and for `d = 3` the equation is false without the last assumption: some theory that
satisfies everything else has a state for which it fails. For `d = 1` the source's claim, which lacks this assumption, fails in Lean as we read and formalise it; for `d = 3` the source assumes `V` unimodular, which our first assumption weakens (`FurtherProofs.not_modifiedQME_as_printed`).  In non-abelian BF
theory of a unimodular Lie algebra the first two assumptions hold for every gauge fixing, and the
equation holds, for `d = 1` as well.

The first assumption is on the sum of the graphs, so it is weaker than that each of them is zero.
In the equation a short loop carries the differential of its form, which the residual fields give,
while the source speaks of graphs whose loops carry the form itself.  The assumption holds if at
every point this differential vanishes or the contraction of `V` by which the vertex of a short loop
enters a graph does (`BVBFV.shortLoopSum_eq_zero`).

Catalogue: qt-thm-w-modified-quantum-master-equation-for-perturbativ
First proved or stated (we believe): Cattaneo, Mnev, Reshetikhin (2015), Perturbative quantum gauge theories on manifolds with boundary.
See more: cmr-perturbative-quantum-gauge p.59
Convention: the full state, whose principal part is that on one-letter words; a formal variable counts vertices; two-vertex faces are assumed only for d = 1 and non-unimodular d = 3, where without this the claim fails as we read it (part 2). -/
theorem feynmanState_satisfiesModifiedQME {n : ℕ} :
    let Theory := fun (M : PolarisedManifold n) (ι : Type) => BFLikeTheory n M.M (1 : ι → ℤ)
    let Functional := fun {M : PolarisedManifold n} (W : ResidualSpace M) (ι : Type) =>
      List (compositeSpace n M.N ι W.Res M.aPart W.deg).Point → PowerSeries (LaurentPolynomial ℂ)
    let ShortLoopsVanish := fun {M : PolarisedManifold n} {ι : Type} [Fintype ι]
        (W : ResidualSpace M) (V : Theory M ι) =>
      ∀ (k : ℕ) (l : List (W.fields ι).Point), W.shortLoopSum V k l = 0
    let SolvesMasterEquation := fun {M : PolarisedManifold n} {ι : Type} [Fintype ι]
        [DecidableEq ι] (W : ResidualSpace M) (V : Theory M ι) (Ψ : Functional W ι) =>
      @Eq (Functional W ι) (W.masterOperator V Ψ) 0
    (∀ (M : PolarisedManifold n) (gf : GaugeFixing M) (c : ResidualBases gf) (ι : Type) [Fintype ι]
      [DecidableEq ι] (V : Theory M ι),
      let W := ResidualSpace.ofBases c
      ShortLoopsVanish W V → W.FacesVanish V (2 < ·) →
      (n = 0 ∨ n = 2 ∧ ¬ V.IsUnimodular → W.FacesCancel V (· = 2)) →
        (∃ Ψ : Functional W ι, W.IsState V Ψ) ∧
          ∀ Ψ : Functional W ι, W.IsState V Ψ → SolvesMasterEquation W V Ψ) ∧
    (n = 0 ∨ n = 2 → ∃ (M : PolarisedManifold n) (gf : GaugeFixing M) (c : ResidualBases gf) (k : ℕ)
      (V : Theory M (Fin k)),
      let W := ResidualSpace.ofBases c
      ShortLoopsVanish W V ∧ W.FacesVanish V (2 < ·) ∧
        ∃ Ψ : Functional W (Fin k), W.IsState V Ψ ∧ ¬ SolvesMasterEquation W V Ψ) ∧
    ∀ (M : PolarisedManifold n) (gf : GaugeFixing M) (c : ResidualBases gf) (ι : Type) [Fintype ι]
      [DecidableEq ι] (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (b : Module.Basis ι ℝ 𝔤),
      (∀ u : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 u) = 0) →
      let W := ResidualSpace.ofBases c
      let V := BFLikeTheory.bf n M.M b
      ShortLoopsVanish W V ∧ W.FacesVanish V (2 < ·) ∧ (∃ Ψ : Functional W ι, W.IsState V Ψ) ∧
        ∀ Ψ : Functional W ι, W.IsState V Ψ → SolvesMasterEquation W V Ψ :=
  sorry

end BVBFV
