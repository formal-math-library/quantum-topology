/-
The correction function of Blanchet, Costantino, Geer and Patureau-Mirand, and the products in
4-manifolds that compute it.
-/
import Canon.Kirby.TwoHandlebody
import Canon.FurtherNotions.QuadraticLinking
import Canon.CGP.QuadraticLinking
import Canon.FloerAnalysis.SpinCFour
import Canon.Manifold.OrientedBoundary

/-!
# The quadratic correction function and 4-manifolds

Let `M` be a closed oriented 3-manifold with a complex spin structure `σ`.  Surgery on a framed
link in the 3-sphere presents `M` as the boundary of a 4-manifold `W`, the ball with a 2-handle for
every component of the link, and `σ` extends to a complex spin structure `σ̃` of `W`, which has a
Chern class `c(σ̃)`.  A class `u` of `H¹(M; ℂ/aℤ)` has a coboundary `δu` in `H²(W, M; ℂ/aℤ)`, which
lifts to complex classes `x` of the pair `(W, M)`.

Blanchet, Costantino, Geer and Patureau-Mirand define a function `ψ_σ(ω) = φ_{σ̄}((1/2) D ω)` on
`H¹(M; ℂ/2ℤ)` by Poincaré duality `D` and the quadratic linking function `φ` of Deloup and
Massuyeau.  Formula (27) computes it by the two numbers `x · x` and `x · c(σ̃)` that belong to `ω`,
where `a = 2`:

`ψ_σ(ω) = -(1/8) x · x - (1/4) x · c(σ̃)`.

For a connected `M` this holds whatever `W`, `σ̃` and `x` are:
`FurtherNotions.isQuadraticCorrection_iff_hasSurgeryProducts`.

## Main definitions

* `FurtherNotions.HasSurgeryProducts o σ u p r`: for some choices `p = x · x` and `r = x · c(σ̃)`.
* `FurtherNotions.IsQuadraticCorrection o σ ω ψ`: the element `ψ` of `ℂ/ℤ` is `ψ_σ(ω)`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology Metric

noncomputable section

namespace FurtherNotions

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The complex numbers `p` and `r` are the products `x · x` and `x · c(σ̃)` of formula (27), for a
complex spin structure `σ` of the closed oriented 3-manifold `(M, o)`, given as a smooth Euler
structure, and a class `u` of `H¹(M; ℂ/aℤ)`.  Formula (27) gives the correction function by them
(`FurtherNotions.isQuadraticCorrection_iff_hasSurgeryProducts`), and the charges of `σ` and the Chern
vector of `σ̃` obey the rule of p. 53 (`ComparisonTheorems.QuadraticLinking.exists_capValue_eq`).  In
full, there are

* a framed link `L` of the 3-sphere and the 4-manifold `W` of the surgery on it, the ball with
  2-handles attached along `L`, whose oriented boundary is `(M, o)` by a map `j`;
* a complex spin structure `σ̃` of `W`, the class of an almost complex structure off finitely many
  points, which restricts to `σ` on `M`, and its first Chern class `c(σ̃)`;
* a class `x` of `H²(W, M; ℂ)` that lifts the image `δu` of `u` under the connecting map;

and `p` and `r` are the values of `x ⌣ x` and `x ⌣ c(σ̃)` on the fundamental class of `W` modulo
its boundary.

See more: bcgp-non-semisimple-tqft p.53
Convention: `σ = [v]` stands for the complex spin structure whose `J v` points out of `W`, so `M` enters the restriction with `-o`: this is p.53's rule `k_j - 1 = -s_j + ∑ lk_jk` for charges and Chern vectors; with `J v` pointing inwards (27) has the wrong linear term. -/
def HasSurgeryProducts (o : Manifold.Orientation (𝓡 3) M) (σ : SmoothEulerStructure (𝓡 3) M)
    {a : ℂ} (u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples a) 1) (p r : ℂ) : Prop :=
  ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
    (_ : IsManifold (𝓡∂ 4) ∞ W) (oW : Manifold.Orientation (𝓡∂ 4) W) (j : C(M, W))
    (S : FloerAnalysis.AlmostComplexPair oW) (c : relativeCocycles ℤ W ℤ (∅ : Set W) 2)
    (x : relativeCocycles ℂ W ℂ ((𝓡∂ 4).boundary W) 2) (z : singularChain W (2 + 2)),
    Kirby.IsTwoHandlebody L W oW ∧ o.IsBoundary j oW ∧
      FloerAnalysis.RestrictsTo (-o) j S.spinC σ ∧ S.IsChernClass (Submodule.Quotient.mk c) ∧
      IsConnectingLift j u x ∧ Manifold.IsFundamentalCycle oW z ∧
      p = Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 x.1 x.1) z ∧
      r = Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul ℂ ℂ) 2 2 x.1 fun s => ((c.1 s : ℤ) : ℂ)) z

/-- The element `ψ` of `ℂ/ℤ` is the value `ψ_σ(ω)` of the quadratic correction function of
Blanchet, Costantino, Geer and Patureau-Mirand, for a complex spin structure `σ` of the closed
oriented 3-manifold `(M, o)`, given as a smooth Euler structure, and a class `ω` of
`H¹(M; ℂ/2ℤ)`:

`ψ_σ(ω) = φ_{σ̄}((1/2) D ω)`,

where `σ̄` is the conjugate of `σ`, `D` is Poincaré duality, `1/2` is the map of homology induced by
the division by two `ℂ/2ℤ → ℂ/ℤ`, and `φ` is the quadratic linking function of Deloup and Massuyeau.
This is `CGP.IsQuadraticLinkingValue`, where `φ` is the function that any compact 4-manifold with
boundary `M` gives.  Exactly one `ψ` belongs to each `ω`
(`CGP.existsUnique_isQuadraticLinkingValue`), and if `M` is connected, then formula (27) gives it by
the products of `HasSurgeryProducts` (`FurtherNotions.isQuadraticCorrection_iff_hasSurgeryProducts`).

See more: bcgp-non-semisimple-tqft p.53
See more: standard textbooks
Convention: relations replace the functions `φ_σ` and `ψ_σ`, `φ_σ` is taken on `H₂(M; ℂ/ℤ)` from the start, and `σ` is a smooth Euler structure, matched with complex spin structures as in `CGP.IsQuadraticLinkingValue`. -/
abbrev IsQuadraticCorrection [T2Space M] [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M)
    (σ : SmoothEulerStructure (𝓡 3) M)
    (w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (ψ : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) : Prop :=
  CGP.IsQuadraticLinkingValue o σ w ψ

end FurtherNotions
