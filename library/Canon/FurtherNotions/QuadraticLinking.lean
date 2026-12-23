/-
The quadratic linking function of Deloup and Massuyeau, and the quadratic correction function of
Blanchet, Costantino, Geer and Patureau-Mirand, in the 4-manifolds that a 3-manifold bounds.
-/
import Canon.CGP.QuadraticLinking
import Canon.FloerAnalysis.SpinCFour
import Canon.Manifold.OrientedBoundary
import Canon.FurtherNotions.ConnectingLift

/-!
# The quadratic linking function and the quadratic correction function

Let `M` be a closed oriented 3-manifold with a complex spin structure `τ`.  The quadratic linking
function of Deloup and Massuyeau, extended to the coefficients `ℂ/ℤ`, is the function

`φ_τ : H₂(M; ℂ/ℤ) → ℂ/ℤ`,  `φ_τ(x) = -(1/2) (y · y - y · c(τ̃))`.

Here `W` is any compact oriented smooth 4-manifold with boundary `M`, the complex spin structure
`τ̃` of `W` restricts to `τ` and has the first Chern class `c(τ̃)`, and `y` is any complex class of
the pair `(W, M)` that lifts `δ(D⁻¹ x)`, the coboundary of the class of `H¹(M; ℂ/ℤ)` with the
Poincaré dual `x`.  The dot is the intersection pairing of `W`.

Blanchet, Costantino, Geer and Patureau-Mirand make from it, for a complex spin structure `σ` with
the conjugate `σ̄`, the quadratic correction function

`ψ_σ : H¹(M; ℂ/2ℤ) → ℂ/ℤ`,  `ψ_σ(ω) = φ_{σ̄}((1/2) D ω)`.

Both are relations here: a value is what some `W`, `τ̃` and `y` give.  Not every `W` has a `τ̃` and
a `y`, as `τ` need not extend over `W` and the coboundary need not lift.  Some `W` has both, and all
choices give one value: `ComparisonTheorems.QuadraticLinking.existsUnique_isLinkingValue`.

## Main definitions

* `ComparisonTheorems.QuadraticLinking.IsLinkingValue o τ x q`: the element `q` of `ℂ/ℤ` is `φ_τ(x)`.
* `CGP.IsQuadraticLinkingValue o σ ω ψ`: the element `ψ` of `ℂ/ℤ` is `ψ_σ(ω)`.

They use `ComparisonTheorems.QuadraticLinking.intersection z a b`, the intersection number `a · b` in a
4-manifold with the fundamental cycle `z`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

namespace ComparisonTheorems.QuadraticLinking

/-- The intersection number `a · b` of two complex 2-cochains of a 4-manifold with the fundamental
cycle `z`: the value of their cup product on `z`. -/
def intersection {W : Type} [TopologicalSpace W] (z : singularChain W (2 + 2))
    (a b : singularCochain W ℂ 2) : ℂ :=
  Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 a b) z

/-- The element `q` of `ℂ/ℤ` is the value `φ_τ(x)` of the **quadratic linking function** of Deloup
and Massuyeau, for a complex spin structure `τ` of the closed oriented 3-manifold `(M, o)` and a
class `x` of `H₂(M; ℂ/ℤ)`.  The function is quadratic over the linking pairing of `M`:
`ComparisonTheorems.QuadraticLinking.isLinkingValue_add_iff`.  It is the one that the surgery
presentations of a connected `M` give:
`ComparisonTheorems.QuadraticLinking.isLinkingFunctionValue_iff_isLinkingValue`.  The complex spin
structure is given as a smooth Euler structure (the same for a connected `M`:
`Checks.SeibergWitten.SpincStructure.existsUnique_equiv_smoothEulerStructure`).

Convention: a relation, with `ℂ/ℤ` from the start; `τ = [v]` is the complex spin structure whose `J v` points out of `W`, so `M` enters the restriction with `-o`: so charges and Chern vectors obey the rule `k_j - 1 = -c_j + ∑ B_ji` of p.53, which fails for the opposite choice. 

In full, there are

* a compact oriented smooth 4-manifold `W` with the fundamental cycle `z`, whose oriented boundary
  is `(M, o)` by a map `j`;
* a complex spin structure `τ̃` of `W`, the class of an almost complex structure `S` off finitely
  many points, which restricts to `τ` on `M`, and a cocycle `c` of its first Chern class `c(τ̃)`;
* the class `u` of `H¹(M; ℂ/ℤ)` with the Poincaré dual `x`, and a class `y` of `H²(W, M; ℂ)` that
  lifts the image `δu` of `u` under the connecting map of the pair `(W, M)`;

and `q` is the class of `-(1/2) (y · y - y · c(τ̃))` modulo the integers.  A closed `M` with a
point has exactly one value at each class `x`:
`ComparisonTheorems.QuadraticLinking.existsUnique_isLinkingValue`.

See more: Deloup and Massuyeau, Quadratic functions and complex spin structures on three-manifolds, Definition 2.2
See more: bcgp-non-semisimple-tqft p.53 -/
def IsLinkingValue (o : Manifold.Orientation (𝓡 3) M) (τ : SmoothEulerStructure (𝓡 3) M)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))))).obj (TopCat.of M))
    (q : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) : Prop :=
  ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
    (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
    (oW : Manifold.Orientation (𝓡∂ 4) W) (z : singularChain W (2 + 2)) (j : C(M, W))
    (S : FloerAnalysis.AlmostComplexPair oW) (c : relativeCocycles ℤ W ℤ (∅ : Set W) 2)
    (u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1)
    (y : relativeCocycles ℂ W ℂ ((𝓡∂ 4).boundary W) 2),
    Manifold.IsFundamentalCycle oW z ∧ o.IsBoundary j oW ∧
      FloerAnalysis.RestrictsTo (-o) j S.spinC τ ∧ S.IsChernClass (Submodule.Quotient.mk c) ∧
      CGP.IsQuadraticLinkingValue.IsPoincareDual o u x ∧ FurtherNotions.IsConnectingLift j u y ∧
      q = ((-(1 / 2) * (intersection z y.1 y.1 - intersection z y.1 fun s => (c.1 s : ℂ)) : ℂ) :
        ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))

end ComparisonTheorems.QuadraticLinking

/-- The element `ψ` of `ℂ/ℤ` is the value `ψ_σ(ω)` of the **quadratic correction function** of
Blanchet, Costantino, Geer and Patureau-Mirand, for a complex spin structure `σ` of the closed
oriented 3-manifold `(M, o)`, given as a smooth Euler structure, and a class `ω` of `H¹(M; ℂ/2ℤ)`:

`ψ_σ(ω) = φ_{σ̄}((1/2) D ω)`,

where `σ̄` is the conjugate of `σ`, `D` is Poincaré duality
(`CGP.IsQuadraticLinkingValue.IsPoincareDual`), `1/2` is the map of homology induced by the
division by two `ℂ/2ℤ → ℂ/ℤ` (`CGP.IsQuadraticLinkingValue.halfHomology`), and `φ` is the quadratic
linking function of Deloup and Massuyeau (`ComparisonTheorems.QuadraticLinking.IsLinkingValue`).  A
closed `M` with a point has exactly one value at each class `ω`:
`CGP.existsUnique_isQuadraticLinkingValue`.
For the conjugate to be defined `M` is Hausdorff and σ-compact, as a closed manifold is.  By linking
numbers it is formula (27) of the source: if a surgery presentation of `M` has the linking matrix
`B`, the structure `σ` the Chern vector `s`, and `ω` the values `α` on the meridians, then
`ψ_σ(ω) = -(1/8) αᵀ B α - (1/4) sᵀ α` (`CGP.isQuadraticLinkingValue_iff_linkingMatrix`).

See more: standard textbooks
See more: bcgp-non-semisimple-tqft p.53
Convention: a relation, as `φ` is one; complex spin structures are smooth Euler structures, matched with those of 4-manifolds as in `ComparisonTheorems.QuadraticLinking.IsLinkingValue`, so that `k_j - 1 = -c_j + ∑ B_ji` for charges and Chern vectors. -/
def CGP.IsQuadraticLinkingValue [T2Space M] [SigmaCompactSpace M] (o : Manifold.Orientation (𝓡 3) M)
    (σ : SmoothEulerStructure (𝓡 3) M)
    (w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (ψ : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) : Prop :=
  haveI := Manifold.metrizableSpace (𝓡 3) M
  ∃ x : CGP.IsQuadraticLinkingValue.SecondHomology M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
    CGP.IsQuadraticLinkingValue.IsPoincareDual o w x ∧
      ComparisonTheorems.QuadraticLinking.IsLinkingValue o σ.conj
        (CGP.IsQuadraticLinkingValue.halfHomology M x) ψ
