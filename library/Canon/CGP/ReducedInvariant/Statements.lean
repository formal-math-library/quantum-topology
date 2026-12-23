import Canon.AlgebraicTopology.BettiNumber
import Canon.CGP.ClassCharacter
import Canon.CGP.ReducedInvariant
import Canon.Export.CGP.SurgeryData
import Canon.Manifold3.RefinedTorsion
import Canon.FurtherNotions.QuadraticCorrection

/-!
# The invariant `Z₂` is the Reidemeister–Turaev torsion, up to a root of unity

Statement of the theorem of Blanchet, Costantino, Geer and Patureau-Mirand which identifies
their invariant at `r = 2` of a closed 3-manifold with a non-zero class `ω` of `H¹(M; ℂ/2ℤ)`
with Turaev's refined abelian torsion twisted by `φ_ω`: for every complex spin structure `σ`,

`τ^{φ_ω}(M, σ) = Z₂(M, ∅, ω) · i^{1 + b₁(M) + 4ψ_σ(ω)}`.
-/

namespace CGP

open QuantumGroup UnrolledSl2 AlgebraicTopology
open scoped Manifold ContDiff

/-- Let `M` be a connected, closed, oriented 3-manifold, `σ` a complex spin structure of `M`,
given as a smooth Euler structure, which is the same by
`Checks.SeibergWitten.SpincStructure.existsUnique_equiv_smoothEulerStructure`, and `w` a non-zero
class of `H¹(M; ℂ/2ℤ)`, with the homomorphism `φ_w : H₁(M) → ℂ^*`, `φ_w(h) = e^{iπ⟨w, h⟩}`.  Then

`τ^{φ_w}(M, σ) = Z₂(M, ∅, w) · i^{1 + b₁(M) + 4ψ_σ(w)}`,

where `τ^{φ_w}(M, σ)` is the Reidemeister–Turaev torsion of `(M, σ)` twisted by `φ_w` and taken
with the canonical homology orientation of `M`, `Z₂(M, ∅, w)` is the invariant `Z` at `r = 2` of
`M` with the empty graph and the class `w`, `b₁(M)` is the first Betti number and
`ψ_σ(w) = φ_σ̄(½ D w)` is the quadratic correction function of `σ`, for which formula (27) holds.

Precisely, for every ribbon graph `T` of `M` without points, the empty graph, whose complement
carries the restriction of `w`, there are complex numbers `τ`, `z` and `ψ` such that

* `τ` is the refined torsion `τ^{φ_w}(M, σ)`, and its only value;
* `z` is the value of `Z₂(M, ∅, w)`, and the only one;
* `Z₂` is the general invariant `Z` at `r = 2`: if `w` is not integral, so that the invariant
  `N(M, ∅, w)` of Costantino, Geer and Patureau-Mirand is defined, then
  `z = η λ^{b₁(M)} N(M, ∅, w)` with `η = 1/2` and `λ = 1/4`, and `N` has no other value;
* the class of `ψ` in `ℂ/ℤ` is the value of `ψ_σ(w)`, and the only one;
* formula (27): this class is `-(1/8) w̃ · w̃ - (1/4) w̃ · c(σ̃)` for some surgery presentation of
  `M` with its 4-manifold `W`, lift `w̃` of `δw` and complex spin structure `σ̃` of `W` that
  restricts to `σ`, and for all of them;
* `τ = z · e^{(iπ/2)(1 + b₁(M) + 4ψ)}`, the power `i^x` being `e^{iπx/2}`, which for
  `x = 1 + b₁(M) + 4ψ` depends only on the class of `ψ` modulo the integers.

Catalogue: qt-thm-z-2-is-turaev-s-refined-torsion-up-to-an-explicit-root-of-un
First proved or stated (we believe): Blanchet, Costantino, Geer, Patureau-Mirand (2016), Non-semi-simple TQFTs, Reidemeister torsion and Kashaev's invariants. -/
theorem isRefinedTorsion_classCharacter_eq_isReducedValue_mul {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M)
    (σ : SmoothEulerStructure (𝓡 3) M)
    (w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (hw : w ≠ 0)
    (T : RibbonGraphB.InManifold (WeightModuleB 2) o) (hT : T.support = ∅) :
    ∃ τ z ψ : ℂ,
      (∀ t : ℂ, Manifold3.IsRefinedTorsion o (classCharacter w) σ t ↔ t = τ) ∧
      (∀ x : ℂ, IsReducedValue T
        (singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
          ⟨Subtype.val, continuous_subtype_val⟩ w) x ↔ x = z) ∧
      (Export.IsNotIntegral w → ∀ x : ℂ, IsSurgeryValue 2 T
        (singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
          ⟨Subtype.val, continuous_subtype_val⟩ w) x ↔
        z = 1 / 2 * (1 / 4) ^ (bettiNumber 1 M).toNat * x) ∧
      (∀ y : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ), FurtherNotions.IsQuadraticCorrection o σ w y ↔
        y = (ψ : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))) ∧
      (∀ y : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ),
        (∃ p r : ℂ, FurtherNotions.HasSurgeryProducts o σ w p r ∧
          y = ((-(1 / 8) * p - 1 / 4 * r : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))) ↔
        y = (ψ : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))) ∧
      τ = z * Complex.exp (Real.pi * Complex.I / 2 *
        (1 + ((bettiNumber 1 M).toNat : ℂ) + 4 * ψ)) :=
  sorry

end CGP
