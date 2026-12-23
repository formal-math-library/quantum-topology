/-
The count of the closed curves among the curves with boundary on a Lagrangian.
-/
import Canon.FurtherProofs.OoguriVafa.TotalCount

/-!
# The count of the closed curves

A curve in a symplectic manifold `X` with boundary on a Lagrangian `L` may be closed.  The closed
curves are counted by a series in one variable `z`, for each class in `H₂(X, L)` apart.

## Main definition

* `FurtherProofs.OoguriVafa.IsClosedCount`: the count for a class.
-/

open AlgebraicTopology Filter Set SkeinCount
open scoped LaurentPolynomial LaurentSeries Manifold ContDiff

noncomputable section

namespace FurtherProofs.OoguriVafa

/-- What a closed bare map `u` of the weight `w` contributes to the count: `w z ^ (-χ(u))`, with the
sign `(-1) ^ (g - 1)` for each component of genus `g`. -/
def IsClosedCount.term {X : Type} [TopologicalSpace X] {L : Set X} (u : BareMap L) (w : ℚ) :
    ℚ[T;T⁻¹]⸨X⸩ :=
  IsTotalCount.closedSign u •
    HahnSeries.single (-eulerCharacteristic u.carrier) (LaurentPolynomial.C w)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {F : Set ℂ} [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : Manifold.OrientedFrameBundle (thickeningOrientation F)} {𝔰 : Manifold.SpinStructureB _ p₀}

/-- The series `y` in `z` is **the count of the closed curves** of the class `A` in `H₂(X, L)`: the
sum of `w(u) z ^ (-χ(u))` over the bare curves `u` of this class without boundary, connected or not.

As in `IsTotalCount`, the curves are the solutions of small regular perturbations, for each `n`
those with Euler characteristic at least `n`, and a component of genus `g` counts with the sign
`(-1) ^ (g - 1)` times its complex orientation. So it contributes `(2 sin (ħ / 2)) ^ (2 * g - 2)`
for `z = 2 i sin (ħ / 2)`, as in Gromov-Witten theory. The Lagrangian and its four-chain do not
enter.

See more: ekholm-shende-skeins-branes p.43
Convention: the source takes the curves for the empty Lagrangian; these are the closed ones among those for `L`, counted without the power of `a`. A series in `z` over `ℚ` is again taken as an element of `ℚ[a^±]((z))`. -/
def IsClosedCount (B : Brane J i 𝔰) (σ : SymplecticForm 𝓘(ℝ, E) X)
    (hJ : IsAlmostComplexStructure J)
    (A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2) (y : ℚ[T;T⁻¹]⸨X⸩) : Prop :=
  IsMaslovZero σ J i ∧ ∀ n : ℤ,
    (∃ᶠ Λ in smallPerturbations σ J (range i), IsRegular B Λ hJ (ofClass A) n) ∧
      ∀ᶠ Λ in smallPerturbations σ J (range i), IsRegular B Λ hJ (ofClass A) n →
        ∃ (m : ℕ) (u : Fin m → BareMap (range i)) (w : Fin m → ℚ),
          IsListOf (solutions Λ {u ∈ ofClass A | (𝓡∂ 2).boundary u.carrier = ∅} n) u ∧
            (∀ k, HasWeight 𝔰 Λ (u k) (w k)) ∧
              ∀ N < 1 - n, y.coeff N = (∑ k, IsClosedCount.term (u k) (w k)).coeff N

end FurtherProofs.OoguriVafa
