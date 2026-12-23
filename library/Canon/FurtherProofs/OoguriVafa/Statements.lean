/-
Skein-valued counts on the Lagrangians of knots are the coloured HOMFLY-PT invariants.
-/
import Canon.Homfly.CoefficientRing
import Canon.Homfly.FramedAnnulus.SkeinCount.ColouredKnot
import Canon.Homfly.FramedAnnulus.SkeinCount.Conifold
import Canon.Homfly.FramedAnnulus.SkeinCount.Degree
import Canon.Homfly.FramedAnnulus.SkeinCount.KnotLagrangian
import Canon.Knot.SelfLinking
import Canon.FurtherProofs.OoguriVafa
import Canon.FurtherProofs.OoguriVafa.ClosedCount
import Canon.FurtherProofs.OoguriVafa.TotalCount

/-!
# The formula of Ooguri and Vafa

The holomorphic curves in the resolved conifold with boundary on the Lagrangian of a knot, counted
by their boundaries in the skein of this solid torus, give the coloured HOMFLY-PT invariants of the
knot.

* `FurtherProofs.ooguriVafa_unknot`: the unknot.
* `FurtherProofs.ooguriVafa_knot`: all knots.
-/

open AlgebraicTopology ConifoldTransition Set SkeinCount
open Homfly hiding thickening
open scoped ContDiff LaurentPolynomial LaurentSeries Manifold

namespace FurtherProofs

/-- **The formula of Ooguri and Vafa for the unknot.** Let `L` be a Lagrangian of the unknot `K`
with framing zero in the resolved conifold `X`. The skein-valued count of all curves with boundary
on `L`, divided by the count of the closed curves, is `∑ H_μ(K) W_μ` at `Q = a ^ 2`, for every
admissible almost complex structure `J`. As printed, without the division, our formal reading of this has a counterexample in Lean:
`FurtherProofs.not_ooguriVafa_unknot`.

Here the series `∑ Q ^ (m / 2) Z k m` counts all bare curves, where `Z k m` belongs to the class in
`H₂(X, L)` with the winding number `k` around `L` and the degree `m / 2` over `ℂP¹`. The series
`∑ Q ^ j Y j` counts the closed curves, and `∑ Q ^ (m / 2) P k m` is the quotient. For each `k` it
is finite, and at `Q = a ^ 2` it is the sum over the partitions `μ` of `k`. The vector field on `L`
is the framing of `K`, and only the 4-chain depends on `J`. If the closed curves of `J` shrink to
`ℂP¹` without meeting `L`, then `P` counts the curves without closed components.

Such Lagrangians exist. The invariants `H_μ(K)`, and the coefficients of `P` at `Q = a ^ 2`, lie in
the image of the coefficient ring `Λ` of the skein in `ℚ[a^±]((z))`, for `v = a⁻¹`, `s = q ^ (1/2)`
and the writhe variable `x = 1`.

First proved or stated (we believe): Ekholm, Shende (2020), Skein recursion for holomorphic curves and invariants of the unknot [up to the orientation of S^3]; Ekholm, Shende (2021), Colored HOMFLYPT counts holomorphic curves [orientation fixed].
See more: ekholm-shende-colored-homflypt-counts p.5
See more: ekholm-shende-skeins-branes p.43
See more: ekholm-shende-skeins-branes p.47
Convention: the count of all curves is divided by that of the closed ones, as on p. 47: without this the formula, as we formalise it, fails in Lean. The spin structure is chosen, like the 4-chain: the other one changes the sign for odd `k`.
Catalogue: qt-thm-w-oogurivafa-formula-for-the-unknot-skein-valued-c -/
theorem ooguriVafa_unknot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X]
    (η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ)
    (hη : IsAsymptoticToConeForm η)
    (e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) (σ : SymplecticForm 𝓘(ℝ, E) X)
    (hX : IsResolvedConifold η e σ)
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (hK : K.toLink.IsUnknot)
    (hf : K.IsSelfLinkingNumber 0) {Λ : Type} [CommRing Λ] {x v s : Λˣ}
    (hΛ : IsCoefficientRing x v s) :
    let 𝓛 : Set (thickening Annulus.region → X) :=
      {i | IsKnotLagrangian η (fun t => spherePoint (K.toFun 0 t))
        (fun t => fderiv ℝ spherePoint (K.toFun 0 t) (K.framing 0 t)) (e ∘ i)}
    ∃ φ : Λ →+* ℚ[T;T⁻¹]⸨X⸩, φ x = 1 ∧ φ v = ↑framingVar⁻¹ ∧ φ s = ↑rootVar ∧
    𝓛.Nonempty ∧ ∀ i ∈ 𝓛,
    ∃ (p₀ : Manifold.OrientedFrameBundle (thickeningOrientation Annulus.region))
      (𝔰 : Manifold.SpinStructureB _ p₀)
      (d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ)
      (Z P : ℤ → ℤ → CountSkein Annulus.region) (Y : ℕ → ℚ[T;T⁻¹]⸨X⸩)
      (W : YoungDiagram → CountSkein Annulus.region) (H : YoungDiagram → ℚ[T;T⁻¹]⸨X⸩),
      IsDegree e i d ∧ (∀ k m, (k, m) ∉ range d → Z k m = 0) ∧
      (∀ (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
        (hJ : IsConifoldStructure e σ J), ∃ B : Brane J i 𝔰,
        (∀ p, B.field p = EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∧
        (∀ A, OoguriVafa.IsTotalCount B σ hJ.toIsAlmostComplexStructure A (Z (d A).1 (d A).2)) ∧
        (∀ A (j : ℕ), d A = (0, 2 * (j : ℤ)) →
          OoguriVafa.IsClosedCount B σ hJ.toIsAlmostComplexStructure A (Y j)) ∧
        ((∀ u : BareMap (∅ : Set X), u.IsHolomorphic (fun _ => J) → ∀ p, ∀ t ≤ 0,
            conifoldFlow t (e (u.toFun p)) ∉ range (e ∘ i)) →
          ∀ A, OoguriVafa.IsOpenCurveCount B σ hJ.toIsAlmostComplexStructure A
            (P (d A).1 (d A).2))) ∧
      (∀ k m, Z k m = ∑ᶠ j : ℕ, Y j • P k (m - 2 * j)) ∧
      (∀ μ, Annulus.IsIdempotentClosure 1 framingVar⁻¹ rootVar μ (W μ) ∧
        IsColouredInvariant framingVar⁻¹ rootVar K μ (H μ) ∧ H μ ∈ φ.range) ∧
      ∀ k, {m | P k m ≠ 0}.Finite ∧
        ∃ y ∈ Submodule.span φ.range (range (ClosedSkein.mk 1 framingVar⁻¹ _)),
          ∑ᶠ m, (↑(framingVar ^ m) : ℚ[T;T⁻¹]⸨X⸩) • P k m = y ∧
            y = ∑ᶠ μ ∈ {μ : YoungDiagram | (μ.card : ℤ) = k}, H μ • W μ :=
  sorry

/-- **The formula of Ooguri and Vafa** for a Lagrangian `L` of a framed knot `K` in the resolved
conifold `X`. The skein-valued count of all curves with boundary on `L`, divided by the count of the
closed curves, is `∑ H_μ(K) W_μ`, with `Q ^ (1/2)` put for the variable `a` in the invariant
`H_μ(K)` but not in the skein, for every admissible almost complex structure `J`. As printed,
without the division, our formal reading of this has a counterexample in Lean: `FurtherProofs.not_ooguriVafa_knot`.

Here the series `∑ Q ^ (m / 2) Z k m` counts all bare curves, where `Z k m` belongs to the class in
`H₂(X, L)` with the winding number `k` around `L` and the degree `m / 2` over `ℂP¹`. The series
`∑ Q ^ j Y j` counts the closed curves, and `∑ Q ^ (m / 2) P k m` is the quotient. For each `k` it
is finite, and `P k m` is the coefficient of `Q ^ (m / 2)` in the sum over the partitions `μ` of
`k`. The vector field on `L` is the framing of `K`, and only the 4-chain depends on `J`. If the
closed curves of `J` shrink to `ℂP¹` without meeting `L`, then `P` counts the curves without closed
components. Such Lagrangians exist.

First proved or stated (we believe): Ekholm, Shende (2021), Colored HOMFLYPT counts holomorphic curves.
See more: ekholm-shende-colored-homflypt-counts p.5
See more: ekholm-shende-skeins-branes p.43
See more: ekholm-shende-skeins-branes p.47
Convention: the count of all curves is divided by that of the closed ones, as on p. 47: without this the formula, as we formalise it, fails in Lean. The spin structure is chosen, like the 4-chain: the other one changes the sign for odd `k`.
Catalogue: qt-thm-w-oogurivafa-formula-for-all-knots-ekholmshende -/
theorem ooguriVafa_knot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X]
    (η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ)
    (hη : IsAsymptoticToConeForm η)
    (e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) (σ : SymplecticForm 𝓘(ℝ, E) X)
    (hX : IsResolvedConifold η e σ)
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    let 𝓛 : Set (thickening Annulus.region → X) :=
      {i | IsKnotLagrangian η (fun t => spherePoint (K.toFun 0 t))
        (fun t => fderiv ℝ spherePoint (K.toFun 0 t) (K.framing 0 t)) (e ∘ i)}
    𝓛.Nonempty ∧ ∀ i ∈ 𝓛,
    ∃ (p₀ : Manifold.OrientedFrameBundle (thickeningOrientation Annulus.region))
      (𝔰 : Manifold.SpinStructureB _ p₀)
      (d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ)
      (Z P : ℤ → ℤ → CountSkein Annulus.region) (Y : ℕ → ℚ[T;T⁻¹]⸨X⸩)
      (W : YoungDiagram → CountSkein Annulus.region) (H : YoungDiagram → ℚ[T;T⁻¹]⸨X⸩),
      IsDegree e i d ∧ (∀ k m, (k, m) ∉ range d → Z k m = 0) ∧
      (∀ (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
        (hJ : IsConifoldStructure e σ J), ∃ B : Brane J i 𝔰,
        (∀ p, B.field p = EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∧
        (∀ A, OoguriVafa.IsTotalCount B σ hJ.toIsAlmostComplexStructure A (Z (d A).1 (d A).2)) ∧
        (∀ A (j : ℕ), d A = (0, 2 * (j : ℤ)) →
          OoguriVafa.IsClosedCount B σ hJ.toIsAlmostComplexStructure A (Y j)) ∧
        ((∀ u : BareMap (∅ : Set X), u.IsHolomorphic (fun _ => J) → ∀ p, ∀ t ≤ 0,
            conifoldFlow t (e (u.toFun p)) ∉ range (e ∘ i)) →
          ∀ A, OoguriVafa.IsOpenCurveCount B σ hJ.toIsAlmostComplexStructure A
            (P (d A).1 (d A).2))) ∧
      (∀ k m, Z k m = ∑ᶠ j : ℕ, Y j • P k (m - 2 * j)) ∧
      (∀ μ, Annulus.IsIdempotentClosure 1 framingVar⁻¹ rootVar μ (W μ) ∧
        IsColouredInvariant framingVar⁻¹ rootVar K μ (H μ)) ∧
      ∀ k, {m | P k m ≠ 0}.Finite ∧ ∀ m, P k m =
        ∑ᶠ μ ∈ {μ : YoungDiagram | (μ.card : ℤ) = k}, framingCoeff m (H μ) • W μ :=
  sorry

end FurtherProofs
