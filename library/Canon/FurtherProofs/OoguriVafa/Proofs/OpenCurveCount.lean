/-
The skein-valued counts on the Lagrangian of a knot.
-/
import Canon.Lemmas.BareCurves.Official.Proofs.KnotCount
import Canon.Lemmas.FurtherProofs.SkeinCount.KnotBrane

/-!
# The counts of the curves on the Lagrangian of a knot

The count of all curves in the resolved conifold with boundary on the Lagrangian of a knot is the
count of the closed curves times the coefficients of the coloured invariants of the knot.

## Main result

* `FurtherProofs.exists_totalCount`: the counts.
-/

open AlgebraicTopology BareCurves ConifoldTransition Set SkeinCount
open Homfly hiding thickening
open scoped ContDiff LaurentPolynomial LaurentSeries Manifold

namespace FurtherProofs

/-- **The formula of Ooguri and Vafa**, for a knot. -/
theorem exists_totalCount {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ} {e : X → Coord}
    {σ : SymplecticForm 𝓘(ℝ, E) X} (he : IsResolvedConifold η e σ)
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {i : thickening Annulus.region → X}
    (hi : IsKnotLagrangian η (fun t => spherePoint (K.toFun 0 t))
      (fun t => fderiv ℝ spherePoint (K.toFun 0 t) (K.framing 0 t)) (e ∘ i)) :
    ∃ (p₀ : Manifold.OrientedFrameBundle (thickeningOrientation Annulus.region))
      (𝔰 : Manifold.SpinStructureB _ p₀)
      (d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ)
      (Z P : ℤ → ℤ → CountSkein Annulus.region) (Y : ℕ → Scalars)
      (W : YoungDiagram → CountSkein Annulus.region) (H : YoungDiagram → Scalars),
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
      (∀ μ, Annulus.IsIdempotentClosure 1 framingVar⁻¹ rootVar μ (W μ)) ∧
      (∀ μ, IsColouredInvariant framingVar⁻¹ rootVar K μ (H μ)) ∧ ∀ k m, P k m =
        ∑ᶠ μ ∈ {μ : YoungDiagram | (μ.card : ℤ) = k}, framingCoeff m (H μ) • W μ := by
  choose W₀ hW₀ using Annulus.exists_isIdempotentClosure 1 ringFraming ringRoot admissible_ringRoot
  let W (μ : YoungDiagram) : CountSkein Annulus.region := ClosedSkein.map paramMap_valueRing (W₀ μ)
  have hW (μ) : Annulus.IsIdempotentClosure 1 framingVar⁻¹ rootVar μ (W μ) :=
    (hW₀ μ).map paramMap_valueRing rfl
  obtain ⟨T, hT⟩ := exists_isTubularFamily K
  choose H hH using fun μ => exists_eq_smul_empty
    (ClosedSkein.pushMap hT.isEmbeddingFamily 1 framingVar⁻¹ _ fun _ => W μ)
  have hH' (μ) : IsColouredInvariant framingVar⁻¹ rootVar K μ (H μ) := ⟨T, hT, W μ, hW μ, hH μ⟩
  obtain ⟨p₀, 𝔰, d, Z, Y, hd, hZ0, hJ, hZ⟩ := exists_isTotalCount he hi hW hH' fun _ _ => rfl
  exact ⟨p₀, 𝔰, d, Z, _, Y, W, H, hd, hZ0, fun J => hJ (J := J), hZ, hW, hH', fun _ _ => rfl⟩

end FurtherProofs
