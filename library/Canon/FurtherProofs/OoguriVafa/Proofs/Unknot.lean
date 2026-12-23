/-
The formula of Ooguri and Vafa for the unknot.
-/
import Canon.FurtherProofs.OoguriVafa.Proofs.OpenCurveCount
import Canon.FurtherProofs.OoguriVafa.Statements

/-!
# Proof of the formula of Ooguri and Vafa for the unknot

* `FurtherProofs.ooguriVafa_unknot_proved`
-/

open AlgebraicTopology BareCurves ConifoldTransition Set SkeinCount
open Homfly hiding thickening
open scoped ContDiff LaurentPolynomial LaurentSeries Manifold

namespace FurtherProofs

/-- **The formula of Ooguri and Vafa** for the unknot, with `Q = a ^ 2`.

Route: the counts of all degrees are found for every knot in the same way
(`FurtherProofs.exists_totalCount`), and `SkeinCount.finsum_framingVar_smul` adds them up.  The
Lagrangians exist by `SkeinCount.exists_isKnotLagrangian`.  Ekholm and Shende use the invariance of
skein-valued counts, here `BareCurves.exists_isValue` with `BareCurves.exists_isRegularNear`, and
the contribution of all covers of an isolated annulus, here `BareCurves.exists_isTubeCount` with
`BareCurves.exists_spinStructure`.  It is diagonal in the closed idempotents
(`BareCurves.IsTubeCount.apply_eq_zero`), which have different eigenvalues for a ring around them
(`BareCurves.exists_ringValue`).  Departures: the relation of the two rings comes from a path of
almost complex structures of a model around the annulus, not from curves with a puncture; the
coefficients come from the curves above and below a plane circle (`BareCurves.exists_isSplitCount`),
not from an earlier count for the unknot, so the unknot is a knot like all others; and instead of
stretching the neck around the zero section, curves of small area are confined to the part where the
resolved conifold is the cotangent bundle (`BareCurves.exists_forall_mem_flatPart`).  The closed
curves stay near the zero section (`BareCurves.exists_forall_isSeparated`), so that their count is a
factor (`BareCurves.IsFlatConormal.eq_finsum`). -/
theorem ooguriVafa_unknot_proved {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
            y = ∑ᶠ μ ∈ {μ : YoungDiagram | (μ.card : ℤ) = k}, H μ • W μ := by
  have _ := hK
  have _ := hf
  obtain ⟨φ, hx, hv, hs, -⟩ := LowDimensionalTopology.OoguriVafa.exists_ringHom_laurentSeries ℚ[T;T⁻¹] hΛ 1
    framingVar⁻¹
  have hφ : valueRing ≤ φ.range := valueRing_le_range hΛ hv hs
  refine ⟨φ, congrArg Units.val hx, congrArg Units.val hv, congrArg Units.val hs,
    (exists_isKnotLagrangian hη hX K).imp fun i h => h.1, fun i hi => ?_⟩
  obtain ⟨p₀, 𝔰, d, Z, P, Y, W, H, hd, hZ0, hJ, hZ, hW, hH, hP⟩ := exists_totalCount hX hi
  refine ⟨p₀, 𝔰, d, Z, P, Y, W, H, hd, hZ0, hJ, hZ,
    fun μ => ⟨hW μ, hH μ, hφ (mem_valueRing (hH μ))⟩, fun k => ?_⟩
  obtain ⟨hfin, y, hy, hk⟩ := finsum_framingVar_smul hW hH k (hP k)
  exact ⟨hfin, y, span_le_span hφ _ hy, hk⟩

end FurtherProofs
