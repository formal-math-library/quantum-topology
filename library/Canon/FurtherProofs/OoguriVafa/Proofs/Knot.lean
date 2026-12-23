/-
The formula of Ooguri and Vafa for all knots.
-/
import Canon.FurtherProofs.OoguriVafa.Proofs.OpenCurveCount
import Canon.FurtherProofs.OoguriVafa.Statements

/-!
# Proof of the formula of Ooguri and Vafa for all knots

* `FurtherProofs.ooguriVafa_knot_proved`
-/

open AlgebraicTopology BareCurves ConifoldTransition Set SkeinCount
open Homfly hiding thickening
open scoped ContDiff LaurentPolynomial LaurentSeries Manifold

namespace FurtherProofs

/-- **The formula of Ooguri and Vafa** for all knots.

Route: Ekholm and Shende deduce the formula from the invariance of skein-valued counts and from the
contribution of all covers of an isolated annulus.  The Lagrangians exist by
`SkeinCount.exists_isKnotLagrangian`, and the four-chain is chosen in
`BareCurves.IsFlatConormal.exists_isFlatBrane`.  Small regular perturbations exist by
`BareCurves.exists_isRegularNear`, and the counts are invariant by `BareCurves.exists_isValue`.  The
contribution of the covers is `BareCurves.exists_isTubeCount` with
`BareCurves.exists_spinStructure`: it is diagonal in the closed idempotents
(`BareCurves.IsTubeCount.apply_eq_zero`), which have different eigenvalues for a ring around them
(`BareCurves.exists_ringValue`), and its coefficients are one.  Departures: the relation of the two
rings comes from a path of almost complex structures of a model around the annulus, not from curves
with a puncture.  The coefficients come from the curves above and below a plane circle
(`BareCurves.exists_isSplitCount`), not from an earlier count for the unknot.  Instead of stretching
the neck around the zero section, as in Theorems 6.6 and 6.7 of *Skeins on branes*, curves of small
area are confined to the part where the resolved conifold is the cotangent bundle
(`BareCurves.exists_forall_mem_flatPart`), and there the almost complex structure is led to that of
a tube near the knot (`BareCurves.exists_isTubePath`, `BareCurves.IsTubePath.exists_isValue`).  The
closed curves stay near the zero section (`BareCurves.exists_forall_isSeparated`), so that their
count is a factor (`BareCurves.IsFlatConormal.eq_finsum`).  The skein of the zero section is
evaluated at the powers `a = s ^ M`, and the counts at `Q ^ (1/2) = s ^ M`
(`BareCurves.IsFlatConormal.finsum_rootVar_smul`); all `M` together give the coefficients
(`BareCurves.eq_of_forall_finsum_eq`). -/
theorem ooguriVafa_knot_proved {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
        ∑ᶠ μ ∈ {μ : YoungDiagram | (μ.card : ℤ) = k}, framingCoeff m (H μ) • W μ := by
  refine ⟨(exists_isKnotLagrangian hη hX K).imp fun i h => h.1, fun i hi => ?_⟩
  obtain ⟨p₀, 𝔰, d, Z, P, Y, W, H, hd, hZ0, hJ, hZ, hW, hH, hP⟩ := exists_totalCount hX hi
  exact ⟨p₀, 𝔰, d, Z, P, Y, W, H, hd, hZ0, hJ, hZ, fun μ => ⟨hW μ, hH μ⟩,
    fun k => ⟨(finsum_framingVar_smul hW hH k (hP k)).1, hP k⟩⟩

end FurtherProofs
