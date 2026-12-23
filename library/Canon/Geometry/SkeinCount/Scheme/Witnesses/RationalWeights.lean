/-
Lemmas: rational weights of perturbation schemes.
-/
import Canon.Geometry.SkeinCount.Scheme.Rational
import Canon.Geometry.SkeinCount.Scheme.Witnesses.Weights
import Canon.Lemmas.SkeinCount.Walls

/-!
# Rational and integral weights

The axioms on the weights of a perturbation scheme say that certain weights are equal up to sign.
So they are preserved by odd functions of the weights: an odd function from the rational numbers to
the integers turns rational weights into integral ones
(`SkeinsOnBranes.PerturbationScheme.IsRationallyAdequate.isAdequate_comp`), and one from the
integers to the rational numbers integral weights into rational ones
(`SkeinsOnBranes.PerturbationScheme.IsAdequate.isRationallyAdequate_comp`).
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.PerturbationScheme

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : RadialBraneFamily σ IM M} {A : B.RelativeClass}
  {S : PerturbationScheme B.toBraneFamily A} {P : Set S.Param} {a b : S.Param} {η : Path a b}

/-- A path which rational weights fit is generic for the integral weights that an odd function
makes of them. -/
theorem IsWeightedPath.isGenericPath_comp {w : S.Param → S.Point → ℚ} (h : S.IsWeightedPath w η)
    {φ : ℚ → ℤ} (hφ : ∀ x, φ (-x) = -φ x) : S.IsGenericPath (fun l c => φ (w l c)) η where
  isCompact := h.isGenericPath.isCompact
  isWeightedArc q hq := (h.hasWeightedArc q hq).comp hφ
  injOn := h.isGenericPath.injOn
  disjoint := h.isGenericPath.disjoint
  finite := h.isGenericPath.finite
  crossing q hq := crossing_comp ((h.gluing q hq).imp_right (.imp_right .inl)) hφ

/-- **An odd function turns rational weights into integral ones.** -/
theorem IsRationallyAdequate.isAdequate_comp {w : S.Param → S.Point → ℚ}
    (h : S.IsRationallyAdequate P w) {φ : ℚ → ℤ} (hφ : ∀ x, φ (-x) = -φ x) :
    S.IsAdequate P (fun l c => φ (w l c)) where
  coherence := h.isAdequate.coherence
  isCompact := h.isAdequate.isCompact
  isDiscrete := h.isAdequate.isDiscrete
  isEmbedded := h.isAdequate.isEmbedded
  isCoveringMap a b γ hγ :=
    ⟨(h.isAdequate.isCoveringMap a b γ hγ).1, (h.isLocallyConstant a b γ hγ).comp φ⟩
  exists_path a ha b hb :=
    let ⟨γ, hγ⟩ := h.exists_path a ha b hb
    ⟨γ, hγ.isGenericPath_comp hφ⟩

/-- Odd functions of integral weights, with rational values, fit a generic path. -/
theorem IsGenericPath.isWeightedPath_comp {w : S.Param → S.Point → ℤ} (h : S.IsGenericPath w η)
    {φ : ℤ → ℚ} (hφ : ∀ x, φ (-x) = -φ x) : S.IsWeightedPath (fun l c => φ (w l c)) η where
  isGenericPath := h.zero
  hasWeightedArc q hq := HasWeightedArc.comp (h.isWeightedArc q hq) hφ
  gluing q hq := (crossing_comp (h.crossing q hq) hφ).imp_right
    (.imp_right fun h => h.resolve_right B.not_isReturnCrossing)

/-- **An odd function with rational values turns integral weights into rational ones.** -/
theorem IsAdequate.isRationallyAdequate_comp {w : S.Param → S.Point → ℤ} (h : S.IsAdequate P w)
    {φ : ℤ → ℚ} (hφ : ∀ x, φ (-x) = -φ x) : S.IsRationallyAdequate P (fun l c => φ (w l c)) where
  isAdequate := h.zero
  isLocallyConstant a b γ hγ := (h.isCoveringMap a b γ hγ).2.comp φ
  exists_path a ha b hb :=
    let ⟨γ, hγ⟩ := h.exists_path a ha b hb
    ⟨γ, hγ.isWeightedPath_comp hφ⟩

end SkeinsOnBranes.PerturbationScheme
