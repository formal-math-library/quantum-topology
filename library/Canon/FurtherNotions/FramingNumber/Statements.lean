/-
The number of a framing given by Chern–Weil theory is its Hirzebruch defect.
-/
import Canon.FurtherNotions.FramingNumber
import Canon.FurtherNotions.FramingNumber.BoundaryParallelConnection
import Canon.FurtherNotions.FramingNumber.Curvature
import Canon.FurtherNotions.FramingNumber.RepresentsClass

/-!
# The number of a framing is its Hirzebruch defect
-/

open AlgebraicTopology Manifold
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.FramingNumber

/-- Let `τ` be a smooth positive framing of the closed oriented three-manifold `M`, and `W` a
compact oriented four-manifold bounded by `M`.  By the outward normal and `τ` the tangent bundle of
`W` descends to an oriented bundle `E` over `W/M`, which gives the relative class `c = p₁(E)` in
`H^4(W, M; ℤ)`, the integer `n = p₁(TW; τ)` and, with the signature `s` of `W`, the Hirzebruch
defect `h(τ) = n - 3 s`, the same for all `W`.  For every smooth connection on `TW` for which the
frame of the outward normal and `τ` is parallel near the boundary, the curvature `R` vanishes near
the boundary, so that `-tr (R ∧ R) / 8π²` is a closed form with compact support in the interior of
`W`; it represents `c`, and its integral over `W` is `n`.  A real number is the Pontryagin number of
the framing in the sense of `Manifold.IsFramingNumber` if and only if it is the integer `h(τ)`.

Catalogue: qt-thm-w-std-bridge-1-37-is-framing-number
First proved or stated (we believe): This library. -/
theorem isFramingNumber_iff_eq_hirzebruchDefect {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
    {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} (hτ : IsFraming o τ)
    (hsmooth : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) Set.univ)
    (W : BordismB.Bounding (𝓡 3) M o) :
    letI : MeasurableSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) := borel _
    haveI : BorelSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) := ⟨rfl⟩
    Nonempty (CollapsedTangentBundle W τ) ∧
    ∃ (c : relativeCohomology ℤ W.carrier ℤ (((𝓡∂ 1).prod (𝓡 3)).boundary W.carrier) 4)
      (n s : ℤ),
      (∀ c', IsRelativePontryaginClass W τ c' ↔ c' = c) ∧
      (∀ n', IsRelativePontryaginNumber W τ n' ↔ n' = n) ∧
      (∀ s', IsSignature 1 W.orientation s' ↔ s' = s) ∧
      (∀ (W' : BordismB.Bounding (𝓡 3) M o) h, IsHirzebruchDefect W' τ h ↔ h = n - 3 * s) ∧
      (∀ D : BoundaryParallelConnection W hsmooth, ∃ R,
        (∀ R', IsCurvature D.toCovariantDerivative R' ↔ R' = R) ∧
        (∀ᶠ x in nhdsSet (((𝓡∂ 1).prod (𝓡 3)).boundary W.carrier), R x = 0) ∧
        (∃ K, IsCompact K ∧ K ⊆ ((𝓡∂ 1).prod (𝓡 3)).interior W.carrier ∧
          ∀ x ∉ K, pontryaginForm R x = 0) ∧
        extDeriv ((𝓡∂ 1).prod (𝓡 3)) (pontryaginForm R) = 0 ∧
        RepresentsClass ((𝓡∂ 1).prod (𝓡 3)) (pontryaginForm R) c ∧
        integral ((𝓡∂ 1).prod (𝓡 3)) W.orientation (pontryaginForm R) = n) ∧
      ∀ p : ℝ, IsFramingNumber o τ p ↔ p = n - 3 * s :=
  sorry

end ComparisonTheorems.FramingNumber
