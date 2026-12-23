import Canon.Export.CGP.SurgeryData
import Mathlib.Analysis.Complex.Circle

/-!
# Surgery presentations with non-zero degrees

Statement that a connected closed oriented 3-manifold with a non-zero class of `H¹(M; ℂ/2ℤ)` is
integral surgery on a non-empty framed link on whose meridians the class is nowhere zero.
-/

universe u

open scoped Manifold ContDiff
open AlgebraicTopology

namespace Export

/-- **Presentations with all degrees non-zero.** Let `M` be a connected closed oriented
3-manifold and `ω` a non-zero class of `H¹(M; ℂ/2ℤ)`.  Then `M` is integral surgery on the
3-sphere along a framed link with at least one component, given with a tube whose parallels are
the framing, such that on each component the degree, the value of `ω` on the meridian
`θ ↦ Tb i (0, e^{iθ})` of the tube carried to `M` by the surgery map, is not zero in `ℂ/2ℤ`.  At
`r = 2` this is what makes the presentation of `(M, ω)` computable.

Catalogue: qt-thm-w-export-exists-presents-ofclosed -/
theorem exists_surgery_meridians_ne_zero {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M)
    (w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (hw : w ≠ 0) :
    ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (Tb : Knot.Tube L.toLink) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      n ≠ 0 ∧ IsSurgeryAlong L Tb o φ ∧
      ∀ i : Fin n, ∃ μ : C(Circle, M), (∀ z : Circle, μ z = φ (Tb i (0, (z : ℂ)))) ∧
        loopValue w μ ≠ 0 := sorry

end Export
