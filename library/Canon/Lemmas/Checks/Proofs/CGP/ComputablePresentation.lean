/-
Which compatible triples have a computable surgery presentation.
-/
import Canon.Bridge.Proofs.CGP.State.Value.Presentation
import Canon.Lemmas.CGP.PresentationMeridian
import Canon.Lemmas.FundamentalGroup.FreeLoopBased

/-!
# Computable presentations and classes that are not integral

The source proves that a compatible triple with a class that is not integral has a computable
surgery presentation, and remarks that a triple with an integral class has none unless the manifold
is the 3-sphere.  Both hold for `CGP.IsComputablePresentation`: on a closed connected manifold other
than the 3-sphere, a compatible triple has a computable surgery presentation exactly when its class
is not integral.

## Main results

* `Checks.ComputablePresentation.exists_isComputablePresentation_iff`
-/

open AlgebraicTopology QuantumGroup UnrolledSl2 RibbonGraphB Metric CGP
open scoped Manifold ContDiff

noncomputable section

namespace Checks.ComputablePresentation

universe u

variable {r : ℕ} [NeZero r] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Computable presentations exist exactly for classes that are not integral**, except on the
3-sphere.  Let `r ≥ 2` and let `(M, T, w)` be a compatible triple on a closed connected oriented
3-manifold that is not homeomorphic to the 3-sphere.  It has a computable surgery presentation if
and only if `w` takes on some closed curve of `M ∖ T` a value outside `ℤ / 2ℤ`. -/
theorem exists_isComputablePresentation_iff (hr : 2 ≤ r)
    (hM : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ M))
    {T : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (hc : IsCompatible r T w) :
    (∃ (n : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
        (Tb : Knot.Tube L) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
        (Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty)
        (κ : Fin n → Fin Λ.graph.ribbons)
        (g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
        IsComputablePresentation T w Tb φ Λ κ g) ↔
      ∃ (y : ↥(T.support)ᶜ) (γ : Path y y), ∀ k : ℤ,
        singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w ≠
          ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  have : r.AtLeastTwo := ⟨hr⟩
  constructor
  · rintro ⟨n, L, Tb, φ, Λ, κ, g, h⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (hM.false (Classical.choice h.1.1.1.nonempty_homeomorph_of_emptyLink)).elim
    · exact h.exists_loop_not_integral hn.ne'
  · rintro ⟨y, γ, hγ⟩
    obtain ⟨l, hl⟩ := FundamentalGroup.exists_circleMap γ
    obtain rfl : l 1 = y := by simpa using hl 0
    have hγl : γ = FundamentalGroup.circleLoop l := Path.ext (funext fun t => (hl t).symm)
    exact CGP.exists_isComputablePresentation hc ⟨l, fun k => hγl ▸ hγ k⟩

end Checks.ComputablePresentation
