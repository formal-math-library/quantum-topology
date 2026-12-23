/-
A twisted intersection matrix at a point of the circle.
-/
import Canon.Lemmas.CassonGordon.Twisted.BoundaryModel
import Canon.Lemmas.CassonGordon.Twisted.EigenPart
import Canon.Lemmas.CassonGordon.Twisted.Nonsingular

/-!
# A twisted intersection matrix at a point of the circle

Off the roots of a nonzero Laurent polynomial a twisted intersection matrix at a unit complex
number is the matrix of the twisted cup values of cocycles spanning the twisted relative
cohomology there.

## Main results

* `Knot.CassonGordon.exists_forall_evaluated`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex
open scoped Manifold ContDiff LaurentPolynomial ComplexConjugate

noncomputable section

namespace Knot.CassonGordon

/-- **A twisted intersection matrix at a generic point of the circle.** -/
theorem exists_forall_evaluated {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] {m : ℕ}
    {oW : Manifold.Orientation (𝓡∂ 4) W} {a : singularCochain W (ZMod m × ℤ) 1}
    {z : singularChain W 4} {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]}
    (hA : IsTwistedIntersectionMatrix oW a z A) :
    ∃ s : ℂ[T;T⁻¹], s ≠ 0 ∧ ∀ ζ : Circle, evalUnit (Circle.toUnits ζ) s ≠ 0 →
      ∃ φ : Fin k → singularCochain W ℂ 2,
        (∀ i, φ i ∈ relativeTwistedCocycles (evalMultiplier a (Circle.toUnits ζ))
          ((𝓡∂ 4).boundary W) 2) ∧
        (∀ ψ ∈ relativeTwistedCocycles (evalMultiplier a (Circle.toUnits ζ))
            ((𝓡∂ 4).boundary W) 2, ∃ c : Fin k → ℂ,
          ψ - ∑ i, c i • φ i ∈ relativeTwistedCoboundaries
            (evalMultiplier a (Circle.toUnits ζ)) ((𝓡∂ 4).boundary W) 1) ∧
        ∀ c : Fin k → ℂ, twistedCupValue (evalMultiplier a (Circle.toUnits ζ)) z
            (∑ i, c i • φ i) (∑ i, c i • φ i) =
          ∑ i, ∑ j, c i * (A.map (evalUnit (Circle.toUnits ζ))) i j * conj (c j) := by
  obtain ⟨hT, hK, -, hm, ha, φ, hφ, hAφ, hspan, hind⟩ := hA
  have : NeZero m := ⟨hm.ne'⟩
  have : IsManifold (𝓡∂ 4) 1 W := IsManifold.of_le (n := ∞) (by simp)
  have : CompactSpace ↥((𝓡∂ 4).boundary W) :=
    isCompact_iff_compactSpace.1 (((𝓡∂ 4).isClosed_boundary (n := 1) one_ne_zero).isCompact)
  obtain ⟨s, hs, hbasis⟩ := exists_specialisation (convexModel_manifold (𝓡∂ 4)) ha
    convexModel_boundary_halfSpace hφ hspan hind
  refine ⟨s, hs, fun ζ hζ => ?_⟩
  set u := Circle.toUnits ζ
  refine ⟨fun i => evalCochain u (φ i), fun i => ?_, (hbasis u hζ).2, fun c => ?_⟩
  · have hφP : φ i ∈ relativeTwistedCocycles (multiplier a) ((𝓡∂ 4).boundary W) 2 :=
      ⟨restrictCochain_eq_zero_iff.2 (hφ i).1,
        (twistedDifferential_monomial a (φ i)).trans (hφ i).2⟩
    refine ⟨funext fun τ => (congrArg (evalUnit u) (congrFun hφP.1 τ)).trans (map_zero _),
      (twistedDifferential_map (evalUnit u) _ _ (φ i)).trans (funext fun σ => ?_)⟩
    rw [show twistedDifferential (multiplier a) 2 (φ i) = 0 from hφP.2, Pi.zero_apply, map_zero]
    rfl
  · rw [twistedCupValue_sum_eval_circle ζ a z φ c c]
    simp only [Matrix.map_apply, hAφ]
    rfl

end Knot.CassonGordon
