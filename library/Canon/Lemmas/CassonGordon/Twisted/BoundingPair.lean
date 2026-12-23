/-
Twisted intersection matrices of bounding pairs.
-/
import Canon.Knot.CassonGordonSignature
import Canon.Lemmas.CassonGordon.Twisted.BoundaryModel
import Canon.Lemmas.CassonGordon.Twisted.Cohomology

/-!
# The twisted intersection matrix of a bounding pair

A compact 4-manifold with boundary and its boundary are modelled on convex sets, so every
bounding pair has a twisted intersection matrix.

## Main results

* `Knot.IsCassonGordonBoundingPair.exists_isTwistedIntersectionMatrix`.
-/

open scoped Manifold ContDiff LaurentPolynomial
open CategoryTheory AlgebraicTopology Metric

noncomputable section

namespace Knot.IsCassonGordonBoundingPair

/-- **Every bounding pair has a twisted intersection matrix.** -/
theorem exists_isTwistedIntersectionMatrix {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {m : ℕ}
    {χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M) →+ ZMod m}
    {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W} {r : ℕ} {z : singularChain W 4}
    {a : singularCochain W (ZMod m × ℤ) 1}
    (h : IsCassonGordonBoundingPair K o p χ oW r z a) :
    ∃ (k : ℕ) (A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]),
      IsTwistedIntersectionMatrix oW a z A := by
  obtain ⟨hm, -, hT, hK, ha, N, _, _, _, oN, f, μ, d, g, zN, b, -, -, -, -, -, hz, -⟩ := h
  have : NeZero m := ⟨hm.ne'⟩
  have : IsManifold (𝓡∂ 4) 1 W := IsManifold.of_le (n := ∞) (by simp)
  have : CompactSpace ↥((𝓡∂ 4).boundary W) :=
    isCompact_iff_compactSpace.1 (((𝓡∂ 4).isClosed_boundary (n := 1) one_ne_zero).isCompact)
  obtain ⟨k, A, hA⟩ := CassonGordon.exists_isTwistedIntersectionMatrix
    (CassonGordon.convexModel_manifold (𝓡∂ 4)) ha CassonGordon.convexModel_boundary_halfSpace z
  exact ⟨k, A, hT, hK, hz, hA⟩

end Knot.IsCassonGordonBoundingPair
