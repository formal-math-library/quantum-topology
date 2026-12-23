/-
A bounding pair has a Casson–Gordon signature.
-/
import Canon.Lemmas.CassonGordon.Twisted.BoundingPair
import Canon.Lemmas.CassonGordon.Twisted.BoundingPairForm
import Canon.Lemmas.Manifold.SignatureExistsUnique

/-!
# A bounding pair has a Casson–Gordon signature

The twisted intersection matrices of a bounding pair are hermitian and nonsingular, so their
averaged signatures exist at every unit complex number, and a compact oriented manifold has a
signature; together they give a signature invariant.

## Main results

* `Knot.IsCassonGordonBoundingPair.exists_isCassonGordonSignature`.
-/

open scoped Manifold ContDiff LaurentPolynomial
open CategoryTheory AlgebraicTopology Metric

noncomputable section

namespace Knot.IsCassonGordonBoundingPair

/-- **Every bounding pair gives a signature invariant at every unit complex number.** -/
theorem exists_isCassonGordonSignature {n m : ℕ} (hn : IsPrimePow n) (hm : IsPrimePow m)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc : IsSmoothCyclicBranchedCover n K o p)
    {χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M) →+ ZMod m}
    {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W} {r : ℕ} {z : singularChain W 4}
    {a : singularCochain W (ZMod m × ℤ) 1} (h : IsCassonGordonBoundingPair K o p χ oW r z a)
    (ζ₀ : Circle) : ∃ σ, IsCassonGordonSignature K o p χ ζ₀ σ := by
  have : IsManifold (𝓡∂ 4) 1 W := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨k, A, hA⟩ := h.exists_isTwistedIntersectionMatrix
  have hdet := (h.det_ne_zero_and_isHermitian hn hm hc hA).1
  obtain ⟨-, -, hT, hK, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hz, -⟩ := id h
  obtain ⟨sW, hsW⟩ := Manifold.exists_isSignature_of_isFundamentalCycle (k := 1) hz
  obtain ⟨s, hs⟩ := IsCassonGordonSignature.exists_isAveragedSignature
    (IsTwistedIntersectionMatrix.isHermitian hz.2.1 hA.2.2.2) hdet ζ₀
  exact ⟨_, W, _, _, ‹_›, oW, r, z, a, k, A, sW, h, hA, hsW, s, hs, rfl⟩

end Knot.IsCassonGordonBoundingPair
