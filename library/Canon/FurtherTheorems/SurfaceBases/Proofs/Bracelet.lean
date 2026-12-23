/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.MarkedSurface.BraceletValue
import Canon.MarkedSurface.BandGraph.CurveElement

/-!
# The elements of bracelets

Over any coefficient semifield the element of a bracelet is a Chebyshev polynomial of the element
of its loop, up to coefficients.

## Main results

* `FurtherTheorems.SurfaceBases.exists_curveElement_bracelet_eq`
-/

open Set Function Cluster ClusterAlgebra MarkedSurface
open scoped Manifold ContDiff

namespace FurtherTheorems.SurfaceBases

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}
  {P F : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {S₀ : SemifieldSeed P F (Fin n)}

/-- The element of the `k`-th bracelet of a loop is a coefficient times the `k`-th Dickson
polynomial of the element of the loop, whose parameter is a coefficient too. -/
theorem exists_curveElement_bracelet_eq (hS : IsBordered o M)
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Injective T)
    (hTri : IsIdealTriangulation (range T)) (R : Realisation o T) (hB₀ : S₀.B = R.matrix)
    (ℓ : EssentialLoop (𝓡∂ 2) M) {k : ℕ} (hk : k ≠ 0) :
    ∃ a y : P, curveElement hS hbd hT hTri R hB₀ (Sum.inl (Sum.inr (Sum.inr (ℓ.bracelet k), 0))) =
      SemifieldSeed.coeff a * (Polynomial.dickson 1 (SemifieldSeed.coeff y) k).eval
        (curveElement hS hbd hT hTri R hB₀ (Sum.inr ℓ)) := by
  have heq : ∀ {c z}, IsCurveElement R S₀ c z → curveElement hS hbd hT hTri R hB₀ c = z :=
    fun {c z} hz =>
      have h := existsUnique_isCurveElement hS hbd hT hTri R hB₀ c
      h.unique h.exists.choose_spec hz
  obtain ⟨d, c, hc⟩ := ℓ.exists_runsAround R
  obtain ⟨x, s, a, -, -, h⟩ := FurtherTheory.exists_isLoopElement_pow hbd S₀ hc
  have hζ := ℓ.exists_isParametrisation.choose_spec
  obtain ⟨hx, hp⟩ := h _ hζ
  rw [heq (c := Sum.inr ℓ) ⟨hbd, _, hζ, hx⟩,
    heq (c := Sum.inl (Sum.inr (Sum.inr (ℓ.bracelet k), 0)))
      ⟨hbd, hp k (Nat.one_le_iff_ne_zero.2 hk)⟩]
  exact ⟨_, _, rfl⟩

end FurtherTheorems.SurfaceBases
