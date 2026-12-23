import Canon.AlgebraicGeometry.Analytic.HolomorphicExtension
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Holomorphic functions on the points of a finitely generated algebra

For generators `a 1, …, a m` of a commutative `ℂ`-algebra `A`, the holomorphic functions on its
points are locally the restrictions of holomorphic functions on `ℂᵐ`.

## Main results

* `Algebra.mem_holomorphicFunctions_iff`
-/

open Filter Topology

namespace Algebra

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- For generators `a 1, …, a m` of `A` the holomorphic functions are those that near each point
are analytic in the values of the generators. -/
theorem mem_holomorphicFunctions_iff {m : ℕ} {a : Fin m → A} (ha : adjoin ℂ (Set.range a) = ⊤)
    (f : (A →ₐ[ℂ] ℂ) → ℂ) :
    f ∈ holomorphicFunctions A ↔ ∀ χ₀ : A →ₐ[ℂ] ℂ, ∃ g : (Fin m → ℂ) → ℂ,
      AnalyticAt ℂ g (fun i => χ₀ (a i)) ∧
        ∀ᶠ v in 𝓝 fun i => χ₀ (a i), ∀ χ : A →ₐ[ℂ] ℂ, (fun i => χ (a i)) = v → f χ = g v := by
  refine ⟨fun h χ₀ => ?_, fun h χ₀ => ?_⟩
  · obtain ⟨n, b, W, g, hW, hmem, hg, hfg⟩ := h χ₀
    have hP (k : Fin n) : ∃ P : MvPolynomial (Fin m) ℂ, MvPolynomial.aeval a P = b k := by
      have hb : b k ∈ adjoin ℂ (Set.range a) := ha ▸ mem_top
      rwa [adjoin_range_eq_range_aeval] at hb
    choose P hP using hP
    let L (v : Fin m → ℂ) (k : Fin n) : ℂ := MvPolynomial.eval v (P k)
    have hL (χ : A →ₐ[ℂ] ℂ) : L (fun i => χ (a i)) = fun k => χ (b k) := funext fun k => by
      rw [← hP k]
      exact (MvPolynomial.comp_aeval_apply a χ (P k)).symm
    have hLa (v : Fin m → ℂ) : AnalyticAt ℂ L v := AnalyticAt.pi fun k =>
      AnalyticAt.aeval_mvPolynomial
        (fun i => (ContinuousLinearMap.proj i : (Fin m → ℂ) →L[ℂ] ℂ).analyticAt v) (P k)
    have hmem' : L (fun i => χ₀ (a i)) ∈ W := by rwa [hL]
    refine ⟨fun v => g (L v), (hg _ hmem').comp (hLa _), ?_⟩
    filter_upwards [(hLa _).continuousAt.preimage_mem_nhds (hW.mem_nhds hmem')] with v hv χ hχ
    subst hχ
    rw [Set.mem_preimage, hL] at hv
    rw [hL, hfg χ hv]
  · obtain ⟨g, hg, hfg⟩ := h χ₀
    obtain ⟨W, hW, hWo, hmem⟩ := mem_nhds_iff.1 (hg.eventually_analyticAt.and hfg)
    exact ⟨m, a, W, g, hWo, hmem, fun v hv => (hW hv).1, fun χ hχ => (hW hχ).2 χ rfl⟩

end Algebra
