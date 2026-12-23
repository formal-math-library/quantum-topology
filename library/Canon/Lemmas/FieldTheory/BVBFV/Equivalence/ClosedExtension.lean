/-
Closed extensions of closed fields on the boundary.
-/
import Canon.Lemmas.FieldTheory.BVBFV.CohomologyPairing
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.RepresentativePeriods
import Canon.Lemmas.FieldTheory.BVBFV.GluingExact
import Canon.Lemmas.Manifold.BoundaryFormExtension

/-!
# Closed extensions

A closed field on `∂₁M` which is orthogonal there to the classes of `H(M, ∂₂M)` is the restriction
of a closed form on `M`: the derivative of any extension is a class of `H(M, ∂₁M)` orthogonal to
all classes, hence the derivative of a form vanishing on `∂₁M`.

## Main results

* `BVBFV.GaugeFixing.exists_closed_extension`
-/

open scoped Manifold ContDiff
open Module Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.GaugeFixing

variable {n : ℕ} {P : PolarisedManifold n} (G : GaugeFixing P)

/-- **A closed `𝔸`-field orthogonal to the representatives of `H(M, ∂₂M)` extends to a closed
form on the manifold.** -/
theorem exists_closed_extension {r : ℕ} (φ : formsOn P P.aPart r)
    (hd : Manifold.extDeriv (𝓡 n) φ.1 = 0)
    (h : ∀ (k : ℕ) (x : P.cohomologyB k), boundaryWedgeIntegral
      (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB k x).1.1) φ.1 = 0) :
    ∃ Φ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin r]→L[ℝ] ℝ,
      IsSmoothForm (𝓡∂ (n + 1)) Φ ∧ Manifold.extDeriv (𝓡∂ (n + 1)) Φ = 0 ∧
      ∀ y ∈ P.aPart, φ.1 y = pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Φ y := by
  by_cases hr : r ≤ n
  swap
  · refine ⟨0, isSmoothForm_zero, (Manifold.extDerivLinear (𝓡∂ (n + 1)) P.M r).map_zero,
      fun y _ => ?_⟩
    exact (PolarisedManifold.alternating_eq_zero (by omega) (φ.1 y)).trans
      (PolarisedManifold.alternating_eq_zero (by omega) _).symm
  obtain ⟨Φ₀, hΦ₀, hpull⟩ := exists_isSmoothForm_boundary_pullback_eq P.smooth_incl
    P.incl_spec.1.injective
    (fun x => show P.incl x ∈ (𝓡∂ (n + 1)).boundary P.M from
      P.incl_spec.2.1 ▸ Set.mem_range_self x)
    P.incl_spec.2.2 φ.2.1
  have hmem : Manifold.extDeriv (𝓡∂ (n + 1)) Φ₀ ∈
      relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (r + 1) :=
    ⟨hΦ₀.extDeriv, fun y _ => by
      rw [← extDeriv_pullback hΦ₀ P.smooth_incl, hpull, hd]
      rfl⟩
  let α : P.closedA (r + 1) := ⟨⟨_, hmem⟩, LinearMap.mem_ker.2 (extDeriv_extDeriv hΦ₀)⟩
  have hα : P.classA (r + 1) α = 0 := P.eq_zero_of_wedgeIntegral_left
    (q := n - r) (show n - r + (r + 1) = n + 1 by omega) α fun β => by
      have hs := P.isBoundary.integral_wedge_pullback P.smooth_incl
        (show n - r + r = n by omega) β.1.2.1 hΦ₀
      change boundaryWedgeIntegral _ _ = P.wedgeIntegral _ Φ₀ +
        _ * P.wedgeIntegral β.1.1 α.1.1 at hs
      rw [P.wedgeIntegral_eq_zero_left _ (P.extDeriv_eq_zero β), zero_add, hpull,
        boundaryWedgeIntegral_comm,
        boundaryWedgeIntegral_congr_class φ.2.1 hd
          (show P.classB (n - r) β = P.classB (n - r) (G.repB (n - r) (P.classB (n - r) β)) from
            (G.classB_repB _ _).symm),
        boundaryWedgeIntegral_comm φ.1, h, mul_zero, mul_zero] at hs
      exact (mul_eq_zero.1 hs.symm).resolve_left (pow_ne_zero _ (by norm_num))
  obtain ⟨σ, hσ⟩ : α.1.1 ∈ relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (r + 1) :=
    (Submodule.Quotient.mk_eq_zero _ (x := α)).1 hα
  refine ⟨Φ₀ + (-1 : ℝ) • σ.1, hΦ₀.add (σ.2.1.const_smul _), ?_, fun y hy => ?_⟩
  · rw [extDeriv_add hΦ₀ (σ.2.1.const_smul _), Manifold.extDeriv_smul,
      show Manifold.extDeriv (𝓡∂ (n + 1)) σ.1 = Manifold.extDeriv (𝓡∂ (n + 1)) Φ₀ from hσ,
      neg_one_smul, add_neg_cancel]
  · rw [pullback_add, pullback_smul, Pi.add_apply, Pi.smul_apply, σ.2.2 y hy, hpull, smul_zero,
      add_zero]

end BVBFV.GaugeFixing
