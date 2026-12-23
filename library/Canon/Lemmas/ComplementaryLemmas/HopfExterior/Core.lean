/-
A great circle of the 3-sphere as a loop transverse to a Hopf field.
-/
import Canon.Lemmas.ComplementaryLemmas.HopfExterior.Fields

/-!
# A great circle transverse to a Hopf field

The great circle `z₂ = 0` of the 3-sphere is an embedded loop of period one.  Its velocity is
nowhere a multiple of the Hopf field `x ↦ x j`, so the two form a pseudo-Legendrian pair.

## Main definitions and results

* `ComplementaryLemmas.HopfExterior.coreLoop`: the loop.
* `ComplementaryLemmas.HopfExterior.contMDiff_coreLoop`, `ComplementaryLemmas.HopfExterior.coreLoop_add_one`,
  `ComplementaryLemmas.HopfExterior.injOn_coreLoop`: it is smooth, of period one and injective on a period.
* `ComplementaryLemmas.HopfExterior.linearIndependent_coreLoop`: it is transverse to the Hopf field.
-/

open Set Metric Function Knot.SphereTube
open ThreeSphere (S3 E3)
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.HopfExterior

/-- The great circle `z₂ = 0` of the 3-sphere as a loop of period one. -/
def coreLoop (t : ℝ) : S3 := greatCircle 0 (2 * Real.pi * t)

/-- The great circle runs through the loop in the time `2π`. -/
theorem greatCircle_eq_coreLoop (t : ℝ) : greatCircle 0 t = coreLoop (t / (2 * Real.pi)) := by
  unfold coreLoop
  rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]

/-- The loop is smooth. -/
theorem contMDiff_coreLoop : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ coreLoop :=
  (greatCircle.contMDiff 0).comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 2 * Real.pi * t).contMDiff

/-- The loop has period one. -/
theorem coreLoop_add_one (t : ℝ) : coreLoop (t + 1) = coreLoop t := by
  unfold coreLoop
  rw [mul_add, mul_one]
  exact greatCircle.periodic 0 _

/-- The loop is injective on a period. -/
theorem injOn_coreLoop : InjOn coreLoop (Ico 0 1) := by
  intro s hs t ht h
  obtain ⟨-, m, hm⟩ := tubeMap_injective 0 h
  have h1 : (2 * Real.pi) * (s - t - m) = 0 := by linarith
  have h2 := (mul_eq_zero.1 h1).resolve_left (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have h3 : (m : ℝ) < 1 := by linarith [hs.2, ht.1]
  have h4 : (-1 : ℝ) < m := by linarith [hs.1, ht.2]
  have h5 : m < 1 := by exact_mod_cast h3
  have h6 : -1 < m := by exact_mod_cast h4
  obtain rfl : m = 0 := by omega
  simp at h2
  linarith

/-- The velocity of the loop. -/
theorem mfderiv_coreLoop (t : ℝ) :
    (mfderiv 𝓘(ℝ) (𝓡 3) coreLoop t (1 : ℝ) : E3) =
      (2 * Real.pi) • (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tube 0 0) (2 * Real.pi * t, 0)
        ((1, 0) : ℝ × ℂ) : E3) := by
  let A : ℝ →L[ℝ] ℝ := (2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ
  have h1 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => 2 * Real.pi * t) t A :=
    A.hasFDerivAt.hasMFDerivAt
  have h2 := h1.prodMk (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, ℂ)) (0 : ℂ) t)
  have h0 := (contMDiff_tubeMap 0).mdifferentiable (by simp) (2 * Real.pi * t, 0)
  have h3 := h0.hasMFDerivAt.comp t h2
  refine (congrArg (fun L => L (1 : ℝ)) h3.mfderiv).trans ?_
  refine Eq.trans ?_ (map_smul (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tube 0 0)
    (2 * Real.pi * t, 0)) (2 * Real.pi) ((1, 0) : ℝ × ℂ))
  refine congrArg (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tube 0 0) (2 * Real.pi * t, 0)) ?_
  exact Prod.ext rfl (smul_zero (2 * Real.pi) : (2 * Real.pi) • (0 : ℂ) = 0).symm

/-- The velocity of the loop is nowhere a multiple of the Hopf field. -/
theorem linearIndependent_coreLoop (t : ℝ) :
    LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ) (𝓡 3) coreLoop t (1 : ℝ) : E3), hopfField (coreLoop t)] := by
  have h := LinearIndependent.pair_iff.1 (linearIndependent_hopfField (2 * Real.pi * t, 0))
  rw [mfderiv_coreLoop]
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  obtain ⟨h1, h2⟩ := h (a * (2 * Real.pi)) b (by rw [mul_smul]; exact hab)
  exact ⟨(mul_eq_zero.1 h1).resolve_right (mul_ne_zero two_ne_zero Real.pi_ne_zero), h2⟩

end ComplementaryLemmas.HopfExterior
