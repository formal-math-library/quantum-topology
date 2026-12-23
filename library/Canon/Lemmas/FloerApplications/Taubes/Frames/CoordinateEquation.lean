/-
The linearised equation of a holomorphic curve in a coordinate of the surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.Frames.Naturality
import Canon.Lemmas.FloerApplications.Taubes.Surface.Coordinates

/-!
# The linearised equation in a coordinate of the surface

The linearised Cauchy–Riemann equation of a holomorphic curve in a holomorphic coordinate of the
surface and coordinates of the symplectisation.

## Main results

* `FarFloer.Taubes.IsCoordinate.linearisedEquation_eq`: the linearised equation in coordinates of
  the surface and of the three-manifold.
-/

universe u

open Complex EmbeddedContact EmbeddedContact.Ends Filter Manifold3 Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes.IsCoordinate

variable {M : Type u} {v : Parametrisation M} {X : v.Domain → ℂ} {E : ℂ → v.Domain} {b : ℂ → ℂ}
  {Ω : Set ℂ} {ζ : ℂ}

/-- The differential of a coordinate. -/
theorem hasMFDerivAt (h : IsCoordinate v X E b Ω) (hζ : ζ ∈ Ω) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) E ζ
      ((conj (b ζ) * X (E ζ)) • ContinuousLinearMap.id ℝ ℂ) := by
  let D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) E ζ
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) E ζ D :=
    ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hζ)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 (L : ℂ →L[ℝ] ℂ) :
      L (D 1) + I * L (D I) = b ζ * (L (X (E ζ)) + I * L (I * X (E ζ))) := h.apply_deriv hζ L
  have h3 := h2 (.id ℝ ℂ)
  have h4 := h2 (conjCLE : ℂ →L[ℝ] ℂ)
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply] at h3 h4
  have h5 : D I = I * D 1 := by
    linear_combination (-I) * h3 + (D I - b ζ * I * X (E ζ)) * I_mul_I
  have h6 : D 1 = conj (b ζ) * X (E ζ) := by
    have h7 := congrArg conj h4
    simp only [h5, map_mul, map_add, map_neg, conj_conj, conj_I, neg_neg] at h7
    linear_combination h7 / 2 + (D 1 - conj (b ζ) * X (E ζ)) / 2 * I_mul_I
  refine h1.congr_mfderiv (ContinuousLinearMap.ext fun w => ?_)
  have h8 : D w = w.re • D 1 + w.im • D I := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  refine h8.trans ?_
  rw [h5, real_smul, real_smul, ← mul_assoc, ← add_mul, re_add_im, h6, mul_comm]
  rfl

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a : V → ℝ} {Ψ : V → M}
  {K : V → V →L[ℝ] V} {U ξ : ℂ → V}

/-- **The linearised equation in a coordinate** `E` of the surface and the coordinates `(a, Ψ)` of
the symplectisation, in which the curve is `U` and the section is `ξ`. -/
theorem linearisedEquation_eq (h : IsCoordinate v X E b Ω) (hζ : ζ ∈ Ω) (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) {η : v.Domain → ℝ × Space} (ha : ContDiffAt ℝ ∞ a (U ζ))
    (hΨ : ContMDiffAt 𝓘(ℝ, V) (𝓡 3) ∞ Ψ (U ζ)) (hK : DifferentiableAt ℝ K (U ζ))
    (hc : ∀ᶠ q in 𝓝 (U ζ), ∀ x, complexStructure α J (Ψ q) (fderiv ℝ a q x, modelDeriv Ψ q x) =
      (fderiv ℝ a q (K q x), modelDeriv Ψ q (K q x)))
    (hv : ∀ᶠ ζ' in 𝓝 ζ, v.map (E ζ') = (a (U ζ'), Ψ (U ζ')))
    (hη : ∀ᶠ ζ' in 𝓝 ζ, η (E ζ') = (fderiv ℝ a (U ζ') (ξ ζ'), modelDeriv Ψ (U ζ') (ξ ζ')))
    {dU dξ : ℂ →L[ℝ] V} (hU : HasFDerivAt U dU ζ) (hξ : HasFDerivAt ξ dξ ζ)
    (hol : ∀ w, dU w + K (U ζ) (dU (I * w)) = 0) :
    linearisedEquation α J v η (E ζ) (conj (b ζ) * X (E ζ)) =
      (fderiv ℝ a (U ζ) (dξ 1 + K (U ζ) (dξ I) + fderiv ℝ K (U ζ) (ξ ζ) (dU I)),
        modelDeriv Ψ (U ζ) (dξ 1 + K (U ζ) (dξ I) + fderiv ℝ K (U ζ) (ξ ζ) (dU I))) := by
  obtain ⟨Φ, hΦζ, hΦ, hΦE⟩ := h.exists_inverse hζ
  set d := conj (b ζ) * X (E ζ) with hd
  let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (E ζ)
  have hL : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (E ζ) L := (hΦ.mdifferentiableAt (by simp)).hasMFDerivAt
  have hE : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) E (Φ (E ζ)) (d • ContinuousLinearMap.id ℝ ℂ) :=
    hΦζ.symm ▸ h.hasMFDerivAt hζ
  have hdL (w : ℂ) : d * L w = w :=
    congrArg (fun L : ℂ →L[ℝ] ℂ => L w) (hasMFDerivAt_unique (hE.comp (E ζ) hL)
      ((hasMFDerivAt_id (I := 𝓘(ℝ, ℂ)) (E ζ)).congr_of_eventuallyEq hΦE))
  have hd0 : d ≠ 0 := fun h0 => one_ne_zero (α := ℂ) (by rw [← hdL 1, h0, zero_mul])
  have hL1 : L d = 1 := mul_left_cancel₀ hd0 (by rw [hdL, mul_one])
  have hLI (w : ℂ) : L (I * w) = I * L w :=
    mul_left_cancel₀ hd0 (by rw [hdL, mul_left_comm, hdL])
  have hΦc : Tendsto Φ (𝓝 (E ζ)) (𝓝 ζ) := by simpa [hΦζ] using hL.1.tendsto
  have key := Taubes.linearisedEquation_eq hα hJ (z := E ζ) (w := U ∘ Φ) (ξ := ξ ∘ Φ) (η := η)
    (a := a) (Ψ := Ψ) (K := K) (dw := dU.comp L) (dξ := dξ.comp L)
    (by simpa [hΦζ] using ha) (by simpa [hΦζ] using hΨ) (by simpa [hΦζ] using hK)
    (by simpa [hΦζ] using hc) ?_ ?_ ?_ ?_ ?_ d
  · simpa [hΦζ, hL1, hLI] using key
  · filter_upwards [hΦc.eventually hv, hΦE] with y h1 h2
    rw [h2] at h1
    exact h1
  · filter_upwards [hΦc.eventually hη, hΦE] with y h1 h2
    rw [h2] at h1
    exact h1
  · exact HasMFDerivAt.comp (E ζ) (hΦζ.symm ▸ hU.hasMFDerivAt) hL
  · exact HasMFDerivAt.comp (E ζ) (hΦζ.symm ▸ hξ.hasMFDerivAt) hL
  · intro w
    simpa [hΦζ, hLI] using hol (L w)

end FarFloer.Taubes.IsCoordinate
