/-
Regular zeros of an invariant equation are isolated modulo phase rotations.
-/
import Canon.Lemmas.Analysis.ParametrisedTransversality.CircleSlice
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Regular orbits of zeros are isolated

Where the derivative of an equation invariant under phase rotations is onto and has a line as
kernel, the line is that of the generator, so the equation together with the phase has bijective
derivative.  By the inverse function theorem the nearby zeros are rotations of the given one.

## Main results

* `ParametrisedTransversality.eventually_exists_rotatePhase_eq`: the nearby zeros.
-/

open Filter Topology Module Function Set
open scoped ContDiff ComplexConjugate

noncomputable section

namespace ParametrisedTransversality

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] {J : X →L[ℝ] X}

/-- **Regular orbits are isolated**: near a zero whose derivative is onto with kernel a line every
zero of an invariant set is a rotation of it. -/
theorem eventually_exists_rotatePhase_eq (hJ : ∀ x, J (J (J x)) = -J x) {F : X → Z} {x₀ : X}
    (hF : ContDiffAt ℝ ∞ F x₀) (hrot₀ : ∀ c : ℂ, ‖c‖ = 1 → F (rotatePhase J c x₀) = 0)
    (hx₀ : J x₀ ≠ 0) (hsurj : Surjective (fderiv ℝ F x₀))
    (hker : finrank ℝ (fderiv ℝ F x₀).ker = 1) {S : Set X}
    (hS : ∀ y ∈ S, ∀ c : ℂ, ‖c‖ = 1 → F (rotatePhase J c y) = 0) :
    ∀ᶠ y in 𝓝 x₀, y ∈ S → ∃ c : ℂ, ‖c‖ = 1 ∧ rotatePhase J c y = x₀ := by
  obtain ⟨ℓ, hℓ, hℓ₀⟩ := exists_functional hJ hx₀
  set D := fderiv ℝ F x₀
  set φ : X →L[ℝ] ℝ := Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (conj (ℓ x₀))).comp ℓ)
  have hφ : ∀ y, φ y = (conj (ℓ x₀) * ℓ y).im := fun y => rfl
  have hgen : D (J x₀) = 0 := fderiv_apply_generator (hF.differentiableAt (by simp)) hrot₀
  have hφJ : φ (J x₀) ≠ 0 := by
    rw [hφ, hℓ, mul_left_comm, Complex.conj_mul', Complex.I_mul_im, ← Complex.ofReal_pow,
      Complex.ofReal_re]
    exact pow_ne_zero _ (norm_ne_zero_iff.2 hℓ₀)
  have hline : ∀ v, D v = 0 → ∃ r : ℝ, r • J x₀ = v := fun v hv => by
    obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' (⟨J x₀, hgen⟩ : D.ker)
      (fun h => hx₀ (congrArg Subtype.val h))).1 hker ⟨v, hv⟩
    exact ⟨r, congrArg Subtype.val hr⟩
  have hinj : Injective (D.prod φ) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨r, rfl⟩ := hline v (congrArg Prod.fst hv)
    have h2 : r * φ (J x₀) = 0 := by simpa using congrArg Prod.snd hv
    rw [(mul_eq_zero.1 h2).resolve_right hφJ, zero_smul]
  have honto : Surjective (D.prod φ) := fun ⟨z, r⟩ => by
    obtain ⟨v, hv⟩ := hsurj z
    exact ⟨v + ((r - φ v) / φ (J x₀)) • J x₀, by simp [hgen, hv, hφJ]⟩
  set e := ContinuousLinearEquiv.ofBijective (D.prod φ) (LinearMap.ker_eq_bot.2 hinj)
    (LinearMap.range_eq_top.2 honto)
  have hG : HasStrictFDerivAt (fun y => (F y, φ y)) (e : X →L[ℝ] Z × ℝ) x₀ :=
    (hF.hasStrictFDerivAt (by simp)).prodMk φ.hasStrictFDerivAt
  set P := hG.toOpenPartialHomeomorph _
  -- the number which aligns the phases
  set c : X → ℂ := fun y => ℓ x₀ / (‖ℓ x₀‖ : ℂ) * (conj (ℓ y) / (‖ℓ y‖ : ℂ)) with hc
  have hn₀ : (‖ℓ x₀‖ : ℂ) ≠ 0 := by simpa using hℓ₀
  have hc₀ : c x₀ = 1 := by
    rw [hc]
    simp only
    rw [div_mul_div_comm, Complex.mul_conj', ← sq, div_self (pow_ne_zero _ hn₀)]
  have hcc : ContinuousAt c x₀ := continuousAt_const.mul
    ((Complex.continuous_conj.continuousAt.comp ℓ.continuous.continuousAt).div
      (Complex.continuous_ofReal.continuousAt.comp ℓ.continuous.norm.continuousAt) hn₀)
  have hlim : Tendsto (fun y => rotatePhase J (c y) y) (𝓝 x₀) (𝓝 x₀) := by
    have h : ContinuousAt (fun y => rotatePhase J (c y) y) x₀ :=
      (continuousAt_id.add ((Complex.continuous_im.continuousAt.comp hcc).smul
        J.continuous.continuousAt)).add ((continuousAt_const.sub
          (Complex.continuous_re.continuousAt.comp hcc)).smul (J.comp J).continuous.continuousAt)
    have h' := h.tendsto
    rwa [hc₀, rotatePhase_one] at h'
  filter_upwards [hlim.eventually (P.open_source.mem_nhds
      hG.mem_toOpenPartialHomeomorph_source),
    ℓ.continuous.continuousAt.eventually_ne hℓ₀] with y hy hℓy hyS
  have hc1 : ‖c y‖ = 1 := by
    rw [hc, norm_mul, norm_phase hℓy, mul_one, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 hℓ₀)]
  refine ⟨c y, hc1, P.injOn hy hG.mem_toOpenPartialHomeomorph_source
    (Prod.ext ?_ ?_)⟩
  · show F (rotatePhase J (c y) y) = F x₀
    exact (hS y hyS _ hc1).trans (by simpa [rotatePhase_one] using (hrot₀ 1 norm_one).symm)
  · show φ (rotatePhase J (c y) y) = φ x₀
    rw [hφ, hφ, apply_rotatePhase hℓ, Complex.conj_mul',
      show conj (ℓ x₀) * (c y * ℓ y) = ((‖ℓ x₀‖ * ‖ℓ y‖ : ℝ) : ℂ) by
        have hny : (‖ℓ y‖ : ℂ) ≠ 0 := by simpa using hℓy
        have h1 := Complex.conj_mul' (ℓ x₀)
        have h2 := Complex.conj_mul' (ℓ y)
        rw [hc]
        push_cast
        field_simp
        linear_combination ((‖ℓ y‖ : ℂ) ^ 2) * h1 + (conj (ℓ x₀) * ℓ x₀) * h2,
      ← Complex.ofReal_pow, Complex.ofReal_im, Complex.ofReal_im]

end ParametrisedTransversality

end
