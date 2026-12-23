/-
Tests of Thurston's complex invariant.
-/
import Canon.Hyperbolic.ChernSimons.Sanity
import Canon.Hyperbolic.ComplexVolume
import Canon.Hyperbolic.Volume.Sanity

/-!
# Tests of the complex volume

* `norm_complexVolumeExp`, `complexVolumeExp_add_pi_sq`, `complexVolumeExp_pi_sq_div_four`: the
  modulus, the period and a value, which fixes the sign and the scale of the angle;
* `thurstonComplexVolume_eq`: the value does not depend on the Chern–Simons value chosen;
* `thurstonComplexVolume_norm`, `thurstonComplexVolume_neg`: the modulus, and the complex conjugate
  on reversing the orientation;
* `exists_thurstonComplexVolume_whitehead`: the value `i exp (16 Λ(π/4) / π) = 10.3… i` of the
  manifold of the Whitehead link, and its conjugate for the other orientation;
* `thurstonComplexVolume_eq_zero_iff`, `thurstonComplexVolume_euclidean`,
  `thurstonComplexVolume_simplyConnected`: the default is taken exactly off the domain, as at
  Euclidean space and at simply connected manifolds.
-/

noncomputable section

namespace ComplexVolumeSanity

open Hyperbolic
open scoped Manifold Real

theorem norm_complexVolumeExp (V c : ℝ) :
    ‖complexVolumeExp V c‖ = Real.exp (2 * V / π) := by
  have h : (2 / (π : ℂ) * V + 4 * π * Complex.I * ((c / (2 * π ^ 2) : ℝ) : ℂ)) =
      ((2 * V / π : ℝ) : ℂ) + ((4 * π * (c / (2 * π ^ 2)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [complexVolumeExp, h, Complex.norm_exp]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]

/-- The invariant depends on `c` only modulo `π²`, that is on `CS` only modulo `1/2`. -/
theorem complexVolumeExp_add_pi_sq (V c : ℝ) (n : ℤ) :
    complexVolumeExp V (c + n * π ^ 2) = complexVolumeExp V c := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h : (2 / (π : ℂ) * V + 4 * π * Complex.I * (((c + n * π ^ 2) / (2 * π ^ 2) : ℝ) : ℂ)) =
      (2 / π * V + 4 * π * Complex.I * ((c / (2 * π ^ 2) : ℝ) : ℂ)) + n * (2 * π * Complex.I) := by
    push_cast
    field_simp
    ring
  rw [complexVolumeExp, h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
    complexVolumeExp]

/-- At volume `0` and `CS = 1/8`, that is `c = π²/4`, the angle is `π/2` and the value is `i`. -/
theorem complexVolumeExp_pi_sq_div_four : complexVolumeExp 0 (π ^ 2 / 4) = Complex.I := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h : (2 / (π : ℂ) * ((0 : ℝ) : ℂ) +
      4 * π * Complex.I * ((π ^ 2 / 4 / (2 * π ^ 2) : ℝ) : ℂ)) = π / 2 * Complex.I := by
    push_cast
    field_simp
    ring
  rw [complexVolumeExp, h, Complex.exp_pi_div_two_mul_I]

theorem complexVolumeExp_neg (V c : ℝ) :
    complexVolumeExp V (-c) = starRingEnd ℂ (complexVolumeExp V c) := by
  rw [complexVolumeExp, complexVolumeExp, ← Complex.exp_conj]
  congr 1
  push_cast
  simp [map_div₀, Complex.conj_ofReal, map_ofNat]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {c : ℝ}

/-- Any value of the Chern–Simons invariant gives the same complex volume. -/
theorem thurstonComplexVolume_eq (h : IsChernSimonsInvariant o c) :
    thurstonComplexVolume o = complexVolumeExp (Hyperbolic.volume M).toReal c := by
  have he : ∃ c, IsChernSimonsInvariant o c := ⟨c, h⟩
  obtain ⟨n, hn⟩ := he.choose_spec.exists_sub_eq h
  rw [thurstonComplexVolume, dif_pos he, show he.choose = c + n * π ^ 2 by linarith,
    complexVolumeExp_add_pi_sq]

/-- The modulus is `exp ((2/π) Vol M)`. -/
theorem thurstonComplexVolume_norm (h : IsChernSimonsInvariant o c) :
    ‖thurstonComplexVolume o‖ = Real.exp (2 * (Hyperbolic.volume M).toReal / π) := by
  rw [thurstonComplexVolume_eq h, norm_complexVolumeExp]

theorem thurstonComplexVolume_eq_zero_iff :
    thurstonComplexVolume o = 0 ↔ ¬ ∃ c, IsChernSimonsInvariant o c := by
  by_cases h : ∃ c, IsChernSimonsInvariant o c
  · obtain ⟨c, hc⟩ := h
    rw [thurstonComplexVolume_eq hc]
    exact ⟨fun e => absurd e (Complex.exp_ne_zero _), fun e => absurd ⟨c, hc⟩ e⟩
  · simp [thurstonComplexVolume, h]

/-- Reversing the orientation conjugates the complex volume. -/
theorem thurstonComplexVolume_neg :
    thurstonComplexVolume (-o) = starRingEnd ℂ (thurstonComplexVolume o) := by
  by_cases h : ∃ c, IsChernSimonsInvariant o c
  · obtain ⟨c, hc⟩ := h
    rw [thurstonComplexVolume_eq hc.neg, thurstonComplexVolume_eq hc, complexVolumeExp_neg]
  · have h' : ¬ ∃ c, IsChernSimonsInvariant (-o) c := fun ⟨c, hc⟩ => h ⟨-c, Manifold.Orientation.neg_neg o ▸ hc.neg⟩
    rw [thurstonComplexVolume_eq_zero_iff.2 h, thurstonComplexVolume_eq_zero_iff.2 h', map_zero]

/-- Value: the manifold of the Whitehead link, the orbit space of its group, has the volume
`8 Λ(π/4)` and the Chern–Simons invariant `CS = 1/8` for one orientation, so its complex volume is
`i exp (16 Λ(π/4) / π)`; for the other orientation it is `-i exp (16 Λ(π/4) / π)`. -/
theorem exists_thurstonComplexVolume_whitehead :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3))
          (MulAction.orbitRel.Quotient Whitehead.group UpperHalfSpace))
      (_ : IsManifold (𝓡 3) 1 (MulAction.orbitRel.Quotient Whitehead.group UpperHalfSpace))
      (o : Manifold.Orientation (𝓡 3) (MulAction.orbitRel.Quotient Whitehead.group UpperHalfSpace)),
      Whitehead.model.IsPositive o ∧
        thurstonComplexVolume o = Complex.I * Real.exp (16 * lobachevsky (π / 4) / π) ∧
        thurstonComplexVolume (-o) = -Complex.I * Real.exp (16 * lobachevsky (π / 4) / π) := by
  obtain ⟨cs, hm, o, ho, -, h⟩ := ChernSimonsSanity.exists_isChernSimonsInvariant_whitehead
  have key : thurstonComplexVolume o = Complex.I * Real.exp (16 * lobachevsky (π / 4) / π) := by
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hpos := Whitehead.eight_mul_lobachevsky_pi_div_four_bounds.1
    have e : 2 / (π : ℂ) * ((8 * lobachevsky (π / 4) : ℝ) : ℂ) +
        4 * π * Complex.I * ((π ^ 2 / 4 / (2 * π ^ 2) : ℝ) : ℂ) =
          π / 2 * Complex.I + ((16 * lobachevsky (π / 4) / π : ℝ) : ℂ) := by
      push_cast
      field_simp
      ring
    rw [thurstonComplexVolume_eq ((h (π ^ 2 / 4)).2 ⟨0, by simp⟩), volume_whitehead_group.2,
      ENNReal.toReal_ofReal (by linarith), complexVolumeExp, e, Complex.exp_add,
      Complex.exp_pi_div_two_mul_I, Complex.ofReal_exp]
  exact ⟨cs, inferInstance, o, ho, key, by
    rw [thurstonComplexVolume_neg, key, map_mul, Complex.conj_I, Complex.conj_ofReal]⟩

theorem thurstonComplexVolume_simplyConnected [SimplyConnectedSpace M] :
    thurstonComplexVolume o = 0 :=
  thurstonComplexVolume_eq_zero_iff.2 fun ⟨c, hc⟩ =>
    ChernSimonsSanity.not_isChernSimonsInvariant_of_simplyConnected o c hc

/-- Euclidean space has no complex volume. -/
theorem thurstonComplexVolume_euclidean :
    thurstonComplexVolume (Manifold.Orientation.euclidean 3) = 0 :=
  thurstonComplexVolume_simplyConnected

end ComplexVolumeSanity

end
