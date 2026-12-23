/-
Motions of the two-sphere that are read in a chart around the point at infinity.
-/
import Canon.Lemmas.Diagram.SphereKit
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Motions of the sphere read in a chart at infinity

The complement of the point over `c` in the sphere `ℝ² ∪ {∞}` is a copy of `ℂ` by
`u ↦ c + ρ / u`, the origin going to the pole.  So a motion of `ℂ` with compact support is a
motion of the sphere that fixes a neighbourhood of the point over `c`.

## Main definitions and results

* `Diagram.inftyChart`, `Diagram.inftyCoord`: the chart and its inverse.
* `Diagram.exists_sphereFamily`: the motion.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Metric Complex

noncomputable section

namespace Diagram

/-- The complex numbers as the coordinate plane. -/
def complexPlane : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr

/-- The coordinates of a complex number in the plane are its real and imaginary parts. -/
theorem complexPlane_apply (w : ℂ) : complexPlane w 0 = w.re ∧ complexPlane w 1 = w.im := by
  simp [complexPlane]

/-- The real and imaginary parts of a point of the plane are its coordinates. -/
theorem complexPlane_symm_apply (z : EuclideanSpace ℝ (Fin 2)) :
    (complexPlane.symm z).re = z 0 ∧ (complexPlane.symm z).im = z 1 := by
  have h := complexPlane_apply (complexPlane.symm z)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- A point of the sphere is the direction of each positive multiple of it. -/
theorem toTwoSphere_eq_of_smul {z : EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 3)}
    {r : ℝ} (hr : 0 < r) (h : v = r • twoSphereVec z) :
    (toTwoSphere z : EuclideanSpace ℝ (Fin 3)) = ‖v‖⁻¹ • v := by
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos hr, smul_smul, mul_inv,
    mul_comm r⁻¹, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
  rfl

/-! ### The chart at infinity -/

variable {c : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ}

/-- A multiple of the point of the sphere over `c + ρ / u`, polynomial in `u`. -/
def inftyVec (c : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) (u : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * ((complexPlane.symm c * u + ρ) * conj u).re,
    2 * ((complexPlane.symm c * u + ρ) * conj u).im,
    normSq (complexPlane.symm c * u + ρ) - normSq u]

/-- The length of `inftyVec` is the sum of the squared moduli of `C u + ρ` and `u`. -/
theorem norm_inftyVec (c : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) (u : ℂ) :
    ‖inftyVec c ρ u‖ = normSq (complexPlane.symm c * u + ρ) + normSq u := by
  rw [← pow_left_inj₀ (norm_nonneg _)
    (add_nonneg (normSq_nonneg _) (normSq_nonneg _)) two_ne_zero,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [inftyVec, normSq_apply]
  ring

/-- For `ρ ≠ 0` the vector `inftyVec` never vanishes. -/
theorem norm_inftyVec_pos (hρ : ρ ≠ 0) (c : EuclideanSpace ℝ (Fin 2)) (u : ℂ) :
    0 < ‖inftyVec c ρ u‖ := by
  rw [norm_inftyVec]
  rcases eq_or_ne u 0 with rfl | hu
  · have := mul_self_pos.2 hρ
    simpa [normSq_apply] using this
  · exact add_pos_of_nonneg_of_pos (normSq_nonneg _) (normSq_pos.2 hu)

/-- The chart of the sphere about the pole whose value at `u` lies over `c + ρ / u`. -/
def inftyChart (hρ : ρ ≠ 0) (c : EuclideanSpace ℝ (Fin 2)) (u : ℂ) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨‖inftyVec c ρ u‖⁻¹ • inftyVec c ρ u, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_inftyVec_pos hρ c u).ne']⟩

/-- The chart is `inftyVec` divided by the sum of the two squared moduli. -/
theorem coe_inftyChart (hρ : ρ ≠ 0) (c : EuclideanSpace ℝ (Fin 2)) (u : ℂ) :
    (inftyChart hρ c u : EuclideanSpace ℝ (Fin 3)) =
      (normSq (complexPlane.symm c * u + ρ) + normSq u)⁻¹ • inftyVec c ρ u := by
  rw [← norm_inftyVec]
  rfl

/-- The denominator of `inftyCoord`; it vanishes at the point over `c` only. -/
def inftyDen (c : EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  normSq ((p 0 + p 1 * I) - complexPlane.symm c * ((1 - p 2 : ℝ) : ℂ)) +
    normSq (((1 + p 2 : ℝ) : ℂ) - complexPlane.symm c * (p 0 - p 1 * I))

/-- The coordinate of a point of the sphere in the chart about the pole. -/
def inftyCoord (c : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ρ * (((1 - p 2 : ℝ) : ℂ) *
        conj ((p 0 + p 1 * I) - complexPlane.symm c * ((1 - p 2 : ℝ) : ℂ)) +
      (p 0 - p 1 * I) * conj (((1 + p 2 : ℝ) : ℂ) - complexPlane.symm c * (p 0 - p 1 * I))) /
    (inftyDen c p : ℂ)

/-- The four combinations of coordinates of a chart point that enter `inftyCoord`. -/
theorem inftyChart_coords (hρ : ρ ≠ 0) (c : EuclideanSpace ℝ (Fin 2)) (u : ℂ) :
    let p : EuclideanSpace ℝ (Fin 3) := inftyChart hρ c u
    let N : ℂ := ((normSq (complexPlane.symm c * u + ρ) + normSq u : ℝ) : ℂ)
    (p 0 + p 1 * I : ℂ) - complexPlane.symm c * ((1 - p 2 : ℝ) : ℂ) = 2 * ρ * conj u / N ∧
      ((1 + p 2 : ℝ) : ℂ) - complexPlane.symm c * (p 0 - p 1 * I) =
        2 * ρ * conj (complexPlane.symm c * u + ρ) / N ∧
      ((1 - p 2 : ℝ) : ℂ) = 2 * (u * conj u) / N ∧
      (p 0 - p 1 * I : ℂ) = 2 * (conj (complexPlane.symm c * u + ρ) * u) / N := by
  intro p N
  set C := complexPlane.symm c
  set a := C * u + ρ with ha
  have hN : N ≠ 0 := by
    have h := norm_inftyVec_pos hρ c u
    rw [norm_inftyVec] at h
    exact Complex.ofReal_ne_zero.2 h.ne'
  have hNe : N = a * conj a + u * conj u := by
    simp only [N, mul_conj]
    push_cast
    rfl
  have hre : ∀ w : ℂ, (2 * w.re : ℂ) = w + conj w := fun w => by
    rw [add_conj]; push_cast; ring
  have him : ∀ w : ℂ, (2 * w.im : ℂ) * I = w - conj w := fun w => by
    rw [sub_conj]; push_cast; ring
  have hM : normSq a + normSq u ≠ 0 := by
    have h := norm_inftyVec_pos hρ c u
    rw [norm_inftyVec] at h
    exact h.ne'
  have hp : ∀ i, p i * (normSq a + normSq u) = inftyVec c ρ u i := fun i => by
    rw [show p i = (normSq a + normSq u)⁻¹ * inftyVec c ρ u i by simp [p, coe_inftyChart, a, C]]
    field_simp
  have hp' : ∀ i, (p i : ℂ) * N = (inftyVec c ρ u i : ℝ) := fun i => by
    rw [← hp i]
    push_cast
    simp [N, a, C]
  have h0 : (p 0 : ℂ) * N = (a * conj u + conj a * u) := by
    rw [hp', show inftyVec c ρ u 0 = 2 * (a * conj u).re by simp [inftyVec, a, C]]
    push_cast
    rw [hre, map_mul, conj_conj]
  have h1 : (p 1 : ℂ) * I * N = (a * conj u - conj a * u) := by
    rw [mul_right_comm, hp', show inftyVec c ρ u 1 = 2 * (a * conj u).im by simp [inftyVec, a, C]]
    push_cast
    rw [him, map_mul, conj_conj]
  have h2 : (p 2 : ℂ) * N = a * conj a - u * conj u := by
    rw [hp', show inftyVec c ρ u 2 = normSq a - normSq u by simp [inftyVec, a, C], mul_conj,
      mul_conj]
    push_cast
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [eq_div_iff hN] <;> push_cast
  · calc _ = (p 0 : ℂ) * N + (p 1 : ℂ) * I * N - C * (N - (p 2 : ℂ) * N) := by ring
      _ = _ := by rw [h0, h1, h2, hNe, ha]; ring
  · calc _ = N + (p 2 : ℂ) * N - C * ((p 0 : ℂ) * N - (p 1 : ℂ) * I * N) := by ring
      _ = _ := by rw [h0, h1, h2, hNe, ha, map_add, map_mul, conj_ofReal]; ring
  · calc _ = N - (p 2 : ℂ) * N := by ring
      _ = _ := by rw [h2, hNe]; ring
  · calc _ = (p 0 : ℂ) * N - (p 1 : ℂ) * I * N := by ring
      _ = _ := by rw [h0, h1]; ring

/-- The denominator of the coordinate is positive on the chart. -/
theorem inftyDen_inftyChart_pos (hρ : ρ ≠ 0) (c : EuclideanSpace ℝ (Fin 2)) (u : ℂ) :
    0 < inftyDen c (inftyChart hρ c u) := by
  obtain ⟨e1, e2, -, -⟩ := inftyChart_coords hρ c u
  have h := norm_inftyVec_pos hρ c u
  rw [norm_inftyVec] at h
  have hN : ((normSq (complexPlane.symm c * u + ρ) + normSq u : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 h.ne'
  rw [inftyDen, e1, e2]
  rcases eq_or_ne u 0 with rfl | hu
  · exact add_pos_of_nonneg_of_pos (normSq_nonneg _) (normSq_pos.2 (div_ne_zero (by simp [hρ]) hN))
  · exact add_pos_of_pos_of_nonneg (normSq_pos.2 (div_ne_zero (by simp [hρ, hu]) hN))
      (normSq_nonneg _)

/-- The coordinate undoes the chart. -/
theorem inftyCoord_inftyChart (hρ : ρ ≠ 0) (c : EuclideanSpace ℝ (Fin 2)) (u : ℂ) :
    inftyCoord c ρ (inftyChart hρ c u) = u := by
  have hd := inftyDen_inftyChart_pos hρ c u
  obtain ⟨e1, e2, e3, e4⟩ := inftyChart_coords hρ c u
  rw [inftyDen] at hd
  generalize hN : ((normSq (complexPlane.symm c * u + ρ) + normSq u : ℝ) : ℂ) = N at e1 e2 e3 e4
  have hNc : conj N = N := by rw [← hN, conj_ofReal]
  rw [inftyCoord, inftyDen, div_eq_iff (Complex.ofReal_ne_zero.2 hd.ne'), e1, e2, e3, e4,
    Complex.ofReal_add (normSq _) (normSq _), ← mul_conj, ← mul_conj]
  simp only [map_div₀, map_mul, map_ofNat, conj_ofReal, conj_conj, hNc]
  ring

/-- The denominator of the coordinate vanishes at the point over `c`. -/
theorem inftyDen_toTwoSphere (c : EuclideanSpace ℝ (Fin 2)) :
    inftyDen c (toTwoSphere c) = 0 := by
  have h0 : (0 : ℝ) < c 0 ^ 2 + c 1 ^ 2 + 1 := by positivity
  have hr := inv_mul_cancel₀ h0.ne'
  rw [coe_toTwoSphere]
  generalize (c 0 ^ 2 + c 1 ^ 2 + 1)⁻¹ = r at hr ⊢
  have e0 : (r • twoSphereVec c) 0 = r * (2 * c 0) := by simp [twoSphereVec]
  have e1 : (r • twoSphereVec c) 1 = r * (2 * c 1) := by simp [twoSphereVec]
  have e2 : (r • twoSphereVec c) 2 = r * (c 0 ^ 2 + c 1 ^ 2 - 1) := by simp [twoSphereVec]
  rw [inftyDen, e0, e1, e2,
    add_eq_zero_iff_of_nonneg (normSq_nonneg _) (normSq_nonneg _), normSq_eq_zero, normSq_eq_zero]
  constructor <;> apply Complex.ext <;>
    simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      zero_re, zero_im, complexPlane_symm_apply]
  · linear_combination c 0 * hr
  · linear_combination c 1 * hr
  · linear_combination -hr
  · ring

/-- The chart misses the point over `c`. -/
theorem inftyChart_ne (hρ : ρ ≠ 0) (c : EuclideanSpace ℝ (Fin 2)) (u : ℂ) :
    inftyChart hρ c u ≠ toTwoSphere c := fun h => by
  have hd := inftyDen_inftyChart_pos hρ c u
  rw [h, inftyDen_toTwoSphere] at hd
  exact hd.false

/-- Away from the origin the chart is the plane. -/
theorem inftyChart_eq_toTwoSphere (hρ : ρ ≠ 0) (c : EuclideanSpace ℝ (Fin 2)) {u : ℂ}
    (hu : u ≠ 0) : inftyChart hρ c u = toTwoSphere (c + complexPlane (ρ / u)) := by
  refine Subtype.ext (toTwoSphere_eq_of_smul (v := inftyVec c ρ u) (r := normSq u)
    (normSq_pos.2 hu) ?_).symm
  have hz : ∀ i, (c + complexPlane (ρ / u)) i =
      if i = 0 then (complexPlane.symm c + ρ / u).re else (complexPlane.symm c + ρ / u).im := by
    intro i
    fin_cases i <;> simp [complexPlane_apply, complexPlane_symm_apply]
  have hn : (normSq u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (normSq_pos.2 hu).ne'
  have key : (complexPlane.symm c * u + ρ) * conj u =
      (normSq u : ℂ) * (complexPlane.symm c + ρ / u) := by
    rw [← mul_conj]
    field_simp
  have key2 : normSq (complexPlane.symm c * u + ρ) =
      normSq u * normSq (complexPlane.symm c + ρ / u) := by
    rw [← normSq_mul, mul_add, mul_div_cancel₀ _ hu, mul_comm u]
  ext i
  fin_cases i <;> simp [inftyVec, twoSphereVec, hz, key, key2, normSq_apply] <;> ring

/-- The chart reaches every other point. -/
theorem inftyChart_inftyCoord (hρ : ρ ≠ 0) {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hp : p ≠ toTwoSphere c) : inftyChart hρ c (inftyCoord c ρ p) = p := by
  suffices h : ∃ u, inftyChart hρ c u = p by
    obtain ⟨u, rfl⟩ := h
    rw [inftyCoord_inftyChart]
  by_cases h2 : (p : EuclideanSpace ℝ (Fin 3)) 2 = 1
  · refine ⟨0, Subtype.ext ?_⟩
    have hn : (p : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (p : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 = 0 := by
      have h := EuclideanSpace.real_norm_sq_eq (p : EuclideanSpace ℝ (Fin 3))
      rw [Fin.sum_univ_three, mem_sphere_zero_iff_norm.1 p.2, h2] at h
      linarith
    have e0 : (p : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by nlinarith
    have e1 : (p : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by nlinarith
    ext i
    fin_cases i <;> simp [coe_inftyChart, inftyVec, e0, e1, h2, normSq_apply]
    field_simp
  · obtain ⟨z, rfl⟩ : ∃ z, toTwoSphere z = p := ⟨_, toTwoSphere_twoSphereProj p h2⟩
    have hne : complexPlane.symm (z - c) ≠ 0 := fun h => hp (by
      rw [LinearIsometryEquiv.map_eq_zero_iff, sub_eq_zero] at h
      rw [h])
    refine ⟨ρ / complexPlane.symm (z - c), ?_⟩
    rw [inftyChart_eq_toTwoSphere hρ c (div_ne_zero (Complex.ofReal_ne_zero.2 hρ) hne),
      div_div_cancel₀ (Complex.ofReal_ne_zero.2 hρ), LinearIsometryEquiv.apply_symm_apply,
      add_sub_cancel]

/-- The coordinate of the point over `z ≠ c` is `ρ / (z - c)`. -/
theorem inftyCoord_toTwoSphere (hρ : ρ ≠ 0) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ c) :
    inftyCoord c ρ (toTwoSphere z) = ρ / complexPlane.symm (z - c) := by
  have hne : complexPlane.symm (z - c) ≠ 0 := by
    rwa [Ne, LinearIsometryEquiv.map_eq_zero_iff, sub_eq_zero]
  have hu : (ρ : ℂ) / complexPlane.symm (z - c) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.2 hρ) hne
  have h := inftyCoord_inftyChart hρ c ((ρ : ℂ) / complexPlane.symm (z - c))
  rwa [inftyChart_eq_toTwoSphere hρ c hu, div_div_cancel₀ (Complex.ofReal_ne_zero.2 hρ),
    LinearIsometryEquiv.apply_symm_apply, add_sub_cancel] at h

/-- The chart is smooth. -/
theorem contMDiff_inftyChart (hρ : ρ ≠ 0) (c : EuclideanSpace ℝ (Fin 2)) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (inftyChart hρ c) := by
  have := Manifold.fact_finrank_euclideanSpace_succ 2
  have hvec : ContDiff ℝ ∞ (inftyVec c ρ) := by
    rw [contDiff_euclidean]
    have ha : ContDiff ℝ ∞ fun u : ℂ => complexPlane.symm c * u + ρ :=
      (contDiff_const.mul contDiff_id).add contDiff_const
    have hb : ContDiff ℝ ∞ fun u : ℂ => (complexPlane.symm c * u + ρ) * conj u :=
      ha.mul conjCLE.contDiff
    intro i
    fin_cases i
    · simpa [inftyVec] using contDiff_const.mul (reCLM.contDiff.comp hb)
    · simpa [inftyVec] using contDiff_const.mul (imCLM.contDiff.comp hb)
    · have hns : ∀ {f : ℂ → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun u => normSq (f u) :=
        fun {f} hf => by
          simp only [normSq_apply]
          exact ((reCLM.contDiff.comp hf).mul (reCLM.contDiff.comp hf)).add
            ((imCLM.contDiff.comp hf).mul (imCLM.contDiff.comp hf))
      simpa [inftyVec] using (hns ha).sub (hns contDiff_id)
  exact (((hvec.norm ℝ fun u h => (norm_inftyVec_pos hρ c u).ne' (by rw [h, norm_zero])).inv
    fun u => (norm_inftyVec_pos hρ c u).ne').smul hvec).contMDiff.codRestrict_sphere
      fun u => (inftyChart hρ c u).2

/-- The coordinate is smooth where its denominator is nonzero. -/
theorem contDiffAt_inftyCoord {p : EuclideanSpace ℝ (Fin 3)} (hp : inftyDen c p ≠ 0) :
    ContDiffAt ℝ ∞ (inftyCoord c ρ) p := by
  have h : ∀ j : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => (q j : ℂ) :=
    fun j => ofRealCLM.contDiff.comp (contDiff_euclidean.1 contDiff_id j)
  have hns : ∀ {f : EuclideanSpace ℝ (Fin 3) → ℂ}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun q => normSq (f q) := fun {f} hf => by
    simp only [normSq_apply]
    exact ((reCLM.contDiff.comp hf).mul (reCLM.contDiff.comp hf)).add
      ((imCLM.contDiff.comp hf).mul (imCLM.contDiff.comp hf))
  have ha : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) =>
      (q 0 + q 1 * I : ℂ) - complexPlane.symm c * ((1 - q 2 : ℝ) : ℂ) := by
    push_cast
    exact ((h 0).add ((h 1).mul contDiff_const)).sub
      (contDiff_const.mul (contDiff_const.sub (h 2)))
  have hb : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) =>
      ((1 + q 2 : ℝ) : ℂ) - complexPlane.symm c * (q 0 - q 1 * I) := by
    push_cast
    exact (contDiff_const.add (h 2)).sub
      (contDiff_const.mul ((h 0).sub ((h 1).mul contDiff_const)))
  have h12 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => ((1 - q 2 : ℝ) : ℂ) := by
    push_cast
    exact contDiff_const.sub (h 2)
  have hd : ContDiff ℝ ∞ fun q => (inftyDen c q : ℂ) :=
    ofRealCLM.contDiff.comp ((hns ha).add (hns hb))
  have hnum : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => (ρ : ℂ) * (((1 - q 2 : ℝ) : ℂ) *
        conj ((q 0 + q 1 * I) - complexPlane.symm c * ((1 - q 2 : ℝ) : ℂ)) +
      (q 0 - q 1 * I) * conj (((1 + q 2 : ℝ) : ℂ) - complexPlane.symm c * (q 0 - q 1 * I))) :=
    contDiff_const.mul ((h12.mul (conjCLE.contDiff.comp ha)).add
      (((h 0).sub ((h 1).mul contDiff_const)).mul (conjCLE.contDiff.comp hb)))
  refine (hnum.contDiffAt.mul (hd.contDiffAt.inv (Complex.ofReal_ne_zero.2 hp))
    ).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun q => div_eq_mul_inv _ _

/-- The denominator of the coordinate is nonzero off the point over `c`. -/
theorem inftyDen_ne_zero (hρ : ρ ≠ 0) {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hp : p ≠ toTwoSphere c) : inftyDen c p ≠ 0 := by
  rw [← inftyChart_inftyCoord hρ hp]
  exact (inftyDen_inftyChart_pos hρ c _).ne'

/-- **A motion read in the chart.**  A motion of `ℂ` with compact support, read in the chart
about the pole, is a motion of the sphere; it fixes a neighbourhood of the point over `c` and of
every point whose coordinate is outside the support. -/
theorem exists_sphereFamily (hρ : ρ ≠ 0) (c : EuclideanSpace ℝ (Fin 2)) {φ φ' : ℝ → ℂ → ℂ}
    (hφ : ContDiff ℝ ∞ fun x : ℝ × ℂ => φ x.1 x.2) (hφ' : ContDiff ℝ ∞ fun x : ℝ × ℂ => φ' x.1 x.2)
    (hl : ∀ s u, φ' s (φ s u) = u) (hr : ∀ s u, φ s (φ' s u) = u) (h0 : ∀ u, φ 0 u = u)
    {K : Set ℂ} (hK : IsCompact K) (hfix : ∀ s, ∀ u ∉ K, φ s u = u) :
    ∃ Ψ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun x : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => Ψ x.1 x.2) ∧
      Ψ 0 = Diffeomorph.refl _ _ _ ∧
      (∀ z, z = c ∨ (ρ : ℂ) / complexPlane.symm (z - c) ∉ K →
        ∀ᶠ p in 𝓝 (toTwoSphere z), Ψ 1 p = p) ∧
      ∀ z, z ≠ c → Ψ 1 (toTwoSphere z) =
        inftyChart hρ c (φ 1 (ρ / complexPlane.symm (z - c))) := by
  classical
  have := Manifold.fact_finrank_euclideanSpace_succ 2
  set N := toTwoSphere c with hN
  have hKc : IsClosed (inftyChart hρ c '' K) :=
    (hK.image (contMDiff_inftyChart hρ c).continuous).isClosed
  let M : (ℝ → ℂ → ℂ) → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun f s p =>
    if p = N then p else inftyChart hρ c (f s (inftyCoord c ρ p))
  have hMfix : ∀ f : ℝ → ℂ → ℂ, (∀ s, ∀ u ∉ K, f s u = u) →
      ∀ s, ∀ p ∉ inftyChart hρ c '' K, M f s p = p := fun f hf s p hp => by
    by_cases hpN : p = N
    · simp only [M, if_pos hpN]
    · simp only [M, if_neg hpN]
      rw [hf s _ fun hm => hp ⟨_, hm, inftyChart_inftyCoord hρ hpN⟩,
        inftyChart_inftyCoord hρ hpN]
  have hMinv : ∀ {f g : ℝ → ℂ → ℂ}, (∀ s u, g s (f s u) = u) → ∀ s p, M g s (M f s p) = p :=
    fun {f g} hgf s p => by
      by_cases hpN : p = N
      · simp only [M, if_pos hpN]
      · simp only [M, if_neg hpN, if_neg (show inftyChart hρ c _ ≠ N from inftyChart_ne hρ c _),
          inftyCoord_inftyChart, hgf]
        exact inftyChart_inftyCoord hρ hpN
  have hMc : ∀ f : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun x : ℝ × ℂ => f x.1 x.2) →
      (∀ s, ∀ u ∉ K, f s u = u) → ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun x : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => M f x.1 x.2) := by
    intro f hf hff x
    by_cases hx : x.2 = N
    · have hxK : x.2 ∉ inftyChart hρ c '' K := by
        rintro ⟨u, -, hu⟩
        exact inftyChart_ne hρ c u (hu.trans hx)
      refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually
        (hKc.isOpen_compl.eventually_mem hxK)] with y hy
      exact hMfix f hff _ _ hy
    · have hg : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞
          (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => inftyCoord c ρ p) x.2 :=
        (contDiffAt_inftyCoord (inftyDen_ne_zero hρ hx)).contMDiffAt.comp x.2
          contMDiff_coe_sphere.contMDiffAt
      refine ((contMDiff_inftyChart hρ c).contMDiffAt.comp x
        (hf.contMDiff.contMDiffAt.comp x
          (contMDiffAt_fst.prodMk_space (hg.comp x contMDiffAt_snd)))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually
        (isOpen_compl_singleton.eventually_mem (show x.2 ∈ ({N}ᶜ : Set _) from hx))] with y hy
      exact if_neg hy
  have hfix' : ∀ s, ∀ u ∉ K, φ' s u = u := fun s u hu => by
    conv_lhs => rw [← hfix s u hu]
    exact hl s u
  let Ψ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun s =>
    { toFun := M φ s
      invFun := M φ' s
      left_inv := hMinv hl s
      right_inv := hMinv hr s
      contMDiff_toFun := (hMc φ hφ hfix).comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := (hMc φ' hφ' hfix').comp (contMDiff_const.prodMk contMDiff_id) }
  have hnear : ∀ z, z = c ∨ (ρ : ℂ) / complexPlane.symm (z - c) ∉ K →
      toTwoSphere z ∉ inftyChart hρ c '' K := by
    rintro z hz ⟨u, hu, he⟩
    have hzc : z ≠ c := fun h => inftyChart_ne hρ c u (h ▸ he)
    rw [← inftyCoord_toTwoSphere hρ hzc, ← he, inftyCoord_inftyChart] at hz
    exact hz.elim hzc fun h => h hu
  have hout : ∀ z, z ≠ c → M φ 1 (toTwoSphere z) =
      inftyChart hρ c (φ 1 (ρ / complexPlane.symm (z - c))) := fun z hz => by
    have hne : toTwoSphere z ≠ N := fun h => hz (by
      rw [← twoSphereProj_toTwoSphere z, h, twoSphereProj_toTwoSphere])
    simp only [M, if_neg hne, inftyCoord_toTwoSphere hρ hz]
  refine ⟨Ψ, hMc φ hφ hfix, Diffeomorph.ext fun p => ?_, fun z hz => ?_, hout⟩
  · show M φ 0 p = p
    by_cases hpN : p = N
    · exact if_pos hpN
    · simp only [M, if_neg hpN, h0]
      exact inftyChart_inftyCoord hρ hpN
  · exact (hKc.isOpen_compl.eventually_mem (hnear z hz)).mono fun p hp => hMfix φ hfix 1 p hp

end Diagram
