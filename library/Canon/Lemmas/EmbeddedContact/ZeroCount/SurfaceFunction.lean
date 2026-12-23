/-
The signed number of zeros of a complex function on a closed surface.
-/
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.Published5.Coincidence.Homotopy

/-!
# Zeros of a function on a closed Riemann surface

A smooth complex-valued function on a closed Riemann surface is homotopic to one without zeros, so
when its zeros are transverse their signs add up to zero.

## Main results

* `EmbeddedContact.finsum_sign_det_eq_zero`: the signs of the zeros add up to zero.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module

noncomputable section

namespace EmbeddedContact

/-- The determinant of a real linear map of the plane. -/
theorem det_eq (L : ℂ →ₗ[ℝ] ℂ) :
    LinearMap.det L = (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  ring

/-- The sign of a number, as an integer, is not zero exactly if the number is not. -/
theorem cast_sign_ne_zero {x : ℝ} : ((SignType.sign x : SignType) : ℤ) ≠ 0 ↔ x ≠ 0 := by
  rcases lt_trichotomy x 0 with h | h | h
  · simp [sign_neg h, h.ne]
  · simp [h]
  · simp [sign_pos h, h.ne']

/-- The signed number of zeros of a smooth function on a closed Riemann surface is zero. -/
theorem finsum_sign_det_eq_zero {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    [IsManifold 𝓘(ℂ) ω D] [CompactSpace D] [T2Space D] {w : D → ℂ} {w' : D → ℂ →L[ℝ] ℂ}
    (hw : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ w)
    (hw' : ∀ z, w z = 0 → HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) w z (w' z))
    (h0 : ∀ z, w z = 0 → (w' z).det ≠ 0) :
    ∑ᶠ z ∈ {z | w z = 0}, (SignType.sign (w' z).det : ℤ) = 0 := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D := HeegaardFloer.SmoothEmbedding.isManifold_real D
  obtain ⟨oX, hoX⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation D
  let b := Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)
  let oN : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ := Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) b.orientation
  obtain ⟨C, hC⟩ := (isCompact_range hw.continuous).isBounded.exists_norm_le
  let F : ℝ × D → ℂ := fun p => w p.2 + ((p.1 * (|C| + 1) : ℝ) : ℂ)
  have hF0 : (fun z => F (0, z)) = w := funext fun z => by simp [F]
  have hF1 : ∀ z, F (1, z) ≠ 0 := fun z h => by
    have h1 : w z = -((|C| + 1 : ℝ) : ℂ) := by
      rw [eq_neg_iff_add_eq_zero]
      simpa [F] using h
    have h2 := hC (w z) ⟨z, rfl⟩
    rw [h1, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h2
    linarith [le_abs_self C]
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ F := by
    refine (hw.comp contMDiff_snd).add ?_
    exact Complex.ofRealCLM.contDiff.contMDiff.comp
      ((contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst)
  have hpow : (-1 : ℤ) ^ (finrank ℝ ℂ * finrank ℝ ℂ) = 1 := by
    rw [Complex.finrank_real_complex]
    norm_num
  have hsign : ∀ z, w z = 0 → Published5.coincidenceSign oX oN w (fun _ => 0) z =
      (SignType.sign (w' z).det : ℤ) := by
    intro z hz
    have hd := h0 z hz
    let T : ℂ ≃ₗ[ℝ] ℂ := LinearMap.equivOfDetNeZero (w' z : ℂ →ₗ[ℝ] ℂ) hd
    have e := Published5.coincidenceSign_eq (oX := oX) (oN := oN) (hw' z hz)
      (hasMFDerivAt_const (0 : ℂ) z) hz T fun u => (sub_zero (w' z u)).symm
    rw [e, hpow, one_mul, hoX z]
    have h1 : _root_.Orientation.congr T b.orientation = b.orientation ↔ 0 < (w' z).det := by
      rw [_root_.Orientation.congr_self, _root_.Orientation.map_eq_iff_det_pos _ _ (by simp)]
      rfl
    rcases hd.lt_or_gt with h | h
    · refine (if_neg fun h' => (lt_asymm h) (h1.1 h')).trans ?_
      rw [sign_neg h]
      rfl
    · refine (if_pos (h1.2 h)).trans ?_
      rw [sign_pos h]
      rfl
  have key := Published5.finsum_coincidenceSign_eq_of_homotopy (oX := oX) (oN := oN) rfl hF
    (contMDiff_const (c := (0 : ℂ))) isCompact_univ (fun t _ x _ _ => by simp)
    (fun z _ hz => by
      have hz' : w z = 0 := by simpa [F] using hz
      rw [hF0, hsign z hz']
      exact cast_sign_ne_zero.2 (h0 z hz'))
    (fun z _ hz => absurd hz (hF1 z))
  have hout : ∀ {f : D → ℂ} {z : D}, f z ≠ 0 →
      Published5.coincidenceSign oX oN f (fun _ => 0) z = 0 := fun {f} {z} h => by
    unfold Published5.coincidenceSign Manifold.intersectionSign
    exact dif_neg fun h' => h (congrArg Prod.snd h'.1)
  rw [hF0, finsum_mem_univ, finsum_mem_univ, finsum_eq_zero_of_forall_eq_zero fun z =>
    hout (f := fun z => F (1, z)) (hF1 z)] at key
  rw [← key]
  refine finsum_congr fun z => ?_
  by_cases h : w z = 0
  · rw [hsign z h]
    exact finsum_eq_if.trans (if_pos h)
  · rw [hout h]
    exact finsum_eq_if.trans (if_neg h)

end EmbeddedContact

end
