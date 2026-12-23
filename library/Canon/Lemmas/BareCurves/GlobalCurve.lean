/-
Curves on the whole plane or half-plane, for structures that are standard near infinity.
-/
import Canon.Lemmas.Analysis.HolderDbar.HalfTransform
import Canon.Lemmas.Analysis.HolderDbar.HolderBall
import Canon.Lemmas.BareCurves.CurveRegularity
import Canon.Lemmas.BareCurves.NearLine

/-!
# Curves on a half-plane

Let `J` be a complex structure on `ℂ × ℂ²` near the standard one, in the sense of Hölder continuous
functions, and standard where the first coordinate is not small.  Then there is a curve near the
first axis on the plane, or on the closed upper half-plane with real boundary values, that tends to
the first axis at infinity.

## Main results

* `BareCurves.exists_fixed_density`: the fixed point.
* `BareCurves.exists_globalCurve`: the curve and its estimates.
-/

open BoundedContinuousFunction Complex Filter HolderDbar Metric Set Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

/-- The plane can be folded onto a half-plane. -/
theorem exists_fold {H : Set ℂ} (hH : IsHalf H) : ∃ f : ℂ → ℂ, (∀ z, f z ∈ H) ∧
    (∀ z ∈ H, f z = z) ∧ (∀ z y, ‖f z - f y‖ ≤ ‖z - y‖) ∧ ∀ z, ‖f z‖ = ‖z‖ := by
  rcases hH with rfl | rfl
  · exact ⟨id, fun z => mem_univ _, fun z _ => rfl, fun z y => le_rfl, fun z => rfl⟩
  · refine ⟨fun z => ⟨z.re, |z.im|⟩, fun z => abs_nonneg z.im, fun z hz => ?_, fun z y => ?_,
      fun z => ?_⟩
    · exact Complex.ext rfl (abs_of_nonneg hz)
    · refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
      simp only [sub_re, sub_im]
      nlinarith [abs_mul_abs_self z.im, abs_mul_abs_self y.im, le_abs_self (z.im * y.im),
        abs_mul z.im y.im]
    · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
        normSq_apply, normSq_apply, abs_mul_abs_self]

/-- The field `A` is a small perturbation of order one half on `H × ℂ²`, in the part where the first
coordinate is small. -/
structure IsDeviation (H : Set ℂ) (A : Along → Along →L[ℝ] Along) (ε : ℝ) : Prop where
  norm_le : ∀ x, x.1 ∈ H → ‖x.2‖ ≤ 1 → ∀ y, ‖A x y‖ ≤ ε * ‖y‖
  norm_sub_le : ∀ x, x.1 ∈ H → ‖x.2‖ ≤ 1 → ∀ x', x'.1 ∈ H → ‖x'.2‖ ≤ 1 → ∀ y,
    ‖A x y - A x' y‖ ≤ ε * √‖x - x'‖ * ‖y‖
  eq_zero : ∀ x, 1 / 2 ≤ ‖x.1‖ → A x = 0

/-- The constant of the Hölder estimate. -/
def holderConstant : ℝ :=
  (exists_bounds_transform_reflect Along).choose

theorem one_le_holderConstant : 1 ≤ holderConstant :=
  (exists_bounds_transform_reflect Along).choose_spec.1

/-- The map of the density `σ`. -/
def ofDensity (H : Set ℂ) (σ : ℂ → Along) (z : ℂ) : Along :=
  (z, 0) + transform (reflect H σ) z

/-- Its derivative along the real axis. -/
def ofDensityDeriv (H : Set ℂ) (σ : ℂ → Along) (z : ℂ) : Along :=
  (1, 0) + fderivWithin ℝ (transform (reflect H σ)) H z 1

variable {H : Set ℂ} {A : Along → Along →L[ℝ] Along} {ε : ℝ} {σ : ℂ → Along} {z : ℂ}

theorem IsDeviation.nonneg (hA : IsDeviation H A ε) (hH : IsHalf H) : 0 ≤ ε := by
  have h1 := (norm_nonneg _).trans (hA.norm_le 0 hH.zero_mem (by simp) (1, 0))
  have h2 : ‖((1, 0) : Along)‖ = 1 := by simp [Prod.norm_def]
  rwa [h2, mul_one] at h1

/-- The bounds of the map of a Hölder continuous density. -/
theorem holderConstant_spec (hH : IsHalf H) {κ : ℝ} (hσ : ∀ ζ ζ', ‖σ ζ - σ ζ'‖ ≤ κ * √‖ζ - ζ'‖)
    (h0 : ∀ ζ, 1 ≤ ‖ζ‖ → σ ζ = 0) (hz : z ∈ H) :
    ‖transform (reflect H σ) z‖ ≤ holderConstant * κ ∧
      ‖fderivWithin ℝ (transform (reflect H σ)) H z 1‖ ≤ holderConstant * κ ∧
      HasFDerivWithinAt (transform (reflect H σ))
        (reCLM.smulRight (fderivWithin ℝ (transform (reflect H σ)) H z 1) + imCLM.smulRight
          (I • fderivWithin ℝ (transform (reflect H σ)) H z 1 - I • σ z)) H z ∧
      ∀ y ∈ H, ‖transform (reflect H σ) y - transform (reflect H σ) z -
          ((y - z).re • fderivWithin ℝ (transform (reflect H σ)) H z 1 + (y - z).im •
            (I • fderivWithin ℝ (transform (reflect H σ)) H z 1 - I • σ z))‖ ≤
              holderConstant * κ * (‖y - z‖ * √‖y - z‖) ∧
        ‖transform (reflect H σ) y - transform (reflect H σ) z‖ ≤
          holderConstant * κ * ‖y - z‖ ∧
        ‖fderivWithin ℝ (transform (reflect H σ)) H y 1 -
          fderivWithin ℝ (transform (reflect H σ)) H z 1‖ ≤ holderConstant * κ * √‖y - z‖ :=
  (exists_bounds_transform_reflect Along).choose_spec.2 hH hσ h0 rfl rfl z hz

/-- The map of a small density stays near the first axis and on its side of the boundary. -/
theorem ofDensity_mem (hH : IsHalf H) (hε : holderConstant * (4 * ε) ≤ 1 / 8)
    (hσ : ∀ ζ ζ', ‖σ ζ - σ ζ'‖ ≤ 4 * ε * √‖ζ - ζ'‖) (h0 : ∀ ζ, 1 ≤ ‖ζ‖ → σ ζ = 0) (hz : z ∈ H) :
    (ofDensity H σ z).1 ∈ H ∧ ‖(ofDensity H σ z).2‖ ≤ 1 / 8 ∧
      ‖(ofDensity H σ z).1 - z‖ ≤ 1 / 8 := by
  obtain ⟨h1, -, -, h2⟩ := holderConstant_spec hH hσ h0 hz
  have h3 := h1.trans hε
  rw [Prod.norm_def, max_le_iff] at h3
  refine ⟨?_, by simpa [ofDensity] using h3.2, by simpa [ofDensity] using h3.1⟩
  rcases hH with rfl | rfl
  · exact mem_univ _
  · have hz' : 0 ≤ z.im := hz
    have h4 : ((z.re : ℂ)) ∈ frontier {z : ℂ | 0 ≤ z.im} := by
      rw [frontier_setOfPred_le_im]
      exact ofReal_im _
    have h5 : (transform (reflect {z | 0 ≤ z.im} σ) z.re).1.im = 0 := by
      have h6 := congrArg Prod.fst (star_transform_reflect (.inr rfl) σ h4)
      exact conj_eq_iff_im.1 h6
    obtain ⟨-, h6, -⟩ := h2 z.re (ofReal_im z.re).ge
    have h7 : ‖(z.re : ℂ) - z‖ = z.im := by
      rw [norm_sub_rev, sub_eq_of_eq_add' (re_add_im z).symm, norm_mul, norm_I, mul_one,
        norm_real, Real.norm_of_nonneg hz']
    rw [h7] at h6
    have h8 : |(transform (reflect {z | 0 ≤ z.im} σ) z).1.im| ≤
        holderConstant * (4 * ε) * z.im := by
      have h9 := ((abs_im_le_norm _).trans (norm_fst_le _)).trans h6
      rwa [Prod.fst_sub, sub_im, h5, zero_sub, abs_neg] at h9
    have h9 := neg_le_of_abs_le h8
    show 0 ≤ (z + (transform (reflect {z | 0 ≤ z.im} σ) z).1).im
    rw [add_im]
    nlinarith

theorem norm_ofDensityDeriv_le (hH : IsHalf H) (hε : holderConstant * (4 * ε) ≤ 1 / 8)
    (hσ : ∀ ζ ζ', ‖σ ζ - σ ζ'‖ ≤ 4 * ε * √‖ζ - ζ'‖) (h0 : ∀ ζ, 1 ≤ ‖ζ‖ → σ ζ = 0) (hz : z ∈ H) :
    ‖ofDensityDeriv H σ z‖ ≤ 2 := by
  have h1 := (holderConstant_spec hH hσ h0 hz).2.1.trans hε
  have h2 : ‖((1, 0) : Along)‖ = 1 := by simp [Prod.norm_def]
  exact (norm_add_le _ _).trans (by linarith)

/-- The density for which the map is a curve. -/
theorem norm_density_le (hA : IsDeviation H A ε) (hH : IsHalf H)
    (hε : holderConstant * (4 * ε) ≤ 1 / 8) (hσ : ∀ ζ ζ', ‖σ ζ - σ ζ'‖ ≤ 4 * ε * √‖ζ - ζ'‖)
    (h0 : ∀ ζ, 1 ≤ ‖ζ‖ → σ ζ = 0) (hz : z ∈ H) :
    ‖A (ofDensity H σ z) (ofDensityDeriv H σ z)‖ ≤ 4 * ε ∧
      (5 / 8 ≤ ‖z‖ → A (ofDensity H σ z) (ofDensityDeriv H σ z) = 0) ∧
      ∀ y ∈ H, ‖A (ofDensity H σ y) (ofDensityDeriv H σ y) -
        A (ofDensity H σ z) (ofDensityDeriv H σ z)‖ ≤ 4 * ε * √‖y - z‖ := by
  have hε0 := hA.nonneg hH
  have he {y : ℂ} (hy : y ∈ H) := norm_ofDensityDeriv_le hH hε hσ h0 hy
  obtain ⟨h1, h2, h3⟩ := ofDensity_mem hH hε hσ h0 hz
  refine ⟨?_, fun h4 => ?_, fun y hy => ?_⟩
  · have h4 := hA.norm_le _ h1 (by linarith) (ofDensityDeriv H σ z)
    have h5 := mul_le_mul_of_nonneg_left (he hz) hε0
    linarith
  · have h5 := norm_sub_norm_le z (ofDensity H σ z).1
    rw [norm_sub_rev] at h5
    rw [hA.eq_zero _ (by linarith), _root_.zero_apply]
  · obtain ⟨k1, k2, -⟩ := ofDensity_mem hH hε hσ h0 hy
    obtain ⟨-, h5, h6⟩ := (holderConstant_spec hH hσ h0 hz).2.2.2 y hy
    have h7 : ‖ofDensity H σ y - ofDensity H σ z‖ ≤ 2 * ‖y - z‖ := by
      have h8 : ofDensity H σ y - ofDensity H σ z =
          (y - z, 0) + (transform (reflect H σ) y - transform (reflect H σ) z) := by
        simp only [ofDensity]
        rw [add_sub_add_comm, Prod.mk_sub_mk, sub_zero]
      have h9 : ‖((y - z, 0) : Along)‖ = ‖y - z‖ := by simp [Prod.norm_def]
      have h10 : holderConstant * (4 * ε) * ‖y - z‖ ≤ 1 / 8 * ‖y - z‖ := by gcongr
      rw [h8]
      refine (norm_add_le _ _).trans ?_
      rw [h9]
      linarith [norm_nonneg (y - z)]
    have h8 : √‖ofDensity H σ y - ofDensity H σ z‖ ≤ 3 / 2 * √‖y - z‖ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      linarith [norm_nonneg (y - z)]
    have h9 : A (ofDensity H σ y) (ofDensityDeriv H σ y) -
        A (ofDensity H σ z) (ofDensityDeriv H σ z) =
        (A (ofDensity H σ y) (ofDensityDeriv H σ y) - A (ofDensity H σ z) (ofDensityDeriv H σ y)) +
          A (ofDensity H σ z) (ofDensityDeriv H σ y - ofDensityDeriv H σ z) := by
      rw [map_sub, sub_add_sub_cancel]
    have h10 := hA.norm_sub_le _ k1 (by linarith) _ h1 (by linarith) (ofDensityDeriv H σ y)
    have h11 := hA.norm_le _ h1 (by linarith) (ofDensityDeriv H σ y - ofDensityDeriv H σ z)
    have h12 : ε * √‖ofDensity H σ y - ofDensity H σ z‖ * ‖ofDensityDeriv H σ y‖ ≤
        ε * (3 / 2 * √‖y - z‖) * 2 := by
      gcongr
      exact he hy
    have h13 : ε * ‖ofDensityDeriv H σ y - ofDensityDeriv H σ z‖ ≤ ε * (1 / 8 * √‖y - z‖) := by
      gcongr
      rw [ofDensityDeriv, ofDensityDeriv, add_sub_add_left_eq_sub]
      exact h6.trans (by gcongr)
    rw [h9]
    refine (norm_add_le _ _).trans ?_
    have h14 : 0 ≤ ε * √‖y - z‖ := by positivity
    linarith

/-- The modulus of continuity of the next theorem. -/
def modulus (ε δ : ℝ) : ℝ :=
  ε * √(δ * size) * 2 + ε * (2 * size * √δ + 1 / 4 * √√δ)

/-- The density for which the map is a curve depends continuously on the density. -/
theorem norm_density_sub_le (hA : IsDeviation H A ε) (hH : IsHalf H)
    (hε : holderConstant * (4 * ε) ≤ 1 / 8) (hσ : ∀ ζ ζ', ‖σ ζ - σ ζ'‖ ≤ 4 * ε * √‖ζ - ζ'‖)
    (h0 : ∀ ζ, 1 ≤ ‖ζ‖ → σ ζ = 0) {τ : ℂ → Along}
    (hτ : ∀ ζ ζ', ‖τ ζ - τ ζ'‖ ≤ 4 * ε * √‖ζ - ζ'‖) (k0 : ∀ ζ, 1 ≤ ‖ζ‖ → τ ζ = 0) {δ : ℝ}
    (hδ : 0 < δ) (hστ : ∀ ζ, ‖σ ζ - τ ζ‖ ≤ δ) (hz : z ∈ H) :
    ‖A (ofDensity H σ z) (ofDensityDeriv H σ z) - A (ofDensity H τ z) (ofDensityDeriv H τ z)‖ ≤
      modulus ε δ := by
  have hε0 := hA.nonneg hH
  have hs := size_nonneg
  have h1 (y : ℂ) : ‖transform (reflect H σ) y - transform (reflect H τ) y‖ ≤ δ * size := by
    rw [← hH.transform_reflect_sub (continuous_of_holder hσ) (norm_le_of_holder hσ h0) h0
      (continuous_of_holder hτ) (norm_le_of_holder hτ k0) k0]
    exact norm_transform_reflect_le hστ (fun ζ hζ => by rw [h0 ζ hζ, k0 ζ hζ, sub_zero]) y
  have h2 : ‖ofDensityDeriv H σ z - ofDensityDeriv H τ z‖ ≤ 2 * size * √δ + 1 / 4 * √√δ := by
    set d := √δ with hd
    have hd0 : 0 < d := Real.sqrt_pos.2 hδ
    have hy : z + d ∈ H := by
      have h3 := (hH.mem_scale one_pos z (x := d)).1.2 hz
      rwa [ofReal_one, one_mul, add_comm] at h3
    have h3 := ((holderConstant_spec hH hσ h0 hz).2.2.2 _ hy).1
    have h4 := ((holderConstant_spec hH hτ k0 hz).2.2.2 _ hy).1
    simp only [add_sub_cancel_left, ofReal_re, ofReal_im, zero_smul, add_zero, norm_real,
      Real.norm_of_nonneg hd0.le] at h3 h4
    have h5 : holderConstant * (4 * ε) * (d * √d) ≤ 1 / 8 * (d * √d) := by gcongr
    have h6 : δ = d * d := (Real.mul_self_sqrt hδ.le).symm
    refine le_of_mul_le_mul_left ?_ hd0
    have h7 (x y x' y' P Q : Along) : ‖d • (P - Q)‖ ≤
        ‖x' - y'‖ + ‖x - y‖ + (‖x' - x - d • P‖ + ‖y' - y - d • Q‖) := by
      have h8 : d • (P - Q) = (x' - y') - (x - y) - ((x' - x - d • P) - (y' - y - d • Q)) := by
        module
      rw [h8]
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
    have h8 := h7 (transform (reflect H σ) z) (transform (reflect H τ) z)
      (transform (reflect H σ) (z + d)) (transform (reflect H τ) (z + d))
      (fderivWithin ℝ (transform (reflect H σ)) H z 1)
      (fderivWithin ℝ (transform (reflect H τ)) H z 1)
    rw [norm_smul, Real.norm_of_nonneg hd0.le] at h8
    have h9 := h1 z
    have h10 := h1 (z + d)
    rw [ofDensityDeriv, ofDensityDeriv, add_sub_add_left_eq_sub]
    rw [h6] at h9 h10
    linarith
  obtain ⟨k1, k2, -⟩ := ofDensity_mem hH hε hσ h0 hz
  obtain ⟨k3, k4, -⟩ := ofDensity_mem hH hε hτ k0 hz
  have h3 : A (ofDensity H σ z) (ofDensityDeriv H σ z) -
      A (ofDensity H τ z) (ofDensityDeriv H τ z) =
      (A (ofDensity H σ z) (ofDensityDeriv H σ z) - A (ofDensity H τ z) (ofDensityDeriv H σ z)) +
        A (ofDensity H τ z) (ofDensityDeriv H σ z - ofDensityDeriv H τ z) := by
    rw [map_sub, sub_add_sub_cancel]
  rw [h3, modulus]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (hA.norm_sub_le _ k1 (by linarith) _ k3 (by linarith) _).trans ?_
    gcongr
    · rw [ofDensity, ofDensity, add_sub_add_left_eq_sub]
      exact h1 z
    · exact norm_ofDensityDeriv_le hH hε hσ h0 hz
  · exact (hA.norm_le _ k3 (by linarith) _).trans (by gcongr)

/-- A curve for a structure that is standard near infinity, through its density: a fixed
point. -/
theorem exists_fixed_density (hA : IsDeviation H A ε) (hH : IsHalf H)
    (hε : holderConstant * (4 * ε) ≤ 1 / 8) :
    ∃ σ : ℂ → Along, (∀ ζ ζ', ‖σ ζ - σ ζ'‖ ≤ 4 * ε * √‖ζ - ζ'‖) ∧
      (∀ ζ, 5 / 8 ≤ ‖ζ‖ → σ ζ = 0) ∧
      ∀ z ∈ H, σ z = A (ofDensity H σ z) (ofDensityDeriv H σ z) := by
  have hε0 := hA.nonneg hH
  obtain ⟨f, hf1, hf2, hf3, hf4⟩ := exists_fold hH
  have hX : CompactSpace (closedBall (0 : ℂ) 2) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 2)
  let Φ : (ℂ → Along) → ℂ → Along := fun σ z => A (ofDensity H σ z) (ofDensityDeriv H σ z)
  have hΦ {σ : closedBall (0 : ℂ) 2 →ᵇ Along} (hσ : σ ∈ holderBall Along (4 * ε)) {z : ℂ}
      (hz : z ∈ H) : ‖Φ (extend σ) z‖ ≤ 4 * ε ∧ (5 / 8 ≤ ‖z‖ → Φ (extend σ) z = 0) ∧
        ∀ y ∈ H, ‖Φ (extend σ) y - Φ (extend σ) z‖ ≤ 4 * ε * √‖y - z‖ :=
    norm_density_le hA hH hε (norm_extend_sub_le hσ) (fun ζ hζ => extend_eq_zero hσ hζ) hz
  have hc {σ : closedBall (0 : ℂ) 2 →ᵇ Along} (hσ : σ ∈ holderBall Along (4 * ε)) :
      Continuous fun x : closedBall (0 : ℂ) 2 => Φ (extend σ) (f x) := by
    refine continuous_iff_continuousAt.2 fun z => tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine squeeze_zero (g := fun x : closedBall (0 : ℂ) 2 => 4 * ε * √‖(x : ℂ) - z‖)
      (fun _ => norm_nonneg _) (fun x => ?_) (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    refine ((hΦ hσ (hf1 z)).2.2 _ (hf1 x)).trans ?_
    gcongr
    exact hf3 _ _
  classical
  let Θ : (closedBall (0 : ℂ) 2 →ᵇ Along) → closedBall (0 : ℂ) 2 →ᵇ Along := fun σ =>
    if h : Continuous fun x : closedBall (0 : ℂ) 2 => Φ (extend σ) (f x) then mkOfCompact ⟨_, h⟩
    else 0
  have hΘ {σ : closedBall (0 : ℂ) 2 →ᵇ Along} (hσ : σ ∈ holderBall Along (4 * ε))
      (x : closedBall (0 : ℂ) 2) : Θ σ x = Φ (extend σ) (f x) := by
    simp only [Θ]
    rw [dif_pos (hc hσ)]
    rfl
  have hm : MapsTo Θ (holderBall Along (4 * ε)) (holderBall Along (4 * ε)) := by
    intro σ hσ
    refine ⟨fun x => ?_, fun x y => ?_, fun x hx => ?_⟩
    · rw [hΘ hσ]
      exact (hΦ hσ (hf1 x)).1
    · rw [hΘ hσ, hΘ hσ]
      refine ((hΦ hσ (hf1 y)).2.2 _ (hf1 x)).trans ?_
      gcongr
      exact hf3 _ _
    · rw [hΘ hσ]
      exact (hΦ hσ (hf1 x)).2.1 (by rw [hf4]; linarith)
  have hcont : ContinuousOn Θ (holderBall Along (4 * ε)) := by
    rw [Metric.continuousOn_iff]
    intro σ hσ η hη
    have h1 : Tendsto (modulus ε) (𝓝[>] 0) (𝓝 0) := by
      unfold modulus
      exact (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨δ, hδη, hδ⟩ := ((h1.eventually (eventually_lt_nhds hη)).and self_mem_nhdsWithin).exists
    refine ⟨δ, hδ, fun τ hτ hd => lt_of_le_of_lt ?_ hδη⟩
    have h2 : 0 ≤ modulus ε δ := by
      have := size_nonneg
      unfold modulus
      positivity
    refine (BoundedContinuousFunction.dist_le h2).2 fun x => ?_
    rw [hΘ hσ, hΘ hτ, dist_eq_norm]
    refine norm_density_sub_le hA hH hε (norm_extend_sub_le hτ) (fun ζ hζ => extend_eq_zero hτ hζ)
      (norm_extend_sub_le hσ) (fun ζ hζ => extend_eq_zero hσ hζ) hδ (fun ζ => ?_) (hf1 x)
    by_cases hζ : ζ ∈ closedBall 0 2
    · rw [extend_of_mem τ hζ, extend_of_mem σ hζ, ← dist_eq_norm]
      exact (dist_coe_le_dist _).trans hd.le
    · rw [extend_of_notMem τ hζ, extend_of_notMem σ hζ, sub_zero, norm_zero]
      exact (mem_Ioi.1 hδ).le
  obtain ⟨σ, hσ, hσf⟩ := exists_eq_of_mapsTo_holderBall (by positivity) hcont hm
  have hσΘ (x : closedBall (0 : ℂ) 2) : σ x = Φ (extend σ) (f x) := by
    rw [← hΘ hσ, hσf]
  have hσ' (ζ : ℂ) : extend σ ζ = Φ (extend σ) (f ζ) := by
    by_cases hζ : ζ ∈ closedBall 0 2
    · rw [extend_of_mem σ hζ, hσΘ]
    · rw [extend_of_notMem σ hζ, (hΦ hσ (hf1 ζ)).2.1]
      rw [mem_closedBall_zero_iff, not_le] at hζ
      rw [hf4]
      linarith
  refine ⟨extend σ, norm_extend_sub_le hσ, fun ζ hζ => ?_, fun z hz => ?_⟩
  · rw [hσ' ζ]
    exact (hΦ hσ (hf1 ζ)).2.1 (by rwa [hf4])
  · exact (hσ' z).trans (by rw [hf2 z hz])

/-- The norm of a linear map with given values. -/
theorem norm_smulRight_add_le (a b : Along) :
    ‖reCLM.smulRight a + imCLM.smulRight b‖ ≤ ‖a‖ + ‖b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  show ‖w.re • a + w.im • b‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul, mul_comm ‖a‖,
    mul_comm ‖b‖]
  exact add_le_add (mul_le_mul_of_nonneg_right (abs_re_le_norm w) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (abs_im_le_norm w) (norm_nonneg _))

/-- Near the first axis of `H × ℂ²` the complex structure `J` is near the standard one, in the sense
of Hölder continuous functions, and it is standard where the first coordinate is not small. -/
structure IsLocalised (J : Along → Along →L[ℝ] Along) (H : Set ℂ) (U : Set Along) (δ : ℝ) :
    Prop where
  isOpen : IsOpen U
  contDiffOn : ContDiffOn ℝ ∞ J U
  sq : ∀ x ∈ U, ∀ y, J x (J x y) = -y
  mem : ∀ x, x.1 ∈ H → ‖x.2‖ ≤ 1 → x ∈ U
  norm_sub_le : ∀ x, x.1 ∈ H → ‖x.2‖ ≤ 1 → ∀ y, ‖J x y - I • y‖ ≤ δ * ‖y‖
  norm_sub_le_sqrt : ∀ x, x.1 ∈ H → ‖x.2‖ ≤ 1 → ∀ x', x'.1 ∈ H → ‖x'.2‖ ≤ 1 → ∀ y,
    ‖J x y - J x' y‖ ≤ δ * √‖x - x'‖ * ‖y‖
  norm_sub_le_of_eq : ∀ x, x.1 ∈ H → ‖x.2‖ ≤ 1 → ∀ x', x'.1 = x.1 → ‖x'.2‖ ≤ 1 → ∀ y,
    ‖J x y - J x' y‖ ≤ δ * ‖x.2 - x'.2‖ * ‖y‖
  eq_smul : ∀ x, 1 / 2 ≤ ‖x.1‖ → ∀ y, J x y = I • y

/-- The map `V` of `H` is a curve for `J` near the first axis, with real boundary values; near
infinity its distance from the axis is a holomorphic function `z⁻¹ * χ z⁻¹`. -/
structure IsGlobalCurve (J : Along → Along →L[ℝ] Along) (H : Set ℂ) (δ : ℝ) (V : ℂ → Along)
    (χ : ℂ → Fin 2 → ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ V
  fst_mem : ∀ z ∈ H, (V z).1 ∈ H
  norm_sub_le : ∀ z ∈ H, ‖V z - (z, 0)‖ ≤ δ
  norm_fderiv_sub_le : ∀ z ∈ H, ‖fderiv ℝ V z - .inl ℝ ℂ (Fin 2 → ℂ)‖ ≤ δ
  fderiv_I_mul : ∀ z ∈ H, ∀ a, fderiv ℝ V z (I * a) = J (V z) (fderiv ℝ V z a)
  star_eq : ∀ z ∈ frontier H, star (V z) = V z
  differentiableOn : DifferentiableOn ℂ χ (ball 0 (8 / 5))
  snd_eq : ∀ z ∈ H, z ≠ 0 → (V z).2 = z⁻¹ • χ z⁻¹
  star_tail : (frontier H).Nonempty → ∀ x : ℝ, star (χ x) = χ x

/-- **A curve for a structure that is standard near infinity.** -/
theorem exists_globalCurve : ∃ C : ℝ, 0 < C ∧ ∀ {H : Set ℂ}, IsHalf H →
    ∀ {J : Along → Along →L[ℝ] Along} {U : Set Along} {ε : ℝ}, ε ≤ C⁻¹ → IsLocalised J H U ε →
    ∃ V χ, IsGlobalCurve J H (C * ε) V χ := by
  have hC := one_le_holderConstant
  refine ⟨32 * holderConstant, by linarith, ?_⟩
  intro H hH J U ε hε hJ
  let i : Along →L[ℝ] Along := I • ContinuousLinearMap.id ℝ Along
  let A : Along → Along →L[ℝ] Along := fun x => ContinuousLinearMap.id ℝ Along + i.comp (J x)
  have hA (x y : Along) : A x y = y + I • J x y := rfl
  have hI (y : Along) : I • I • y = -y := by rw [smul_smul, I_mul_I, neg_one_smul]
  have hAd : IsDeviation H A ε := by
    refine ⟨fun x h1 h2 y => ?_, fun x h1 h2 x' h3 h4 y => ?_, fun x h1 => ?_⟩
    · have h3 : A x y = I • (J x y - I • y) := by rw [hA, smul_sub, hI, sub_neg_eq_add, add_comm]
      rw [h3, norm_smul, norm_I, one_mul]
      exact hJ.norm_sub_le x h1 h2 y
    · rw [hA, hA, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, norm_I, one_mul]
      exact hJ.norm_sub_le_sqrt x h1 h2 x' h3 h4 y
    · exact ContinuousLinearMap.ext fun y => by
        rw [hA, hJ.eq_smul x h1, hI, add_neg_cancel, _root_.zero_apply]
  have hε0 := hAd.nonneg hH
  have hε' : holderConstant * (4 * ε) ≤ 1 / 8 := by
    rw [← one_div, le_div_iff₀ (by linarith)] at hε
    linarith
  obtain ⟨σ, hσ, h0, hσA⟩ := exists_fixed_density hAd hH hε'
  have h01 (ζ : ℂ) (hζ : 1 ≤ ‖ζ‖) : σ ζ = 0 := h0 ζ (by linarith)
  set h := transform (reflect H σ) with hh
  set p : ℂ → Along := fun z => fderivWithin ℝ h H z 1 with hp
  have hσn := norm_le_of_holder hσ h01
  have hVd {z : ℂ} (hz : z ∈ H) : HasFDerivWithinAt (ofDensity H σ)
      (ContinuousLinearMap.inl ℝ ℂ (Fin 2 → ℂ) +
        (reCLM.smulRight (p z) + imCLM.smulRight (I • p z - I • σ z))) H z :=
    (ContinuousLinearMap.inl ℝ ℂ (Fin 2 → ℂ)).hasFDerivWithinAt.add
      (holderConstant_spec hH hσ h01 hz).2.2.1
  have hVf {z : ℂ} (hz : z ∈ H) := (hVd hz).fderivWithin (hH.uniqueDiffOn z hz)
  have hVx {z : ℂ} (hz : z ∈ H) : fderivWithin ℝ (ofDensity H σ) H z 1 = ofDensityDeriv H σ z := by
    rw [hVf hz]
    simp [ofDensityDeriv, hp, hh]
  have hVy {z : ℂ} (hz : z ∈ H) : fderivWithin ℝ (ofDensity H σ) H z I =
      J (ofDensity H σ z) (fderivWithin ℝ (ofDensity H σ) H z 1) := by
    have h1 : fderivWithin ℝ (ofDensity H σ) H z I =
        I • ofDensityDeriv H σ z - I • σ z := by
      have h2 : ContinuousLinearMap.inl ℝ ℂ (Fin 2 → ℂ) I = I • ((1, 0) : Along) := by
        refine Prod.ext ?_ (by simp)
        simp
      rw [hVf hz, _root_.add_apply, h2, ofDensityDeriv, smul_add]
      simp [hp, hh, add_sub_assoc]
    rw [hVx hz, h1, hσA z hz, hA, smul_add, hI]
    abel
  have hVD {y z : ℂ} (hy : y ∈ H) (hz : z ∈ H) :
      ‖fderivWithin ℝ (ofDensity H σ) H y - fderivWithin ℝ (ofDensity H σ) H z‖ ≤
        (2 * (holderConstant * (4 * ε)) + 4 * ε) * √‖y - z‖ := by
    have h1 : fderivWithin ℝ (ofDensity H σ) H y - fderivWithin ℝ (ofDensity H σ) H z =
        reCLM.smulRight (p y - p z) + imCLM.smulRight (I • (p y - p z) - I • (σ y - σ z)) := by
      rw [hVf hy, hVf hz, add_sub_add_left_eq_sub]
      refine ContinuousLinearMap.ext fun w => ?_
      show w.re • p y + w.im • (I • p y - I • σ y) - (w.re • p z + w.im • (I • p z - I • σ z)) =
        w.re • (p y - p z) + w.im • (I • (p y - p z) - I • (σ y - σ z))
      module
    have h2 : ‖p y - p z‖ ≤ holderConstant * (4 * ε) * √‖y - z‖ :=
      ((holderConstant_spec hH hσ h01 hz).2.2.2 y hy).2.2
    rw [h1]
    refine (norm_smulRight_add_le _ _).trans ((add_le_add_right (norm_sub_le _ _) _).trans ?_)
    rw [norm_smul, norm_smul, norm_I, one_mul, one_mul]
    linarith [hσ y z]
  have hV1 : ContDiffOn ℝ 1 (ofDensity H σ) H := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderivWithin hH.uniqueDiffOn]
    refine ⟨fun z hz => (hVd hz).differentiableWithinAt, by simp, contDiffOn_zero.2 fun z hz => ?_⟩
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall
      fun _ => norm_nonneg _) (eventually_mem_nhdsWithin.mono fun y hy => hVD hy hz)
      ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds))
  have hVn {z : ℂ} (hz : z ∈ H) : ‖ofDensity H σ z - (z, 0)‖ ≤ holderConstant * (4 * ε) := by
    rw [ofDensity, add_sub_cancel_left]
    exact (holderConstant_spec hH hσ h01 hz).1
  have hVU : MapsTo (ofDensity H σ) H U := fun z hz => by
    obtain ⟨h1, h2, -⟩ := ofDensity_mem hH hε' hσ h01 hz
    exact hJ.mem _ h1 (by linarith)
  have hVb (z : ℂ) (hz : z ∈ frontier H) : star (ofDensity H σ z) = ofDensity H σ z := by
    have h1 : conj z = z := by
      rcases hH with rfl | rfl
      · simp at hz
      · rw [frontier_setOfPred_le_im] at hz
        exact conj_eq_iff_im.2 hz
    rw [ofDensity, star_add, star_transform_reflect hH σ hz]
    exact congrArg (· + _) (Prod.ext h1 (star_zero _))
  have hVs := contDiffOn_of_equation hH hJ.isOpen hJ.contDiffOn hJ.sq (fun z hz y => by
    obtain ⟨h1, h2, -⟩ := ofDensity_mem hH hε' hσ h01 hz
    refine (hJ.norm_sub_le _ h1 (by linarith) y).trans ?_
    gcongr
    have h3 : ε ≤ holderConstant * ε := le_mul_of_one_le_left hε0 hC
    linarith) hV1 hVU (fun z hz => hVy hz) hVb
  obtain ⟨V, hV, h1⟩ := hH.exists_contDiff_eqOn isOpen_univ isClosed_univ subset_rfl
    (by rwa [inter_univ])
  rw [inter_univ] at h1
  have hVf' {z : ℂ} (hz : z ∈ H) : fderiv ℝ V z = fderivWithin ℝ (ofDensity H σ) H z := by
    rw [← fderivWithin_eq_fderiv (hH.uniqueDiffOn z hz) (hV.differentiable (by simp) z)]
    exact fderivWithin_congr h1 (h1 hz)
  refine ⟨V, fun z => (tail (reflect H σ) z).2, hV, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_,
    fun z hz a => ?_, fun z hz => ?_, ?_, fun z hz h0 => ?_, fun h2 x => ?_⟩
  · rw [h1 hz]
    exact (ofDensity_mem hH hε' hσ h01 hz).1
  · rw [h1 hz]
    refine (hVn hz).trans ?_
    linarith [mul_nonneg (zero_le_one.trans hC) hε0]
  · rw [hVf' hz, hVf hz, add_sub_cancel_left]
    refine (norm_smulRight_add_le _ _).trans ((add_le_add_right (norm_sub_le _ _) _).trans ?_)
    rw [norm_smul, norm_smul, norm_I, one_mul, one_mul]
    have h1 := (holderConstant_spec hH hσ h01 hz).2.1
    have h2 : ε ≤ holderConstant * ε := le_mul_of_one_le_left hε0 hC
    linarith [hσn z]
  · have h2 := hVy hz
    have h3 := hJ.sq _ (hVU hz) (fderivWithin ℝ (ofDensity H σ) H z 1)
    rw [← h2] at h3
    rw [h1 hz, hVf' hz, fderivWithin_apply_eq, fderivWithin_apply_eq z a, map_add, map_smul,
      map_smul, h3, ← h2]
    simp
    abel
  · have h2 := hH.isClosed.frontier_subset hz
    rw [h1 h2, hVb z hz]
  · refine DifferentiableOn.snd (𝕜 := ℂ) (f₂ := tail (reflect H σ)) ?_
    rw [show (8 / 5 : ℝ) = (5 / 8)⁻¹ by norm_num]
    refine differentiableOn_tail (M := 4 * ε) (aestronglyMeasurable_reflect hH
      (continuous_of_holder hσ).aestronglyMeasurable) (fun ζ => ?_) (by norm_num) fun ζ hζ => ?_
    · by_cases h1 : ζ ∈ H
      · rw [reflect_of_mem h1]
        exact hσn ζ
      · rw [reflect_of_notMem h1, norm_star]
        exact hσn _
    · by_cases h1 : ζ ∈ H
      · rw [reflect_of_mem h1, h0 ζ hζ]
      · rw [reflect_of_notMem h1, h0 _ (by rwa [norm_conj]), star_zero]
  · rw [h1 hz, ofDensity, transform_eq_tail _ h0]
    simp
  · rcases hH with rfl | rfl
    · simp at h2
    · exact congrArg Prod.snd (star_tail_reflect σ x)

end BareCurves
