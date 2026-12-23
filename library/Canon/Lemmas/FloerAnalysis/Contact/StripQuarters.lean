/-
The quarters at the middle of a strip between an arc and its push.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.FloerAnalysis.Contact.LocalDegree

/-!
# The quarters at the middle of a strip

In the coordinates `(s, u)` of a strip, written `z = s + i u`, the arc is the line `u = 0` and its
push the line `u = 2 s - 1`.  When the coordinates keep the orientation of the surface, in a
positive crossing chart with the push as real and the arc as imaginary axis the two wide sectors,
which reach the sides `u = ± 1`, are the quarters `0` and `2`.

## Main results

* `FloerAnalysis.Contact.hasWinding_of_signs`: a function with the signs of a linear map winds as
  its determinant says.
* `FloerAnalysis.Contact.quarters_eq_zero`: a function on the regions which vanishes on the wide
  sectors vanishes in the quarters `0` and `2`.
-/

open Set Filter Metric Complex HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.CurveFamily
open scoped Topology

noncomputable section

namespace FloerAnalysis.Contact

/-- A function on the circle has the winding of a linear map if, wherever the real part of the
latter is not zero, the real parts have the same sign, and elsewhere the imaginary parts have. -/
theorem hasWinding_of_signs {L : ℂ →L[ℝ] ℂ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hdet : 0 < ε * L.det)
    {f : ℂ → ℂ} (hf : ContinuousOn f (sphere 0 1))
    (hre : ∀ z : ℂ, ‖z‖ = 1 → (L z).re ≠ 0 → 0 < (L z).re * (f z).re)
    (him : ∀ z : ℂ, ‖z‖ = 1 → (L z).re = 0 → 0 < (L z).im * (f z).im) : HasWinding f ε := by
  have h0 : HasWinding (fun z => L z) ε := by
    simpa using hasWinding_clm_sub (L := L) (a := 0) (by simp) hε hdet
  have key := MultiplicityUnique.hasWinding_of_homotopy
    (F := fun s z => (1 - s : ℝ) * L z + (s : ℝ) * f z) (n := ε) ?_ ?_ ?_
  · simpa using key
  · refine ContinuousOn.add ?_ ((continuous_ofReal.comp continuous_fst).continuousOn.mul
      (hf.comp continuous_snd.continuousOn fun p hp => hp.2))
    exact ((continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul
      (L.continuous.comp continuous_snd)).continuousOn
  · intro s hs z hz h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, zero_re, zero_im] at hr hi
    rcases hs.2.eq_or_lt with h1 | h1
    · subst h1
      simp only [sub_self, zero_mul, zero_add, one_mul] at hr hi
      by_cases hL : (L z).re = 0
      · have := him z hz hL
        rw [hi, mul_zero] at this
        exact lt_irrefl _ this
      · have := hre z hz hL
        rw [hr, mul_zero] at this
        exact lt_irrefl _ this
    · by_cases hL : (L z).re = 0
      · have h2 := him z hz hL
        have h3 := mul_pos (sub_pos.2 h1) (mul_self_pos.2 (left_ne_zero_of_mul h2.ne'))
        have h4 := mul_nonneg hs.1 h2.le
        have h5 : (L z).im * ((1 - s) * (L z).im + s * (f z).im) = 0 := by rw [hi, mul_zero]
        linarith
      · have h2 := hre z hz hL
        have h3 := mul_pos (sub_pos.2 h1) (mul_self_pos.2 hL)
        have h4 := mul_nonneg hs.1 h2.le
        have h5 : (L z).re * ((1 - s) * (L z).re + s * (f z).re) = 0 := by rw [hr, mul_zero]
        linarith
  · simpa using h0

/-- The coordinates at the middle of a strip in which the arc and its push are the axes. -/
def sectorCoord (ζ : ℂ) : ℂ := ⟨1 / 2 + (ζ.re - ζ.im) / 2, ζ.re⟩

/-- The linear map with the signs `e₁`, `e₂` along the axes of `sectorCoord`. -/
def signMap (e₁ e₂ : ℤ) : ℂ →L[ℝ] ℂ :=
  ((e₁ : ℝ) • imCLM).smulRight (1 : ℂ) + ((e₂ : ℝ) • (imCLM - (2 : ℝ) • reCLM)).smulRight I

/-- The values of the linear map with given signs. -/
theorem signMap_apply (e₁ e₂ : ℤ) (z : ℂ) :
    (signMap e₁ e₂ z).re = e₁ * z.im ∧ (signMap e₁ e₂ z).im = e₂ * (z.im - 2 * z.re) := by
  simp [signMap]

/-- The determinant of the linear map with given signs. -/
theorem det_signMap (e₁ e₂ : ℤ) : (signMap e₁ e₂).det = 2 * e₁ * e₂ := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr, signMap]
  ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℂ → S}
  {U : Set ℂ} {A B : Set S} {f : S → ℤ} {Ψ : OpenPartialHomeomorph S ℂ}

/-- **The wide sectors are the quarters `0` and `2`.**  Let the strip coordinates at the middle of
the strip have local degree one, with the arc the points of `B` and its push those of `A`.  A
function on the regions that vanishes on the wide sectors vanishes in the quarters `0` and `2` of
a positive crossing chart. -/
theorem quarters_eq_zero (hU : IsOpen U) (hc : ContinuousOn G U) (hi : InjOn G U)
    (hhalf : (1 / 2 : ℂ) ∈ U) {n : ℕ∞} (hn : n ≠ 0) (hΨ : IsStraightening n (G (1 / 2)) Ψ)
    (hax : ∀ x ∈ Ψ.source, (x ∈ A ↔ (Ψ x).im = 0) ∧ (x ∈ B ↔ (Ψ x).re = 0))
    (hf : ∀ x ∉ A ∪ B, ∀ y ∈ connectedComponentIn (A ∪ B)ᶜ x, f y = f x)
    (hA : ∀ z ∈ U, G z ∈ A ↔ z.im = 2 * z.re - 1) (hB : ∀ z ∈ U, G z ∈ B ↔ z.im = 0)
    (hdeg : HasLocalDegree G (1 / 2) 1)
    (hzero : ∀ z ∈ U, (0 < z.im ∧ 2 * z.re - 1 < z.im) ∨ (z.im < 0 ∧ z.im < 2 * z.re - 1) →
      f (G z) = 0) :
    f (quadrantPoint (CornerChart.onUniv Ψ) 0) = 0 ∧
      f (quadrantPoint (CornerChart.onUniv Ψ) 2) = 0 := by
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.1 (hc.isOpen_inter_preimage hU Ψ.open_source)
    (1 / 2) ⟨hhalf, hΨ.mem_source⟩
  have hmid : sectorCoord 0 = 1 / 2 := by
    apply Complex.ext <;> simp [sectorCoord]
  have hcoord : Continuous sectorCoord := by
    have : sectorCoord = fun ζ : ℂ => ((1 / 2 + (ζ.re - ζ.im) / 2 : ℝ) : ℂ) + (ζ.re : ℂ) * I :=
      funext fun ζ => by apply Complex.ext <;> simp [sectorCoord]
    rw [this]
    fun_prop
  obtain ⟨r, hr, hrR⟩ := Metric.mem_nhds_iff.1
    (hcoord.continuousAt.preimage_mem_nhds (x := (0 : ℂ))
      (show ball (1 / 2 : ℂ) R ∈ 𝓝 (sectorCoord 0) by
        rw [hmid]; exact ball_mem_nhds _ hR))
  set T : ℂ → ℂ := fun ζ => Ψ (G (sectorCoord ζ)) with hT
  have hTU : ∀ ζ ∈ ball (0 : ℂ) r, sectorCoord ζ ∈ U ∧ G (sectorCoord ζ) ∈ Ψ.source :=
    fun ζ hζ => hsub (hrR hζ)
  have hTc : ContinuousOn T (ball 0 r) := Ψ.continuousOn.comp
    (hc.comp hcoord.continuousOn fun ζ hζ => (hTU ζ hζ).1) fun ζ hζ => (hTU ζ hζ).2
  have hTi : InjOn T (ball 0 r) := fun ζ hζ ξ hξ h => by
    have h1 := hi (hTU ζ hζ).1 (hTU ξ hξ).1 (Ψ.injOn (hTU ζ hζ).2 (hTU ξ hξ).2 h)
    simp only [sectorCoord, Complex.mk.injEq] at h1
    obtain ⟨h1, h2⟩ := h1
    exact Complex.ext h2 (by linarith)
  have hT0 : T 0 = 0 := by simp only [hT, hmid, hΨ.map_self]
  have hnhds : T '' ball 0 r ∈ 𝓝 (0 : ℂ) :=
    (Complex.isOpen_image_of_continuousOn_of_injOn isOpen_ball hTc hTi).mem_nhds
      ⟨0, mem_ball_self hr, hT0⟩
  have haxB : ∀ ζ ∈ ball (0 : ℂ) r, reCLM (T ζ) = 0 ↔ reCLM ζ = 0 := fun ζ hζ => by
    rw [reCLM_apply, reCLM_apply, ← (hax _ (hTU ζ hζ).2).2, hB _ (hTU ζ hζ).1]
    rfl
  have haxA : ∀ ζ ∈ ball (0 : ℂ) r, imCLM (T ζ) = 0 ↔ imCLM ζ = 0 := fun ζ hζ => by
    rw [imCLM_apply, imCLM_apply, ← (hax _ (hTU ζ hζ).2).1, hA _ (hTU ζ hζ).1]
    simp only [sectorCoord]
    constructor <;> intro h <;> linarith
  obtain ⟨e₁, he₁, hs₁⟩ := CornerChart.exists_sign_of_axis hr hTc hnhds reCLM (v := 1) (by simp)
    haxB
  obtain ⟨e₂, he₂, hs₂⟩ := CornerChart.exists_sign_of_axis hr hTc hnhds imCLM (v := I) (by simp)
    haxA
  -- the degree in the chart is the product of the signs
  have he : e₁ = e₂ := by
    have hprod : e₁ * e₂ = 1 ∨ e₁ * e₂ = -1 := by
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;> simp
    have hd : HasFDerivAt (fun w => chartAt ℂ (G (1 / 2)) (Ψ.symm w))
        (fderiv ℝ (chartAt ℂ (G (1 / 2)) ∘ Ψ.symm) 0) 0 :=
      ((hΨ.contDiffOn.differentiableOn (by exact_mod_cast hn)).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasFDerivAt
    have hev : HasLocalDegree G (1 / 2) (e₁ * e₂) := by
      refine hasLocalDegree_of_eq_comp hd (hΨ.det_pos 0 (mem_ball_self one_pos))
        (h := fun z => Ψ (G z)) (by simp only [hΨ.map_self]) ?_ ?_
      · filter_upwards [ball_mem_nhds (1 / 2 : ℂ) hR] with z hz
        have h1 := hc.continuousAt (hU.mem_nhds (hsub hz).1)
        exact ⟨h1, (Ψ.continuousAt (hsub hz).2).comp h1, (Ψ.left_inv (hsub hz).2).symm⟩
      · filter_upwards [Ioo_mem_nhdsGT (show 0 < min R (r / 4) by positivity)] with ρ hρ
        have hmem : ∀ z : ℂ, ‖z‖ = 1 → (1 / 2 + ρ * z) ∈ ball (1 / 2 : ℂ) R := fun z hz => by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hz, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ.1]
          exact hρ.2.trans_le (min_le_left _ _)
        have hζ : ∀ z : ℂ, ‖z‖ = 1 → ∃ ζ ∈ ball (0 : ℂ) r, sectorCoord ζ = 1 / 2 + ρ * z ∧
            ζ.re = ρ * z.im ∧ ζ.im = ρ * (z.im - 2 * z.re) := fun z hz => by
          refine ⟨⟨ρ * z.im, ρ * (z.im - 2 * z.re)⟩, ?_, ?_, rfl, rfl⟩
          · rw [mem_ball_zero_iff]
            refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
            have h1 := (abs_im_le_norm z).trans hz.le
            have h2 := (abs_re_le_norm z).trans hz.le
            have h3 : |z.im - 2 * z.re| ≤ 3 := by
              refine (abs_sub _ _).trans ?_
              rw [abs_mul, abs_two]
              linarith
            simp only [abs_mul, abs_of_pos hρ.1]
            nlinarith [hρ.1, hρ.2, min_le_right R (r / 4)]
          · apply Complex.ext <;> simp [sectorCoord]; ring
        refine hasWinding_of_signs (L := signMap e₁ e₂) hprod ?_ ?_ ?_ ?_
        · rw [det_signMap]
          push_cast
          rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;> norm_num
        · exact Ψ.continuousOn.comp (hc.comp (f := fun z : ℂ => 1 / 2 + ρ * z) (by fun_prop)
            fun z hz => (hsub (hmem z (mem_sphere_zero_iff_norm.1 hz))).1)
              fun z hz => (hsub (hmem z (mem_sphere_zero_iff_norm.1 hz))).2
        · intro z hz hne
          obtain ⟨ζ, hζ, hζz, hζre, -⟩ := hζ z hz
          rw [(signMap_apply e₁ e₂ z).1] at hne ⊢
          have hz0 : z.im ≠ 0 := right_ne_zero_of_mul hne
          have h1 := hs₁ ζ hζ (by rw [reCLM_apply, hζre]; exact mul_ne_zero hρ.1.ne' hz0)
          simp only [reCLM_apply, hT, hζz, hζre] at h1
          exact pos_of_mul_pos_right (show 0 < ρ * (e₁ * z.im * (Ψ (G (1 / 2 + ρ * z))).re) by
            linarith) hρ.1.le
        · intro z hz hzero'
          obtain ⟨ζ, hζ, hζz, -, hζim⟩ := hζ z hz
          rw [(signMap_apply e₁ e₂ z).1, mul_eq_zero] at hzero'
          have hzim : z.im = 0 := hzero'.resolve_left (by
            rcases he₁ with rfl | rfl <;> norm_num)
          have hzre : z.re ≠ 0 := fun h => by
            rw [show z = 0 from Complex.ext h hzim, norm_zero] at hz
            exact zero_ne_one hz
          have hne : z.im - 2 * z.re ≠ 0 := by simp [hzim, hzre]
          have h1 := hs₂ ζ hζ (by rw [imCLM_apply, hζim]; exact mul_ne_zero hρ.1.ne' hne)
          simp only [imCLM_apply, hT, hζz, hζim] at h1
          rw [(signMap_apply e₁ e₂ z).2]
          exact pos_of_mul_pos_right (show 0 < ρ * (e₂ * (z.im - 2 * z.re) *
            (Ψ (G (1 / 2 + ρ * z))).im) by linarith) hρ.1.le
    have h := hev.unique hdeg
    rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;> first | rfl | norm_num at h
  -- the values in the quarters
  subst he
  have hchart := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
  have hsector : ∀ t : ℝ, (⟨t, t⟩ : ℂ) ∈ ball (0 : ℂ) r → t ≠ 0 →
      ∃ j : ZMod 4, (j = 0 ∧ 0 < (e₁ : ℝ) * t ∨ j = 2 ∧ (e₁ : ℝ) * t < 0) ∧
        f (quadrantPoint (CornerChart.onUniv Ψ) j) = 0 := by
    intro t ht ht0
    obtain ⟨hzU, hzs⟩ := hTU _ ht
    have h1 : 0 < (e₁ : ℝ) * (t * (T ⟨t, t⟩).re) := by simpa using hs₁ _ ht (by simpa using ht0)
    have h2 : 0 < (e₁ : ℝ) * (t * (T ⟨t, t⟩).im) := by simpa using hs₂ _ ht (by simpa using ht0)
    have hz := hzero _ hzU (by
      simp only [sectorCoord]
      rcases lt_or_gt_of_ne ht0 with h | h
      · exact Or.inr ⟨h, by linarith⟩
      · exact Or.inl ⟨h, by linarith⟩)
    have hn1 : ‖T ⟨t, t⟩‖ < 1 := mem_ball_zero_iff.1 (hΨ.target_eq ▸ Ψ.map_source hzs)
    have hmemj : ∀ j : ZMod 4, T ⟨t, t⟩ ∈ sector j →
        f (quadrantPoint (CornerChart.onUniv Ψ) j) = 0 := fun j hj => by
      rw [← CornerChart.apply_eq_quadrantPoint hf hchart hj, CornerChart.onUniv_symm_apply]
      simp only [hT]
      rw [Ψ.left_inv hzs, hz]
    rw [← mul_assoc] at h1 h2
    rcases lt_or_gt_of_ne (mul_ne_zero (show (e₁ : ℝ) ≠ 0 by
      rcases he₁ with rfl | rfl <;> norm_num) ht0) with h | h
    · refine ⟨2, Or.inr ⟨rfl, h⟩, hmemj 2 ((Manifold3.mem_sector_iff _ _).2 ⟨hn1, ?_, ?_⟩)⟩
      · have : (T ⟨t, t⟩).re < 0 := neg_of_mul_pos_right h1 h.le
        simpa [show (2 : ZMod 4).val = 2 from rfl] using this
      · have : (T ⟨t, t⟩).im < 0 := neg_of_mul_pos_right h2 h.le
        simpa [show (2 : ZMod 4).val = 2 from rfl] using this
    · refine ⟨0, Or.inl ⟨rfl, h⟩, hmemj 0 ((Manifold3.mem_sector_iff _ _).2 ⟨hn1, ?_, ?_⟩)⟩
      · simpa using pos_of_mul_pos_right h1 h.le
      · simpa using pos_of_mul_pos_right h2 h.le
  have hsmall : ∀ t : ℝ, |t| = r / 4 → (⟨t, t⟩ : ℂ) ∈ ball (0 : ℂ) r := fun t ht => by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    simp only [ht]
    linarith
  have hr4 : 0 < r / 4 := by linarith
  obtain ⟨j, hj, hj0⟩ := hsector (r / 4) (hsmall _ (abs_of_pos hr4)) hr4.ne'
  obtain ⟨k, hk, hk0⟩ := hsector (-(r / 4))
    (hsmall _ (by rw [abs_neg, abs_of_pos hr4])) (neg_ne_zero.2 hr4.ne')
  rw [mul_neg] at hk
  rcases hj with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;> rcases hk with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
  · linarith
  · exact ⟨hj0, hk0⟩
  · exact ⟨hk0, hj0⟩
  · linarith

end FloerAnalysis.Contact
