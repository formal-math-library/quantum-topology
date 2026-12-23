import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Fields
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Generic
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarDisc

/-!
# Linear maps near the centre of the square

A homeomorphism of the plane that is fixed off the square can shrink a box round the centre and turn
and stretch it at the same time.

## Main definitions

* `BordismPresentation.StringNets.IsPlaneGerm T`: small multiples of the linear map `T` are such
  homeomorphisms on a box round the centre.

## Main results

* `BordismPresentation.StringNets.IsPlaneGerm.mul_comp`,
  `BordismPresentation.StringNets.IsPlaneGerm.stretch_comp`: turned and stretched boxes.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology
open _root_.BordismPresentation.StringNet

/-- The box round the centre of the square in which the collars of a disc lie. -/
abbrev collarBox : Set ℂ :=
  centredBox squareCentre (7 / 32)

/-- On a box round the centre of the square, the small multiples of the linear map `T` are
piecewise-linear homeomorphisms of the plane that are fixed off the square. -/
def IsPlaneGerm (T : ℂ →ₗ[ℝ] ℂ) : Prop :=
  ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ F : ℂ ≃ₜ ℂ, IsPlaneAut F ∧
    ∀ w, squareCentre + w ∈ collarBox → F (squareCentre + w) = squareCentre + ρ • T w

theorem norm_le_of_mem_box {w : ℂ} (hw : squareCentre + w ∈ collarBox) : ‖w‖ ≤ 7 / 16 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
  simp only [Complex.add_re, Complex.add_im] at h1 h2 h3 h4
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h5 : |w.re| ≤ 7 / 32 := abs_le.2 ⟨by linarith, by linarith⟩
  have h6 : |w.im| ≤ 7 / 32 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

theorem mem_box_of_norm_le {w : ℂ} (hw : ‖w‖ ≤ 7 / 32) : squareCentre + w ∈ collarBox := by
  have h1 := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.add_im] <;>
    linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Linear maps near the identity** are such homeomorphisms on the box. -/
theorem exists_isPlaneAut_of_near {T : ℂ →ₗ[ℝ] ℂ} (hT : ∀ w, ‖T w - w‖ ≤ 1 / 8 * ‖w‖) :
    ∃ F : ℂ ≃ₜ ℂ, IsPlaneAut F ∧
      ∀ w, squareCentre + w ∈ collarBox → F (squareCentre + w) = squareCentre + T w := by
  set N : ℂ →ᵃ[ℝ] ℂ := (T - LinearMap.id).toAffineMap -
    AffineMap.const ℝ ℂ (T squareCentre - squareCentre) with hN
  have hNw : ∀ w, N (squareCentre + w) = T w - w := fun w => by
    simp only [hN, AffineMap.coe_sub, LinearMap.coe_toAffineMap, AffineMap.coe_const, Pi.sub_apply,
      Function.const_apply, map_add, LinearMap.sub_apply, LinearMap.id_apply]
    ring
  have hlip : ∀ x y, ‖N x - N y‖ ≤ 1 / 8 * ‖x - y‖ := fun x y => by
    obtain ⟨v, rfl⟩ : ∃ v, x = squareCentre + v := ⟨x - squareCentre, by ring⟩
    obtain ⟨w, rfl⟩ : ∃ w, y = squareCentre + w := ⟨y - squareCentre, by ring⟩
    rw [hNw, hNw, add_sub_add_left_eq_sub]
    convert hT (v - w) using 2
    rw [map_sub]
    ring
  have hm : IsTameFun (1 / 4) fun x => 1 / 4 * rimDist x :=
    isTameFun_rimDist.const_mul (by norm_num)
  have hre : IsTameFun (1 / 4) fun x => (N x).re :=
    .of_affine (a := Complex.reLm.toAffineMap.comp N) (fun _ => rfl)
      (LipschitzWith.of_dist_le_mul fun x y => by
        refine ((Complex.abs_re_le_norm (N x - N y)).trans (hlip x y)).trans ?_
        rw [dist_eq_norm]
        have := norm_nonneg (x - y)
        norm_num
        linarith)
  have him : IsTameFun (1 / 4) fun x => (N x).im :=
    .of_affine (a := Complex.imLm.toAffineMap.comp N) (fun _ => rfl)
      (LipschitzWith.of_dist_le_mul fun x y => by
        refine ((Complex.abs_im_le_norm (N x - N y)).trans (hlip x y)).trans ?_
        rw [dist_eq_norm]
        have := norm_nonneg (x - y)
        norm_num
        linarith)
  have h0 : ∀ (p : ℂ → ℝ) (x), x ∉ openUnitSquare → clampTo (1 / 4 * rimDist x) (p x) = 0 :=
    fun p x hx => by rw [rimDist_eq_zero_of_notMem hx, mul_zero, clampTo_zero_left]
  obtain ⟨F, hF, hFx, -⟩ := exists_isPlaneAut_disp (hre.clamp hm) (him.clamp hm) (h0 _) (h0 _)
  refine ⟨F, hF, fun w hw => ?_⟩
  have hrim : 9 / 32 ≤ rimDist (squareCentre + w) := by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
    exact le_rimDist_of_mem ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hnorm : ‖N (squareCentre + w)‖ ≤ 1 / 4 * rimDist (squareCentre + w) := by
    rw [hNw]
    linarith [hT w, norm_le_of_mem_box hw]
  rw [hFx, disp, clampTo_of_abs_le ((Complex.abs_re_le_norm _).trans hnorm),
    clampTo_of_abs_le ((Complex.abs_im_le_norm _).trans hnorm), hNw]
  apply Complex.ext <;> simp

/-- A germ may be followed by a linear map near the identity. -/
theorem IsPlaneGerm.near_comp {T T' : ℂ →ₗ[ℝ] ℂ} (h : IsPlaneGerm T')
    (hT : ∀ w, ‖T w - w‖ ≤ 1 / 8 * ‖w‖) : IsPlaneGerm (T ∘ₗ T') := by
  obtain ⟨G, hG, hGw⟩ := exists_isPlaneAut_of_near hT
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ w, ‖T' w‖ ≤ K * ‖w‖ :=
    ⟨_, (LinearMap.toContinuousLinearMap T').le_opNorm⟩
  have hc : Tendsto (fun ρ : ℝ => ρ * (|K| + 1)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) 0 _ (zero_mul _)
  have hρ : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ * (|K| + 1) < 1 / 2 :=
    nhdsWithin_le_nhds (hc.eventually_lt_const (by norm_num))
  filter_upwards [h, hρ, self_mem_nhdsWithin] with ρ ⟨F, hF, hFw⟩ hρ (hρ0 : 0 < ρ)
  refine ⟨F.trans G, hF.trans hG, fun w hw => ?_⟩
  rw [Homeomorph.trans_apply, hFw w hw, hGw _ (mem_box_of_norm_le ?_), map_smul]
  · rfl
  rw [norm_smul, Real.norm_of_nonneg hρ0.le]
  have h1 := norm_le_of_mem_box hw
  have h2 : ‖T' w‖ ≤ (|K| + 1) * ‖w‖ := (hK w).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self K).trans (by linarith)) (norm_nonneg w))
  nlinarith [norm_nonneg w, abs_nonneg K, mul_le_mul_of_nonneg_left h2 hρ0.le]

/-- The plane stretched in the horizontal direction. -/
noncomputable def stretch (a : ℝ) : ℂ →ₗ[ℝ] ℂ :=
  Complex.reLm.smulRight (a : ℂ) + Complex.imLm.smulRight Complex.I

theorem stretch_apply (a : ℝ) (z : ℂ) : stretch a z = ⟨a * z.re, z.im⟩ := by
  apply Complex.ext <;> simp [stretch, mul_comm]

/-- The boxes round the centre shrink. -/
theorem isPlaneGerm_id : IsPlaneGerm LinearMap.id := by
  have step : ∀ {μ ρ : ℝ}, μ ∈ Icc (7 / 8 : ℝ) 1 → ρ ∈ Icc (0 : ℝ) 1 →
      (∃ F : ℂ ≃ₜ ℂ, IsPlaneAut F ∧
        ∀ w, squareCentre + w ∈ collarBox → F (squareCentre + w) = squareCentre + ρ • w) →
      ∃ F : ℂ ≃ₜ ℂ, IsPlaneAut F ∧
        ∀ w, squareCentre + w ∈ collarBox → F (squareCentre + w) = squareCentre + (μ * ρ) • w := by
    rintro μ ρ hμ hρ ⟨F, hF, hFw⟩
    obtain ⟨G, hG, hGw⟩ := exists_isPlaneAut_of_near (T := μ • LinearMap.id) fun w => by
      rw [LinearMap.smul_apply, LinearMap.id_apply, show μ • w - w = (μ - 1) • w by module,
        norm_smul, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith [hμ.2])]
      exact mul_le_mul_of_nonneg_right (by linarith [hμ.1]) (norm_nonneg w)
    refine ⟨F.trans G, hF.trans hG, fun w hw => ?_⟩
    rw [Homeomorph.trans_apply, hFw w hw, hGw, LinearMap.smul_apply, LinearMap.id_apply, mul_smul]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
    simp only [Complex.add_re, Complex.add_im] at h1 h2 h3 h4
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;>
      nlinarith [hρ.1, hρ.2]
  have hpow : ∀ n : ℕ, ∃ F : ℂ ≃ₜ ℂ, IsPlaneAut F ∧ ∀ w, squareCentre + w ∈ collarBox →
      F (squareCentre + w) = squareCentre + ((7 / 8 : ℝ) ^ n) • w := fun n => by
    induction n with
    | zero => exact ⟨Homeomorph.refl ℂ, .refl, fun w _ => by simp⟩
    | succ n ih =>
      rw [pow_succ']
      exact step ⟨le_rfl, by norm_num⟩ ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩ ih
  filter_upwards [Ioc_mem_nhdsGT one_pos] with ρ hρ
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near_of_lt_one hρ.1 hρ.2 (show (0 : ℝ) < 7 / 8 by norm_num)
    (by norm_num)
  have h0 : (0 : ℝ) < (7 / 8) ^ n := by positivity
  obtain ⟨F, hF, hFw⟩ := step (μ := ρ / (7 / 8) ^ n)
    ⟨(le_div_iff₀ h0).2 (by rw [← pow_succ']; exact h1.le), (div_le_one h0).2 h2⟩
    ⟨h0.le, pow_le_one₀ (by norm_num) (by norm_num)⟩ (hpow n)
  exact ⟨F, hF, fun w hw => by rw [hFw w hw, div_mul_cancel₀ _ h0.ne', LinearMap.id_apply]⟩

/-- **Turned boxes.** -/
theorem IsPlaneGerm.mul_comp {T : ℂ →ₗ[ℝ] ℂ} (h : IsPlaneGerm T) {d : ℂ} (hd : d ≠ 0) :
    IsPlaneGerm (LinearMap.mulLeft ℝ d ∘ₗ T) := by
  have ht : Tendsto (fun n : ℕ => Complex.exp (Complex.log d / n)) atTop (𝓝 1) :=
    Complex.exp_zero ▸ (Complex.continuous_exp.tendsto 0).comp
      (tendsto_const_div_atTop_nhds_zero_nat (Complex.log d))
  obtain ⟨n, hn, hn0⟩ := ((ht.eventually (Metric.closedBall_mem_nhds 1
    (show (0 : ℝ) < 1 / 8 by norm_num))).and (eventually_ne_atTop 0)).exists
  set e := Complex.exp (Complex.log d / n) with he
  have hpow : ∀ m : ℕ, IsPlaneGerm (LinearMap.mulLeft ℝ (e ^ m) ∘ₗ T) := fun m => by
    induction m with
    | zero =>
      convert h using 1
      ext
      simp
    | succ m ih =>
      convert ih.near_comp (T := LinearMap.mulLeft ℝ e) fun w => ?_ using 1
      · ext
        simp [pow_succ']
      · rw [LinearMap.mulLeft_apply, show e * w - w = (e - 1) * w by ring, norm_mul]
        exact mul_le_mul_of_nonneg_right (dist_eq_norm e 1 ▸ hn) (norm_nonneg w)
  convert hpow n
  rw [he, ← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn0), Complex.exp_log hd]

/-- **Narrow boxes.** -/
theorem IsPlaneGerm.stretch_comp {T : ℂ →ₗ[ℝ] ℂ} (h : IsPlaneGerm T) {a : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) 1) : IsPlaneGerm (stretch a ∘ₗ T) := by
  have step : ∀ {μ b : ℝ}, μ ∈ Icc (7 / 8 : ℝ) 1 → IsPlaneGerm (stretch b ∘ₗ T) →
      IsPlaneGerm (stretch (μ * b) ∘ₗ T) := fun {μ b} hμ hb => by
    convert hb.near_comp (T := stretch μ) fun w => ?_ using 1
    · ext
      simp [stretch_apply, mul_assoc]
    · have e : stretch μ w - w = ((μ - 1) * w.re : ℝ) := by
        apply Complex.ext <;> simp [stretch_apply]
        ring
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_sub_comm,
        abs_of_nonneg (by linarith [hμ.2])]
      exact mul_le_mul (by linarith [hμ.1]) (Complex.abs_re_le_norm w) (abs_nonneg _) (by norm_num)
  have hpow : ∀ n : ℕ, IsPlaneGerm (stretch ((7 / 8 : ℝ) ^ n) ∘ₗ T) := fun n => by
    induction n with
    | zero =>
      convert h using 1
      ext
      simp [stretch_apply]
    | succ n ih => exact pow_succ' (7 / 8 : ℝ) n ▸ step ⟨le_rfl, by norm_num⟩ ih
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near_of_lt_one ha.1 ha.2 (show (0 : ℝ) < 7 / 8 by norm_num)
    (by norm_num)
  have h0 : (0 : ℝ) < (7 / 8) ^ n := by positivity
  have := step (μ := a / (7 / 8) ^ n)
    ⟨(le_div_iff₀ h0).2 (by rw [← pow_succ']; exact h1.le), (div_le_one h0).2 h2⟩ (hpow n)
  rwa [div_mul_cancel₀ _ h0.ne'] at this

end BordismPresentation.StringNets
