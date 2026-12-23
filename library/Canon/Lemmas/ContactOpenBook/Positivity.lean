/-
Existence of adapted sections.
-/
import Canon.Lemmas.ContactOpenBook.AdaptedSection
import Canon.Lemmas.ContactOpenBook.Transversality

/-!
# Positivity

Let `S` be a transverse section for a large `k` and put `r = dS(R) - i k S` for the Reeb field
`R`; it is `O(√k)`.  Where `S` is small the area `D` of `dS` on the planes has size `k`, so
`H = 1 + χ Re (conj (i r) S) / D`, with `χ` cutting off to small values of `S`, is close to one and
its derivatives along the planes remove `r` from the rate at which the Reeb field of `a / H` turns
the argument of `S`, up to `O(√k |S|)`.  That rate is then `k |S|² (1 + o(1))`.

## Main results

* `ContactOpenBook.Ambient.Bounds.norm_fderiv_rate_le`: the derivative of `r` along the planes.
* `ContactOpenBook.Ambient.Bounds.exists_abs_fderiv_pairing_le`: the derivative of `D`.
* `ContactOpenBook.Ambient.exists_isAdaptedSection`: an adapted section exists.
-/

open scoped ContDiff ComplexConjugate Topology
open Set Metric Filter

noncomputable section

namespace ContactOpenBook

/-- The cut-off is nonnegative. -/
theorem cutoff_nonneg (x : ℝ) : 0 ≤ cutoff x := Real.smoothTransition.nonneg _

/-- The cut-off is at most one. -/
theorem cutoff_le_one (x : ℝ) : cutoff x ≤ 1 := Real.smoothTransition.le_one _

/-- In a pair of vectors of area `D`, the coefficients `Re (conj (i r) p)`, `Re (conj (i r) q)`
reproduce `-D r`. -/
theorem re_conj_mul_combination (r p q : ℂ) :
    ((conj (Complex.I * r) * p).re : ℂ) * q - ((conj (Complex.I * r) * q).re : ℂ) * p =
      -((conj p * q).im : ℂ) * r := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

namespace Ambient

variable {N : ℕ} (A : Ambient N)

/-- The derivative of `S` along the Reeb field, less `i k S`. -/
def rate (k : ℝ) (S : Space N → ℂ) (y : Space N) : ℂ :=
  fderiv ℝ S y (A.reeb y) - Complex.I * k * S y

/-- One plus the correction cut off to the points where `8 ‖S‖² < 4 η²`. -/
def stretch (k η : ℝ) (S : Space N → ℂ) (y : Space N) : ℝ :=
  1 + cutoff (8 / η ^ 2 * ‖S y‖ ^ 2) *
    ((conj (Complex.I * A.rate k S y) * S y).re * (A.pairing y (fderiv ℝ S y))⁻¹)

/-- The quantity `r` is smooth near the manifold. -/
theorem contDiffOn_rate (k : ℝ) {S : Space N → ℂ} (hS : ContDiff ℝ ∞ S) :
    ContDiffOn ℝ ∞ (A.rate k S) A.nhd :=
  ((hS.fderiv_right (m := ∞) (by simp)).contDiffOn.clm_apply A.contDiffOn_reeb).sub
    (contDiff_const.mul hS).contDiffOn

/-- The area of the differential is smooth near the manifold. -/
theorem contDiffOn_pairing_fderiv {S : Space N → ℂ} (hS : ContDiff ℝ ∞ S) :
    ContDiffOn ℝ ∞ (fun y => A.pairing y (fderiv ℝ S y)) A.nhd :=
  ContDiffOn.comp (f := fun y => (y, fderiv ℝ S y)) (t := A.nhd ×ˢ univ) A.contDiffOn_pairing
    (contDiff_id.prodMk (hS.fderiv_right (m := ∞) (by simp))).contDiffOn
    fun _ hy => ⟨hy, mem_univ _⟩

/-- The corrected function is smooth where the area is positive or `S` is large. -/
theorem contDiffOn_stretch (k η : ℝ) (hη : 0 < η) {S : Space N → ℂ} (hS : ContDiff ℝ ∞ S) :
    ContDiffOn ℝ ∞ (A.stretch k η S) ((A.nhd ∩ {y | 0 < A.pairing y (fderiv ℝ S y)}) ∪
      (A.nhd ∩ {y | η ^ 2 / 2 < ‖S y‖ ^ 2})) := by
  have hD := A.contDiffOn_pairing_fderiv hS
  refine ContDiffOn.union_of_isOpen ?_ ?_
    (hD.continuousOn.isOpen_inter_preimage A.isOpen_nhd isOpen_Ioi)
    (A.isOpen_nhd.inter (isOpen_lt continuous_const (hS.continuous.norm.pow 2)))
  · refine contDiffOn_const.add (((contDiff_cutoff.comp
      (contDiff_const.mul (hS.norm_sq ℝ))).contDiffOn).mul
      ((Complex.reCLM.contDiff.comp_contDiffOn ((Complex.conjCLE.contDiff.comp_contDiffOn
        (contDiffOn_const.mul ((A.contDiffOn_rate k hS).mono inter_subset_left))).mul
          hS.contDiffOn)).mul ((hD.mono inter_subset_left).inv fun y hy => ne_of_gt hy.2)))
  · refine (contDiffOn_const (c := (1 : ℝ))).congr fun y hy => ?_
    rw [stretch, cutoff_eq_zero, zero_mul, add_zero]
    have h : η ^ 2 / 2 < ‖S y‖ ^ 2 := hy.2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith

/-- In the gauge of a point the differential at this point loses `i k S a`. -/
theorem hasFDerivAt_gauge (k : ℝ) (q : Space N) {S : Space N → ℂ} {z : Space N}
    (hS : DifferentiableAt ℝ S z) :
    HasFDerivAt (A.gauge k q S) (Complex.exp (-((k * A.phase q z : ℝ) : ℂ) * Complex.I) •
      (fderiv ℝ S z - (k • A.phaseDeriv q z).smulRight (Complex.I * S z))) z := by
  have h : HasFDerivAt (A.gauge k q S) _ z :=
    (((Complex.ofRealCLM.hasFDerivAt.comp z ((A.hasFDerivAt_phase q z).const_mul k)).neg.mul_const
      Complex.I).cexp).mul hS.hasFDerivAt
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp
  ring

/-- A vector with unit length does not change the area of a covector. -/
theorem pairing_smul_comp_proj {y : Space N} (hy : y ∈ A.carrier) (l : Space N →L[ℝ] ℂ) {u : ℂ}
    (hu : ‖u‖ = 1) : A.pairing y (u • l.comp (A.proj y)) = A.pairing y l := by
  have hF := A.isFrame hy
  have h1 : (u • l.comp (A.proj y)) (A.frame₁ y) = u * l (A.frame₁ y) := by
    simp [A.proj_eq hF.T_left hF.a_left]
  have h2 : (u • l.comp (A.proj y)) (A.frame₂ y) = u * l (A.frame₂ y) := by
    simp [A.proj_eq hF.T_right hF.a_right]
  rw [hF.pairing_eq, hF.pairing_eq, h1, h2, map_mul, mul_mul_mul_comm, Complex.conj_mul', hu]
  simp

namespace Bounds

variable {A} {C δ : ℝ} (hB : A.Bounds C δ)
include hB

/-- The area of covectors is Lipschitz in the covector. -/
theorem abs_pairing_sub_le {y : Space N} (hy : y ∈ A.carrier) (l l' : Space N →L[ℝ] ℂ) :
    |A.pairing y l - A.pairing y l'| ≤ C ^ 2 * (‖l - l'‖ * (‖l‖ + ‖l'‖)) := by
  have hF := A.isFrame hy
  obtain ⟨h1, h2⟩ := hB.frame_le y hy _ _ hF
  have hC : (0 : ℝ) ≤ C := le_trans zero_le_one hB.one_le
  rw [hF.pairing_eq, hF.pairing_eq, ← Complex.sub_im]
  refine (Complex.abs_im_le_norm _).trans ?_
  set e₁ := A.frame₁ y
  set e₂ := A.frame₂ y
  rw [show conj (l e₁) * l e₂ - conj (l' e₁) * l' e₂ =
    conj ((l - l') e₁) * l e₂ + conj (l' e₁) * (l - l') e₂ by simp; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
  have hop : ∀ (m : Space N →L[ℝ] ℂ) {e}, ‖e‖ ≤ C → ‖m e‖ ≤ ‖m‖ * C := fun m e he =>
    (m.le_opNorm e).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  calc ‖(l - l') e₁‖ * ‖l e₂‖ + ‖l' e₁‖ * ‖(l - l') e₂‖
      ≤ ‖l - l'‖ * C * (‖l‖ * C) + ‖l'‖ * C * (‖l - l'‖ * C) :=
        add_le_add (mul_le_mul (hop _ h1) (hop _ h2) (norm_nonneg _) (by positivity))
          (mul_le_mul (hop _ h1) (hop _ h2) (norm_nonneg _) (by positivity))
    _ = C ^ 2 * (‖l - l'‖ * (‖l‖ + ‖l'‖)) := by ring

variable {k B : ℝ} {S : Space N → ℂ} {y : Space N}

/-- The values of `dS` on the planes and of `r` are `O(√k)`. -/
theorem norm_values_le (hk : 0 < k) (hS : ContDiff ℝ ∞ S) (hy : y ∈ A.carrier)
    (hb : IsScaledBound k B (ball y (2 / √k)) (A.gauge k y S)) :
    0 ≤ B ∧ ‖S y‖ ≤ B ∧ ‖A.rate k S y‖ ≤ C * B * √k ∧
      ∀ e, A.a y e = 0 → ‖e‖ ≤ C → ‖fderiv ℝ S y e‖ ≤ C * B * √k := by
  have hyb : y ∈ ball y (2 / √k) := mem_ball_self (by positivity)
  have hfy : A.gauge k y S y = S y := by simp [gauge, phase]
  have hd := (A.hasFDerivAt_gauge k y (hS.differentiable (by simp) y)).fderiv
  have hpd : A.phaseDeriv y y = A.a y := by simp [phaseDeriv]
  have hu : Complex.exp (-((k * A.phase y y : ℝ) : ℂ) * Complex.I) = 1 := by simp [phase]
  rw [hpd, hu, one_smul] at hd
  have h0 := hb.norm_le hyb
  rw [hfy] at h0
  have hB0 : 0 ≤ B := (norm_nonneg _).trans h0
  have h1 : ∀ {v}, ‖v‖ ≤ C → ‖fderiv ℝ (A.gauge k y S) y v‖ ≤ C * B * √k := fun {v} hv =>
    ((ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul (hb.norm_fderiv_le hyb) hv (norm_nonneg _) (by positivity))).trans
        (le_of_eq (by ring))
  refine ⟨hB0, h0, ?_, fun e ha he => ?_⟩
  · have h := h1 (hB.reeb_le y hy)
    rw [hd] at h
    convert h using 2
    simp [rate, (A.reeb_spec hy).2.1]
    ring
  · have h := h1 he
    rw [hd] at h
    simpa [ha] using h

/-- **The derivative of `r` along the planes is `O(k)`.** -/
theorem norm_fderiv_rate_le (hk : 1 ≤ k) (hS : ContDiff ℝ ∞ S) (hy : y ∈ A.carrier)
    (hb : IsScaledBound k B (ball y (2 / √k)) (A.gauge k y S)) {e : Space N}
    (ha : A.a y e = 0) (he : ‖e‖ ≤ C) :
    ‖fderiv ℝ (A.rate k S) y e‖ ≤ 6 * C ^ 3 * B * k := by
  have hC := hB.one_le
  have hC0 : (0 : ℝ) ≤ C := by linarith
  have hk0 : 0 < k := by linarith
  obtain ⟨hB0, -, -, -⟩ := hB.norm_values_le hk0 hS hy hb
  have hSd : Differentiable ℝ S := hS.differentiable (by simp)
  set f := A.gauge k y S with hfdef
  set U := ball y (2 / √k)
  have hyU : y ∈ U := mem_ball_self (by positivity)
  let u : Space N → ℂ := fun z => Complex.exp (-((k * A.phase y z : ℝ) : ℂ) * Complex.I)
  let g : Space N → ℂ := fun z => u z * A.rate k S z
  have hg : ∀ z, g z = fderiv ℝ f z (A.reeb z) +
      Complex.I * k * f z * ((A.phaseDeriv y z (A.reeb z) - 1 : ℝ) : ℂ) := fun z => by
    rw [hfdef, (A.hasFDerivAt_gauge k y (hSd z)).fderiv]
    simp [g, u, rate, gauge]
    ring
  have hy1 : A.phaseDeriv y y (A.reeb y) = 1 := by simp [phaseDeriv, (A.reeb_spec hy).2.1]
  have hud : HasFDerivAt u _ y :=
    ((Complex.ofRealCLM.hasFDerivAt.comp y ((A.hasFDerivAt_phase y y).const_mul k)).neg.mul_const
      Complex.I).cexp
  have hrd : DifferentiableAt ℝ (A.rate k S) y :=
    ((A.contDiffOn_rate k hS).contDiffAt (A.isOpen_nhd.mem_nhds (A.subset_nhd hy))).differentiableAt
      (by simp)
  have hgd : HasFDerivAt g _ y := hud.mul hrd.hasFDerivAt
  have hlip : ∀ᶠ z in 𝓝 y, ‖g z - g y‖ ≤ 6 * C ^ 2 * B * k * ‖z - y‖ := by
    filter_upwards [ball_mem_nhds y (show 0 < 2 / √k by positivity),
      closedBall_mem_nhds y hB.pos] with z hzU hzδ
    rw [mem_closedBall, dist_eq_norm] at hzδ
    set d := ‖z - y‖
    have hd0 : 0 ≤ d := norm_nonneg _
    have hCd : C * d ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hzδ hC0
      linarith [hB.small, mul_nonneg hC0 hd0]
    have hρ0 : ‖A.reeb y‖ ≤ C := hB.reeb_le y hy
    have hρd := hB.reeb_sub y hy z hzδ
    have hρ : ‖A.reeb z‖ ≤ 2 * C := by
      linarith [norm_sub_norm_le (A.reeb z) (A.reeb y)]
    have t1 : ‖fderiv ℝ f z (A.reeb z) - fderiv ℝ f y (A.reeb y)‖ ≤
        B * k * d * (2 * C) + B * √k * (C * d) := by
      rw [show fderiv ℝ f z (A.reeb z) - fderiv ℝ f y (A.reeb y) =
        (fderiv ℝ f z - fderiv ℝ f y) (A.reeb z) + fderiv ℝ f y (A.reeb z - A.reeb y) by
          simp]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
          (hb.norm_fderiv_sub_le hk0.le isOpen_ball (convex_ball _ _) hyU hzU) hρ
          (norm_nonneg _) (by positivity))
      · exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hb.norm_fderiv_le hyU) hρd (norm_nonneg _) (by positivity))
    have t2 : |A.phaseDeriv y z (A.reeb z) - 1| ≤ 3 * C ^ 2 * d := by
      have e1 : A.phaseDeriv y z (A.reeb z) - 1 = A.a y (A.reeb z - A.reeb y) +
          (2 : ℝ)⁻¹ * (fderiv ℝ A.a y (z - y) (A.reeb z) +
            fderiv ℝ A.a y (A.reeb z) (z - y)) := by
        simp [phaseDeriv, (A.reeb_spec hy).2.1]
        ring
      have hq : ∀ v w, |fderiv ℝ A.a y v w| ≤ C * ‖v‖ * ‖w‖ := fun v w => by
        rw [← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm₂ _ v w).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hB.fderiv_a_le y hy) (norm_nonneg _)) (norm_nonneg _))
      have a1 : |A.a y (A.reeb z - A.reeb y)| ≤ C * (C * d) := by
        rw [← Real.norm_eq_abs]
        exact ((A.a y).le_opNorm _).trans (mul_le_mul (hB.a_le y hy) hρd (norm_nonneg _) hC0)
      have a2 := hq (z - y) (A.reeb z)
      have a3 := hq (A.reeb z) (z - y)
      have a4 := mul_le_mul_of_nonneg_left hρ (mul_nonneg hC0 hd0)
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      have := abs_add_le (fderiv ℝ A.a y (z - y) (A.reeb z)) (fderiv ℝ A.a y (A.reeb z) (z - y))
      linarith
    rw [hg z, hg y, hy1, sub_self, Complex.ofReal_zero, mul_zero, add_zero, add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hk0.le, Real.norm_eq_abs, one_mul]
    have t3 := mul_le_mul (mul_le_mul_of_nonneg_left (hb.norm_le hzU) hk0.le) t2 (abs_nonneg _)
      (by positivity)
    have hsk : √k ≤ k := (Real.sqrt_le_self_iff.2 (Or.inr hk))
    have hC2 : C ≤ C ^ 2 := le_self_pow₀ hC two_ne_zero
    have t4 := mul_le_mul_of_nonneg_right hsk (show 0 ≤ B * C * d by positivity)
    have t5 := mul_le_mul_of_nonneg_right hC2 (show 0 ≤ B * k * d by positivity)
    linarith
  have hop := hgd.le_of_lip' (by positivity) hlip
  have := (ContinuousLinearMap.le_opNorm _ e).trans
    (mul_le_mul hop he (norm_nonneg _) (by positivity))
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
  congr 1
  simp [u, phase, phaseDeriv, ha]

/-- **The derivative of the area along the planes is `O(k√k)`.** -/
theorem exists_abs_fderiv_pairing_le :
    ∃ K, 0 ≤ K ∧ ∀ k B : ℝ, 1 ≤ k → 4 / √k ≤ δ → ∀ S : Space N → ℂ, ContDiff ℝ ∞ S →
      ∀ y ∈ A.carrier, IsScaledBound k B (ball y (2 / √k)) (A.gauge k y S) →
        ∀ e, A.T y e = e → ‖e‖ ≤ C →
          |fderiv ℝ (fun z => A.pairing z (fderiv ℝ S z)) y e| ≤ K * B ^ 2 * (k * √k) := by
  obtain ⟨K, hK, hplane⟩ := hB.exists_planeDeriv_bounds
  have hC0 : (0 : ℝ) ≤ C := le_trans zero_le_one hB.one_le
  refine ⟨3 * C ^ 2 * K ^ 2 * (C + 1) * C, by positivity, ?_⟩
  intro k B hk hsmall S hS y hy hb e hTe he
  have hk0 : 0 < k := by linarith
  obtain ⟨hB0, -, -, -⟩ := hB.norm_values_le hk0 hS hy hb
  set U := ball y (2 / √k)
  have hyU : y ∈ U := mem_ball_self (by positivity)
  set D := fun z => A.pairing z (fderiv ℝ S z) with hD
  let P := fun z => A.planeDeriv k y (A.gauge k y S) z
  have hP : ∀ z ∈ A.carrier, D z = A.pairing z (P z) := fun z hz => by
    simp only [P]
    rw [A.planeDeriv_gauge k y (hS.differentiable (by simp) z),
      A.pairing_smul_comp_proj hz _ (by
        rw [Complex.norm_exp]; simp)]
  have hlipX : ∀ z ∈ A.carrier, z ∈ U → ‖z - y‖ ≤ δ →
      |D z - D y| ≤ 3 * C ^ 2 * K ^ 2 * B ^ 2 * (k * √k) * ‖z - y‖ := fun z hz hzU hzδ => by
    obtain ⟨p1, -⟩ := hplane k B hk hsmall y hy _ hb y hy hyU
    obtain ⟨p2, p3⟩ := hplane k B hk hsmall y hy _ hb z hz hzU
    have p4 := p3 y hy hyU
    have q1 := hB.abs_pairing_sub_le hz (P z) (P y)
    have q2 := hB.pairing_sub y hy z hzδ (P y)
    rw [hP z hz, hP y hy]
    refine (abs_sub_le _ (A.pairing z (P y)) _).trans ((add_le_add q1 q2).trans ?_)
    have q3 : ‖P z - P y‖ * (‖P z‖ + ‖P y‖) ≤ K * B * k * ‖z - y‖ * (2 * (K * B * √k)) :=
      mul_le_mul p4 (by simp only [P]; linarith) (by positivity) (by positivity)
    have q4 : C * ‖z - y‖ * ‖P y‖ ^ 2 ≤ C ^ 2 * ‖z - y‖ * (K * B * √k) ^ 2 := by
      gcongr
      · exact le_self_pow₀ hB.one_le two_ne_zero
    have q5 : (√k) ^ 2 ≤ k * √k := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.2 (Or.inr hk)) (Real.sqrt_nonneg _)
    have q6 := mul_le_mul_of_nonneg_left q5
      (show 0 ≤ C ^ 2 * ‖z - y‖ * (K * B) ^ 2 by positivity)
    have q7 := mul_le_mul_of_nonneg_left q3 (sq_nonneg C)
    linarith
  have hΦ : HasFDerivAt A.Φ (A.T y) y := ((A.contDiffOn_Φ.contDiffAt
    (A.isOpen_dom.mem_nhds (A.subset_dom hy))).differentiableAt (by simp)).hasFDerivAt
  have hD' : HasFDerivAt D (fderiv ℝ D y) (A.Φ y) := by
    rw [A.Φ_eq y hy]
    exact (((A.contDiffOn_pairing_fderiv hS).contDiffAt
      (A.isOpen_nhd.mem_nhds (A.subset_nhd hy))).differentiableAt (by simp)).hasFDerivAt
  have hL : 0 ≤ 3 * C ^ 2 * K ^ 2 * B ^ 2 * (k * √k) * (C + 1) := by positivity
  have hlip : ∀ᶠ z in 𝓝 y, ‖(D ∘ A.Φ) z - (D ∘ A.Φ) y‖ ≤
      3 * C ^ 2 * K ^ 2 * B ^ 2 * (k * √k) * (C + 1) * ‖z - y‖ := by
    have hc : ∀ r > 0, ∀ᶠ z in 𝓝 y, A.Φ z ∈ closedBall y r := fun r hr =>
      hΦ.continuousAt.eventually_mem (by rw [A.Φ_eq y hy]; exact closedBall_mem_nhds y hr)
    filter_upwards [A.isOpen_dom.mem_nhds (A.subset_dom hy), hΦ.isLittleO.def one_pos,
      hc δ hB.pos, hc (1 / √k) (by positivity)] with z hz hlo h1 h2
    rw [A.Φ_eq y hy, one_mul] at hlo
    rw [mem_closedBall, dist_eq_norm] at h1 h2
    have hzU : A.Φ z ∈ U := by
      rw [mem_ball, dist_eq_norm]
      exact h2.trans_lt (div_lt_div_of_pos_right one_lt_two (by positivity))
    have hn : ‖A.Φ z - y‖ ≤ (C + 1) * ‖z - y‖ := by
      have := (A.T y).le_opNorm (z - y)
      have := mul_le_mul_of_nonneg_right (hB.T_le y hy) (norm_nonneg (z - y))
      linarith [norm_sub_norm_le (A.Φ z - y) (A.T y (z - y))]
    rw [Function.comp_apply, Function.comp_apply, A.Φ_eq y hy, Real.norm_eq_abs]
    exact (hlipX _ (A.mapsTo_Φ hz) hzU h1).trans
      ((mul_le_mul_of_nonneg_left hn (by positivity)).trans (le_of_eq (by ring)))
  have hop := (hD'.comp y hΦ).le_of_lip' hL hlip
  have := (ContinuousLinearMap.le_opNorm _ e).trans (mul_le_mul hop he (norm_nonneg _) hL)
  rw [ContinuousLinearMap.comp_apply, hTe, Real.norm_eq_abs] at this
  exact this.trans (le_of_eq (by ring))

/-- **The bracket in the rate of turning is `O(√k |S|)`, and the correction is small.** -/
theorem exists_stretch_bounds (B η : ℝ) (hη : 0 < η) :
    ∃ L, ∀ k : ℝ, 1 ≤ k → 4 / √k ≤ δ → L ≤ √k → ∀ S : Space N → ℂ, ContDiff ℝ ∞ S →
      ∀ y ∈ A.carrier, IsScaledBound k B (ball y (2 / √k)) (A.gauge k y S) →
        (η ≤ ‖S y‖ ∨ η ^ 2 * k ≤ 2 * A.pairing y (fderiv ℝ S y)) →
          1 / 2 ≤ A.stretch k η S y ∧ ∀ e₁ e₂, A.IsFrame y e₁ e₂ →
            ‖(A.stretch k η S y : ℂ) * A.rate k S y +
              (fderiv ℝ (A.stretch k η S) y e₁ : ℂ) * fderiv ℝ S y e₂ -
              (fderiv ℝ (A.stretch k η S) y e₂ : ℂ) * fderiv ℝ S y e₁‖ ≤ L * √k * ‖S y‖ := by
  obtain ⟨K, hK, hpair⟩ := hB.exists_abs_fderiv_pairing_le
  have hC0 : (0 : ℝ) ≤ C := le_trans zero_le_one hB.one_le
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 8 / η ^ 2 * B ^ 2)).exists_bound_of_continuousOn
      (contDiff_cutoff.continuous_deriv (by simp)).continuousOn
  set R := C * |B| with hR
  set E := 16 * |M| * R * |B| / η ^ 2 * (2 * R / η ^ 2) + 2 * (6 * C ^ 3 * |B|) / η ^ 2 +
    4 * R * (K * B ^ 2) / η ^ 4 with hE
  refine ⟨(4 / η + 2 * R / η ^ 2) * R + 2 * E * R + 4 * R * |B| / η ^ 2,
    fun k hk hsmall hkL S hS y hy hb htr => ?_⟩
  have hk0 : 0 < k := by linarith
  have hs : 0 < √k := Real.sqrt_pos.2 hk0
  have hsk : √k * √k = k := Real.mul_self_sqrt hk0.le
  obtain ⟨hB0, hSB, hr, hp⟩ := hB.norm_values_le hk0 hS hy hb
  rw [abs_of_nonneg hB0] at hR hE hkL ⊢
  rw [← hR] at hr hp
  have hR0 : 0 ≤ R := by positivity
  have hE0 : 0 ≤ E := by positivity
  set L := (4 / η + 2 * R / η ^ 2) * R + 2 * E * R + 4 * R * B / η ^ 2 with hL
  have hL0 : 0 ≤ L := by positivity
  clear_value L E R
  have hy' := A.subset_nhd hy
  rcases le_or_gt η ‖S y‖ with hbig | hlt
  · have hev : ∀ᶠ z in 𝓝 y, A.stretch k η S z = 1 := by
      have : ∀ᶠ z in 𝓝 y, η ^ 2 / 2 < ‖S z‖ ^ 2 :=
        (hS.continuous.norm.pow 2).continuousAt.eventually_const_lt
          (show η ^ 2 / 2 < ‖S y‖ ^ 2 by linarith [pow_le_pow_left₀ hη.le hbig 2, pow_pos hη 2])
      filter_upwards [this] with z hz
      rw [stretch, cutoff_eq_zero, zero_mul, add_zero]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    refine ⟨by rw [hev.self_of_nhds]; norm_num, fun e₁ e₂ _ => ?_⟩
    rw [hev.self_of_nhds, EventuallyEq.fderiv_eq (f := fun _ => (1 : ℝ)) hev]
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply,
      Complex.ofReal_zero, zero_mul, add_zero, sub_zero, Complex.ofReal_one, one_mul]
    have h1 : R / η ≤ L := by
      have : 0 ≤ 3 / η * R + 2 * R / η ^ 2 * R + 2 * E * R + 4 * R * B / η ^ 2 := by positivity
      rw [hL, show (4 / η + 2 * R / η ^ 2) * R = R / η + (3 / η * R + 2 * R / η ^ 2 * R) by ring]
      linarith
    calc ‖A.rate k S y‖ ≤ R / η * √k * η := hr.trans (le_of_eq (by field_simp))
      _ ≤ L * √k * ‖S y‖ := by gcongr
  · set D := A.pairing y (fderiv ℝ S y) with hDdef
    have hDk : η ^ 2 * k ≤ 2 * D := htr.resolve_left hlt.not_ge
    have hDpos : 0 < D := by linarith [mul_pos (pow_pos hη 2) hk0]
    have hinv : D⁻¹ ≤ 2 / (η ^ 2 * k) := by
      rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ hDpos]; linarith
    set r := A.rate k S y with hrdef
    set χ := cutoff (8 / η ^ 2 * ‖S y‖ ^ 2) with hχ
    set m := (conj (Complex.I * r) * S y).re with hm
    have hmle : |m| ≤ R * √k * ‖S y‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_I, one_mul]
      exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)
    have hratio : |m * D⁻¹| ≤ 2 * R / η ^ 2 / √k * ‖S y‖ := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hDpos)]
      refine (mul_le_mul hmle hinv (inv_pos.2 hDpos).le (by positivity)).trans (le_of_eq ?_)
      field_simp
      linear_combination (R * ‖S y‖) * hsk
    have hχ0 : 0 ≤ χ := cutoff_nonneg _
    have hχ1 : χ ≤ 1 := cutoff_le_one _
    have hHval : A.stretch k η S y = 1 + χ * (m * D⁻¹) := rfl
    have hχm : |χ * (m * D⁻¹)| ≤ 2 * R / η ^ 2 / √k * ‖S y‖ := by
      rw [abs_mul, abs_of_nonneg hχ0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hχ1).trans hratio
    refine ⟨?_, fun e₁ e₂ he => ?_⟩
    · have h1 : 4 * R * B / η ^ 2 ≤ L := by
        have : 0 ≤ (4 / η + 2 * R / η ^ 2) * R + 2 * E * R := by positivity
        linarith
      have h2 : 2 * R / η ^ 2 / √k * ‖S y‖ ≤ 1 / 2 := by
        refine (mul_le_mul_of_nonneg_left hSB (by positivity)).trans ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ hs]
        linarith [show 2 * R / η ^ 2 * B * 2 = 4 * R * B / η ^ 2 by ring]
      linarith [(abs_le.1 hχm).1]
    obtain ⟨hn1, hn2⟩ := hB.frame_le y hy e₁ e₂ he
    have hSd : HasFDerivAt S (fderiv ℝ S y) y := (hS.differentiable (by simp) y).hasFDerivAt
    have hrd : HasFDerivAt (A.rate k S) (fderiv ℝ (A.rate k S) y) y :=
      (((A.contDiffOn_rate k hS).contDiffAt (A.isOpen_nhd.mem_nhds hy')).differentiableAt
        (by simp)).hasFDerivAt
    have hDd : HasFDerivAt (fun z => A.pairing z (fderiv ℝ S z))
        (fderiv ℝ (fun z => A.pairing z (fderiv ℝ S z)) y) y :=
      (((A.contDiffOn_pairing_fderiv hS).contDiffAt
        (A.isOpen_nhd.mem_nhds hy')).differentiableAt (by simp)).hasFDerivAt
    have hcd : HasFDerivAt (fun z => cutoff (8 / η ^ 2 * ‖S z‖ ^ 2)) _ y :=
      ((contDiff_cutoff.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt y
        (hSd.norm_sq.const_mul (8 / η ^ 2))
    have hmd : HasFDerivAt (fun z => (conj (Complex.I * A.rate k S z) * S z).re) _ y :=
      Complex.reCLM.hasFDerivAt.comp y
        (((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp y (hrd.const_mul Complex.I)).mul hSd)
    have hid : HasFDerivAt (fun z => (A.pairing z (fderiv ℝ S z))⁻¹) _ y :=
      (hasDerivAt_inv hDpos.ne').comp_hasFDerivAt y hDd
    have hH : HasFDerivAt (A.stretch k η S) _ y := (hcd.mul (hmd.mul hid)).const_add 1
    have hval : ∀ e, fderiv ℝ (A.stretch k η S) y e =
        χ * ((conj (Complex.I * r) * fderiv ℝ S y e).re * D⁻¹) +
        (deriv cutoff (8 / η ^ 2 * ‖S y‖ ^ 2) *
            (8 / η ^ 2 * (2 * inner ℝ (S y) (fderiv ℝ S y e))) * (m * D⁻¹) +
          χ * (conj (Complex.I * fderiv ℝ (A.rate k S) y e) * S y).re * D⁻¹ -
          χ * m * (fderiv ℝ (fun z => A.pairing z (fderiv ℝ S z)) y e * (D ^ 2)⁻¹)) := fun e => by
      rw [hH.fderiv, hm, hrdef, hDdef, hχ]
      simp
      ring
    clear_value m χ D r
    have herr : ∀ e, A.a y e = 0 → A.T y e = e → ‖e‖ ≤ C →
        |fderiv ℝ (A.stretch k η S) y e - χ * ((conj (Complex.I * r) * fderiv ℝ S y e).re * D⁻¹)| ≤
          E * ‖S y‖ := by
      intro e ha hT hn
      rw [hval, add_sub_cancel_left, hE]
      refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
      have hp' := hp e ha hn
      have hs2 : |inner ℝ (S y) (fderiv ℝ S y e)| ≤ B * (R * √k) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul hSB hp' (norm_nonneg _) hB0)
      have hcut : |deriv cutoff (8 / η ^ 2 * ‖S y‖ ^ 2)| ≤ |M| := by
        rw [← Real.norm_eq_abs]
        exact (hM _ ⟨by positivity, by gcongr⟩).trans (le_abs_self M)
      have b1 : |deriv cutoff (8 / η ^ 2 * ‖S y‖ ^ 2) *
          (8 / η ^ 2 * (2 * inner ℝ (S y) (fderiv ℝ S y e))) * (m * D⁻¹)| ≤
          16 * |M| * R * B / η ^ 2 * (2 * R / η ^ 2) * ‖S y‖ := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (show 0 < 8 / η ^ 2 by positivity),
          abs_two]
        refine (mul_le_mul (mul_le_mul hcut (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hs2 zero_le_two) (by positivity)) (by positivity)
          (abs_nonneg _)) hratio (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
        field_simp
        ring
      have b2 : |χ * (conj (Complex.I * fderiv ℝ (A.rate k S) y e) * S y).re * D⁻¹| ≤
          2 * (6 * C ^ 3 * B) / η ^ 2 * ‖S y‖ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hχ0, abs_of_pos (inv_pos.2 hDpos)]
        have h : |(conj (Complex.I * fderiv ℝ (A.rate k S) y e) * S y).re| ≤
            6 * C ^ 3 * B * k * ‖S y‖ := by
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_I, one_mul]
          exact mul_le_mul_of_nonneg_right (hB.norm_fderiv_rate_le hk hS hy hb ha hn)
            (norm_nonneg _)
        refine (mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) hχ1).trans h) hinv
          (inv_pos.2 hDpos).le (by positivity)).trans (le_of_eq ?_)
        field_simp
      have b3 : |χ * m * (fderiv ℝ (fun z => A.pairing z (fderiv ℝ S z)) y e * (D ^ 2)⁻¹)| ≤
          4 * R * (K * B ^ 2) / η ^ 4 * ‖S y‖ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hχ0,
          abs_of_pos (inv_pos.2 (pow_pos hDpos 2)), ← inv_pow]
        refine (mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) hχ1).trans hmle)
          (mul_le_mul (hpair k B hk hsmall S hS y hy hb e hT hn)
            (pow_le_pow_left₀ (inv_pos.2 hDpos).le hinv 2) (by positivity) (by positivity))
          (by positivity) (by positivity)).trans (le_of_eq ?_)
        field_simp
        linear_combination (4 * R * K * B ^ 2 * ‖S y‖) * hsk
      linarith
    have hid' : (((conj (Complex.I * r) * fderiv ℝ S y e₁).re * D⁻¹ : ℝ) : ℂ) * fderiv ℝ S y e₂ -
        (((conj (Complex.I * r) * fderiv ℝ S y e₂).re * D⁻¹ : ℝ) : ℂ) * fderiv ℝ S y e₁ = -r := by
      have h := re_conj_mul_combination r (fderiv ℝ S y e₁) (fderiv ℝ S y e₂)
      rw [← he.pairing_eq, ← hDdef] at h
      have : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hDpos.ne'
      push_cast
      field_simp
      linear_combination h
    have hHχ : |A.stretch k η S y - χ| ≤ (4 / η + 2 * R / η ^ 2) * ‖S y‖ := by
      have h1 : 1 - χ ≤ 4 / η * ‖S y‖ := by
        rcases le_or_gt (8 / η ^ 2 * ‖S y‖ ^ 2) 1 with h | h
        · rw [hχ, cutoff_eq_one h, sub_self]; positivity
        · refine (sub_le_self _ hχ0).trans ?_
          rw [div_mul_eq_mul_div, one_lt_div (by positivity)] at h
          rw [div_mul_eq_mul_div, one_le_div hη]
          exact le_of_sq_le_sq (by linarith [sq_nonneg ‖S y‖]) (by positivity)
      have h2 : 2 * R / η ^ 2 / √k * ‖S y‖ ≤ 2 * R / η ^ 2 * ‖S y‖ :=
        mul_le_mul_of_nonneg_right (div_le_self (by positivity) (Real.one_le_sqrt.2 hk))
          (norm_nonneg _)
      have h3 := abs_le.1 hχm
      rw [hHval, abs_le]
      constructor <;> linarith
    have g1 := herr e₁ he.a_left he.T_left hn1
    have g2 := herr e₂ he.a_right he.T_right hn2
    set H₁ := fderiv ℝ (A.stretch k η S) y e₁
    set H₂ := fderiv ℝ (A.stretch k η S) y e₂
    set c₁ := (conj (Complex.I * r) * fderiv ℝ S y e₁).re * D⁻¹
    set c₂ := (conj (Complex.I * r) * fderiv ℝ S y e₂).re * D⁻¹
    clear_value H₁ H₂ c₁ c₂
    have hsplit : (A.stretch k η S y : ℂ) * r + (H₁ : ℂ) * fderiv ℝ S y e₂ -
        (H₂ : ℂ) * fderiv ℝ S y e₁ = ((A.stretch k η S y - χ : ℝ) : ℂ) * r +
          ((H₁ - χ * c₁ : ℝ) : ℂ) * fderiv ℝ S y e₂ -
          ((H₂ - χ * c₂ : ℝ) : ℂ) * fderiv ℝ S y e₁ := by
      push_cast
      linear_combination (χ : ℂ) * hid'
    rw [hsplit]
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (add_le_add (add_le_add (mul_le_mul hHχ hr (norm_nonneg _) (by positivity))
      (mul_le_mul g1 (hp e₂ he.a_right hn2) (norm_nonneg _) (by positivity)))
      (mul_le_mul g2 (hp e₁ he.a_left hn1) (norm_nonneg _) (by positivity))).trans ?_
    have : 0 ≤ 4 * R * B / η ^ 2 * √k * ‖S y‖ := by positivity
    rw [hL]
    linarith

end Bounds

/-- **An adapted section exists.** -/
theorem exists_isAdaptedSection :
    ∃ (S : Space N → ℂ) (H : Space N → ℝ), A.IsAdaptedSection S H := by
  obtain ⟨C, δ, hB⟩ := A.exists_bounds
  obtain ⟨B, η, hη, hev⟩ := A.exists_transverse
  obtain ⟨L, hL⟩ := hB.exists_stretch_bounds B η hη
  obtain ⟨k, ⟨S, hS, hbound, htrans, hzero⟩, hk, hk'⟩ := (hev.and ((eventually_ge_atTop (1 : ℝ)).and
    (Real.tendsto_sqrt_atTop.eventually_ge_atTop (4 / δ + 4 * |L|)))).exists
  have hk0 : 0 < k := by linarith
  have hs : 0 < √k := Real.sqrt_pos.2 hk0
  have hd4 : 0 ≤ 4 / δ := div_nonneg (by norm_num) hB.pos.le
  have hsmall : 4 / √k ≤ δ := by
    rw [div_le_iff₀ hs, ← div_le_iff₀' hB.pos]; linarith [abs_nonneg L]
  have hat := fun y (hy : y ∈ A.carrier) =>
    hL k hk hsmall (by linarith [le_abs_self L, abs_nonneg L]) S hS y hy (hbound y hy) (htrans y hy)
  have hpos : ∀ y ∈ A.carrier, ¬η ≤ ‖S y‖ → 0 < A.pairing y (fderiv ℝ S y) := fun y hy h => by
    have := (htrans y hy).resolve_left h
    linarith [mul_pos (pow_pos hη 2) hk0]
  refine ⟨S, A.stretch k η S, hS, ⟨_, ?_, ?_, ?_, A.contDiffOn_stretch k η hη hS⟩,
    fun y hy => lt_of_lt_of_le (by norm_num) (hat y hy).1, hzero,
    fun y hy h => hpos y hy (by rw [h, norm_zero]; exact hη.not_ge), k / 4, by positivity,
    fun y hy e₁ e₂ he => ?_⟩
  · exact ((A.contDiffOn_pairing_fderiv hS).continuousOn.isOpen_inter_preimage A.isOpen_nhd
      isOpen_Ioi).union (A.isOpen_nhd.inter (isOpen_lt continuous_const (hS.continuous.norm.pow 2)))
  · intro y hy
    by_cases h : η ≤ ‖S y‖
    · refine Or.inr ⟨A.subset_nhd hy, ?_⟩
      show η ^ 2 / 2 < ‖S y‖ ^ 2
      linarith [pow_le_pow_left₀ hη.le h 2, pow_pos hη 2]
    · exact Or.inl ⟨A.subset_nhd hy, hpos y hy h⟩
  · exact union_subset (fun _ h => h.1.1) fun _ h => h.1.1
  obtain ⟨hH, hbr⟩ := hat y hy
  set H := A.stretch k η S
  set Z := (H y : ℂ) * A.rate k S y + (fderiv ℝ H y e₁ : ℂ) * fderiv ℝ S y e₂ -
    (fderiv ℝ H y e₂ : ℂ) * fderiv ℝ S y e₁ with hZ
  have heq : (conj (S y) * (H y • fderiv ℝ S y (A.reeb y) -
      fderiv ℝ H y e₂ • fderiv ℝ S y e₁ + fderiv ℝ H y e₁ • fderiv ℝ S y e₂)).im =
      H y * k * ‖S y‖ ^ 2 + (conj (S y) * Z).im := by
    have hsplit : H y • fderiv ℝ S y (A.reeb y) - fderiv ℝ H y e₂ • fderiv ℝ S y e₁ +
        fderiv ℝ H y e₁ • fderiv ℝ S y e₂ = Z + Complex.I * ((H y * k : ℝ) : ℂ) * S y := by
      simp only [hZ, rate, Complex.real_smul]
      push_cast
      ring
    rw [hsplit, mul_add, Complex.add_im,
      show conj (S y) * (Complex.I * ((H y * k : ℝ) : ℂ) * S y) =
        (((H y * k * ‖S y‖ ^ 2 : ℝ) : ℂ) * Complex.I) by
          push_cast; linear_combination (Complex.I * (H y : ℂ) * k) * Complex.conj_mul' (S y)]
    rw [Complex.mul_I_im, Complex.ofReal_re, add_comm]
  rw [heq]
  have h1 : |(conj (S y) * Z).im| ≤ L * √k * ‖S y‖ ^ 2 := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_left (hbr e₁ e₂ he) (norm_nonneg _)).trans (le_of_eq (by ring))
  have h2 : L * √k ≤ k / 4 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    calc L * √k * 4 = 4 * L * √k := by ring
      _ ≤ √k * √k := mul_le_mul_of_nonneg_right (by linarith [le_abs_self L]) hs.le
      _ = k := Real.mul_self_sqrt hk0.le
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖S y‖)
  have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH hk0.le) (sq_nonneg ‖S y‖)
  linarith [(abs_le.1 h1).1]

end Ambient

end ContactOpenBook
