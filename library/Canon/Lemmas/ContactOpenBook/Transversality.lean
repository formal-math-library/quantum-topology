/-
Transverse sections with a zero.
-/
import Canon.Lemmas.ContactOpenBook.Choice
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Transverse sections

For large `k` there is a function on the ambient space whose bounds at the scale do not depend on
`k`, which has a zero on the manifold and whose differential along the contact planes has
positive area of size `k` wherever it is small.

## Main results

* `ContactOpenBook.Ambient.Bounds.exists_zero`: a strong seed gives a zero.
* `ContactOpenBook.Ambient.exists_transverse`: the transverse section.
-/

open scoped ContDiff ComplexConjugate Topology
open Set Metric Filter

noncomputable section

namespace ContactOpenBook.Ambient

variable {N : ℕ} (A : Ambient N)

/-- Near a point of the manifold every value of the coordinates is taken on the manifold. -/
theorem exists_point_of_coord {p : Space N} (hp : p ∈ A.carrier) {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ z : ℂ, ‖z‖ ≤ ε →
      ∃ y ∈ A.carrier, ‖y - p‖ ≤ r ∧ A.tau p (y - p) = 0 ∧ A.zeta p (y - p) = z := by
  have hF := A.isFrame hp
  obtain ⟨hTr, har, hform, -⟩ := A.reeb_spec hp
  let L : ℝ × ℂ →L[ℝ] Space N := (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (A.reeb p) +
    ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight (A.frame₁ p) +
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight (A.frame₂ p))
  let F : ℝ × ℂ → ℝ × ℂ := fun ξ =>
    ((A.tau p).prod (A.zeta p)) (A.Φ (p + L ξ) - p)
  have hL : ∀ ξ, A.tau p (L ξ) = ξ.1 ∧ A.zeta p (L ξ) = ξ.2 := by
    intro ξ
    obtain ⟨hz1, hz2⟩ := A.zeta_frame hp
    have h1 : A.form p (A.reeb p) (A.frame₂ p) = 0 := by rw [← hF.T_right]; exact hform _
    have h2 : A.form p (A.frame₁ p) (A.reeb p) = 0 := by
      rw [A.form_swap, ← hF.T_left, hform, neg_zero]
    have hzr : A.zeta p (A.reeb p) = 0 := by simp [zeta, hTr, h1, h2]
    refine ⟨?_, ?_⟩
    · simp [L, tau, hTr, har, hF.T_left, hF.T_right, hF.a_left, hF.a_right]
    · simp only [L, add_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul, hzr, hz1,
        hz2, smul_zero, zero_add, Complex.real_smul, mul_one]
      simp [Complex.re_add_im]
  have hTcoord : ∀ v, ((A.tau p).prod (A.zeta p)) (A.T p v) = ((A.tau p).prod (A.zeta p)) v := by
    intro v
    simp [tau, zeta, A.T_T hp]
  have hΦ : HasStrictFDerivAt A.Φ (A.T p) p :=
    (A.contDiffOn_Φ.contDiffAt (A.isOpen_dom.mem_nhds (A.subset_dom hp))).hasStrictFDerivAt
      (by simp)
  have hd : HasStrictFDerivAt F ((ContinuousLinearEquiv.refl ℝ (ℝ × ℂ)) : ℝ × ℂ →L[ℝ] ℝ × ℂ) 0 := by
    have h0 : HasStrictFDerivAt (fun ξ => p + L ξ) L 0 := L.hasStrictFDerivAt.const_add p
    have hΦ' : HasStrictFDerivAt A.Φ (A.T p) (p + L 0) := by rw [map_zero, add_zero]; exact hΦ
    refine (((A.tau p).prod (A.zeta p)).hasStrictFDerivAt.comp 0
      ((hΦ'.comp 0 h0).sub_const p)).congr_fderiv (ContinuousLinearMap.ext fun ξ => ?_)
    simp only [ContinuousLinearMap.comp_apply, hTcoord]
    exact Prod.ext (hL ξ).1 (hL ξ).2
  have hF0 : F 0 = 0 := by simp [F, A.Φ_eq p hp]
  have hmap := hd.map_nhds_eq_of_equiv
  rw [hF0] at hmap
  have hgood : ∀ᶠ ξ in 𝓝 (0 : ℝ × ℂ), p + L ξ ∈ A.dom ∧ ‖A.Φ (p + L ξ) - p‖ ≤ r := by
    have hc : ContinuousAt (fun ξ => p + L ξ) 0 := (continuous_const.add L.continuous).continuousAt
    have h1 : ∀ᶠ ξ in 𝓝 (0 : ℝ × ℂ), p + L ξ ∈ A.dom :=
      hc.eventually_mem (A.isOpen_dom.mem_nhds (by simpa using A.subset_dom hp))
    have h2 : ContinuousAt (fun ξ => A.Φ (p + L ξ) - p) 0 := by
      refine (ContinuousAt.comp ?_ hc).sub continuousAt_const
      simpa using hΦ.continuousAt
    have h3 := h2.eventually_mem (closedBall_mem_nhds (A.Φ (p + L 0) - p) hr)
    filter_upwards [h1, h3] with ξ e1 e3
    exact ⟨e1, by simpa [A.Φ_eq p hp] using e3⟩
  have himg : F '' {ξ | p + L ξ ∈ A.dom ∧ ‖A.Φ (p + L ξ) - p‖ ≤ r} ∈ 𝓝 (0 : ℝ × ℂ) := by
    rw [← hmap]
    exact image_mem_map hgood
  obtain ⟨ε, hε, hsub⟩ := nhds_basis_closedBall.mem_iff.1 himg
  refine ⟨ε, hε, fun z hz => ?_⟩
  obtain ⟨ξ, ⟨hdom, hr'⟩, he⟩ := hsub (show ((0 : ℝ), z) ∈ closedBall 0 ε by
    simpa [Prod.norm_def] using hz)
  simp only [F, ContinuousLinearMap.prod_apply, Prod.mk.injEq] at he
  exact ⟨_, A.mapsTo_Φ hdom, hr', he.1, he.2⟩

namespace Bounds

variable {A} {C δ : ℝ} (hB : A.Bounds C δ)
include hB

/-- **A strong seed gives a zero.** -/
theorem exists_zero :
    ∃ K, 1 ≤ K ∧ ∀ ℓ G : ℝ, 2 ≤ ℓ → K * ℓ ^ 8 ≤ G → ∀ p₀ ∈ A.carrier, ∀ᶠ k in atTop,
      ∀ P : Finset (Space N), ↑P ⊆ A.carrier → (∀ z ∈ P, ∀ z' ∈ P, z ≠ z' → 1 / √k ≤ ‖z - z'‖) →
      ∀ c : Space N → ℂ × ℂ, (∀ p, ‖c p‖ ≤ 2) →
        ∃ y ∈ A.carrier, A.seededSum k ℓ P c p₀ G y = 0 := by
  obtain ⟨K₁, hK₁, hsum⟩ := hB.exists_isScaledBound_sumTerms
  have hC := hB.one_le
  have hC0 : (0 : ℝ) ≤ C := by linarith
  refine ⟨200 * C * K₁, one_le_mul_of_one_le_of_one_le (by linarith) hK₁, ?_⟩
  intro ℓ G hℓ hG p₀ hp₀
  obtain ⟨ε, hε, hpoint⟩ := A.exists_point_of_coord hp₀ (half_pos hB.pos)
  set B := K₁ * ℓ ^ 8 * 2 with hBdef
  have hℓ8 : (1 : ℝ) ≤ ℓ ^ 8 := one_le_pow₀ (by linarith)
  have hB0 : 0 ≤ B := by positivity
  have hG0 : 0 < G := by
    have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (show (1 : ℝ) ≤ 200 * C by linarith) hK₁) hℓ8
    linarith
  set r := 1 / (4 * C) with hrdef
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop (12 * ℓ / δ + r / ε)] with k hk hk'
  intro P hP hsep c hc
  have hk0 : 0 < k := by linarith
  have hs : 0 < √k := Real.sqrt_pos.2 hk0
  have p1 : 0 ≤ 12 * ℓ / δ := div_nonneg (by linarith) hB.pos.le
  have p2 : 0 ≤ r / ε := by positivity
  have hsmall : 12 * ℓ / √k ≤ δ := by
    rw [div_le_iff₀ hs, ← div_le_iff₀' hB.pos]; linarith
  have hsc : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) r → ‖z / (√k : ℂ)‖ ≤ ε := fun z hz => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, div_le_iff₀ hs, mul_comm]
    refine (mem_closedBall_zero_iff.1 hz).trans ((div_le_iff₀ hε).1 ?_)
    linarith
  choose! σ hσX hσd hστ hσζ using fun z (hz : z ∈ closedBall (0 : ℂ) r) => hpoint _ (hsc z hz)
  have hco : ∀ z ∈ closedBall (0 : ℂ) r, ∀ w ∈ closedBall (0 : ℂ) r,
      ‖σ z - σ w‖ ≤ 6 * C * (‖z - w‖ / √k) := fun z hz w hw => by
    refine (hB.norm_sub_le_coord hp₀ (hσX z hz) (hσX w hw) (hσd z hz) (hσd w hw)).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have e : σ z - σ w = (σ z - p₀) - (σ w - p₀) := by abel
    rw [e, map_sub (A.tau p₀) (σ z - p₀) (σ w - p₀), map_sub (A.zeta p₀) (σ z - p₀) (σ w - p₀),
      hστ z hz, hστ w hw, hσζ z hz, hσζ w hw, sub_zero, abs_zero,
      ← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le]
    exact max_le (by positivity) le_rfl
  have hdist : ∀ z ∈ closedBall (0 : ℂ) r, ‖σ z - p₀‖ ≤ 3 / 2 / √k := fun z hz => by
    have h := hB.norm_sub_le_coord hp₀ (hσX z hz) hp₀ (hσd z hz)
        (by simpa using (half_pos hB.pos).le)
    rw [hστ z hz, hσζ z hz, abs_zero, max_eq_right (norm_nonneg _), norm_div, Complex.norm_real,
      Real.norm_of_nonneg hs.le] at h
    refine h.trans ?_
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hs.le
    calc 6 * C * ‖z‖ ≤ 6 * C * r := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz)
          (by positivity)
      _ = 3 / 2 := by rw [hrdef]; field_simp; norm_num
  have hball : ∀ z ∈ closedBall (0 : ℂ) r, σ z ∈ ball p₀ (2 / √k) := fun z hz => by
    rw [mem_ball, dist_eq_norm]
    exact (hdist z hz).trans_lt (div_lt_div_of_pos_right (by norm_num) hs)
  set R := A.gauge k p₀ (A.sumTerms k ℓ P c) with hR
  have hRB : IsScaledBound k B (ball p₀ (2 / √k)) R :=
    hsum k ℓ hk hℓ hsmall P hP hsep c 2 (fun p _ => hc p) zero_le_two p₀ hp₀
  let E : ℂ → ℝ := fun z => Real.exp (‖z‖ ^ 2 / 4)
  have hE1 : ∀ z ∈ closedBall (0 : ℂ) r, E z ≤ 3 := fun z hz => by
    have h : ‖z‖ ^ 2 / 4 ≤ 1 := by
      have := pow_le_one₀ (n := 2) (norm_nonneg z) ((mem_closedBall_zero_iff.1 hz).trans hr1)
      linarith
    exact (Real.exp_le_exp.2 h).trans (by linarith [Real.exp_one_lt_d9])
  have hE2 : ∀ z ∈ closedBall (0 : ℂ) r, ∀ w ∈ closedBall (0 : ℂ) r,
      |E z - E w| ≤ 3 * ‖z - w‖ := fun z hz w hw => by
    have hb : ∀ a b : ℝ, a ≤ b → Real.exp b ≤ 3 → Real.exp b - Real.exp a ≤ 3 * (b - a) := by
      intro a b hab h3
      have h := Real.add_one_le_exp (a - b)
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos b)] at h
      nlinarith [Real.exp_pos b]
    have hsq : |‖z‖ ^ 2 / 4 - ‖w‖ ^ 2 / 4| ≤ ‖z - w‖ := by
      rw [← sub_div, sq_sub_sq, abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ)
          ≤ ‖z‖ + ‖w‖),
        abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (by norm_num), mul_comm (‖z - w‖)]
      refine mul_le_mul ?_ (abs_norm_sub_norm_le z w) (abs_nonneg _) (by norm_num)
      linarith [(mem_closedBall_zero_iff.1 hz).trans hr1, (mem_closedBall_zero_iff.1 hw).trans hr1]
    rw [abs_sub_le_iff] at hsq ⊢
    rcases le_total (‖w‖ ^ 2 / 4) (‖z‖ ^ 2 / 4) with h | h
    · have := hb _ _ h (hE1 z hz)
      have := Real.exp_le_exp.2 h
      exact ⟨by simp only [E]; linarith, by simp only [E]; linarith [norm_nonneg (z - w)]⟩
    · have := hb _ _ h (hE1 w hw)
      have := Real.exp_le_exp.2 h
      exact ⟨by simp only [E]; linarith [norm_nonneg (z - w)], by simp only [E]; linarith⟩
  let Ψ : ℂ → ℂ := fun z => -((E z : ℂ) * R (σ z)) / (G : ℂ)
  have hEpos : ∀ z, 0 < E z := fun z => Real.exp_pos _
  have hGB : 100 * C * B ≤ G := le_trans (le_of_eq (by rw [hBdef]; ring)) hG
  have hmaps : MapsTo Ψ (closedBall 0 r) (closedBall 0 r) := fun z hz => by
    rw [mem_closedBall_zero_iff]
    simp only [Ψ]
    rw [norm_div, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hEpos z).le, Real.norm_of_nonneg hG0.le, div_le_iff₀ hG0]
    refine (mul_le_mul (hE1 z hz) (hRB.norm_le (hball z hz)) (norm_nonneg _) (by norm_num)).trans ?_
    rw [hrdef, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith [mul_nonneg hC0 hB0]
  have hcontr : ∀ z ∈ closedBall (0 : ℂ) r, ∀ w ∈ closedBall (0 : ℂ) r,
      ‖Ψ z - Ψ w‖ ≤ 1 / 2 * ‖z - w‖ := fun z hz w hw => by
    have hRd : ‖R (σ z) - R (σ w)‖ ≤ 6 * C * B * ‖z - w‖ := by
      refine (hRB.norm_sub_le isOpen_ball (convex_ball _ _) (hball w hw) (hball z hz)).trans ?_
      refine (mul_le_mul_of_nonneg_left (hco z hz w hw) (by positivity)).trans (le_of_eq ?_)
      field_simp
    have e : Ψ z - Ψ w = (((E w - E z : ℝ) : ℂ) * R (σ z) + (E w : ℂ) * (R (σ w) - R (σ z)))
        / (G : ℂ) := by
      simp only [Ψ]; push_cast; ring
    rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg hG0.le, div_le_iff₀ hG0]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (hEpos w).le, norm_sub_rev (R (σ w)), abs_sub_comm]
    refine le_trans (add_le_add (mul_le_mul (hE2 z hz w hw) (hRB.norm_le (hball z hz))
      (norm_nonneg _) (by positivity)) (mul_le_mul (hE1 w hw) hRd (norm_nonneg _) (by norm_num))) ?_
    have h1 := mul_le_mul_of_nonneg_right hGB (norm_nonneg (z - w))
    have h2 : 0 ≤ C * B * ‖z - w‖ := by positivity
    have h3 := mul_le_mul_of_nonneg_right hC (mul_nonneg hB0 (norm_nonneg (z - w)))
    linarith
  obtain ⟨z, hz, hfix, -⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
    (show ContractingWith (1 / 2) (hmaps.restrict Ψ _ _) from ⟨by norm_num,
      LipschitzWith.of_dist_le_mul fun u v => by
        rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
        simpa using hcontr u u.2 v v.2⟩) (mem_closedBall_self hr.le) (edist_ne_top _ _)
  refine ⟨σ z, hσX z hz, ?_⟩
  have hcut : cutoff (k * ‖σ z - p₀‖ ^ 2 / ℓ ^ 2) = 1 := cutoff_eq_one (by
    rw [div_le_one (by positivity)]
    calc k * ‖σ z - p₀‖ ^ 2 ≤ k * (3 / 2 / √k) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hdist z hz) 2) hk0.le
      _ = (3 / 2) ^ 2 := by
          rw [div_pow, Real.sq_sqrt hk0.le, mul_div_cancel₀ _ hk0.ne']
      _ ≤ ℓ ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2)
  have hw : k * A.weight p₀ (σ z) = ‖z‖ ^ 2 / 4 := by
    simp only [weight, hστ z hz, hσζ z hz, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs, div_pow, Real.sq_sqrt hk0.le]
    field_simp
    ring
  set u := Complex.exp (((k * A.phase p₀ (σ z) : ℝ) : ℂ) * Complex.I)
  have hpk : A.peak k ℓ p₀ (σ z) = u * ((E z)⁻¹ : ℝ) := by
    rw [peak, hcut, Complex.ofReal_one, mul_one, gaussian, hw, add_comm, Complex.exp_add]
    simp only [u, E, ← Real.exp_neg, Complex.ofReal_exp, Complex.ofReal_neg]
  have hz' : z * (G : ℂ) = -((E z : ℂ) * R (σ z)) := by
    have h : Ψ z = z := hfix
    conv_lhs => rw [← h]
    simp only [Ψ]
    rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hG0.ne')]
  have hsumR : A.sumTerms k ℓ P c (σ z) = u * R (σ z) := by
    simp only [hR, gauge, u]
    rw [← mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [seededSum, hsumR, term, hpk, hσζ z hz]
  have hne : ((E z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hEpos z).ne'
  have hsne : ((√k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  push_cast
  field_simp
  linear_combination u * hz'

end Bounds

/-- **The transverse section.**  For large `k` there is a smooth function with bounds at the
scale independent of `k` that has a zero on the manifold and whose differential along the contact
planes has positive area of size `k` wherever the function is small. -/
theorem exists_transverse :
    ∃ B η : ℝ, 0 < η ∧ ∀ᶠ k in atTop, ∃ S : Space N → ℂ, ContDiff ℝ ∞ S ∧
      (∀ q ∈ A.carrier, IsScaledBound k B (ball q (2 / √k)) (A.gauge k q S)) ∧
      (∀ y ∈ A.carrier, η ≤ ‖S y‖ ∨ η ^ 2 * k ≤ 2 * A.pairing y (fderiv ℝ S y)) ∧
      ∃ y ∈ A.carrier, S y = 0 := by
  obtain ⟨C, δ, hB⟩ := A.exists_bounds
  obtain ⟨K₁, hK₁, hbound⟩ := hB.exists_isScaledBound_seededSum
  obtain ⟨K₂, hK₂, hchoice⟩ := hB.exists_choice
  obtain ⟨K₃, hK₃, hzero⟩ := hB.exists_zero
  obtain ⟨K₄, c₄, hK₄, hc₄, hanti⟩ := hB.exists_antiholo_sumTerms
  obtain ⟨K₅, c₅, hK₅, hc₅, hanti'⟩ := hB.exists_antiholo_term
  obtain ⟨p₀, hp₀⟩ := A.nonempty
  set c₀ := min c₄ c₅ with hc₀def
  have hc₀ : 0 < c₀ := lt_min hc₄ hc₅
  set K' := 4 * (2 * K₄ + K₅) * (3 * K₃) * (K₂ * (2 * K₃) ^ 3) with hK'
  obtain ⟨ℓ, hℓ, hℓexp⟩ : ∃ ℓ : ℝ, 2 ≤ ℓ ∧ K' * (ℓ ^ 66 * Real.exp (-(c₀ * ℓ ^ 2))) ≤ 1 := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 66 c₀ hc₀).const_mul K')
    rw [mul_zero] at h
    obtain ⟨ℓ, hℓ, hle⟩ := ((eventually_ge_atTop (2 : ℝ)).and
      (h.eventually (ge_mem_nhds zero_lt_one))).exists
    refine ⟨ℓ, hℓ, le_trans ?_ hle⟩
    rw [show (66 : ℝ) = ((66 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have : 0 ≤ K' := by positivity
    gcongr
    rw [neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) two_ne_zero) hc₀.le)
  set G := K₃ * ℓ ^ 8 with hG
  have hℓ8 : (1 : ℝ) ≤ ℓ ^ 8 := one_le_pow₀ (by linarith)
  have hG1 : 1 ≤ G := one_le_mul_of_one_le_of_one_le hK₃ hℓ8
  set X := ℓ ^ 8 * (1 + G) with hX
  set η := (K₂ * X ^ 3 * ℓ ^ 3)⁻¹ with hη
  have hη0 : 0 < η := by positivity
  have hs4 : (2 * K₄ + K₅ * G) * ℓ ^ 7 * Real.exp (-(c₀ * ℓ ^ 2)) * 4 ≤ η := by
    rw [hη, ← one_div, le_div_iff₀ (by positivity)]
    refine le_trans ?_ hℓexp
    have e1 : 2 * K₄ + K₅ * G ≤ (2 * K₄ + K₅) * (3 * K₃) * ℓ ^ 8 := by
      have : 2 * K₄ ≤ 2 * K₄ * G := le_mul_of_one_le_right (by linarith) hG1
      have : 0 ≤ (2 * K₄ + K₅) * (2 * G) := by positivity
      rw [hG] at *
      linarith
    have e2 : X ≤ 2 * K₃ * ℓ ^ 16 := by
      have : ℓ ^ 8 * 1 ≤ ℓ ^ 8 * G := mul_le_mul_of_nonneg_left hG1 (by positivity)
      rw [hX, hG] at *
      linarith [show ℓ ^ 8 * (K₃ * ℓ ^ 8) = K₃ * ℓ ^ 16 by ring]
    calc (2 * K₄ + K₅ * G) * ℓ ^ 7 * Real.exp (-(c₀ * ℓ ^ 2)) * 4 * (K₂ * X ^ 3 * ℓ ^ 3)
        ≤ (2 * K₄ + K₅) * (3 * K₃) * ℓ ^ 8 * ℓ ^ 7 * Real.exp (-(c₀ * ℓ ^ 2)) * 4 *
            (K₂ * (2 * K₃ * ℓ ^ 16) ^ 3 * ℓ ^ 3) := by gcongr
      _ = _ := by rw [hK']; ring
  refine ⟨K₁ * X, η, hη0, ?_⟩
  have hδ := hB.pos
  set W := (2 * K₄ + K₅ * G) * ℓ ^ 7 with hW
  have hW0 : 0 < W := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop (12 * ℓ / δ + (4 * W / η) ^ 2),
    hchoice ℓ G η hℓ (by linarith) hη0 (by rw [hη, mul_inv_cancel₀ (by positivity)]),
    hzero ℓ G hℓ le_rfl p₀ hp₀] with k hk hk' hch hz
  have hk0 : 0 < k := by linarith
  have hs : 0 < √k := Real.sqrt_pos.2 hk0
  have hss : 0 < √(√k) := Real.sqrt_pos.2 hs
  have p1 : 0 ≤ 12 * ℓ / δ := div_nonneg (by linarith) hδ.le
  have hsmall : 12 * ℓ / √k ≤ δ := by
    rw [div_le_iff₀ hs, ← div_le_iff₀' hδ]; linarith [sq_nonneg (4 * W / η)]
  have hquarter : W * (1 / √(√k)) * 4 ≤ η := by
    have h : 4 * W / η ≤ √(√k) := (Real.le_sqrt (by positivity) hs.le).2 (by linarith)
    rw [div_le_iff₀ hη0] at h
    rw [mul_one_div, div_mul_eq_mul_div, div_le_iff₀ hss]
    linarith
  obtain ⟨P, hP, hsep, hcov⟩ := exists_net A.isCompact (one_div_pos.2 hs)
  obtain ⟨c, hc, htrans⟩ := hch P hP hsep hcov p₀ hp₀
  refine ⟨A.seededSum k ℓ P c p₀ G, A.contDiff_seededSum k ℓ P c p₀ G, fun q hq =>
    hbound k ℓ G hk hℓ (by linarith) hsmall P hP hsep c hc p₀ hp₀ q hq, fun y hy => ?_,
    hz P hP hsep c hc⟩
  refine (htrans y hy).imp_right fun h => ?_
  have ha : ‖A.antiholo y (fderiv ℝ (A.seededSum k ℓ P c p₀ G) y)‖ ≤ η / 2 * √k := by
    have h1 := hanti k ℓ hk hℓ hsmall P hP hsep c 2 (fun p _ => hc p) zero_le_two y hy
    have h2 := hanti' k ℓ hk (by linarith)
      (le_trans (div_le_div_of_nonneg_right (by linarith) hs.le) hsmall) p₀ hp₀ y hy (0, (G : ℂ))
    have hadd : fderiv ℝ (A.seededSum k ℓ P c p₀ G) y = fderiv ℝ (A.sumTerms k ℓ P c) y +
        fderiv ℝ (A.term k ℓ p₀ (0, (G : ℂ))) y :=
      fderiv_fun_add ((A.contDiff_sumTerms k ℓ P c).differentiable (by simp) y)
        ((A.contDiff_term k ℓ p₀ _).differentiable (by simp) y)
    have hl : ∀ l l' : Space N →L[ℝ] ℂ, A.antiholo y (l + l') = A.antiholo y l + A.antiholo y l' :=
      fun l l' => by simp only [antiholo, add_apply]; ring
    rw [hadd, hl]
    have hGn : ‖((0 : ℂ), (G : ℂ))‖ = G := by
      simp [Prod.norm_def, abs_of_nonneg (by linarith : (0 : ℝ) ≤ G)]
      linarith
    rw [hGn] at h2
    have he : ∀ c, c₀ ≤ c → 1 / √(√k) + Real.exp (-(c * ℓ ^ 2)) ≤
        1 / √(√k) + Real.exp (-(c₀ * ℓ ^ 2)) := fun c hc' =>
      add_le_add le_rfl (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_right hc' (sq_nonneg ℓ))))
    have e1 : ‖A.antiholo y (fderiv ℝ (A.sumTerms k ℓ P c) y)‖ ≤
        2 * K₄ * ℓ ^ 7 * √k * (1 / √(√k) + Real.exp (-(c₀ * ℓ ^ 2))) :=
      h1.trans ((mul_le_mul_of_nonneg_left (he c₄ (min_le_left _ _)) (by positivity)).trans
        (le_of_eq (by ring)))
    have e2 : ‖A.antiholo y (fderiv ℝ (A.term k ℓ p₀ (0, (G : ℂ))) y)‖ ≤
        K₅ * G * ℓ ^ 7 * √k * (1 / √(√k) + Real.exp (-(c₀ * ℓ ^ 2))) := by
      refine h2.trans ((mul_le_mul_of_nonneg_left (he c₅ (min_le_right _ _))
          (by positivity)).trans ?_)
      gcongr
      · linarith
      · norm_num
    refine (norm_add_le _ _).trans ((add_le_add e1 e2).trans ?_)
    calc 2 * K₄ * ℓ ^ 7 * √k * (1 / √(√k) + Real.exp (-(c₀ * ℓ ^ 2))) +
          K₅ * G * ℓ ^ 7 * √k * (1 / √(√k) + Real.exp (-(c₀ * ℓ ^ 2)))
        = √k * (W * (1 / √(√k)) + W * Real.exp (-(c₀ * ℓ ^ 2))) := by rw [hW]; ring
      _ ≤ √k * (η / 2) := mul_le_mul_of_nonneg_left (by linarith) hs.le
      _ = η / 2 * √k := by ring
  rw [A.pairing_eq_holo hy]
  have ha2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
  rw [mul_pow, Real.sq_sqrt hk0.le, div_pow] at ha2
  linarith [mul_nonneg (sq_nonneg η) hk0.le]

end ContactOpenBook.Ambient
