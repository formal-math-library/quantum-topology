import Canon.AlgebraicGeometry.Adic.TateDisc.GaussMul
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The Gauss points of the closed unit disc

The valuations `f ↦ |f(x_r)|` of `K⟨T⟩` give the Gauss points `x_r` of the closed unit disc over a
complete nonarchimedean field `K`. Over an algebraically closed `K` the value `|f(x_r)|` is the
supremum of `|f(y)|` over the points `y` of the disc `D(x, r)`, and `x_r` depends only on this disc.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace TateDisc

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
/-- For algebraically closed `K`, `|K×|` meets every interval `(a, b)` with `0 < a < b`: take an
`n`-th root `w` of an element of norm `< 1` with `(a / b) < |w| < 1`, then the integer power of
`w⁻¹` just below `b`. -/
theorem exists_norm_btwn [IsAlgClosed K] {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ z : K, a < ‖z‖ ∧ ‖z‖ < b := by
  obtain ⟨ϖ, hϖ0, hϖ1⟩ := NormedField.exists_norm_lt_one K
  have hb : 0 < b := ha.trans hab
  have hab1 : a / b < 1 := (div_lt_one hb).2 hab
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hϖ0 hab1
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    exact absurd (hn.trans hϖ1) (lt_irrefl 1)
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ϖ (Nat.pos_of_ne_zero hn0)
  have hwn : ‖w‖ ^ n = ‖ϖ‖ := by rw [← norm_pow, hw]
  have hw0 : 0 < ‖w‖ := by
    refine norm_pos_iff.2 fun h => ?_
    rw [h, zero_pow hn0] at hw
    rw [← hw, norm_zero] at hϖ0
    exact lt_irrefl 0 hϖ0
  have hw1 : ‖w‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg w) hn0).1 (hwn ▸ hϖ1)
  have hwab : a / b < ‖w‖ :=
    lt_of_pow_lt_pow_left₀ n (norm_nonneg w) (hwn ▸ hn)
  obtain ⟨k, hk1, hk2⟩ := exists_mem_Ioc_zpow hb ((one_lt_inv₀ hw0).2 hw1)
  refine ⟨w⁻¹ ^ k, ?_, ?_⟩
  · rw [norm_zpow, norm_inv]
    rw [zpow_add_one₀ (inv_ne_zero hw0.ne')] at hk2
    have h1 : a < b * ‖w‖ := by
      rw [div_lt_iff₀ hb, mul_comm] at hwab
      exact hwab
    have h2 : b * ‖w‖ ≤ ‖w‖⁻¹ ^ k := by
      have := mul_le_mul_of_nonneg_right hk2 hw0.le
      rwa [mul_assoc, inv_mul_cancel₀ hw0.ne', mul_one] at this
    exact h1.trans_le h2
  · rw [norm_zpow, norm_inv]
    exact hk1

/-- Over an algebraically closed `K` the value of `f` at the Gauss point `x_r` is the supremum of
`|f(y)|` over the points `y` of the disc `D(x, r)`, the formula of the source. -/
theorem gp_eq [CompleteSpace K] [IsAlgClosed K] {x : K} (hx : ‖x‖ ≤ 1) {r : ℝ≥0} (hr0 : 0 < r)
    (hr1 : r ≤ 1) (f : Disc K) :
    gp K x r f = ⨆ y : Metric.closedBall x (r : ℝ), ‖eval (y : K) f‖₊ :=
  (ComplementaryLemmas.GaussNorm.iSup_nnnorm_eval_eq_value (fun _ _ => exists_norm_btwn) one_pos
    (ComplementaryLemmas.GaussPoint.isRestricted_toPowerSeries f) hx hr1 hr0).symm

/-- `𝒪_K⟨T⟩` is made up of power-bounded elements. -/
theorem _root_.ComplementaryLemmas.GaussPoint.unitBall_subset_powerBounded :
    (unitBall K : Set (Disc K)) ⊆ powerBounded (Disc K) := by
  intro f hf U hU
  obtain ⟨ε, hε, hεU⟩ := (nhds_zero_basis (K := K)).mem_iff.1 hU
  refine ⟨_, (nhds_zero_basis (K := K)).mem_of_mem hε, ?_⟩
  rintro v hv _ ⟨n, rfl⟩
  refine hεU fun m => ?_
  have h := norm_coeff_mul_le hε.le zero_le_one hv ((unitBall K).pow_mem hf n) m
  rwa [mul_one, ← map_mul] at h

variable (K) in
/-- The Huber pair `(K⟨T⟩, 𝒪_K⟨T⟩)`, whose adic spectrum is the closed unit disc over `K`. -/
def _root_.ComplementaryLemmas.GaussPoint.discPair : HuberPair (Disc K) where
  isHuberRing := isHuberRing_disc
  plus := unitBall K
  isRingOfIntegralElements :=
    ⟨isOpen_unitBall, intClosed, ComplementaryLemmas.GaussPoint.unitBall_subset_powerBounded⟩

variable [CompleteSpace K]

/-- The Gauss point `x_r` of the disc `D(x, r)`, as a point of the closed unit disc: the class of
the valuation `f ↦ |f(x_r)|`. For `r = 0` it is the point `x`.
See more: Scholze–Weinstein, Example 2.3.7. -/
def _root_.ComplementaryLemmas.GaussPoint.spaPoint (x : K) (r : ℝ≥0) (hx : ‖x‖ ≤ 1) (hr1 : r ≤ 1) :
    Spa (ComplementaryLemmas.GaussPoint.discPair K) :=
  ⟨ValuativeRel.ofValuation (gaussValuation x r hx hr1), fun b => by
    convert isContinuous_gaussValuation x r hx hr1 b using 1
    ext a
    exact not_le, fun a ha => by
    change gp K x r a ≤ gp K x r 1
    rw [gp_one]
    exact gp_le_one_of_mem hx hr1 ha⟩

end TateDisc

namespace ComplementaryLemmas.GaussPoint

open TateDisc

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- At `x_r` one has `|f| ≤ |g|` exactly when `|f(x_r)| ≤ |g(x_r)|`. -/
theorem spaPoint_vle (x : K) (r : ℝ≥0) (hx : ‖x‖ ≤ 1) (hr1 : r ≤ 1) (f g : Disc K) :
    (spaPoint x r hx hr1).1.vle f g ↔ gp K x r f ≤ gp K x r g :=
  Iff.rfl

variable [IsAlgClosed K]

/-- Over an algebraically closed `K` the Gauss point `x_r` depends only on the disc `D(x, r)`. -/
theorem spaPoint_congr {x x' : K} {r r' : ℝ≥0}
    (h : Metric.closedBall x (r : ℝ) = Metric.closedBall x' (r' : ℝ)) (hx : ‖x‖ ≤ 1)
    (hx' : ‖x'‖ ≤ 1) (hr0 : 0 < r) (hr0' : 0 < r') (hr1 : r ≤ 1) (hr1' : r' ≤ 1) :
    spaPoint x r hx hr1 = spaPoint x' r' hx' hr1' := by
  have hv : gaussValuation x r hx hr1 = gaussValuation x' r' hx' hr1' :=
    Valuation.ext fun f => by
      rw [gaussValuation_apply, gaussValuation_apply, gp_eq hx hr0 hr1, gp_eq hx' hr0' hr1', h]
  exact Subtype.ext (congrArg ValuativeRel.ofValuation hv)

/-- Over an algebraically closed `K` discs of different radii have different Gauss points: `T - x`
and a constant of norm between the radii compare differently at the two points. -/
theorem spaPoint_ne {x : K} (hx : ‖x‖ ≤ 1) {r s : ℝ≥0} (hr0 : 0 < r) (hrs : r < s) (hs1 : s ≤ 1) :
    spaPoint x r hx (hrs.le.trans hs1) ≠ spaPoint x s hx hs1 := by
  intro h
  obtain ⟨z, hz1, hz2⟩ := exists_norm_btwn (K := K) (NNReal.coe_pos.2 hr0) hrs
  have hC (t : ℝ≥0) : gp K x t (C z) = ‖z‖₊ := by
    rw [gp, toPowerSeries_C, ComplementaryLemmas.GaussNorm.value_C]
  have h1 : gp K x r (X - C x) ≤ gp K x r (C z) := by
    rw [gp_X_sub_C, hC, sub_self, nnnorm_zero, max_eq_left zero_le]
    exact hz1.le
  rw [← spaPoint_vle x r hx (hrs.le.trans hs1), h, spaPoint_vle, gp_X_sub_C, hC, sub_self,
    nnnorm_zero, max_eq_left zero_le] at h1
  exact absurd hz2 (not_lt.2 h1)

end ComplementaryLemmas.GaussPoint
