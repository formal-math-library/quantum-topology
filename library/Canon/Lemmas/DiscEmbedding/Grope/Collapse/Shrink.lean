/-
Shrinking finitely many round holes of a disc.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.Basic

/-!
# Shrinking holes

A diffeomorphism of the plane which fixes the complement of the unit disc and shrinks finitely
many disjoint round holes in the disc about their centres by any given factor.

## Main definitions and results

* `DiscEmbedding.keptDisc P ε`: the closed unit disc less the open `ε`-discs about `P`.
* `DiscEmbedding.exists_shrink`: the diffeomorphism.
-/

open Set Metric Function Filter LipschitzFlow
open scoped ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- The closed unit disc less the open discs of radius `ε` about the points of `P`. -/
def keptDisc (P : Finset ℂ) (ε : ℝ) : Set ℂ := {x | ‖x‖ ≤ 1 ∧ ∀ p ∈ P, ε ≤ ‖x - p‖}

theorem isClosed_keptDisc (P : Finset ℂ) (ε : ℝ) : IsClosed (keptDisc P ε) := by
  have h : keptDisc P ε = closedBall 0 1 ∩ ⋂ p ∈ P, {x : ℂ | ε ≤ ‖x - p‖} := by
    ext x; simp [keptDisc]
  rw [h]
  exact isClosed_closedBall.inter (isClosed_biInter fun p _ =>
    isClosed_le continuous_const (by fun_prop))

theorem isCompact_keptDisc (P : Finset ℂ) (ε : ℝ) : IsCompact (keptDisc P ε) :=
  (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_keptDisc P ε)
    fun _ hx => mem_closedBall_zero_iff.2 hx.1

/-- Disjoint holes inside the disc can be shrunk by any factor `c ≤ 1`, by a diffeomorphism with
a smooth inverse which carries kept disc onto kept disc and each edge circle onto its image. -/
theorem exists_shrink {P : Finset ℂ} {ε : ℝ} (hε : 0 < ε) (hin : ∀ p ∈ P, ‖p‖ + ε < 1)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * ε < ‖p - q‖) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∃ φ ψ : ℂ → ℂ, ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧ (∀ x, ψ (φ x) = x) ∧ (∀ x, φ (ψ x) = x) ∧
      (∀ x, φ x ∈ keptDisc P (c * ε) ↔ x ∈ keptDisc P ε) ∧
      ∀ p ∈ P, ∀ x, φ x ∈ sphere p (c * ε) ↔ x ∈ sphere p ε := by
  classical
  -- a margin about the holes
  have hev : ∀ᶠ σ in 𝓝 (0 : ℝ), (∀ p ∈ P, ‖p‖ + ε + σ < 1) ∧
      ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * ε + 2 * σ < ‖p - q‖ := by
    refine ((Finset.eventually_all P).2 fun p hp => ?_).and ((Finset.eventually_all P).2
      fun p hp => (Finset.eventually_all P).2 fun q hq => ?_)
    · exact ((continuous_const.add continuous_id).tendsto' 0 (‖p‖ + ε) (by simp)).eventually
        (gt_mem_nhds (hin p hp))
    · by_cases hpq : p = q
      · exact Eventually.of_forall fun _ h => absurd hpq h
      · filter_upwards [((continuous_const.add (continuous_const.mul continuous_id)).tendsto'
          (0 : ℝ) (2 * ε) (by simp) : Tendsto (fun σ : ℝ => 2 * ε + 2 * σ) _ _).eventually
          (gt_mem_nhds (hsep p hp q hq hpq))] with σ hσ _ using hσ
  obtain ⟨σ, ⟨hσin, hσsep⟩, hσ⟩ :=
    (hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) |>.exists
  replace hσ : 0 < σ := hσ
  let bump : ℂ → ℂ → ℝ := fun p =>
    (⟨ε + σ / 2, ε + σ, by linarith, by linarith⟩ : ContDiffBump p)
  set v : ℂ → ℂ := fun x => ∑ p ∈ P, bump p x • (p - x) with hvdef
  have hv : ContDiff ℝ ∞ v :=
    ContDiff.sum fun p _ => (ContDiffBump.contDiff _).smul (contDiff_const.sub contDiff_id)
  have hbump0 : ∀ (p x : ℂ), ε + σ ≤ ‖x - p‖ → bump p x = 0 := fun p x h =>
    ContDiffBump.zero_of_le_dist _ (by rwa [dist_eq_norm])
  have hout : ∀ x : ℂ, 1 ≤ ‖x‖ → v x = 0 := fun x hx => Finset.sum_eq_zero fun p hp => by
    rw [hbump0 p x (by linarith [norm_sub_norm_le x p, hσin p hp]), zero_smul]
  have hvc : HasCompactSupport v :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun x hx => hout x (by
      simp only [mem_closedBall_zero_iff, not_le] at hx
      exact hx.le)
  obtain ⟨Θ, hΘ, h0, hΘd, hadd, hfix⟩ := SmoothFlow.exists_contDiff_flow hv hvc
  obtain ⟨L, B, hL, -⟩ := SmoothFlow.exists_lipschitzWith_bound (hv.of_le (by simp)) hvc
  set T := -Real.log c with hT
  have hT0 : 0 ≤ T := by rw [hT]; linarith [Real.log_nonpos hc.le hc1]
  have hexp : Real.exp (-T) = c := by rw [hT, neg_neg, Real.exp_log hc]
  -- inside a hole the flow is the contraction
  have hball : ∀ p ∈ P, ∀ a : ℂ, ‖a‖ ≤ ε → Θ T (p + a) = p + c • a := by
    intro p hp a ha
    have hkey : ∀ t ∈ Icc 0 T, v (p + Real.exp (-t) • a) = -(Real.exp (-t) • a) := fun t ht => by
      have hsmall : ‖Real.exp (-t) • a‖ ≤ ε := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        nlinarith [Real.exp_le_one_iff.2 (neg_nonpos.2 ht.1), norm_nonneg a, Real.exp_pos (-t)]
      rw [hvdef]
      simp only
      rw [Finset.sum_eq_single_of_mem p hp fun q hq hqp => by
        rw [hbump0 q _ ?_, zero_smul]
        have h1 := hσsep p hp q hq hqp.symm
        have h2 : ‖p - q‖ ≤ ‖p + Real.exp (-t) • a - q‖ + ‖Real.exp (-t) • a‖ := by
          refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
          congr 1; abel
        linarith]
      rw [show bump p (p + Real.exp (-t) • a) = 1 from ContDiffBump.one_of_mem_closedBall _ (by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact hsmall.trans (by linarith)), one_smul]
      abel
    have hline : ∀ t ∈ Icc 0 T,
        HasDerivAt (fun t => p + Real.exp (-t) • a) (v (p + Real.exp (-t) • a)) t := fun t ht => by
      rw [hkey t ht]
      simpa using (((hasDerivAt_id t).neg.exp).smul_const a).const_add p
    have := ODE_solution_unique (v := fun _ => v) (fun _ => hL)
      (f := fun t => Θ t (p + a)) (g := fun t => p + Real.exp (-t) • a)
      (fun t _ => (hΘd t _).continuousAt.continuousWithinAt)
      (fun t _ => (hΘd t _).hasDerivWithinAt)
      (fun t ht => (hline t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hline t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (by simp [h0]) (right_mem_Icc.2 hT0)
    simpa [hexp] using this
  have hsm : ∀ t, ContDiff ℝ ∞ (Θ t) := fun t => hΘ.comp (contDiff_const.prodMk contDiff_id)
  have hl : ∀ x, Θ (-T) (Θ T x) = x := fun x => by rw [← hadd, neg_add_cancel, h0]
  have hr : ∀ x, Θ T (Θ (-T) x) = x := fun x => by rw [← hadd, add_neg_cancel, h0]
  have hinj : Injective (Θ T) := LeftInverse.injective hl
  -- how it acts on radii about a centre
  have hrad : ∀ p ∈ P, ∀ x, (‖x - p‖ ≤ ε → ‖Θ T x - p‖ = c * ‖x - p‖) ∧
      (‖Θ T x - p‖ ≤ c * ε → ‖x - p‖ ≤ ε) := by
    refine fun p hp x => ⟨fun h => ?_, fun h => ?_⟩
    · have := hball p hp (x - p) h
      rw [add_sub_cancel] at this
      rw [this, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc.le]
    · have ha : ‖c⁻¹ • (Θ T x - p)‖ ≤ ε := by
        rwa [norm_smul, norm_inv, Real.norm_of_nonneg hc.le, inv_mul_le_iff₀ hc]
      have := hball p hp _ ha
      rw [smul_inv_smul₀ hc.ne', add_sub_cancel] at this
      rw [← hinj this, add_sub_cancel_left]
      exact ha
  have hdisc : ∀ x, ‖Θ T x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := fun x => by
    constructor <;> intro h <;> by_contra! h'
    · rw [hfix T x (hout x h'.le)] at h
      linarith
    · have := hinj (hfix T _ (hout _ h'.le))
      rw [this] at h'
      linarith
  refine ⟨Θ T, Θ (-T), hsm T, hsm (-T), hl, hr, fun x => ?_, fun p hp x => ?_⟩
  · refine and_congr (hdisc x) (forall₂_congr fun p hp => ?_)
    rw [← not_lt, ← not_lt, not_iff_not]
    constructor
    · intro h
      have h1 := (hrad p hp x).2 h.le
      rw [(hrad p hp x).1 h1] at h
      exact lt_of_mul_lt_mul_left h hc.le
    · intro h
      rw [(hrad p hp x).1 h.le]
      exact mul_lt_mul_of_pos_left h hc
  · rw [mem_sphere, mem_sphere, dist_eq_norm, dist_eq_norm]
    constructor
    · intro h
      rw [(hrad p hp x).1 ((hrad p hp x).2 h.le)] at h
      exact mul_left_cancel₀ hc.ne' h
    · intro h
      rw [(hrad p hp x).1 h.le, h]

end DiscEmbedding
