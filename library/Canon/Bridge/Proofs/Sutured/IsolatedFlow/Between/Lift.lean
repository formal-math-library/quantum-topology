/-
A function that does not decrease between the edges.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Increase
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Signed

/-!
# A lift between the edges

The height of the sheet next to it, the sign of the side with a steepening that leaves the sheet
alone elsewhere, and a small multiple of the edge factor next to the sheet add up to a function
that increases along the field between the edges, except at the zeros of the slab.

## Main definitions

* `Canon.Sutured.BetweenData.slabZeros`

## Main results

* `Canon.Sutured.BetweenData.exists_lift`
-/

noncomputable section

open Set Filter Topology Real
open scoped Manifold ContDiff
open Sutured

namespace Canon.Sutured.BetweenData

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h s : N → ℝ} {φ : N → ℂ} (B : BetweenData h s φ)

/-- The points of the open side over the saddles of the sheet at the zeros of the slab's speed. -/
def slabZeros (r : ℝ) : Set N :=
  {x | 0 < h x ∧ B.zone ≤ (φ x).re ∧ rateAlong B.base B.sheetHeight x = 0 ∧
    SlabProfile.speed (SlabAngle.slope r (φ x)) = 0}

/-- One next to the sheet, zero away from its zone. -/
def sheetWeight (x : N) : ℝ :=
  smoothTransition (3 * ((φ x).re - (2 * B.zone + 1) / 3) / (1 - B.zone))

theorem contMDiff_sheetWeight : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ B.sheetWeight :=
  ((smoothTransition.contDiff.comp ((contDiff_const.mul
    (Complex.reCLM.contDiff.sub contDiff_const)).div_const _)).contMDiff).comp B.contMDiff_map

theorem rate_sheetWeight (X : N → EuclideanSpace ℝ (Fin 3)) (x : N) :
    rateAlong X B.sheetWeight x =
      deriv smoothTransition (3 * ((φ x).re - (2 * B.zone + 1) / 3) / (1 - B.zone)) *
        (3 / (1 - B.zone) * rateAlong X (fun y => (φ y).re) x) := by
  have hd : HasDerivAt (fun t : ℝ => 3 * (t - (2 * B.zone + 1) / 3) / (1 - B.zone))
      (3 / (1 - B.zone)) (φ x).re := by
    simpa using (((hasDerivAt_id (φ x).re).sub_const ((2 * B.zone + 1) / 3)).const_mul 3).div_const
      (1 - B.zone)
  have hs : DifferentiableAt ℝ smoothTransition
      (3 * ((φ x).re - (2 * B.zone + 1) / 3) / (1 - B.zone)) :=
    (smoothTransition.contDiff (n := 1)).differentiable (by simp) _
  have hcomp : HasDerivAt
      (fun t : ℝ => smoothTransition (3 * (t - (2 * B.zone + 1) / 3) / (1 - B.zone)))
      (deriv smoothTransition (3 * ((φ x).re - (2 * B.zone + 1) / 3) / (1 - B.zone)) *
        (3 / (1 - B.zone))) (φ x).re :=
    HasDerivAt.comp (h := fun t : ℝ => 3 * (t - (2 * B.zone + 1) / 3) / (1 - B.zone))
      (φ x).re hs.hasDerivAt hd
  have h1 : rateAlong X B.sheetWeight x =
      deriv (fun t : ℝ => smoothTransition (3 * (t - (2 * B.zone + 1) / 3) / (1 - B.zone)))
        (φ x).re * rateAlong X (fun y => (φ y).re) x :=
    rateAlong_real_comp X (f := fun t : ℝ =>
      smoothTransition (3 * (t - (2 * B.zone + 1) / 3) / (1 - B.zone)))
      hcomp.differentiableAt (B.mdifferentiableAt_re x)
  rw [h1, hcomp.deriv]
  ring

/-- Away from the band where it changes the weight is constant. -/
theorem sheetWeight_of_re_le {x : N} (h0 : (φ x).re ≤ (2 * B.zone + 1) / 3) :
    B.sheetWeight x = 0 ∧ ∀ X, rateAlong X B.sheetWeight x = 0 := by
  have hz := B.zone_mem.2
  have h1 : 3 * ((φ x).re - (2 * B.zone + 1) / 3) / (1 - B.zone) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  refine ⟨smoothTransition.zero_of_nonpos h1, fun X => ?_⟩
  rw [B.rate_sheetWeight, SlabProfile.deriv_smoothTransition_eq_zero (Or.inl h1), zero_mul]

theorem sheetWeight_of_le_re {x : N} (h0 : (B.zone + 2) / 3 ≤ (φ x).re) :
    B.sheetWeight x = 1 ∧ ∀ X, rateAlong X B.sheetWeight x = 0 := by
  have hz := B.zone_mem.2
  have h1 : 1 ≤ 3 * ((φ x).re - (2 * B.zone + 1) / 3) / (1 - B.zone) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  refine ⟨smoothTransition.one_of_one_le h1, fun X => ?_⟩
  rw [B.rate_sheetWeight, SlabProfile.deriv_smoothTransition_eq_zero (Or.inr h1), zero_mul]

/-- The lift before the slab is added. -/
def sheetLift (L : ℝ) (x : N) : ℝ :=
  B.sheetWeight x * B.sheetHeight x + (1 + -1 * B.sheetWeight x) * (s x * (1 + -L * h x))

theorem contMDiff_sheetLift (L : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (B.sheetLift L) :=
  (B.contMDiff_sheetWeight.mul B.contMDiff_sheetHeight).add
    ((contMDiff_const.add (contMDiff_const.mul B.contMDiff_sheetWeight)).mul
      (B.contMDiff_sign.mul (contMDiff_const.add (contMDiff_const.mul B.contMDiff_height))))

theorem rate_sheetLift (L : ℝ) (X : N → EuclideanSpace ℝ (Fin 3)) (x : N) :
    rateAlong X (B.sheetLift L) x = B.sheetWeight x * rateAlong X B.sheetHeight x +
      (B.sheetHeight x - s x * (1 + -L * h x)) * rateAlong X B.sheetWeight x +
      (1 + -1 * B.sheetWeight x) *
        ((1 + -L * h x) * rateAlong X s x - L * s x * rateAlong X h x) := by
  have hc := B.contMDiff_sheetWeight.mdifferentiable (by simp) x
  have hg := B.contMDiff_sheetHeight.mdifferentiable (by simp) x
  have hs := B.contMDiff_sign.mdifferentiable (by simp) x
  have hh := B.contMDiff_height.mdifferentiable (by simp) x
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => 1 + -1 * B.sheetWeight y) x :=
    mdifferentiableAt_const.add (mdifferentiableAt_const.mul hc)
  have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => 1 + -L * h y) x :=
    mdifferentiableAt_const.add (mdifferentiableAt_const.mul hh)
  rw [show B.sheetLift L = fun y => B.sheetWeight y * B.sheetHeight y +
      (1 + -1 * B.sheetWeight y) * (s y * (1 + -L * h y)) from rfl,
    rateAlong_add X (u := fun y => B.sheetWeight y * B.sheetHeight y)
      (v := fun y => (1 + -1 * B.sheetWeight y) * (s y * (1 + -L * h y)))
      (hc.mul hg) (h1.mul (hs.mul h2)),
    rateAlong_mul X hc hg, rateAlong_mul X (v := fun y => s y * (1 + -L * h y)) h1 (hs.mul h2),
    rateAlong_mul X hs h2,
    rateAlong_add X (u := fun _ => (1 : ℝ)) (v := fun y => -1 * B.sheetWeight y)
      mdifferentiableAt_const (mdifferentiableAt_const.mul hc),
    rateAlong_add X (u := fun _ => (1 : ℝ)) (v := fun y => -L * h y)
      mdifferentiableAt_const (mdifferentiableAt_const.mul hh),
    rateAlong_mul X mdifferentiableAt_const hc, rateAlong_mul X mdifferentiableAt_const hh,
    rateAlong_const, rateAlong_const, rateAlong_const]
  ring

/-- With a large steepening the sheet lift increases along the base field next to the edge. -/
theorem exists_sheetLift_rate (hK : IsCompact {x | 0 ≤ h x}) :
    ∃ L : ℝ, ∃ δ > 0, ∀ x, 0 ≤ h x → h x < δ → δ ≤ rateAlong B.base (B.sheetLift L) x := by
  have hcH := contMDiff_rateAlong B.contMDiff_sheetHeight B.contMDiff_base
  have hcs := contMDiff_rateAlong B.contMDiff_sign B.contMDiff_base
  have hcw := contMDiff_rateAlong B.contMDiff_sheetWeight B.contMDiff_base
  set p : N → ℝ := fun x => B.sheetWeight x * rateAlong B.base B.sheetHeight x +
    (B.sheetHeight x - s x) * rateAlong B.base B.sheetWeight x +
    (1 + -1 * B.sheetWeight x) * rateAlong B.base s x with hp
  set q : N → ℝ := fun x => (1 + -1 * B.sheetWeight x) * s x ^ 2 with hq
  have hcp : Continuous p := ((B.contMDiff_sheetWeight.continuous.mul hcH.continuous).add
    ((B.contMDiff_sheetHeight.continuous.sub B.contMDiff_sign.continuous).mul hcw.continuous)).add
    ((continuous_const.add (continuous_const.mul B.contMDiff_sheetWeight.continuous)).mul
      hcs.continuous)
  have hcq : Continuous q :=
    (continuous_const.add (continuous_const.mul B.contMDiff_sheetWeight.continuous)).mul
      (B.contMDiff_sign.continuous.pow 2)
  have hK0 : IsCompact {x | h x = 0} := hK.of_isClosed_subset
    (isClosed_eq B.contMDiff_height.continuous continuous_const) fun x (hx : h x = 0) => hx.ge
  have hq0 : ∀ x ∈ {x | h x = 0}, 0 ≤ q x := fun x _ => by
    have : B.sheetWeight x ≤ 1 := smoothTransition.le_one _
    exact mul_nonneg (by linarith) (sq_nonneg _)
  obtain ⟨L, -, hL⟩ := exists_pos_add_mul hK0 hcp.continuousOn hcq.continuousOn hq0
    fun x (hx : h x = 0) hqx => by
    have hz2 := B.zone_mem.2
    show 0 < B.sheetWeight x * rateAlong B.base B.sheetHeight x +
      (B.sheetHeight x - s x) * rateAlong B.base B.sheetWeight x +
      (1 + -1 * B.sheetWeight x) * rateAlong B.base s x
    rcases le_or_gt (φ x).re ((2 * B.zone + 1) / 3) with ha | ha
    · obtain ⟨h1, h2⟩ := B.sheetWeight_of_re_le ha
      have hs0 : s x = 0 := by simpa [hq, h1] using hqx
      rw [h1, h2]
      simpa using B.sign_base x hx hs0
    · have hz : B.zone ≤ (φ x).re := by linarith
      obtain ⟨hg0, hg1⟩ := B.sheetHeight_edge x hx hz
      have hw0 : 0 ≤ B.sheetWeight x := smoothTransition.nonneg _
      have hw1 : B.sheetWeight x ≤ 1 := smoothTransition.le_one _
      by_cases hs0 : s x = 0
      · rw [hg1 hs0, hs0]
        rcases hw0.lt_or_eq with h0 | h0
        · linarith [mul_pos h0 hg0, mul_nonneg (show 0 ≤ 1 + -1 * B.sheetWeight x by linarith)
            (B.sign_base x hx hs0).le]
        · rw [← h0]; simpa using B.sign_base x hx hs0
      · have h1 : B.sheetWeight x = 1 := by
          have : 1 + -1 * B.sheetWeight x = 0 :=
            (mul_eq_zero.1 hqx).resolve_right (pow_ne_zero 2 hs0)
          linarith
        have h2 : rateAlong B.base B.sheetWeight x = 0 := by
          have hm : IsLocalMax smoothTransition
              (3 * ((φ x).re - (2 * B.zone + 1) / 3) / (1 - B.zone)) := by
            refine Eventually.of_forall fun y => ?_
            rw [show smoothTransition _ = B.sheetWeight x from rfl, h1]
            exact smoothTransition.le_one y
          rw [B.rate_sheetWeight, hm.deriv_eq_zero, zero_mul]
        rw [h1, h2]
        linarith
  -- spread to a neighbourhood of the edge
  rcases {x | 0 ≤ h x}.eq_empty_or_nonempty with he | hne
  · exact ⟨L, 1, one_pos, fun x hx => absurd (he ▸ (show x ∈ {x | 0 ≤ h x} from hx)) (by simp)⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne (B.contMDiff_height.continuous.max
    (contMDiff_rateAlong (B.contMDiff_sheetLift L) B.contMDiff_base).continuous).continuousOn
  refine ⟨L, max (h x₀) (rateAlong B.base (B.sheetLift L) x₀), ?_, fun x hx h1 => ?_⟩
  · rcases (show 0 ≤ h x₀ from hx₀).lt_or_eq with h0 | h0
    · exact lt_max_of_lt_left h0
    · refine lt_max_of_lt_right ?_
      have e : rateAlong B.base h x₀ = -s x₀ := by
        rcases le_or_gt B.zone (φ x₀).re with hz | hz
        · exact B.edge_base x₀ h0.le (h0 ▸ B.depth_pos) hz
        · have hg : 2 - 2 * (φ x₀).re ≠ 0 := by linarith [B.zone_mem.2]
          have := B.edge_base_mul x₀ h0.le (h0 ▸ B.depth_pos)
          rw [← h0, zero_mul, zero_mul, add_zero, ← mul_neg] at this
          exact mul_left_cancel₀ hg this
      have := hL x₀ h0.symm
      rw [B.rate_sheetLift, ← h0, e]
      simp only [hp, hq] at this
      linarith
  · have hm : max (h x₀) (rateAlong B.base (B.sheetLift L) x₀) ≤
        max (h x) (rateAlong B.base (B.sheetLift L) x) := hmin hx
    rcases le_max_iff.1 hm with h2 | h2
    · exact absurd h2 (not_le.2 h1)
    · exact h2

/-- Between the edges of a thin cut, with a narrow slab, there is a function that does not decrease
along the field, and increases except at the zeros of the slab, which lie deep. -/
theorem exists_lift (hK : IsCompact {x | 0 ≤ h x}) :
    ∃ δ > 0, ∃ ε₀ > 0, ∃ r₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ r ∈ Ioc 0 r₀, ∃ G : N → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G ∧ ∀ x ∈ B.between ε, 0 ≤ rateAlong (B.field r) G x ∧
        (rateAlong (B.field r) G x = 0 → δ ≤ h x ∧ x ∈ B.slabZeros r) := by
  obtain ⟨L, δ, hδ, hL⟩ := B.exists_sheetLift_rate hK
  obtain ⟨hz1, hz2⟩ := B.zone_mem
  set b := (B.zone + 2) / 3 with hb
  have hb2 : b < 1 := by linarith
  have hb0 : 1 / 2 < b := by linarith
  have hb3 : 0 < 1 - b ^ 2 := sub_pos.2 (pow_lt_one₀ (by linarith) hb2 two_ne_zero)
  obtain ⟨C, hC⟩ := hK.bddAbove_image
    (contMDiff_rateAlong B.contMDiff_sheetWeight B.contMDiff_base).continuous.abs.continuousOn
  set k := 1 / (2 * (1 - b)) with hk
  have hk0 : 0 < k := by rw [hk]; exact div_pos one_pos (by linarith)
  set C' := max C 0 + 1 with hC'
  have hC'0 : 0 < C' := by positivity
  set ν := δ / (2 * (k * C')) with hν
  have hν0 : 0 < ν := by positivity
  set ε₀ := δ * (2 - 2 * b) / 2 with hε₀
  have hε0 : 0 < ε₀ := by rw [hε₀]; exact div_pos (mul_pos hδ (by linarith)) two_pos
  set r₀ := min (1 / 2) (Real.sqrt (1 - b ^ 2) / 10) with hr₀
  have hr0 : 0 < r₀ := lt_min (by norm_num) (by have := Real.sqrt_pos.2 hb3; positivity)
  refine ⟨δ, hδ, ε₀, hε0, r₀, hr0, fun ε hε r hr => ?_⟩
  have hr' : r ≠ 0 := hr.1.ne'
  have hrb : (10 * r) ^ 2 ≤ 1 - b ^ 2 := by
    rw [← Real.sq_sqrt hb3.le]
    have := hr.2.trans (min_le_right _ _)
    exact pow_le_pow_left₀ (by linarith [hr.1]) (by linarith) 2
  have hm : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => SlabAngle.edgeFactor r (φ y) :=
    (SlabAngle.contDiff_edgeFactor hr').contMDiff.comp B.contMDiff_map
  refine ⟨fun y => B.sheetLift L y + ν * (B.sheetWeight y * SlabAngle.edgeFactor r (φ y)),
    (B.contMDiff_sheetLift L).add (contMDiff_const.mul (B.contMDiff_sheetWeight.mul hm)),
    fun x hx => ?_⟩
  obtain ⟨hx0, hxε⟩ := hx
  rw [B.gauge_eq hx0] at hxε
  have hc1 := B.contMDiff_sheetWeight.mdifferentiable (by simp) x
  have hm1 := hm.mdifferentiable (by simp) x
  have hG : rateAlong (B.field r) (fun y => B.sheetLift L y +
      ν * (B.sheetWeight y * SlabAngle.edgeFactor r (φ y))) x =
      rateAlong (B.field r) (B.sheetLift L) x + ν *
        (B.sheetWeight x * rateAlong (B.field r) (fun y => SlabAngle.edgeFactor r (φ y)) x +
          SlabAngle.edgeFactor r (φ x) * rateAlong (B.field r) B.sheetWeight x) := by
    rw [rateAlong_add _ (v := fun y => ν * (B.sheetWeight y * SlabAngle.edgeFactor r (φ y)))
        ((B.contMDiff_sheetLift L).mdifferentiable (by simp) x)
        (mdifferentiableAt_const.mul (hc1.mul hm1)),
      rateAlong_mul _ (v := fun y => B.sheetWeight y * SlabAngle.edgeFactor r (φ y))
        mdifferentiableAt_const (hc1.mul hm1),
      rateAlong_mul _ hc1 hm1, rateAlong_const]
    ring
  rw [hG]
  rcases lt_or_ge (φ x).re b with hxb | hxb
  · -- away from the sheet: the height is small
    have hhδ : h x < δ := by
      have h1 : (2 - 2 * b) * h x ≤ (2 - 2 * (φ x).re) * h x :=
        mul_le_mul_of_nonneg_right (by linarith) hx0
      have h2 : (2 - 2 * b) * h x < (2 - 2 * b) * δ := by
        linarith [hε.2, mul_pos hδ (show 0 < 2 - 2 * b by linarith)]
      exact lt_of_mul_lt_mul_left h2 (by linarith)
    have hp := hL x hx0 hhδ
    have hcirc := (B.re_sq_add_im_sq hx0).self_of_nhds
    have h5 : (φ x).re < 1 / 4 ∨ (φ x).re ≠ -1 ∧ 5 ≤ |SlabAngle.slope r (φ x)| :=
      (lt_or_ge (φ x).re (1 / 4)).imp_right fun h4 =>
        ⟨by linarith, SlabAngle.five_le_abs_slope hcirc hr.1 hxb.le (by linarith) hrb⟩
    have hsh := SlabAngle.speedShift_outer (r := r) (h5.imp le_of_lt fun h => h.2)
    have e1 : ∀ u, rateAlong (B.field r) u x = rateAlong B.base u x := fun u => by
      rw [B.rate_field, hsh, zero_mul, add_zero]
    have hq : -(k * C') ≤ B.sheetWeight x *
        rateAlong (B.field r) (fun y => SlabAngle.edgeFactor r (φ y)) x +
        SlabAngle.edgeFactor r (φ x) * rateAlong (B.field r) B.sheetWeight x := by
      have hmk : |SlabAngle.edgeFactor r (φ x)| ≤ k := by
        have hg : 0 < 2 * (1 - (φ x).re) := by linarith
        rw [SlabAngle.edgeFactor_outer hcirc hr' (h5.imp le_of_lt fun h => by linarith [h.2]),
          abs_div, abs_neg, abs_of_pos hg, hk]
        exact div_le_div₀ zero_le_one (B.abs_re_le hx0).2 (by linarith) (by linarith)
      have hdc : |rateAlong (B.field r) B.sheetWeight x| ≤ C' := by
        rw [e1]
        have : |rateAlong B.base B.sheetWeight x| ≤ C :=
          hC (mem_image_of_mem _ (show x ∈ {x | 0 ≤ h x} from hx0))
        linarith [le_max_left C 0]
      have h1 : |SlabAngle.edgeFactor r (φ x) * rateAlong (B.field r) B.sheetWeight x| ≤
          k * C' := by
        rw [abs_mul]; exact mul_le_mul hmk hdc (abs_nonneg _) hk0.le
      have h2 : 0 ≤ B.sheetWeight x *
          rateAlong (B.field r) (fun y => SlabAngle.edgeFactor r (φ y)) x := by
        rcases le_or_gt (φ x).re ((2 * B.zone + 1) / 3) with ha | ha
        · rw [(B.sheetWeight_of_re_le ha).1, zero_mul]
        · exact mul_nonneg (smoothTransition.nonneg _)
            (B.rate_edgeFactor_nonneg hr.1 hx0 (by linarith))
      linarith [(abs_le.1 h1).1]
    have hνk : ν * (k * C') = δ / 2 := by rw [hν]; field_simp
    have hpos : 0 < rateAlong (B.field r) (B.sheetLift L) x + ν *
        (B.sheetWeight x * rateAlong (B.field r) (fun y => SlabAngle.edgeFactor r (φ y)) x +
          SlabAngle.edgeFactor r (φ x) * rateAlong (B.field r) B.sheetWeight x) := by
      rw [e1 (B.sheetLift L)]
      have h3 := mul_le_mul_of_nonneg_left hq hν0.le
      rw [mul_neg, hνk] at h3
      linarith
    exact ⟨hpos.le, fun h0 => absurd h0 hpos.ne'⟩
  · -- next to the sheet the lift is the height of the sheet
    have hz : B.zone ≤ (φ x).re := by linarith
    obtain ⟨hw1, hw2⟩ := B.sheetWeight_of_le_re hxb
    have e0 : rateAlong (B.field r) (B.sheetLift L) x = rateAlong B.base B.sheetHeight x := by
      rw [B.rate_sheetLift, hw1, hw2, B.rate_field, B.sheetHeight_across x hx0 hz]
      ring
    have e2 : rateAlong B.base (B.sheetLift L) x = rateAlong B.base B.sheetHeight x := by
      rw [B.rate_sheetLift, hw1, hw2]; ring
    rw [e0, hw1, hw2, one_mul, mul_zero, add_zero]
    have hg := B.sheetHeight_base x hx0 hz
    have hd := B.rate_edgeFactor_nonneg hr.1 hx0 hz
    refine ⟨add_nonneg hg (mul_nonneg hν0.le hd), fun h0 => ?_⟩
    have hg0 : rateAlong B.base B.sheetHeight x = 0 := by nlinarith
    have hd0 : rateAlong (B.field r) (fun y => SlabAngle.edgeFactor r (φ y)) x = 0 := by
      nlinarith
    have hδx : δ ≤ h x := by
      by_contra hlt
      linarith [hL x hx0 (not_le.1 hlt)]
    refine ⟨hδx, hδ.trans_le hδx, hz, hg0, ?_⟩
    by_contra hne
    rw [B.rateAlong_edgeFactor_inner _ hr' hx0 (by linarith), B.turn_field, B.turn_base x hx0 hz,
      B.turn_across x hx0 hz, mul_one] at hd0
    have hp := SlabAngle.deriv_inner_pos hr.1 (w := φ x) (by linarith) hne
    have h1 : 0 < 1 + (φ x).re := by linarith
    have hfac : deriv SlabProfile.barrier (SlabAngle.slope r (φ x)) *
        (2 * (1 / 2 + SlabAngle.speedShift r (φ x)) / (r * (1 + (φ x).re))) / r =
        deriv SlabProfile.barrier (SlabAngle.slope r (φ x)) *
          (1 / 2 + SlabAngle.speedShift r (φ x)) * (2 / (r ^ 2 * (1 + (φ x).re))) := by
      field_simp
    rw [hfac] at hd0
    have := mul_pos hp (show 0 < 2 / (r ^ 2 * (1 + (φ x).re)) by positivity)
    linarith

end Canon.Sutured.BetweenData
