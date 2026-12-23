/-
One linear move of barycentric coordinates.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.Cut
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# One linear move of barycentric coordinates

* `DefectTQFT.Linear.areJoined_of_circuit`: the coordinates of the two sides of a linear move are
  joined by deformations and one exchange.
-/

open Set Filter Topology Module Manifold
open scoped ContDiff NNReal

noncomputable section

namespace DefectTQFT.Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Outside the points between the two sides nothing is cut out. -/
theorem cut_eq_bot {bot top : E → ℝ} (φ : E → ℝ) {z : E} (hz : top z ≤ bot z) :
    cut bot top φ z = bot z :=
  max_eq_left ((min_le_left _ _).trans hz)

namespace IsSide

variable {p : Fin N → E} {Q : Finset (Fin N)} {c : Fin N → ℝ} {a : Fin N → E →L[ℝ] ℝ}
  {bot top : E → ℝ} {F : E → Fin N → ℝ} (h : IsSide p Q c a bot top F) {U : Set E}

include h

theorem bot_centre_neg : bot (centre p Q) < 0 := by
  obtain ⟨i, hi, hi₀⟩ := h.isEnd_bot.exists_eq_zero (centre p Q)
  rw [weight_centre ((h.ne_zero_iff i).1 hi.ne')] at hi₀
  have := inv_pos.2 h.card_pos
  by_contra! hn
  nlinarith [mul_nonneg hn hi.le]

theorem top_centre_pos : 0 < top (centre p Q) := by
  obtain ⟨i, hi, hi₀⟩ := h.isEnd_top.exists_eq_zero (centre p Q)
  simp only [Pi.neg_apply, neg_mul_neg] at hi hi₀
  rw [weight_centre ((h.ne_zero_iff i).1 (by linarith))] at hi₀
  have := inv_pos.2 h.card_pos
  by_contra! hn
  nlinarith [mul_nonneg_of_nonpos_of_nonpos hn (by linarith : c i ≤ 0)]

theorem isLipschitzAt_between {φ : E → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) {x : E}
    (hx : bot x ≤ top x) : IsLipschitzAt 𝓘(ℝ, E) (between F c bot (cut bot top φ)) x := by
  obtain ⟨K₁, h₁⟩ := h.exists_lipschitzWith_bot
  obtain ⟨K₂, h₂⟩ := h.exists_lipschitzWith_top
  obtain ⟨C, s, hs, hC⟩ := isLipschitzAt_iff.1 (h.isLipschitzAt x hx)
  have h₃ := (ContinuousLinearMap.toSpanSingleton ℝ c).lipschitz.comp
    ((h₁.max (h₂.min hφ)).sub h₁)
  exact isLipschitzAt_iff.2 ⟨_, s, hs, hC.add h₃.lipschitzOnWith⟩

/-- Cuts at nearly the same height are deformations of each other, unless the height zero at the
centre is between them. -/
theorem isDeformation {φ₁ φ₂ : E → ℝ} {K : ℝ≥0} (h₁ : LipschitzWith K φ₁)
    (h₂ : LipschitzWith K φ₂) (hδ : ∀ x i, Q.card * (|φ₁ x - φ₂ x| * |c i|) < 1)
    (hK : ∀ e : Fin N → ℝ, e ≠ 0 → (∀ i ∉ Q, e i = 0) → (∃ i ∈ Q, e i = 0) →
      K * ‖∑ i, e i • p i‖ * |∑ i, e i * c i| <
        ∑ i, e i ^ 2 - (∑ i, e i * c i) ^ 2 / ∑ i, c i ^ 2)
    (hφ : 0 < φ₁ (centre p Q) * φ₂ (centre p Q)) (hU : {z | bot z ≤ top z} ⊆ U) :
    IsDeformation 𝓘(ℝ, E) U (between F c bot (cut bot top φ₁))
      (between F c bot (cut bot top φ₂)) := by
  refine ⟨_, hU, h.isCompact, fun x hx => ?_, fun x hx => ⟨h.isLipschitzAt_between h₁ hx,
    h.isLipschitzAt_between h₂ hx, fun s hs => ?_⟩⟩
  · have : top x ≤ bot x := le_of_not_ge hx
    simp [between, cut_eq_bot _ this]
  · have h₃ := h.isIndependentAt h₁ h₂ hx (hδ x) hK hs ?_
    · convert h₃ using 1
      funext z i
      simp only [between, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · refine or_iff_not_imp_left.2 fun hne => ?_
      obtain rfl := not_not.1 hne
      have hb := h.bot_centre_neg
      have ht := h.top_centre_pos
      have hpos : ∀ φ : E → ℝ, 0 < φ (centre p Q) → 0 < cut bot top φ (centre p Q) := fun φ hφ =>
        lt_max_of_lt_right (lt_min ht hφ)
      have hneg : ∀ φ : E → ℝ, φ (centre p Q) < 0 → cut bot top φ (centre p Q) < 0 := fun φ hφ =>
        max_lt hb (min_lt_of_right_lt hφ)
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hφ with ⟨h₄, h₅⟩ | ⟨h₄, h₅⟩
      · have h₆ := hpos _ h₄
        have h₇ := hpos _ h₅
        rcases hs.1.eq_or_lt with rfl | hs₀
        · simpa using h₆.ne'
        · have := mul_pos hs₀ h₇
          have := mul_nonneg (sub_nonneg.2 hs.2) h₆.le
          linarith
      · have h₆ := hneg _ h₄
        have h₇ := hneg _ h₅
        rcases hs.1.eq_or_lt with rfl | hs₀
        · simpa using h₆.ne
        · have := mul_neg_of_pos_of_neg hs₀ h₇
          have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs.2) h₆.le
          linarith

/-- Cuts at constant heights of one sign are joined by deformations. -/
theorem areJoined_const (hU : {z | bot z ≤ top z} ⊆ U) {t t' : ℝ} (ht : 0 < t * t') :
    AreJoined 𝓘(ℝ, E) U (between F c bot (cut bot top fun _ => t))
      (between F c bot (cut bot top fun _ => t')) := by
  obtain ⟨K₀, hK₀, hK⟩ := h.toIsDual.toIsRelation.exists_bound
  have key : ∀ s : Set ℝ, IsPreconnected s → (∀ t ∈ s, ∀ t' ∈ s, 0 < t * t') → ∀ t ∈ s, ∀ t' ∈ s,
      AreJoined 𝓘(ℝ, E) U (between F c bot (cut bot top fun _ => t))
        (between F c bot (cut bot top fun _ => t')) := by
    intro s hs hpos t ht t' ht'
    refine hs.induction₂ (fun t t' => AreJoined 𝓘(ℝ, E) U (between F c bot (cut bot top fun _ => t))
      (between F c bot (cut bot top fun _ => t'))) (fun t ht => ?_)
      (fun _ _ _ _ _ _ => .trans _ _ _) (fun _ _ _ _ => .symm _ _) ht ht'
    have h₁ : ∀ᶠ t' in 𝓝 t, ∀ i, Q.card * (|t - t'| * |c i|) < 1 := by
      refine eventually_all.2 fun i => ?_
      have : Continuous fun t' => Q.card * (|t - t'| * |c i|) := by fun_prop
      refine (this.tendsto t).eventually_lt_const ?_
      simp
    filter_upwards [nhdsWithin_le_nhds h₁, self_mem_nhdsWithin] with t' h₂ ht'
    exact .rel _ _ (.inl (h.isDeformation (K := 0) (.const t) (.const t') (fun _ => h₂)
      (hK 0 le_rfl hK₀.le) (hpos t ht t' ht') hU))
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos ht with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact key (Ioi 0) isPreconnected_Ioi (fun _ h _ h' => mul_pos h h') t h₁ t' h₂
  · exact key (Iio 0) isPreconnected_Iio (fun _ h _ h' => mul_pos_of_neg_of_neg h h') t h₁ t' h₂

/-- The height zero at the centre is passed by an exchange. -/
theorem exists_areJoined [FiniteDimensional ℝ E] (hU : {z | bot z ≤ top z} ⊆ U) :
    ∃ t > (0 : ℝ), AreJoined 𝓘(ℝ, E) U (between F c bot (cut bot top fun _ => t))
      (between F c bot (cut bot top fun _ => -t)) := by
  obtain ⟨K₀, hK₀, hK⟩ := h.toIsDual.toIsRelation.exists_bound
  set y := centre p Q with hy
  have hb := h.bot_centre_neg
  have ht := h.top_centre_pos
  obtain ⟨d, hd, hdb, hdt⟩ : ∃ d > (0 : ℝ), bot y < -d ∧ d < top y :=
    ⟨min (-bot y) (top y) / 2, half_pos (lt_min (neg_pos.2 hb) ht),
      by linarith [min_le_left (-bot y) (top y)], by linarith [min_le_right (-bot y) (top y)]⟩
  have hV : ∀ᶠ z in 𝓝 y, bot z < -d ∧ d < top z :=
    (h.continuous_bot.continuousAt.eventually_lt_const hdb).and
      (h.continuous_top.continuousAt.eventually_const_lt hdt)
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hV
  let χ : ContDiffBump y := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hχV : ∀ z ∈ tsupport χ, bot z < -d ∧ d < top z := fun z hz =>
    hrV (by rwa [χ.tsupport_eq] at hz)
  obtain ⟨L, hL⟩ := (χ.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport χ.hasCompactSupport
    one_ne_zero
  -- a small height
  obtain ⟨t, ht₀, htd, htK, htc⟩ : ∃ t > (0 : ℝ), t < d ∧ 2 * t * L < K₀ ∧
      ∀ i, Q.card * (2 * t * |c i|) < 1 := by
    have h₁ : ∀ᶠ t : ℝ in 𝓝 0, t < d := eventually_lt_nhds hd
    have h₂ : ∀ᶠ t : ℝ in 𝓝 0, 2 * t * L < K₀ := by
      have : Continuous fun t : ℝ => 2 * t * L := by fun_prop
      exact (this.tendsto 0).eventually_lt_const (by simpa using hK₀)
    have h₃ : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, Q.card * (2 * t * |c i|) < 1 := by
      refine eventually_all.2 fun i => ?_
      have : Continuous fun t : ℝ => Q.card * (2 * t * |c i|) := by fun_prop
      exact (this.tendsto 0).eventually_lt_const (by simp)
    have h₄ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ⟨⟨h₅, h₆⟩, h₇⟩, h₈⟩ :=
      ((((h₁.and h₂).and h₃).filter_mono nhdsWithin_le_nhds).and h₄).exists
    exact ⟨t, h₈, h₅, h₆, h₇⟩
  -- the height is lowered near the centre
  let φ : ℝ → E → ℝ := fun s z => t - 2 * t * s * χ z
  let K : ℝ≥0 := ⟨2 * t * L, by positivity⟩
  have hKt : (K : ℝ) = 2 * t * L := rfl
  have hφ : ∀ s ∈ Icc (0 : ℝ) 1, LipschitzWith K (φ s) := fun s hs =>
    LipschitzWith.of_dist_le_mul fun z z' => by
      have h₁ := hL.dist_le_mul z z'
      rw [Real.dist_eq] at h₁ ⊢
      have h₂ : φ s z - φ s z' = -(2 * t * s * (χ z - χ z')) := by simp only [φ]; ring
      rw [h₂, abs_neg, abs_mul, abs_of_nonneg (by have := hs.1; positivity)]
      calc 2 * t * s * |χ z - χ z'| ≤ 2 * t * 1 * (L * dist z z') := by
            gcongr
            exact hs.2
        _ = K * dist z z' := by rw [hKt]; ring
  have hcut : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ tsupport χ, cut bot top (φ s) z = φ s z := by
    intro s hs z hz
    have h₁ := hχV z hz
    have h₂ : 0 ≤ s * χ z := mul_nonneg hs.1 χ.nonneg
    have h₃ : s * χ z ≤ 1 := mul_le_one₀ hs.2 χ.nonneg χ.le_one
    rw [cut, min_eq_right, max_eq_right]
    · simp only [φ]; nlinarith
    · simp only [φ]; nlinarith
  have hφ₀ : φ 0 = fun _ => t := by simp [φ]
  have hbetween : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, between F c bot (cut bot top (φ s)) z =
      between F c bot (cut bot top fun _ => t) z + (s * χ z) • (-(2 * t)) • c := fun s hs z => by
    by_cases hz : z ∈ tsupport χ
    · rw [between, between, hcut s hs z hz, ← hφ₀, hcut 0 (left_mem_Icc.2 zero_le_one) z hz]
      funext i
      simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · have h₁ : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [between, cut, φ, h₁]
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hχy : χ y = 1 := χ.eventuallyEq_one.eq_of_nhds
  have hsub : ∀ z ∈ tsupport χ, bot z ≤ top z := fun z hz => by
    have := hχV z hz
    linarith
  have hyχ : y ∈ tsupport χ := subset_tsupport _ (by simp [hχy])
  have hFt : ∀ z ∈ tsupport χ, ∀ i, between F c bot (cut bot top fun _ => t) z i =
      weight p Q a z i + t * c i := fun z hz i => by
    have h₁ := hcut 0 h01 z hz
    rw [hφ₀] at h₁
    rw [between, h₁, h.eq z (hsub z hz)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hK₁ := hK K K.2 (hKt.trans_lt htK).le
  have hexch : IsExchangeAt 𝓘(ℝ, E) U (between F c bot (cut bot top fun _ => t))
      (between F c bot (cut bot top (φ 1))) y id Q ((-(2 * t)) • c) a χ (1 / 2) :=
    { mem := hU (hsub y hyχ)
      isLocalDiffeomorphAt := (Diffeomorph.refl 𝓘(ℝ, E) E ∞).isLocalDiffeomorph y
      card_eq := h.card_eq
      ne_zero_iff := fun i => by
        rw [← h.ne_zero_iff, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff, and_iff_right]
        linarith
      sum_eq_zero := by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h.sum_eq_zero, mul_zero]
      sum_smul_eq_zero := by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, h.sum_smul_apply,
          smul_zero]
      affineIndependent := h.affineIndependent_apply
      eventually_eq := by
        have : tsupport χ ∈ 𝓝 y := by
          rw [χ.tsupport_eq]
          exact Metric.closedBall_mem_nhds _ χ.rOut_pos
        filter_upwards [this] with z hz i _
        rw [hFt z hz, hFt y hyχ]
        simp only [weight, id, map_sub]
        ring
      contMDiff := χ.contDiff.contMDiff
      eventually_one := χ.eventuallyEq_one
      isCompact := χ.hasCompactSupport
      subset := fun z hz => hU (hsub z hz)
      eq_add := by
        funext z
        rw [hbetween 1 h11 z, one_mul]
      mem_Ioo := ⟨by norm_num, by norm_num⟩
      largest := fun i hi j => by
        rw [hFt y hyχ, hFt y hyχ, weight_centre hi]
        simp only [Pi.smul_apply, smul_eq_mul]
        by_cases hj : j ∈ Q
        · rw [weight_centre hj]
          linarith
        · rw [h.weight_of_notMem _ hj]
          have := inv_pos.2 h.card_pos
          linarith
      lt_of_notMem := fun i hi j hj => by
        rw [hFt y hyχ, hFt y hyχ, weight_centre hi, h.weight_of_notMem _ hj, h.eq_zero hj]
        simp only [Pi.smul_apply, smul_eq_mul]
        have := inv_pos.2 h.card_pos
        linarith
      isLipschitzAt := fun z hz => h.isLipschitzAt_between (K := 0) (.const t) (hsub z hz)
      isIndependentAt := fun z hz s hs hne => by
        have h₁ := h.isIndependentAt (hφ s hs) (hφ s hs) (hsub z hz) (by simp) hK₁ h01 (by
          by_cases hzy : z = y
          · have h₂ : cut bot top (φ s) z = t * (1 - 2 * s) := by
              rw [hcut s hs z hz]
              simp only [φ, hzy, hχy]
              ring
            have h₃ := hne.resolve_left fun h => h hzy
            simp only [sub_zero, one_mul, zero_mul, add_zero, h₂]
            exact .inr (mul_ne_zero ht₀.ne' fun h₄ => h₃ (by linarith))
          · exact .inl hzy)
        convert h₁ using 1
        funext w
        rw [← hbetween s hs w]
        simp [between] }
  refine ⟨t, ht₀, .trans _ _ _ (.rel _ _ (.inr ⟨_, _, _, _, _, _, _, hexch⟩))
    (.rel _ _ (.inl (h.isDeformation (hφ 1 h11) ?_ (fun z i => ?_) hK₁ ?_ hU)))⟩
  · exact (LipschitzWith.const (-t)).weaken zero_le
  · have h₁ : φ 1 z - -t = 2 * t * (1 - χ z) := by simp only [φ]; ring
    rw [h₁, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 χ.le_one))]
    refine lt_of_le_of_lt ?_ (htc i)
    have h₂ : 2 * t * (1 - χ z) ≤ 2 * t :=
      mul_le_of_le_one_right (by positivity) (sub_le_self _ χ.nonneg)
    gcongr
  · have h₁ : φ 1 (centre p Q) = -t := by simp only [φ, ← hy, hχy]; ring
    rw [h₁]
    nlinarith

end IsSide

/-- **One linear move.**  The `n + 2` points `p i`, `i ∈ Q`, have one relation `c`.  On their convex
hull `F` are the coordinates of one side of the boundary of the simplex `Q`, and `F'` those of the
other. -/
theorem areJoined_of_circuit [FiniteDimensional ℝ E] {p : Fin N → E} {F F' : E → Fin N → ℝ}
    {Q : Finset (Fin N)} {c : Fin N → ℝ} (hQ : Q.card = finrank ℝ E + 2)
    (hc : ∀ i, c i ≠ 0 ↔ i ∈ Q) (hc₀ : ∑ i, c i = 0) (hcp : ∑ i, c i • p i = 0)
    (hi : ∀ i ∈ Q, AffineIndependent ℝ fun j : Q.erase i => p j)
    (hv : ∀ z ∈ convexHull ℝ (p '' Q), HasVerticesAt p F z ∧ IsLipschitzAt 𝓘(ℝ, E) F z)
    (hF : ∀ z ∈ convexHull ℝ (p '' Q), IsWeighted p Q z (F z) ∧ ∃ i, 0 < c i ∧ F z i = 0)
    (hF' : ∀ z ∈ convexHull ℝ (p '' Q), IsWeighted p Q z (F' z) ∧ ∃ i, c i < 0 ∧ F' z i = 0)
    (heq : ∀ z ∉ convexHull ℝ (p '' Q), F' z = F z) {U : Set E} (hU : convexHull ℝ (p '' Q) ⊆ U) :
    AreJoined 𝓘(ℝ, E) U F F' := by
  have hrel : IsRelation p Q c := ⟨hQ, hc, hc₀, hcp, hi⟩
  obtain ⟨a, ha₁, ha₂, ha₃, ha₄⟩ := hrel.exists_dual
  have hd : IsDual p Q c a := { hrel with
    apply_eq_zero := ha₁, sum_apply := ha₂, sum_smul_apply := ha₃, sum_apply_smul := ha₄ }
  set C := convexHull ℝ (p '' Q) with hC
  have hCc : IsCompact C := (Q.finite_toSet.image p).isCompact_convexHull ℝ
  obtain ⟨k, hk⟩ := hrel.nonempty
  have hck := (hc k).2 hk
  have hpos : ∃ i, 0 < c i := by
    obtain ⟨i, -, hi⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero c hc₀
      ⟨k, Finset.mem_univ k, hck⟩
    exact ⟨i, hi⟩
  have hneg : ∃ i, 0 < (-c) i := by
    obtain ⟨i, -, hi⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero (s := Finset.univ) (-c)
      (by simp [hc₀]) ⟨k, Finset.mem_univ k, neg_ne_zero.2 hck⟩
    exact ⟨i, hi⟩
  have hm : ∀ i, ∃ K, LipschitzWith K fun z => weight p Q a z i := fun i => by
    refine ⟨‖a i‖₊, LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
    rw [Real.dist_eq, weight, weight, add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right,
      dist_eq_norm, ← Real.norm_eq_abs]
    exact (a i).le_opNorm _
  obtain ⟨bot, hbL, hb⟩ := exists_isEnd hm hpos
  obtain ⟨top', ⟨K', htL⟩, ht'⟩ := exists_isEnd hm hneg
  obtain ⟨top, rfl⟩ : ∃ top, top' = -top := ⟨-top', (neg_neg _).symm⟩
  have htL' : ∃ K, LipschitzWith K top := ⟨K', by simpa using htL.neg⟩
  -- the coordinates on the convex hull
  have hFz : ∀ z ∈ C, F z = weight p Q a z + bot z • c ∧ F' z = weight p Q a z + top z • c ∧
      bot z ≤ top z := fun z hz => by
    obtain ⟨h₁, i, hi, hi₀⟩ := hF z hz
    obtain ⟨h₂, j, hj, hj₀⟩ := hF' z hz
    obtain ⟨r, hr⟩ := hd.exists_eq_add h₁.eq_zero h₁.sum_eq_one h₁.sum_smul
    obtain ⟨r', hr'⟩ := hd.exists_eq_add h₂.eq_zero h₂.sum_eq_one h₂.sum_smul
    have h₃ : ∀ i, F z i = weight p Q a z i + r * c i := fun i => by rw [hr]; simp
    have h₄ : ∀ i, F' z i = weight p Q a z i + r' * c i := fun i => by rw [hr']; simp
    have h₅ : r = bot z := by
      obtain ⟨l, hl, hl₀⟩ := hb.exists_eq_zero z
      have h₅ := h₁.nonneg l
      have h₆ := hb.nonneg z i hi
      rw [h₃] at h₅ hi₀
      apply le_antisymm
      · exact le_of_mul_le_mul_right (by linarith) hi
      · exact le_of_mul_le_mul_right (by linarith) hl
    have h₆ : r' = top z := by
      obtain ⟨l, hl, hl₀⟩ := ht'.exists_eq_zero z
      have h₆ := h₂.nonneg l
      have h₇ := ht'.nonneg z j (by simpa using hj)
      rw [h₄] at h₆ hj₀
      simp only [Pi.neg_apply, neg_mul_neg] at hl hl₀ h₇
      apply le_antisymm
      · exact le_of_mul_le_mul_right (by linarith) hl
      · exact le_of_mul_le_mul_right (by linarith) (neg_pos.2 hj)
    refine ⟨by rw [hr, h₅], by rw [hr', h₆], ?_⟩
    have h₇ := h₂.nonneg i
    rw [h₄] at h₇
    rw [h₃] at hi₀
    rw [← h₅, ← h₆]
    exact le_of_mul_le_mul_right (by linarith) hi
  have hCz : {z | bot z ≤ top z} = C := by
    refine Subset.antisymm (fun z (hz : bot z ≤ top z) => ?_) fun z hz => (hFz z hz).2.2
    refine IsWeighted.mem_convexHull (y := weight p Q a z + bot z • c)
      ⟨fun i => ?_, ?_, fun i hi => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases lt_trichotomy (c i) 0 with h | h | h
      · have := ht'.nonneg z i (by simpa using h)
        simp only [Pi.neg_apply, neg_mul_neg] at this
        nlinarith
      · rw [h, mul_zero, add_zero, hd.weight_of_notMem z fun hi => (hc i).2 hi h]
      · exact hb.nonneg z i h
    · simp [Finset.sum_add_distrib, hd.sum_weight, ← Finset.mul_sum, hc₀]
    · simp [hd.weight_of_notMem z hi, hrel.eq_zero hi]
    · simp [add_smul, Finset.sum_add_distrib, hd.sum_weight_smul, mul_smul, ← Finset.smul_sum, hcp]
  have hmem : ∀ {z}, bot z ≤ top z → z ∈ C := fun {z} hz => hCz.subset hz
  have h : IsSide p Q c a bot top F := { hd with
    isEnd_bot := hb
    isEnd_top := ht'
    exists_lipschitzWith_bot := hbL
    exists_lipschitzWith_top := htL'
    isCompact := hCz ▸ hCc
    eq := fun z hz => (hFz z (hmem hz)).1
    hasVerticesAt := fun z hz => (hv z (hmem hz)).1
    isLipschitzAt := fun z hz => (hv z (hmem hz)).2 }
  obtain ⟨R₁, hR₁⟩ := hCc.exists_bound_of_continuousOn h.continuous_bot.continuousOn
  obtain ⟨R₂, hR₂⟩ := hCc.exists_bound_of_continuousOn h.continuous_top.continuousOn
  set R := max (max R₁ R₂) 1 with hR
  have hR₀ : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have h₁ : between F c bot (cut bot top fun _ => -R) = F := funext fun z => by
    have : cut bot top (fun _ => -R) z = bot z := by
      by_cases hz : z ∈ C
      · have h₁ := (abs_le.1 (hR₁ z hz)).1
        have h₂ : R₁ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
        exact max_eq_left ((min_le_right _ _).trans (by linarith))
      · exact cut_eq_bot _ (le_of_not_ge fun h => hz (hmem h))
    rw [between, this, sub_self, zero_smul, add_zero]
  have h₂ : between F c bot (cut bot top fun _ => R) = F' := funext fun z => by
    by_cases hz : z ∈ C
    · have h₁ := (abs_le.1 (hR₂ z hz)).2
      have h₂ : R₂ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
      obtain ⟨h₃, h₄, h₅⟩ := hFz z hz
      have : cut bot top (fun _ => R) z = top z := by
        rw [cut, min_eq_left (by linarith), max_eq_right h₅]
      rw [between, this, h₃, h₄, sub_smul]
      abel
    · rw [between, cut_eq_bot _ (le_of_not_ge fun h => hz (hmem h)), sub_self, zero_smul, add_zero,
        heq z hz]
  have hU' : {z | bot z ≤ top z} ⊆ U := hCz.trans_subset hU
  obtain ⟨t, ht, h₃⟩ := h.exists_areJoined hU'
  rw [← h₁, ← h₂]
  exact .symm _ _ (.trans _ _ _ (h.areJoined_const hU' (mul_pos hR₀ ht)) (.trans _ _ _ h₃
    (h.areJoined_const hU' (mul_pos_of_neg_of_neg (neg_neg_of_pos ht) (neg_neg_of_pos hR₀)))))

end DefectTQFT.Linear
