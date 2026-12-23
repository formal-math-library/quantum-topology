/-
The turned collars of the circles of the corners.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Fins
import Canon.Lemmas.DiscEmbedding.Proofs.Good.RimTwist
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Shrink

/-!
# Collars on the circles of the corners

However often a collar turns round the circle of a corner, near the circle it meets the discs in
the circle only: along the row it leaves the disc normally, inside the corner it is off both
sheets, and where the circle touches a sheet the eighth turn of the normal coordinate keeps it off
that sheet.  The collar which does not turn leaves the filled corner outwards.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.eventually_turnCircle_notMem`: off the discs.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.eventually_circle_notMem`: off the filled corners.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

open PairTube

/-- At a quarter turn the eighth turn is not real. -/
theorem im_conj_cornerPhase_mul_ne_zero {θ : ℝ} {k : ℤ} (h : 4 * θ = k) :
    ((starRingEnd ℂ) cornerPhase * circlePoint θ).im ≠ 0 := fun h0 => by
  set z := (starRingEnd ℂ) cornerPhase * circlePoint θ
  have hk : circlePoint (4 * θ) = 1 := circlePoint_eq_one_iff.2 ⟨k, h⟩
  have hζ : cornerPhase ^ 4 = -1 := by
    rw [cornerPhase, ← exp_nat_mul, show ((4 : ℕ) : ℂ) * ((Real.pi / 4 : ℝ) * I) =
      (Real.pi : ℂ) * I by push_cast; ring, exp_pi_mul_I]
  have h4 : z ^ 4 = -1 := by
    rw [mul_pow, ← map_pow, hζ, map_neg, map_one, neg_one_mul,
      show circlePoint θ ^ 4 = circlePoint (4 * θ) by
        rw [circlePoint, circlePoint, ← exp_nat_mul]; push_cast; ring_nf, hk]
  have hz : z = (z.re : ℂ) := Complex.ext rfl (by simp [h0])
  rw [hz, ← ofReal_pow, ← ofReal_one, ← ofReal_neg, ofReal_inj] at h4
  nlinarith [sq_nonneg (z.re ^ 2)]

/-- Before the place `1 / 3` the height of the corner over the second sheet. -/
theorem im_cornerModel_fst (b : Bool) (t : ℝ) {p : ℂ × ℂ} (hp : p.1.re ≤ 1 / 3) :
    (cornerModel b t p).1.im = -(signValue b * p.2.im) := by
  simp [cornerModel, cornerAngle, cornerTurn_of_le (show p.1.re ≤ 9 / 8 by linarith),
    Real.smoothTransition.zero_of_nonpos (show 3 * p.1.re - 1 ≤ 0 by linarith)]

/-- From the place `2 / 3` on the corner over the first sheet, apart from its place on the axis. -/
theorem cornerModel_snd_of_ge (b : Bool) (t : ℝ) {p : ℂ × ℂ} (hp : 2 / 3 ≤ p.1.re) :
    (cornerModel b t p).2 = ((-(t * cornerFoot (1 - p.1.re)) : ℝ) : ℂ) -
      (starRingEnd ℂ) (exp ((cornerTurn p.1.re : ℝ) * I) * p.2) := by
  have h1 : Real.smoothTransition (3 * p.1.re - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  refine Complex.ext ?_ ?_ <;>
    simp [cornerModel, cornerAngle, h1, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;>
    ring

/-- The corner stays near the centre. -/
theorem norm_cornerModel_le (b : Bool) {t τ : ℝ} (ht : 0 ≤ t) (hτ : τ ∈ Icc (-1 : ℝ) 2) (w : ℂ) :
    ‖cornerModel b t ((τ : ℂ), w)‖ ≤ 2 * t + 4 * ‖w‖ := by
  have hfoot : ∀ x : ℝ, x ≤ 2 → |t * cornerFoot x| ≤ 2 * t := fun x hx => by
    rw [abs_of_nonneg (mul_nonneg ht (cornerFoot_nonneg x)), mul_comm 2 t]
    refine mul_le_mul_of_nonneg_left ?_ ht
    rcases le_or_gt x 0 with h | h
    · rw [cornerFoot_of_nonpos h]; norm_num
    · exact (mul_le_of_le_one_right h.le (Real.smoothTransition.le_one _)).trans hx
  have hcs : ∀ θ u : ℝ, |Real.cos θ * u| ≤ |u| ∧ |Real.sin θ * u| ≤ |u| := fun θ u =>
    ⟨by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg u) (Real.abs_cos_le_one θ),
      by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg u) (Real.abs_sin_le_one θ)⟩
  have hw : ∀ x y : ℝ, |x| ≤ ‖w‖ → |y| ≤ ‖w‖ → ∀ C S : ℝ, |C| ≤ 1 → |S| ≤ 1 →
      |x * C - y * S| ≤ 2 * ‖w‖ ∧ |x * S + y * C| ≤ 2 * ‖w‖ := fun x y hx hy C S hC hS => by
    have h : ∀ u v : ℝ, |u| ≤ ‖w‖ → |v| ≤ 1 → |u * v| ≤ ‖w‖ := fun u v hu hv => by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg u) hv).trans hu
    exact ⟨(abs_sub _ _).trans (by linarith [h x C hx hC, h y S hy hS]),
      (abs_add_le _ _).trans (by linarith [h x S hx hS, h y C hy hC])⟩
  obtain ⟨hX, hY⟩ := hw w.re w.im (abs_re_le_norm w) (abs_im_le_norm w) _ _
    (Real.abs_cos_le_one (cornerTurn τ)) (Real.abs_sin_le_one (cornerTurn τ))
  have hσ : |signValue b| = 1 := by cases b <;> simp [signValue]
  refine max_le ?_ ?_ <;> refine (norm_le_abs_re_add_abs_im _).trans ?_
  · simp [cornerModel, abs_mul, hσ, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    have := (hcs (cornerAngle τ) (w.re * Real.cos (cornerTurn τ) -
      w.im * Real.sin (cornerTurn τ))).1
    have := (hcs (cornerAngle τ) (w.re * Real.sin (cornerTurn τ) +
      w.im * Real.cos (cornerTurn τ))).1
    have := hfoot τ hτ.2
    simp [abs_mul] at *
    linarith
  · simp [cornerModel, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
    have := (hcs (cornerAngle τ) (w.re * Real.cos (cornerTurn τ) -
      w.im * Real.sin (cornerTurn τ))).2
    have := (hcs (cornerAngle τ) (w.re * Real.sin (cornerTurn τ) +
      w.im * Real.cos (cornerTurn τ))).2
    have := hfoot (1 - τ) (by linarith [hτ.1])
    simp [abs_mul] at *
    linarith

/-- With the normal coordinate of the collar which does not turn a real place of the corner is
beyond its chord. -/
theorem lt_re_sub_re_cornerModel (b : Bool) {t τ k : ℝ} (ht : 0 ≤ t) (hk : 0 < k)
    (him : (cornerModel b t ((τ : ℂ), (k : ℂ) * (starRingEnd ℂ) cornerPhase)).1.im = 0)
    (him' : (cornerModel b t ((τ : ℂ), (k : ℂ) * (starRingEnd ℂ) cornerPhase)).2.im = 0) :
    t < (cornerModel b t ((τ : ℂ), (k : ℂ) * (starRingEnd ℂ) cornerPhase)).1.re -
      (cornerModel b t ((τ : ℂ), (k : ℂ) * (starRingEnd ℂ) cornerPhase)).2.re := by
  have h2 : (0 : ℝ) < √2 / 2 := by positivity
  have hσ : signValue b ≠ 0 := by cases b <;> simp [signValue]
  set w : ℂ := (k : ℂ) * (starRingEnd ℂ) cornerPhase
  have hwre : w.re = k * (√2 / 2) := by
    simp only [w, re_ofReal_mul, cornerPhase, conj_re, exp_ofReal_mul_I_re, Real.cos_pi_div_four]
  have hwim : w.im = -(k * (√2 / 2)) := by
    simp only [w, im_ofReal_mul, cornerPhase, conj_im, exp_ofReal_mul_I_im, Real.sin_pi_div_four,
      mul_neg]
  simp [cornerModel, hwre, hwim, hσ, Complex.cos_ofReal_re, Complex.sin_ofReal_re] at him him' ⊢
  set r := √2 / 2
  have hu := Real.sin_sq_add_cos_sq (cornerAngle τ)
  have hU := Real.sin_sq_add_cos_sq (cornerTurn τ)
  set c := Real.cos (cornerAngle τ) with hc
  set s := Real.sin (cornerAngle τ) with hs
  set C := Real.cos (cornerTurn τ)
  set S := Real.sin (cornerTurn τ) with hS
  have hY : k * r * S - k * r * C = 0 := by
    rcases him with h | h <;> rcases him' with h' | h' <;> nlinarith
  have hSC : S = C := by nlinarith [mul_pos hk h2]
  have hT0 := Real.smoothTransition.nonneg (8 * τ - 9)
  have hT1 := Real.smoothTransition.le_one (8 * τ - 9)
  have hπ := Real.pi_pos
  have hS0 : 0 < S := by
    refine lt_of_le_of_ne (Real.sin_nonneg_of_nonneg_of_le_pi (by unfold cornerTurn; positivity)
      (mul_le_of_le_one_right hπ.le hT1)) fun h0 => ?_
    rw [← h0] at hSC
    rw [← h0, ← hSC] at hU
    norm_num at hU
  have hτ : 9 / 8 < τ := by
    by_contra hle
    rw [hS, cornerTurn_of_le (not_lt.1 hle), Real.sin_zero] at hS0
    exact lt_irrefl _ hS0
  have hθ : cornerAngle τ = Real.pi / 2 := by
    rw [cornerAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  have hc0 : c = 0 := by rw [hc, hθ, Real.cos_pi_div_two]
  have hs0 : s = 1 := by rw [hs, hθ, Real.sin_pi_div_two]
  rw [cornerFoot_of_le (by linarith), cornerFoot_of_nonpos (by linarith : 1 - τ ≤ 0), hc0, hs0]
  have hX : 0 < k * r * (C + S) := mul_pos (mul_pos hk h2) (by linarith)
  have : t ≤ t * τ := le_mul_of_one_le_right ht (by linarith)
  nlinarith

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}

namespace PlumbedDiscs.CornerPlan

variable {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq : (ι × ℂ) × (ι × ℂ)}

/-- Beside the middle of a row a point with a normal coordinate is off the discs. -/
theorem eventually_notMem_support_row [T2Space M] [Finite ι] (h : pq ∈ C.pairs) {σ : ℝ}
    (hσ : σ ∈ Icc (2 * P.scale) (P.len - 2 * P.scale)) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (P.move pq.1.1 (P.start pq + σ), 0),
      p.2 ≠ 0 → C.toFun pq.1.1 p ∉ C.support := by
  obtain ⟨ht, htr, htl⟩ := P.scale_pos
  set y := P.move pq.1.1 (P.start pq + σ) with hy
  have hy1 : ‖y‖ < 1 := P.norm_lt pq h σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hr := C.radius_pos
  have hcy : ContinuousAt (C.toFun pq.1.1) (y, 0) :=
    (C.contMDiffOn pq.1.1).continuousOn.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds
      ⟨mem_ball_zero_iff.2 (hy1.trans one_lt_two), mem_ball_self hr⟩)
  have hall : ∀ᶠ p : ℂ × ℂ in 𝓝 (y, 0), ∀ k, ∀ x ∈ closedBall (0 : ℂ) 1,
      p.2 ≠ 0 → C.toFun pq.1.1 p ≠ C.toFun k (x, 0) := by
    refine eventually_all.2 fun k => ?_
    refine ((isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually
      (P := fun (p : ℂ × ℂ) (x : ℂ) => ‖x‖ ≤ 1 → p.2 ≠ 0 → C.toFun pq.1.1 p ≠ C.toFun k (x, 0))
      fun x hx => ?_).mono fun p hp x hx => hp x hx (mem_closedBall_zero_iff.1 hx)
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
    have hcx : ContinuousAt (fun u : (ℂ × ℂ) × ℂ => C.toFun k (u.2, 0)) ((y, 0), x) :=
      ContinuousAt.comp (g := C.toFun k) ((C.contMDiffOn k).continuousOn.continuousAt
        ((isOpen_ball.prod isOpen_ball).mem_nhds
          ⟨mem_ball_zero_iff.2 (hx1.trans_lt one_lt_two), mem_ball_self hr⟩))
        (continuous_snd.prodMk continuous_const).continuousAt
    by_cases hne : C.toFun pq.1.1 (y, 0) = C.toFun k (x, 0)
    swap
    · filter_upwards [((hcy.comp_of_eq continuousAt_fst rfl).prodMk hcx).preimage_mem_nhds
        (isClosed_diagonal.isOpen_compl.mem_nhds hne)] with u hu
      exact fun _ _ he => hu he
    obtain ⟨rfl, hxy⟩ := P.row_eq_cases h hσ hx1 hne
    have e1 : ∀ᶠ u : (ℂ × ℂ) × ℂ in 𝓝 ((y, 0), x), ‖u.1.1‖ < 1 ∧ ‖u.1.2‖ < C.radius :=
      (((continuous_fst.comp continuous_fst).norm.tendsto' _ ‖y‖ rfl).eventually_lt_const hy1).and
        (((continuous_snd.comp continuous_fst).norm.tendsto' _ (0 : ℝ)
          (by simp)).eventually_lt_const hr)
    have e2 : ∀ᶠ u : (ℂ × ℂ) × ℂ in 𝓝 ((y, 0), x), ∀ pq' ∈ C.pairs,
        ‖u.1.1 - u.2‖ < ‖pq'.1.2 - pq'.2.2‖ - 2 * C.radius :=
      (eventually_all_finset _).2 fun pq' h' =>
        (((continuous_fst.comp continuous_fst).sub continuous_snd).norm.tendsto' _ (0 : ℝ)
          (by rw [hxy]; simp [hy])).eventually_lt_const
          (sub_pos.2 ((C.separated pq' h' pq' h').2.2 (P.self pq' h')))
    filter_upwards [e1, e2] with u hu hu' hux hu0 he
    rcases C.eq_imp _ _ u.1.1 (mem_closedBall_zero_iff.2 hu.1.le) u.2
        (mem_closedBall_zero_iff.2 hux) u.1.2 0 hu.2 (by simpa using hr) he with
      ⟨-, -, h0⟩ | ⟨pq', h', ⟨-, -, h1, h2⟩ | ⟨-, -, h1, h2⟩⟩
    · exact hu0 h0
    all_goals
      have h3 := hu' pq' h'
    · linarith [norm_sub_le_norm_sub_add_norm_sub pq'.1.2 u.1.1 pq'.2.2,
        norm_sub_le_norm_sub_add_norm_sub u.1.1 u.2 pq'.2.2, norm_sub_rev pq'.1.2 u.1.1]
    · linarith [norm_sub_le_norm_sub_add_norm_sub pq'.1.2 u.2 pq'.2.2,
        norm_sub_le_norm_sub_add_norm_sub u.2 u.1.1 pq'.2.2, norm_sub_rev pq'.1.2 u.2,
        norm_sub_rev u.2 u.1.1]
  filter_upwards [hall] with p hp hp0 hm
  obtain ⟨k, x, hx, he⟩ := mem_iUnion.1 hm
  exact hp k x hx hp0 he.symm

/-- The normal coordinate of the turned collar, times a positive factor. -/
theorem exists_collar_fibre {η : ℝ} (hη : 0 < η) (θ ρ : ℝ) :
    ∃ k : ℝ, 0 < k ∧ OpenPartialHomeomorph.univBall (0 : ℂ) η (circlePoint θ * (ρ : ℂ)) =
      ((k * ρ : ℝ) : ℂ) * circlePoint θ := by
  refine ⟨η / √(1 + ‖circlePoint θ * (ρ : ℂ)‖ ^ 2), div_pos hη (Real.sqrt_pos.2 (by positivity)),
    ?_⟩
  rw [HandleCalculus.Wall.univBall_eq_squash hη, HandleCalculus.Wall.squash, Complex.real_smul]
  push_cast
  ring

/-- **Turned collars near the circle of a corner meet the discs and a closed set missing the open
discs and the boxes in the circle only.** -/
theorem eventually_turnCircle_notMem [T2Space M] [Finite ι] (h : pq ∈ C.pairs) {η : ℝ}
    (hη : 0 < η) (hηt : η ≤ P.scale) (htube : IsTube J circlePeriods (P.circle η pq))
    {W X₀ : Set M} (hbox : P.BoxesIn W) (hX₀ : IsClosed X₀) (hW : Disjoint W X₀)
    (hdisc : ∀ i x, ‖x‖ < 1 → C.toFun i (x, 0) ∉ X₀) (j : ℤ) :
    ∀ᶠ ρ : ℝ in 𝓝[≠] 0, ∀ s : ℝ,
      turnCircle j (P.circle η pq) (⟨s, 0⟩, ⟨ρ, 0⟩) ∉ X₀ ∪ C.support := by
  classical
  obtain ⟨ht, htr, htl⟩ := P.scale_pos
  set Q : ℝ × ℝ → M := fun u =>
    P.circle η pq ((u.2 : ℂ), circlePoint ((j : ℝ) * u.2) * (u.1 : ℂ))
  set v : ℝ × ℝ → ℂ := fun u =>
    OpenPartialHomeomorph.univBall (0 : ℂ) η (circlePoint ((j : ℝ) * u.2) * (u.1 : ℂ))
  have hcp : Continuous circlePoint := by unfold circlePoint; fun_prop
  have hQc : Continuous Q := htube.contMDiff.continuous.comp (by fun_prop)
  have hvc : Continuous v :=
    (OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).continuous.comp (by fun_prop)
  have hv : ∀ u, ‖v u‖ < η := fun u => by simpa using univBall_mem_ball (0 : ℂ) hη _
  have hv0 : ∀ u : ℝ × ℝ, u.1 ≠ 0 → v u ≠ 0 := fun u hu h0 => by
    have := univBall_injective (0 : ℂ) η
      (h0.trans (OpenPartialHomeomorph.univBall_apply_zero _ _).symm)
    exact hu (ofReal_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (circlePoint_ne_zero _)))
  have hQloop : ∀ u : ℝ × ℝ, Q u = P.loop pq ((u.2 : ℂ), v u) := fun u => by
    simp [Q, v, circle, bandCircle, OpenPartialHomeomorph.univBall_apply_zero]
  have key : ∀ᶠ ρ : ℝ in 𝓝 0, ∀ s ∈ Icc (0 : ℝ) 1,
      ρ ≠ 0 → Q (ρ, s) ∉ X₀ ∪ C.support := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have hs0 : Q ((0 : ℝ), s) = P.loop pq ((s : ℂ), 0) := by
      simp [hQloop, v, OpenPartialHomeomorph.univBall_apply_zero]
    have hX : Q (0, s) ∉ X₀ := by
      rw [hs0]
      rcases row_or_box s with ⟨n, hx⟩ | ⟨n, hx⟩
      · rw [P.loop_line_row h (n := n) ⟨by linarith [hx.1], by linarith [hx.2]⟩]
        have hσ := P.stripPos_mem hx
        exact hdisc _ _ (P.norm_lt pq h _ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
      · rw [P.loop_line_box h (n := n) ⟨hx.1, by linarith [hx.2]⟩]
        obtain ⟨ha, hb⟩ := P.norm_box_lt (τ := 4 * (s - n) - 2)
          ⟨by linarith [hx.1], by linarith [hx.2]⟩
        exact disjoint_left.1 hW (hbox pq h _ _ ha hb)
    have hsupp : ∀ᶠ u : ℝ × ℝ in 𝓝 (0, s), u.1 ≠ 0 → Q u ∉ C.support := by
      have hre : Tendsto (fun u : ℝ × ℝ => u.2) (𝓝 (0, s)) (𝓝 s) := continuous_snd.tendsto' _ _ rfl
      have hv00 : v (0, s) = 0 := by simp [v, OpenPartialHomeomorph.univBall_apply_zero]
      rcases row_or_box s with ⟨n, hx⟩ | ⟨n, hx⟩
      · have hT : Tendsto (fun u : ℝ × ℝ => P.rowParam pq n ((u.2 : ℂ), v u)) (𝓝 (0, s))
            (𝓝 (P.move pq.1.1 (P.start pq + (stripPos P.scale P.len (s - n) : ℝ)), 0)) := by
          refine Continuous.tendsto' ?_ _ _ (by simp [rowParam, hv00])
          have h1 := (P.contDiff pq.1.1).continuous
          have h2 := (contDiff_stripPos P.scale P.len).continuous
          unfold rowParam
          fun_prop
        filter_upwards [hT.eventually (P.eventually_notMem_support_row h (P.stripPos_mem hx)),
          (hre.sub_const (n : ℝ)).eventually (Ioo_mem_nhds
            (show -(1 / 16) < s - n by linarith [hx.1]) (show s - n < 5 / 16 by linarith [hx.2]))]
          with u hu hu' hu0
        rw [hQloop, P.loop_eq_row h (n := n) (by simpa using hu') (by simpa using ht)]
        refine hu ?_
        simp [rowParam, cornerPhase_ne_zero, hv0 u hu0]
      · set τ : ℝ → ℝ := fun x => 4 * (x - n) - 2
        set K : ℝ × ℝ → ℂ × ℂ := fun u => P.boxParam pq n ((u.2 : ℂ), v u) with hK
        have hKc : Continuous K :=
          (contDiff_cornerModel _ _).continuous.comp (by fun_prop)
        have hKmodel : ∀ u, K u = cornerModel (C.sign pq) P.scale
            (((τ u.2 : ℝ) : ℂ), (starRingEnd ℂ) cornerPhase * v u) := fun u => by
          simp [hK, boxParam, τ]
        have hK0 : K (0, s) = (((P.scale * cornerFoot (τ s) : ℝ) : ℂ),
            ((-(P.scale * cornerFoot (1 - τ s)) : ℝ) : ℂ)) := by
          rw [hKmodel, hv00, mul_zero, cornerModel_axis]
        have hw0 : ∀ u : ℝ × ℝ, u.1 ≠ 0 → (starRingEnd ℂ) cornerPhase * v u ≠ 0 := fun u hu =>
          mul_ne_zero ((map_ne_zero _).2 cornerPhase_ne_zero) (hv0 u hu)
        have hτ : Tendsto (fun u : ℝ × ℝ => τ u.2) (𝓝 (0, s)) (𝓝 (τ s)) :=
          (show Continuous τ by fun_prop).continuousAt.tendsto.comp hre
        -- at the ends the normal coordinate is not real
        have him : ∀ k : ℤ, 4 * ((j : ℝ) * s) = k → ∀ᶠ u : ℝ × ℝ in 𝓝 (0, s), u.1 ≠ 0 →
            ((starRingEnd ℂ) cornerPhase * v u).im ≠ 0 := fun k hk => by
          have hc : ContinuousAt
              (fun u : ℝ × ℝ => ((starRingEnd ℂ) cornerPhase * circlePoint ((j : ℝ) * u.2)).im)
              (0, s) := by fun_prop
          filter_upwards [hc.eventually_ne (im_conj_cornerPhase_mul_ne_zero hk)] with u hu hu0
          obtain ⟨c, hc0, hce⟩ := exists_collar_fibre hη ((j : ℝ) * u.2) u.1
          rw [show v u = _ from hce, mul_left_comm, im_ofReal_mul]
          exact mul_ne_zero (mul_ne_zero hc0.ne' hu0) hu
        have ha : ∀ᶠ u : ℝ × ℝ in 𝓝 (0, s), u.1 ≠ 0 → (K u).1 ≠ 0 := by
          rcases lt_trichotomy (τ s) 0 with h0 | h0 | h0
          · filter_upwards [hτ.eventually_lt_const h0] with u hu hu0
            rw [hKmodel, cornerModel_of_le _ _ (by simpa using hu.le)]
            have := hw0 u hu0
            exact fun e => this (by
              have := congrArg (sheetFlip (C.sign pq)) e
              rw [sheetFlip_sheetFlip, sheetFlip_zero] at this
              simpa using this)
          · have hk : 4 * ((j : ℝ) * s) = ((j * (4 * n + 2) : ℤ) : ℝ) := by
              simp only [τ] at h0
              push_cast
              rw [show s = n + 1 / 2 by linarith]
              ring
            filter_upwards [him _ hk, hτ.eventually_lt_const (show τ s < 1 / 3 by linarith)]
              with u hu hu' hu0 e
            have := congrArg Complex.im e
            rw [hKmodel, im_cornerModel_fst _ _ (by simpa using hu'.le), zero_im] at this
            exact hu hu0 ((mul_eq_zero.1 (neg_eq_zero.1 this)).resolve_left
              (by cases C.sign pq <;> norm_num [signValue]))
          · filter_upwards [(continuous_fst.comp hKc).continuousAt.eventually_ne (x := ((0 : ℝ), s))
              (show (K (0, s)).1 ≠ 0 by
                rw [hK0]; exact ofReal_ne_zero.2 (mul_pos ht (cornerFoot_pos h0)).ne')] with u hu _
            exact hu
        have hb : ∀ᶠ u : ℝ × ℝ in 𝓝 (0, s), u.1 ≠ 0 → (K u).2 ≠ 0 := by
          rcases lt_trichotomy (τ s) 1 with h0 | h0 | h0
          · filter_upwards [(continuous_snd.comp hKc).continuousAt.eventually_ne (x := ((0 : ℝ), s))
              (show (K (0, s)).2 ≠ 0 by
                rw [hK0]
                exact ofReal_ne_zero.2 (neg_ne_zero.2
                  (mul_pos ht (cornerFoot_pos (sub_pos.2 h0))).ne'))] with u hu _
            exact hu
          · have hk : 4 * ((j : ℝ) * s) = ((j * (4 * n + 3) : ℤ) : ℝ) := by
              simp only [τ] at h0
              push_cast
              rw [show s = n + 3 / 4 by linarith]
              ring
            filter_upwards [him _ hk, hτ.eventually_const_lt (show 2 / 3 < τ s by linarith),
              hτ.eventually_lt_const (show τ s < 9 / 8 by linarith)] with u hu hu' hu'' hu0 e
            have := congrArg Complex.im e
            rw [hKmodel, cornerModel_snd_of_ge _ _ (by simpa using hu'.le),
              cornerTurn_of_le (by simpa using hu''.le)] at this
            simp at this
            exact hu hu0 (by simp; linarith)
          · filter_upwards [hτ.eventually_const_lt h0] with u hu hu0
            rw [hKmodel, cornerModel_snd_of_ge _ _ (by simp; linarith),
              cornerFoot_of_nonpos (by simp; linarith)]
            simpa using hw0 u hu0
        obtain ⟨h1, h2⟩ := P.norm_box_lt (τ := τ s)
          ⟨by simp only [τ]; linarith [hx.1], by simp only [τ]; linarith [hx.2]⟩
        filter_upwards [ha, hb,
          ((continuous_fst.comp hKc).norm.tendsto ((0 : ℝ), s)).eventually_lt_const
            (show ‖(K (0, s)).1‖ < C.radius by rw [hK0]; linarith),
          ((continuous_snd.comp hKc).norm.tendsto ((0 : ℝ), s)).eventually_lt_const
            (show ‖(K (0, s)).2‖ < C.radius by rw [hK0]; linarith),
          (hre.sub_const (n : ℝ)).eventually (Ioo_mem_nhds hx.1
            (show s - n < 17 / 16 by linarith [hx.2]))] with u hua hub hun hun' hu' hu0
        rw [hQloop, P.loop_eq_box h (n := n) (by simpa using hu') (by simpa using ht)
          ((hv u).trans_le hηt)]
        have := box_notMem_support h hun hun' (hua hu0) (hub hu0)
        show C.toFun pq.1.1 (pq.1.2 + (K u).1, 0 + (K u).2) ∉ C.support
        rwa [zero_add]
    filter_upwards [hsupp,
      hQc.continuousAt.preimage_mem_nhds (hX₀.isOpen_compl.mem_nhds hX)]
      with u hu hu' hu0 hm
    exact hm.elim hu' (hu hu0)
  filter_upwards [key.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ρ hρ hρ0 s
  have hm := hρ (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ hρ0
  convert hm using 2
  refine (htube.eq_iff _ _).2 ⟨?_, mem_circlePeriods.2 ⟨-⌊s⌋, ?_⟩⟩
  · show circlePoint ((j : ℝ) * s) * (⟨ρ, 0⟩ : ℂ) = circlePoint ((j : ℝ) * Int.fract s) * (ρ : ℂ)
    rw [show (⟨ρ, 0⟩ : ℂ) = (ρ : ℂ) from rfl]
    congr 1
    exact circlePoint_eq_circlePoint_iff.2 ⟨-j * ⌊s⌋, by rw [Int.fract]; push_cast; ring⟩
  · refine Complex.ext ?_ (by simp)
    simp only [intCast_re, sub_re, ofReal_re, Int.fract]
    push_cast
    ring

/-- **The collar which does not turn meets discs, filled corners and a closed set missing the open
discs and the boxes in the circle only**, on its positive side. -/
theorem eventually_circle_notMem [T2Space M] [Finite ι] (h : pq ∈ C.pairs) {η : ℝ} (hη : 0 < η)
    (hηt : η ≤ P.scale) (htube : IsTube J circlePeriods (P.circle η pq)) {W X₀ : Set M}
    (hbox : P.BoxesIn W) (hX₀ : IsClosed X₀) (hW : Disjoint W X₀)
    (hdisc : ∀ i x, ‖x‖ < 1 → C.toFun i (x, 0) ∉ X₀) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ s : ℝ,
      P.circle η pq ((s : ℂ), (ρ : ℂ)) ∉ X₀ ∪ (C.support ∪ P.fins) := by
  obtain ⟨ht, htr, htl⟩ := P.scale_pos
  have hA := (P.eventually_turnCircle_notMem h hη hηt htube hbox hX₀ hW hdisc 0).filter_mono
    (nhdsWithin_mono (0 : ℝ) (s := Ioi (0 : ℝ)) (t := {0}ᶜ) fun ρ hρ => ne_of_gt hρ)
  have hQc : Continuous fun u : ℝ × ℝ => P.circle η pq ((u.2 : ℂ), (u.1 : ℂ)) :=
    htube.contMDiff.continuous.comp (by fun_prop)
  have hfins : IsClosed P.fins :=
    (C.pairs.finite_toSet.isCompact_biUnion fun _ h => P.isCompact_fin h).isClosed
  have hrow : ∀ᶠ ρ : ℝ in 𝓝 0, ∀ s ∈ Icc (0 : ℝ) (1 / 4),
      P.circle η pq ((s : ℂ), (ρ : ℂ)) ∉ P.fins := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    refine hQc.continuousAt.preimage_mem_nhds (hfins.isOpen_compl.mem_nhds fun hm => ?_)
    simp only [ofReal_zero] at hm
    rw [P.circle_line, P.loop_line_row h (n := 0) (by simp; constructor <;> linarith [hs.1, hs.2]),
      Int.cast_zero, sub_zero] at hm
    obtain ⟨pq', h', ⟨u, τ⟩, ⟨hu, hτ⟩, he⟩ := mem_iUnion₂.1 hm
    have hq := (P.smul_cornerPlace_bounds hu hτ).1
    obtain ⟨h1, h2⟩ := max_le_iff.1 hq
    have hσ := P.stripPos_mem hs
    obtain ⟨-, ⟨-, ha⟩ | ⟨-, hb⟩⟩ := P.box_ne_row h h' hσ (a := (u • P.cornerPlace τ).1)
      (b := (u • P.cornerPlace τ).2) (by linarith) (by linarith) (by simpa [Prod.add_def] using he)
    · rw [ha, norm_real, Real.norm_of_nonneg (by linarith [hσ.1])] at h1
      linarith [hσ.1]
    · rw [← norm_sheetFlip (C.sign pq), hb, norm_real,
        Real.norm_of_nonpos (by linarith [hσ.2])] at h2
      linarith [hσ.2]
  filter_upwards [hA, hrow.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with ρ hρ hρrow hρ0 s
  have hsupp : P.circle η pq ((s : ℂ), (ρ : ℂ)) ∉ X₀ ∪ C.support := by
    convert hρ s using 2
    simp [turnCircle, show (⟨s, 0⟩ : ℂ) = (s : ℂ) from rfl, show (⟨ρ, 0⟩ : ℂ) = (ρ : ℂ) from rfl]
  suffices hfin : P.circle η pq ((s : ℂ), (ρ : ℂ)) ∉ P.fins from
    fun hm => hm.elim (fun h' => hsupp (Or.inl h')) fun hm =>
      hm.elim (fun h' => hsupp (Or.inr h')) hfin
  rcases row_or_box s with ⟨n, hx⟩ | ⟨n, hx⟩
  · have hper : P.circle η pq ((s : ℂ), (ρ : ℂ)) = P.circle η pq (((s - n : ℝ) : ℂ), (ρ : ℂ)) :=
      (htube.eq_iff _ _).2 ⟨rfl, mem_circlePeriods.2 ⟨-n, by push_cast; ring⟩⟩
    rw [hper]
    exact hρrow _ hx
  · obtain ⟨c, hc, hce⟩ := exists_collar_fibre hη 0 ρ
    rw [(circlePoint_eq_one_iff (θ := 0)).2 ⟨0, by simp⟩, one_mul, mul_one] at hce
    have hv : ‖((c * ρ : ℝ) : ℂ)‖ < η := by
      rw [← hce]; simpa using univBall_mem_ball (0 : ℂ) hη _
    have hQ : P.circle η pq ((s : ℂ), (ρ : ℂ)) =
        C.toFun pq.1.1 ((pq.1.2, 0) + cornerModel (C.sign pq) P.scale
          (((4 * (s - n) - 2 : ℝ) : ℂ), ((c * ρ : ℝ) : ℂ) * (starRingEnd ℂ) cornerPhase)) := by
      rw [circle, bandCircle, hce]
      simp only [ofReal_im, OpenPartialHomeomorph.univBall_apply_zero, ofReal_zero, zero_mul,
        add_zero, ofReal_re]
      rw [P.loop_eq_box h (n := n) (by simp; constructor <;> linarith [hx.1, hx.2])
        (by simpa using ht) (hv.trans_le hηt), boxParam]
      simp [mul_comm]
    rw [hQ]
    intro hm
    set K := cornerModel (C.sign pq) P.scale (((4 * (s - n) - 2 : ℝ) : ℂ),
      ((c * ρ : ℝ) : ℂ) * (starRingEnd ℂ) cornerPhase)
    have hK : ‖K‖ < 8 * P.scale := by
      refine (norm_cornerModel_le _ ht.le
        (τ := 4 * (s - n) - 2) ⟨by linarith [hx.1], by linarith [hx.2]⟩ _).trans_lt ?_
      rw [norm_mul, norm_conj, norm_cornerPhase, mul_one]
      linarith
    obtain ⟨-, him, him', hle⟩ := P.bounds_of_mem_fins h hK hm
    exact (lt_re_sub_re_cornerModel (C.sign pq) ht.le (mul_pos hc hρ0) him him').not_ge hle

end PlumbedDiscs.CornerPlan

end DiscEmbedding
