/-
The complements of the two families of glued curves are connected.
-/
import Canon.Lemmas.BorderedFloer.Gluing.RadialPush
import Canon.Manifold3.PointedHeegaardDiagram

/-!
# Connectedness of the glued complements

Outside the discs each piece is connected off its curves, the direction of the basepoints joins
the two through the neck, and in the neck a point between two of the curves moves between them to
the outside of the disc.  So off either family the glued surface is connected.

## Main definitions

* `BorderedFloer.Gluing.gluedBasepoint`: the basepoint in the neck.

## Main results

* `BorderedFloer.Gluing.isPreconnected_compl_lowerCircle`,
  `BorderedFloer.Gluing.isPreconnected_compl_upperCircle`: the connectedness.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer Manifold3

noncomputable section

namespace BorderedFloer.Gluing

/-- Angles in `(-2π, 0]` of one direction are equal. -/
theorem eq_of_exp_eq' {a b : ℝ} (ha : a ∈ Ioc (-(2 * π)) 0) (hb : b ∈ Ioc (-(2 * π)) 0)
    (h : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I)) : a = b := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (Subtype.ext h : Circle.exp a = Circle.exp b)
  have hπ : 0 < 2 * π := by positivity
  have h1 : ((-1 : ℤ) : ℝ) < m := by push_cast; nlinarith [ha.1, hb.2]
  have h2 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith [ha.2, hb.1]
  have : m = 0 := by
    have := Int.cast_lt.1 h1
    have := Int.cast_lt.1 h2
    omega
  simpa [this] using hm

/-- Between ordered continuous functions a value extends to a continuous function between
them. -/
theorem exists_between {n : ℕ} {N : Fin n → ℝ → ℝ} (hN : ∀ q, Continuous (N q))
    (hmem : ∀ q s, N q s ∈ Ioo (-(2 * π)) 0) (hanti : ∀ s, StrictAnti fun q => N q s)
    {r θ : ℝ} (hθ : θ ∈ Ioc (-(2 * π)) 0) (hoff : ∀ q, θ ≠ N q r) :
    ∃ f : ℝ → ℝ, Continuous f ∧ f r = θ ∧
      ∀ s, f s ∈ Ioc (-(2 * π)) 0 ∧ ∀ q, f s ≠ N q s := by
  classical
  rcases hθ.2.eq_or_lt with rfl | hθ0
  · exact ⟨fun _ => 0, continuous_const, rfl, fun s => ⟨hθ, fun q => (hmem q s).2.ne'⟩⟩
  set S := Finset.univ.filter fun q => θ < N q r with hS
  set T := Finset.univ.filter fun q => N q r < θ with hT
  set hi : ℝ → ℝ := fun s => S.fold min 0 fun q => N q s
  set lo : ℝ → ℝ := fun s => T.fold max (-(2 * π)) fun q => N q s
  have hcont : ∀ (op : ℝ → ℝ → ℝ) [Std.Commutative op] [Std.Associative op] (b : ℝ)
      (A : Finset (Fin n)), (Continuous fun p : ℝ × ℝ => op p.1 p.2) →
      Continuous fun s => A.fold op b fun q => N q s := by
    intro op _ _ b A hop
    induction A using Finset.induction with
    | empty => simpa using continuous_const
    | insert a A ha ih => simpa [Finset.fold_insert ha, Function.comp_def] using hop.comp ((hN a).prodMk ih)
  have hlohi : ∀ s, lo s < hi s := by
    refine fun s => (Finset.fold_max_lt _).2 ⟨(Finset.lt_fold_min _).2 ⟨neg_lt_zero.2 (by positivity),
      fun q _ => (hmem q s).1⟩, fun q' hq' => (Finset.lt_fold_min _).2 ⟨(hmem q' s).2,
      fun q hq => hanti s ?_⟩⟩
    simp only [hS, hT, Finset.mem_filter, Finset.mem_univ, true_and] at hq hq'
    exact (hanti r).lt_iff_gt.1 (hq'.trans hq)
  have hlo : lo r < θ := (Finset.fold_max_lt _).2 ⟨hθ.1, fun q hq => (Finset.mem_filter.1 hq).2⟩
  have hhi : θ < hi r := (Finset.lt_fold_min _).2 ⟨hθ0, fun q hq => (Finset.mem_filter.1 hq).2⟩
  set t := (θ - lo r) / (hi r - lo r) with ht
  have hpos : 0 < hi r - lo r := sub_pos.2 (hlohi r)
  have ht0 : 0 < t := div_pos (sub_pos.2 hlo) hpos
  have ht1 : t < 1 := (div_lt_one hpos).2 (by linarith)
  refine ⟨fun s => lo s + t * (hi s - lo s), ?_, ?_, fun s => ?_⟩
  · have h1 : Continuous hi := hcont min 0 S continuous_min
    have h2 : Continuous lo := hcont max (-(2 * π)) T continuous_max
    exact h2.add (continuous_const.mul (h1.sub h2))
  · simp only [ht, div_mul_cancel₀ _ hpos.ne']
    ring
  · have a := hlohi s
    have a1 : lo s < lo s + t * (hi s - lo s) := by nlinarith
    have a2 : lo s + t * (hi s - lo s) < hi s := by nlinarith
    have b1 : -(2 * π) ≤ lo s := (Finset.le_fold_max _).2 (.inl le_rfl)
    have b2 : hi s ≤ 0 := (Finset.fold_min_le _).2 (.inl le_rfl)
    refine ⟨⟨b1.trans_lt a1, (a2.trans_le b2).le⟩, fun q h => ?_⟩
    rcases (hoff q).lt_or_gt with hq | hq
    · have : hi s ≤ N q s :=
        (Finset.fold_min_le _).2 (.inr ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ q, hq⟩, le_rfl⟩)
      exact (a2.trans_le this).ne h
    · have : N q s ≤ lo s :=
        (Finset.le_fold_max _).2 (.inr ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ q, hq⟩, le_rfl⟩)
      exact (this.trans_lt a1).ne' h

variable {k : ℕ} {W : PointedMatchedCircle k} (H₁ : AnalyticBorderedDiagram W.reverse)
  (H₂ : AnalyticBorderedDiagram W)

/-- The point of the neck at a radius and an angle of the first chart. -/
def neckAt (r θ : ℝ) : GluedSurface H₁ H₂ :=
  left H₁ H₂ (H₁.endChart.symm ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))

/-- The basepoint of the glued diagram, in the direction of both basepoints. -/
def gluedBasepoint : GluedSurface H₁ H₂ := neckAt H₁ H₂ (1 / 4) 0

theorem norm_neckAt {r θ : ℝ} (hr : 0 ≤ r) :
    ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
  simp [Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]

theorem neckAt_mem {r θ : ℝ} (hr : r ∈ Ioo (1 / 16 : ℝ) 1) :
    H₁.endChart.symm ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ∈ (left H₁ H₂).source := by
  have hn := norm_neckAt (θ := θ) (show 0 ≤ r by linarith [hr.1])
  rw [left_source, symm_notMem_disc_iff H₁ (mem_ball_zero_iff.2 (hn.trans_lt hr.2)), hn]
  exact hr.1

/-- A path in the neck is continuous. -/
theorem continuousOn_neckAt {f : ℝ → ℝ} (hf : Continuous f) :
    ContinuousOn (fun s => neckAt H₁ H₂ s (f s)) (Ioo (1 / 16 : ℝ) 1) := by
  refine (left H₁ H₂).continuousOn.comp (H₁.endChart.continuousOn_symm.comp (by fun_prop) ?_)
    fun s hs => neckAt_mem H₁ H₂ hs
  intro s hs
  rw [H₁.endChart_spec.2.2.1, mem_ball_zero_iff, norm_neckAt (by linarith [hs.1])]
  exact hs.2

/-- Outside the first disc the lower family is the lower set of the first diagram. -/
theorem left_mem_lower_iff {x : H₁.Surface} (hx : x ∉ H₁.endChart.symm '' ball 0 (1 / 2)) :
    left H₁ H₂ x ∈ circleSet (lowerCircle H₁ H₂) ↔ x ∈ H₁.alphaSet := by
  constructor
  · intro h
    obtain ⟨(i | i) | i, hi⟩ := mem_iUnion.1 h
    · obtain ⟨s, hs⟩ := hi
      exact .inl (.inr (mem_iUnion.2 ⟨i, s, (left H₁ H₂).injOn (mem_piece H₁ H₂
        (notMem_disc H₁ (alpha_notMem H₁ i s) (ball_subset_ball (by norm_num))))
        (mem_piece H₁ H₂ hx) hs⟩))
    · obtain ⟨s, hs⟩ := hi
      exact absurd hs.symm
        (right_ne_left H₁ H₂ (alpha_notMem H₂ i s) (mem_piece H₁ H₂ hx))
    · exact .inr (mem_iUnion.2 ⟨i, mem_arc_of_left H₁ H₂ hx (range_gluedArcCircle H₁ H₂ i ▸ hi)⟩)
  · rintro ((h | h) | h)
    · exact absurd ((mem_singleton_iff.1 h).symm ▸ puncture_mem H₁ (by norm_num)) hx
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨.inl (.inl i), s, rfl⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      refine mem_iUnion.2 ⟨.inr i, ?_⟩
      exact (range_gluedArcCircle H₁ H₂ i).symm ▸
        (mem_gluedArc_iff H₁ H₂ i _).2 (.inl ⟨x, ⟨hi, hx⟩, rfl⟩)

/-- Outside the second disc the lower family is the lower set of the second diagram. -/
theorem right_mem_lower_iff {y : H₂.Surface} (hy : y ∉ H₂.endChart.symm '' ball 0 (1 / 2)) :
    right H₁ H₂ y ∈ circleSet (lowerCircle H₁ H₂) ↔ y ∈ H₂.alphaSet := by
  constructor
  · intro h
    obtain ⟨(i | i) | i, hi⟩ := mem_iUnion.1 h
    · obtain ⟨s, hs⟩ := hi
      exact absurd hs (left_ne_right H₁ H₂ (alpha_notMem H₁ i s) (mem_piece' H₁ H₂ hy))
    · obtain ⟨s, hs⟩ := hi
      exact .inl (.inr (mem_iUnion.2 ⟨i, s, (right H₁ H₂).injOn (mem_piece' H₁ H₂
        (notMem_disc H₂ (alpha_notMem H₂ i s) (ball_subset_ball (by norm_num))))
        (mem_piece' H₁ H₂ hy) hs⟩))
    · exact .inr (mem_iUnion.2 ⟨i, mem_arc_of_right H₁ H₂ hy (range_gluedArcCircle H₁ H₂ i ▸ hi)⟩)
  · rintro ((h | h) | h)
    · exact absurd ((mem_singleton_iff.1 h).symm ▸ puncture_mem H₂ (by norm_num)) hy
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨.inl (.inr i), s, rfl⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      refine mem_iUnion.2 ⟨.inr i, ?_⟩
      exact (range_gluedArcCircle H₁ H₂ i).symm ▸
        (mem_gluedArc_iff H₁ H₂ i _).2 (.inr (.inl ⟨y, ⟨hi, hy⟩, rfl⟩))

/-- The upper family is in the first piece the β-circles of the first diagram. -/
theorem left_mem_upper_iff {x : H₁.Surface} (hx : x ∈ (left H₁ H₂).source) :
    left H₁ H₂ x ∈ circleSet (upperCircle H₁ H₂) ↔ x ∈ H₁.betaSet := by
  constructor
  · intro h
    obtain ⟨j | j, s, hs⟩ := mem_iUnion.1 h
    · exact mem_iUnion.2 ⟨j, s, (left H₁ H₂).injOn (mem_piece H₁ H₂
        (notMem_disc H₁ (beta_notMem H₁ j s) (ball_subset_ball (by norm_num)))) hx hs⟩
    · exact absurd hs.symm (right_ne_left H₁ H₂ (beta_notMem H₂ j s) hx)
  · intro h
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨.inl j, s, rfl⟩

/-- The upper family is in the second piece the β-circles of the second diagram. -/
theorem right_mem_upper_iff {y : H₂.Surface} (hy : y ∈ (right H₁ H₂).source) :
    right H₁ H₂ y ∈ circleSet (upperCircle H₁ H₂) ↔ y ∈ H₂.betaSet := by
  constructor
  · intro h
    obtain ⟨j | j, s, hs⟩ := mem_iUnion.1 h
    · exact absurd hs (left_ne_right H₁ H₂ (beta_notMem H₁ j s) hy)
    · exact mem_iUnion.2 ⟨j, s, (right H₁ H₂).injOn (mem_piece' H₁ H₂
        (notMem_disc H₂ (beta_notMem H₂ j s) (ball_subset_ball (by norm_num)))) hy hs⟩
  · intro h
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨.inr j, s, rfl⟩

/-- In the neck the lower family is the neck curves. -/
theorem neckAt_notMem_lower {r θ : ℝ} (hr : r ∈ Ioc (1 / 8 : ℝ) (1 / 2))
    (hθ : θ ∈ Ioc (-(2 * π)) 0) (h : ∀ q, θ ≠ neckAngle H₁ H₂ q r) :
    neckAt H₁ H₂ r θ ∉ circleSet (lowerCircle H₁ H₂) := by
  have hr' : r ∈ Ioo (1 / 16 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hn := norm_neckAt (θ := θ) (show 0 ≤ r by linarith [hr.1])
  have hmem := neckAt_mem H₁ H₂ (θ := θ) hr'
  have hb : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.2 (hn.trans_lt hr'.2)
  have hsrc := H₁.endChart.map_target (mem_endChart_target H₁ (mem_ball_zero_iff.1 hb))
  intro hL
  rcases hr.2.eq_or_lt with rfl | hlt
  · have hout : H₁.endChart.symm (((1 / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ∉
        H₁.endChart.symm '' ball 0 (1 / 2) := by
      rintro ⟨w, hw, hwe⟩
      rw [mem_ball_zero_iff] at hw
      rw [H₁.endChart.symm.injOn (mem_endChart_target H₁ (hw.trans (by norm_num)))
        (mem_endChart_target H₁ (mem_ball_zero_iff.1 hb)) hwe, hn] at hw
      exact lt_irrefl _ hw
    have hA : _ ∈ H₁.alphaSet := (left_mem_lower_iff H₁ H₂ hout).1 hL
    have hne : ((1 / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
      fun e => by rw [e, norm_zero] at hn; norm_num at hn
    obtain ⟨q, hq⟩ := (DomainFiniteness.symm_mem_curves_iff H₁ hb hne).1 (.inl hA)
    rw [hn] at hq
    refine h q ?_
    rw [neckAngle, bend_of_ge (by norm_num), sub_zero, one_mul, zero_mul, add_zero]
    exact eq_of_exp_eq' hθ (Ioo_subset_Ioc_self (H₁.angle_spec.2 q))
      (mul_left_cancel₀ (by norm_num) hq)
  obtain ⟨(i | i) | i, hi⟩ := mem_iUnion.1 hL
  · obtain ⟨s, hs⟩ := hi
    exact alpha_notMem H₁ i s ((left H₁ H₂).injOn (mem_piece H₁ H₂
      (notMem_disc H₁ (alpha_notMem H₁ i s) (ball_subset_ball (by norm_num)))) hmem hs ▸ hsrc)
  · obtain ⟨s, hs⟩ := hi
    exact right_ne_left H₁ H₂ (alpha_notMem H₂ i s) hmem hs.symm
  · rcases (mem_gluedArc_iff H₁ H₂ i _).1 (range_gluedArcCircle H₁ H₂ i ▸ hi) with
      ⟨x, hx, he⟩ | ⟨y, hy, he⟩ | ⟨q, -, r', hr1, he⟩
    · exact hx.2 ((left H₁ H₂).injOn (mem_piece H₁ H₂ hx.2) hmem he ▸
        ⟨_, mem_ball_zero_iff.2 (hn.trans_lt hlt), rfl⟩)
    · obtain ⟨z, hz1, hz, hzx, rfl⟩ :=
        (left_eq_right_iff H₁ H₂ hmem (mem_piece' H₁ H₂ hy.2)).1 he.symm
      have hzn : ‖z‖ = r := by
        rw [← H₁.endChart.symm.injOn (mem_endChart_target H₁ (mem_ball_zero_iff.1 hb))
          (mem_endChart_target H₁ hz) hzx, hn]
      refine hy.2 ⟨_, mem_ball_zero_iff.2 ?_, rfl⟩
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, div_lt_iff₀ (by linarith), hzn]
      linarith [hr.1]
    · have hn' := norm_neck H₁ H₂ q (show 0 < r' by linarith [hr1.1])
      have h1 := (left H₁ H₂).injOn
        (neckPoint_spec H₁ H₂ q ⟨by linarith [hr1.1], by linarith [hr1.2]⟩).1 hmem he
      have h2 := H₁.endChart.symm.injOn (x₁ := (r' : ℂ) * _)
        (mem_endChart_target H₁ (hn'.trans_lt (by linarith [hr1.2])))
        (mem_endChart_target H₁ (mem_ball_zero_iff.1 hb)) h1
      have hrr : r' = r := by rw [← hn', h2, hn]
      subst hrr
      exact h q (eq_of_exp_eq' hθ (Ioo_subset_Ioc_self (neckAngle_mem H₁ H₂ q r'))
        (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith [hr.1])) h2).symm)

/-- A point of the circle of radius `1/2` is outside the open disc of that radius. -/
theorem halfPoint_notMem {m : ℕ} {Z : PointedMatchedCircle m} (H : AnalyticBorderedDiagram Z)
    (θ : ℝ) : H.endChart.symm (((1 / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ∉
      H.endChart.symm '' ball 0 (1 / 2) := by
  rintro ⟨w, hw, hwe⟩
  have hn := norm_neckAt (θ := θ) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rw [mem_ball_zero_iff] at hw
  rw [H.endChart.symm.injOn (mem_endChart_target H (hw.trans (by norm_num)))
    (mem_endChart_target H (hn.trans_lt (by norm_num))) hwe, hn] at hw
  exact lt_irrefl _ hw

/-- Every angle of the neck can be taken in `(-2π, 0]`. -/
theorem exists_neck_angle (r θ : ℝ) :
    ∃ θ' ∈ Ioc (-(2 * π)) 0, neckAt H₁ H₂ r θ' = neckAt H₁ H₂ r θ := by
  refine ⟨toIocMod Real.two_pi_pos (-(2 * π)) θ, ?_, ?_⟩
  · have := toIocMod_mem_Ioc Real.two_pi_pos (-(2 * π)) θ
    rwa [neg_add_cancel] at this
  · have he : Circle.exp (toIocMod Real.two_pi_pos (-(2 * π)) θ) = Circle.exp θ :=
      Circle.exp_eq_exp.2 ⟨-toIocDiv Real.two_pi_pos (-(2 * π)) θ, by
        rw [toIocMod, zsmul_eq_mul]; push_cast; ring⟩
    have he' := congrArg Subtype.val he
    simp only [Circle.coe_exp] at he'
    rw [neckAt, neckAt, he']

/-- The glued surface consists of the two pieces outside the discs of radius `1/2` and of the
open neck between them. -/
theorem exists_outer_or_neck (p : GluedSurface H₁ H₂) :
    (∃ x ∉ H₁.endChart.symm '' ball 0 (1 / 2), left H₁ H₂ x = p) ∨
      (∃ y ∉ H₂.endChart.symm '' ball 0 (1 / 2), right H₁ H₂ y = p) ∨
      ∃ r ∈ Ioo (1 / 8 : ℝ) (1 / 2), ∃ θ ∈ Ioc (-(2 * π)) 0, neckAt H₁ H₂ r θ = p := by
  have key : ∀ z : ℂ, 1 / 8 < ‖z‖ → ‖z‖ < 1 / 2 → left H₁ H₂ (H₁.endChart.symm z) = p →
      ∃ r ∈ Ioo (1 / 8 : ℝ) (1 / 2), ∃ θ ∈ Ioc (-(2 * π)) 0, neckAt H₁ H₂ r θ = p := by
    intro z h1 h2 hzp
    obtain ⟨θ, hθ, he⟩ := exists_neck_angle H₁ H₂ ‖z‖ (Complex.arg z)
    refine ⟨‖z‖, ⟨h1, h2⟩, θ, hθ, ?_⟩
    rw [he, neckAt, Complex.norm_mul_exp_arg_mul_I, hzp]
  rcases exists_left_or_right H₁ H₂ p with ⟨x, hx, -, rfl⟩ | ⟨y, hy, -, rfl⟩
  · by_cases hd : x ∈ H₁.endChart.symm '' ball 0 (1 / 2)
    · obtain ⟨z, hz, rfl⟩ := hd
      have h4 : 1 / 4 ≤ ‖z‖ := not_lt.1 fun h => hx ⟨z, mem_ball_zero_iff.2 h, rfl⟩
      exact .inr (.inr (key z (by linarith) (mem_ball_zero_iff.1 hz) rfl))
    · exact .inl ⟨x, hd, rfl⟩
  · by_cases hd : y ∈ H₂.endChart.symm '' ball 0 (1 / 2)
    · obtain ⟨z, hz, rfl⟩ := hd
      have h4 : 1 / 4 ≤ ‖z‖ := not_lt.1 fun h => hy ⟨z, mem_ball_zero_iff.2 h, rfl⟩
      rw [mem_ball_zero_iff] at hz
      have hn : ‖1 / (16 * z)‖ = 1 / (16 * ‖z‖) := by
        rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat]
      have a1 : 1 / 8 < ‖1 / (16 * z)‖ := by
        rw [hn, lt_div_iff₀ (by linarith)]; linarith
      have a2 : ‖1 / (16 * z)‖ < 1 / 2 := by
        rw [hn, div_lt_iff₀ (by linarith)]; linarith
      refine .inr (.inr (key _ a1 a2 ?_))
      rw [left_symm_eq_right H₁ H₂ (by linarith) (by linarith)]
      congr 2
      field_simp
    · exact .inr (.inl ⟨y, hd, rfl⟩)

/-- The complement of a family of curves of the glued surface is connected when it is so outside
both discs, the direction of the basepoints misses it, and points of the neck off it move off it
to the outside of the first disc. -/
theorem isPreconnected_compl {L : Set (GluedSurface H₁ H₂)} {A₁ : Set H₁.Surface}
    {A₂ : Set H₂.Surface} (hA₁ : IsRadial H₁ A₁) (hA₂ : IsRadial H₂ A₂)
    (hU₁ : IsPreconnected ({H₁.puncture} ∪ A₁)ᶜ) (hU₂ : IsPreconnected ({H₂.puncture} ∪ A₂)ᶜ)
    (hleft : ∀ x ∉ H₁.endChart.symm '' ball 0 (1 / 2), (left H₁ H₂ x ∈ L ↔ x ∈ A₁))
    (hright : ∀ y ∉ H₂.endChart.symm '' ball 0 (1 / 2), (right H₁ H₂ y ∈ L ↔ y ∈ A₂))
    (hbase : ∀ r ∈ Icc (1 / 8 : ℝ) (1 / 2), neckAt H₁ H₂ r 0 ∉ L)
    (hneck : ∀ r ∈ Ioo (1 / 8 : ℝ) (1 / 2), ∀ θ ∈ Ioc (-(2 * π)) 0, neckAt H₁ H₂ r θ ∉ L →
      ∃ f : ℝ → ℝ, Continuous f ∧ f r = θ ∧ ∀ s ∈ Icc r (1 / 2), neckAt H₁ H₂ s (f s) ∉ L) :
    IsPreconnected Lᶜ ∧ gluedBasepoint H₁ H₂ ∉ L := by
  have hb : gluedBasepoint H₁ H₂ ∉ L := hbase _ ⟨by norm_num, by norm_num⟩
  refine ⟨isPreconnected_of_forall (gluedBasepoint H₁ H₂) fun p hp => ?_, hb⟩
  set D₁ := (H₁.endChart.symm '' ball 0 (1 / 2))ᶜ with hD₁
  set D₂ := (H₂.endChart.symm '' ball 0 (1 / 2))ᶜ with hD₂
  set P₁ := left H₁ H₂ '' (D₁ \ A₁)
  set P₂ := right H₁ H₂ '' (D₂ \ A₂)
  set B := (fun r => neckAt H₁ H₂ r 0) '' Icc (1 / 8 : ℝ) (1 / 2)
  have hout : ∀ {m : ℕ} {Z : PointedMatchedCircle m} (H : AnalyticBorderedDiagram Z) (θ : ℝ),
      H.endChart.symm (((1 / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ∈
        (H.endChart.symm '' ball 0 (1 / 2))ᶜ := fun H θ => halfPoint_notMem H θ
  have hP₁ : IsPreconnected P₁ ∧ P₁ ⊆ Lᶜ :=
    ⟨(isPreconnected_outside H₁ hA₁ hU₁).image _
      ((left H₁ H₂).continuousOn.mono fun x hx => mem_piece H₁ H₂ hx.1),
      fun q ⟨x, hx, hq⟩ => hq ▸ fun h => hx.2 ((hleft x hx.1).1 h)⟩
  have hP₂ : IsPreconnected P₂ ∧ P₂ ⊆ Lᶜ :=
    ⟨(isPreconnected_outside H₂ hA₂ hU₂).image _
      ((right H₁ H₂).continuousOn.mono fun y hy => mem_piece' H₁ H₂ hy.1),
      fun q ⟨y, hy, hq⟩ => hq ▸ fun h => hy.2 ((hright y hy.1).1 h)⟩
  have hB : IsPreconnected B ∧ B ⊆ Lᶜ :=
    ⟨isPreconnected_Icc.image _ ((continuousOn_neckAt H₁ H₂ continuous_const).mono
      fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩),
      fun q ⟨r, hr, hq⟩ => hq ▸ hbase r hr⟩
  have hB1 : neckAt H₁ H₂ (1 / 2) 0 ∈ P₁ :=
    ⟨_, ⟨hout H₁ 0, fun h => hbase (1 / 2) ⟨by norm_num, le_rfl⟩
      ((hleft _ (hout H₁ 0)).2 h)⟩, rfl⟩
  have h8 : neckAt H₁ H₂ (1 / 8) 0 =
      right H₁ H₂ (H₂.endChart.symm (((1 / 2 : ℝ) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I))) := by
    rw [neckAt, left_symm_eq_right H₁ H₂ (by simp; norm_num) (by simp; norm_num)]
    congr 2
    simp
    norm_num
  have hB2 : neckAt H₁ H₂ (1 / 8) 0 ∈ P₂ :=
    ⟨_, ⟨hout H₂ 0, fun h => hbase (1 / 8) ⟨le_rfl, by norm_num⟩
      (h8 ▸ (hright _ (hout H₂ 0)).2 h)⟩, h8.symm⟩
  set C := P₁ ∪ B ∪ P₂
  have hC : IsPreconnected C ∧ C ⊆ Lᶜ :=
    ⟨IsPreconnected.union (neckAt H₁ H₂ (1 / 8) 0)
      (.inr ⟨_, ⟨le_rfl, by norm_num⟩, rfl⟩) hB2
      (IsPreconnected.union (neckAt H₁ H₂ (1 / 2) 0) hB1 ⟨_, ⟨by norm_num, le_rfl⟩, rfl⟩
        hP₁.1 hB.1) hP₂.1,
      union_subset (union_subset hP₁.2 hB.2) hP₂.2⟩
  have hbC : gluedBasepoint H₁ H₂ ∈ C := .inl (.inr ⟨_, ⟨by norm_num, by norm_num⟩, rfl⟩)
  suffices p ∈ C ∨ ∃ r ∈ Ioo (1 / 8 : ℝ) (1 / 2), ∃ θ ∈ Ioc (-(2 * π)) 0,
      neckAt H₁ H₂ r θ = p by
    rcases this with h | ⟨r, hr, θ, hθ, rfl⟩
    · exact ⟨C, hC.2, hbC, h, hC.1⟩
    obtain ⟨f, hf, hfr, hfL⟩ := hneck r hr θ hθ hp
    set Q := (fun s => neckAt H₁ H₂ s (f s)) '' Icc r (1 / 2)
    have hQ : IsPreconnected Q := isPreconnected_Icc.image _
      ((continuousOn_neckAt H₁ H₂ hf).mono fun s hs =>
        ⟨by linarith [hs.1, hr.1], by linarith [hs.2]⟩)
    have hend : neckAt H₁ H₂ (1 / 2) (f (1 / 2)) ∈ C :=
      .inl (.inl ⟨_, ⟨hout H₁ _, fun h => hfL _ ⟨hr.2.le, le_rfl⟩
        ((hleft _ (hout H₁ _)).2 h)⟩, rfl⟩)
    exact ⟨C ∪ Q, union_subset hC.2 fun q ⟨s, hs, hq⟩ => hq ▸ hfL s hs, .inl hbC,
      .inr ⟨r, ⟨le_rfl, hr.2.le⟩, by simp only [hfr]⟩,
      IsPreconnected.union _ hend ⟨_, ⟨hr.2.le, le_rfl⟩, rfl⟩ hC.1 hQ⟩
  rcases exists_outer_or_neck H₁ H₂ p with ⟨x, hd, rfl⟩ | ⟨y, hd, rfl⟩ | h
  · exact .inl (.inl (.inl ⟨x, ⟨hd, fun h => hp ((hleft x hd).2 h)⟩, rfl⟩))
  · exact .inl (.inr ⟨y, ⟨hd, fun h => hp ((hright y hd).2 h)⟩, rfl⟩)
  · exact .inr h

/-- Off the lower circles the glued surface is connected, and the basepoint is off them. -/
theorem isPreconnected_compl_lowerCircle :
    IsPreconnected (circleSet (lowerCircle H₁ H₂))ᶜ ∧
      gluedBasepoint H₁ H₂ ∉ circleSet (lowerCircle H₁ H₂) := by
  have hU : ∀ {m : ℕ} {Z : PointedMatchedCircle m} (H : AnalyticBorderedDiagram Z),
      IsPreconnected ({H.puncture} ∪ H.alphaSet)ᶜ := by
    intro m Z H
    rw [union_eq_right.2 (singleton_subset_iff.2 (.inl (.inl rfl)))]
    exact H.connected.1.isPreconnected
  have hzero : (0 : ℝ) ∈ Ioc (-(2 * π)) 0 := ⟨neg_lt_zero.2 (by positivity), le_rfl⟩
  have hb : ∀ r ∈ Ioc (1 / 8 : ℝ) (1 / 2), neckAt H₁ H₂ r 0 ∉ circleSet (lowerCircle H₁ H₂) :=
    fun r hr => neckAt_notMem_lower H₁ H₂ hr hzero
      fun q => (neckAngle_mem H₁ H₂ q r).2.ne'
  refine isPreconnected_compl H₁ H₂ (alphaSet_radial H₁) (alphaSet_radial H₂) (hU H₁) (hU H₂)
    (fun x hx => left_mem_lower_iff H₁ H₂ hx) (fun y hy => right_mem_lower_iff H₁ H₂ hy)
    (fun r hr => ?_) fun r hr θ hθ hL => ?_
  · rcases hr.1.eq_or_lt with rfl | h
    · rw [neckAt, left_symm_eq_right H₁ H₂ (by simp; norm_num) (by simp; norm_num)]
      have hz : (1 / (16 * ((((1 / 8 : ℝ)) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)))) =
          ((1 / 2 : ℝ) : ℂ) := by
        simp
        norm_num
      rw [hz]
      have hball : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by simp; norm_num
      have hout : H₂.endChart.symm ((1 / 2 : ℝ) : ℂ) ∉ H₂.endChart.symm '' ball 0 (1 / 2) := by
        rintro ⟨w, hw, hwe⟩
        rw [mem_ball_zero_iff] at hw
        rw [H₂.endChart.symm.injOn (mem_endChart_target H₂ (hw.trans (by norm_num)))
          (mem_endChart_target H₂ (mem_ball_zero_iff.1 hball)) hwe] at hw
        simp at hw
      rw [right_mem_lower_iff H₁ H₂ hout]
      intro hA
      obtain ⟨q, hq⟩ := (DomainFiniteness.symm_mem_curves_iff H₂ hball
        (Complex.ofReal_ne_zero.2 (by norm_num))).1 (.inl hA)
      refine (H₂.angle_spec.2 q).2.ne (eq_of_exp_eq' (Ioo_subset_Ioc_self (H₂.angle_spec.2 q))
        hzero ?_)
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at hq
      have := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by norm_num : (1 / 2 : ℝ) ≠ 0))
        ((mul_one _).trans hq).symm
      simpa using this
    · exact hb r ⟨h, hr.2⟩
  · have hoff : ∀ q, θ ≠ neckAngle H₁ H₂ q r := fun q hq => hL (mem_iUnion.2
      ⟨.inr (W.reverse.matching q), (range_gluedArcCircle H₁ H₂ _).symm ▸
        (mem_gluedArc_iff H₁ H₂ _ _).2 (.inr (.inr ⟨q, rfl, r, hr, hq ▸ rfl⟩))⟩)
    obtain ⟨f, hf, hfr, hfs⟩ := exists_between (fun q => (contDiff_neckAngle H₁ H₂ q).continuous)
      (neckAngle_mem H₁ H₂) (neckAngle_strictAnti H₁ H₂) hθ hoff
    exact ⟨f, hf, hfr, fun s hs => neckAt_notMem_lower H₁ H₂
      ⟨hr.1.trans_le hs.1, hs.2⟩ (hfs s).1 (hfs s).2⟩

/-- Off the upper circles the glued surface is connected, and the basepoint is off them. -/
theorem isPreconnected_compl_upperCircle :
    IsPreconnected (circleSet (upperCircle H₁ H₂))ᶜ ∧
      gluedBasepoint H₁ H₂ ∉ circleSet (upperCircle H₁ H₂) := by
  have hb : ∀ r ∈ Icc (1 / 8 : ℝ) (1 / 2), ∀ θ : ℝ,
      neckAt H₁ H₂ r θ ∉ circleSet (upperCircle H₁ H₂) := by
    intro r hr θ
    rw [neckAt, left_mem_upper_iff H₁ H₂
      (neckAt_mem H₁ H₂ ⟨by linarith [hr.1], by linarith [hr.2]⟩)]
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (H₁.circle_spec.1 j).2 hj (H₁.endChart.map_target (mem_endChart_target H₁
      ((norm_neckAt (by linarith [hr.1])).trans_lt (by linarith [hr.2]))))
  exact isPreconnected_compl H₁ H₂ (betaSet_radial H₁) (betaSet_radial H₂)
    H₁.connected.2.isPreconnected H₂.connected.2.isPreconnected
    (fun x hx => left_mem_upper_iff H₁ H₂ (mem_piece H₁ H₂ hx))
    (fun y hy => right_mem_upper_iff H₁ H₂ (mem_piece' H₁ H₂ hy)) (fun r hr => hb r hr 0)
    fun r hr θ _ _ => ⟨fun _ => θ, continuous_const, rfl,
      fun s hs => hb s ⟨hr.1.le.trans hs.1, hs.2⟩ θ⟩

end BorderedFloer.Gluing
