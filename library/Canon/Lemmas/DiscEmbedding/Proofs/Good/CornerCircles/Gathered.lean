/-
Gathered circles of corners near the discs and the filled corners.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Gathered
import Canon.Lemmas.DiscEmbedding.Proofs.Good.CornerCircles.Collar

/-!
# Gathered circles off the discs and the filled corners

Near its core a gathered circle of a corner is off the discs and the filled corners wherever the
normal coordinate is not `0` and, over the short interval of the corner, lies in the cone round the
positive ray: there the normal coordinate is never real in the frame of the corner.  Off the
interval its middle surface lies on the discs.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_gatheredCircle_notMem`: the cone is free.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_gatheredCircle_mem`: the middle surface.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

open PairTube

/-- A positive multiple of the normal coordinate in the squeeze. -/
theorem exists_univBall_eq_mul {η : ℝ} (hη : 0 < η) (w : ℂ) :
    ∃ k : ℝ, 0 < k ∧ OpenPartialHomeomorph.univBall (0 : ℂ) η w = (k : ℂ) * w :=
  ⟨η / √(1 + ‖w‖ ^ 2), div_pos hη (Real.sqrt_pos.2 (by positivity)), by
    rw [HandleCalculus.Wall.univBall_eq_squash hη, HandleCalculus.Wall.squash, real_smul]⟩

/-- In the cone round the positive ray the coordinate of the corner is not real. -/
theorem im_conj_cornerPhase_mul_neg {w : ℂ} (hw : |w.im| < w.re) :
    ((starRingEnd ℂ) cornerPhase * w).im < 0 := by
  have h : ((starRingEnd ℂ) cornerPhase * w).im = √2 / 2 * (w.im - w.re) := by
    simp only [cornerPhase, mul_im, conj_re, conj_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
      Real.sin_pi_div_four, Real.cos_pi_div_four]
    ring
  rw [h]
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith [(abs_lt.1 hw).2])

/-- Before the half turn the two heights of a place of the corner vanish only together with the
place beside the curve and the height in the fibre. -/
theorem cornerModel_im_eq_zero (b : Bool) (t : ℝ) {p : ℂ × ℂ} (hp : p.1.re ≤ 9 / 8)
    (h1 : (cornerModel b t p).1.im = 0) (h2 : (cornerModel b t p).2.im = 0) : p.2.im = 0 := by
  simp [cornerModel, cornerTurn_of_le hp, Complex.cos_ofReal_re, Complex.sin_ofReal_re] at h1 h2
  have hu := Real.sin_sq_add_cos_sq (cornerAngle p.1.re)
  have hσ : signValue b * signValue b = 1 := by cases b <;> simp [signValue]
  set c := Real.cos (cornerAngle p.1.re)
  set s := Real.sin (cornerAngle p.1.re)
  set σ := signValue b
  have h0 : p.1.im = 0 := by
    linear_combination s * h1 + σ * c * h2 - p.1.im * hu - p.1.im * c ^ 2 * hσ
  rw [h0] at h1 h2
  linear_combination (-σ * c) * h1 + s * h2 - p.2.im * hu - p.2.im * c ^ 2 * hσ

namespace PlumbedDiscs.CornerPlan

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq : (ι × ℂ) × (ι × ℂ)}

/-- The middle of a row is off the filled corners. -/
theorem loop_row_notMem_fins (h : pq ∈ C.pairs) {σ : ℝ}
    (hσ : σ ∈ Icc (2 * P.scale) (P.len - 2 * P.scale)) :
    C.toFun pq.1.1 (P.move pq.1.1 (P.start pq + σ), 0) ∉ P.fins := by
  obtain ⟨ht, -, -⟩ := P.scale_pos
  intro hm
  obtain ⟨pq', h', ⟨u, τ⟩, ⟨hu, hτ⟩, he⟩ := mem_iUnion₂.1 hm
  obtain ⟨h1, h2⟩ := max_le_iff.1 (P.smul_cornerPlace_bounds hu hτ).1
  obtain ⟨-, ⟨-, ha⟩ | ⟨-, hb⟩⟩ := P.box_ne_row h h' hσ (a := (u • P.cornerPlace τ).1)
    (b := (u • P.cornerPlace τ).2) (by linarith) (by linarith) (by simpa [Prod.add_def] using he)
  · rw [ha, norm_real, Real.norm_of_nonneg (by linarith [hσ.1])] at h1
    linarith [hσ.1]
  · rw [← norm_sheetFlip (C.sign pq), hb, norm_real,
      Real.norm_of_nonpos (by linarith [hσ.2])] at h2
    linarith [hσ.2]

/-- **The cone is free**, where only the places of the corner ask for it. -/
theorem exists_gatheredCircle_notMem_of_corner [T2Space M] [Finite ι] (h : pq ∈ C.pairs) {η : ℝ}
    (hη : 0 < η) (hηt : η ≤ P.scale) (htube : IsTube J circlePeriods (P.circle η pq)) :
    ∃ r > (0 : ℝ), ∀ z w : ℂ, |z.im| ≤ r → w ≠ 0 → ‖w‖ ≤ r →
      (7 / 16 < Int.fract (cornerGather z.re) → 0 < w.re ∧ |w.im| < w.re) →
      P.gatheredCircle η pq (z, w) ∉ C.support ∪ P.fins := by
  classical
  obtain ⟨ht, htr, htl⟩ := P.scale_pos
  have hA := P.isTube_gatheredCircle htube
  have hfins : IsClosed P.fins :=
    (C.pairs.finite_toSet.isCompact_biUnion fun _ h => P.isCompact_fin h).isClosed
  set φc : ℂ := (starRingEnd ℂ) cornerPhase
  set T : (ℝ × ℂ) × ℝ → ℝ := fun u => cornerGather u.2 with hTdef
  set U : (ℝ × ℂ) × ℝ → ℝ := fun u => OpenPartialHomeomorph.univBall (0 : ℝ) η u.1.1
  set V : (ℝ × ℂ) × ℝ → ℂ := fun u => OpenPartialHomeomorph.univBall (0 : ℂ) η u.1.2
  have hTc : Continuous T := contDiff_cornerGather.continuous.comp continuous_snd
  have hUc : Continuous U :=
    (OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).continuous.comp
      (continuous_fst.comp continuous_fst)
  have hVc : Continuous V :=
    (OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).continuous.comp
      (continuous_snd.comp continuous_fst)
  have hTn : ∀ c : ℤ, Continuous fun u => T u - (c : ℝ) := fun c => hTc.sub continuous_const
  have hU : ∀ u, |U u| < P.scale := fun u => lt_of_lt_of_le (by
    simpa [U] using univBall_mem_ball (0 : ℝ) hη u.1.1) hηt
  have hV : ∀ u, ‖V u‖ < P.scale := fun u => lt_of_lt_of_le (by
    simpa [V] using univBall_mem_ball (0 : ℂ) hη u.1.2) hηt
  have hV0 : ∀ u, u.1.2 ≠ 0 → V u ≠ 0 := fun u hu h0 => hu
    (univBall_injective (0 : ℂ) η (h0.trans (OpenPartialHomeomorph.univBall_apply_zero _ _).symm))
  have hQ : ∀ u : (ℝ × ℂ) × ℝ, P.gatheredCircle η pq (⟨u.2, u.1.1⟩, u.1.2) =
      P.loop pq ((T u : ℂ) + (U u : ℂ) * I, V u) := fun u => by
    simp [gatheredCircle, circle, bandCircle, gatherPlace, T, U, V]
  have key : ∀ᶠ q : ℝ × ℂ in 𝓝 0, ∀ s ∈ Icc (0 : ℝ) 1, q.2 ≠ 0 →
      (7 / 16 < Int.fract (cornerGather s) → 0 < q.2.re ∧ |q.2.im| < q.2.re) →
      P.gatheredCircle η pq (⟨s, q.1⟩, q.2) ∉ C.support ∪ P.fins := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    set y : (ℝ × ℂ) × ℝ := (0, s)
    have hU0 : U y = 0 := by simp [U, y, OpenPartialHomeomorph.univBall_apply_zero]
    have hV00 : V y = 0 := by simp [V, y, OpenPartialHomeomorph.univBall_apply_zero]
    rcases row_or_box (T y) with ⟨n, hx⟩ | ⟨n, hx⟩
    · -- on the row
      have hσ := P.stripPos_mem hx
      set R : (ℝ × ℂ) × ℝ → ℂ × ℂ := fun u =>
        P.rowParam pq n ((T u : ℂ) + (U u : ℂ) * I, V u) with hR
      have hRc : Continuous R := by
        have h1 := (P.contDiff pq.1.1).continuous
        have h2 := (contDiff_stripPos P.scale P.len).continuous
        simp only [hR, rowParam]
        fun_prop
      have hR0 : R y =
          (P.move pq.1.1 (P.start pq + (stripPos P.scale P.len (T y - n) : ℝ)), 0) := by
        simp [hR, rowParam, hU0, hV00]
      have hoff : ∀ᶠ u in 𝓝 y, C.toFun pq.1.1 (R u) ∉ P.fins := by
        have hnorm := P.norm_lt pq h _
          ⟨(by linarith [hσ.1] : 0 ≤ stripPos P.scale P.len (T y - n)), by linarith [hσ.2]⟩
        refine (ContinuousAt.comp (g := C.toFun pq.1.1) ?_ hRc.continuousAt).preimage_mem_nhds
          (hfins.isOpen_compl.mem_nhds ?_)
        · rw [hR0]
          exact (C.contMDiffOn pq.1.1).continuousOn.continuousAt
            ((isOpen_ball.prod isOpen_ball).mem_nhds
              ⟨mem_ball_zero_iff.2 (hnorm.trans one_lt_two), mem_ball_self C.radius_pos⟩)
        · show C.toFun pq.1.1 (R y) ∉ P.fins
          rw [hR0]
          exact P.loop_row_notMem_fins h hσ
      filter_upwards [hoff, (hRc.tendsto' y _ hR0).eventually
          (P.eventually_notMem_support_row h hσ),
        (hTn n).continuousAt.eventually_const_lt
          (show -(1 / 16) < T y - n by linarith [hx.1]),
        (hTn n).continuousAt.eventually_lt_const
          (show T y - n < 5 / 16 by linarith [hx.2])] with u hu hu' hu1 hu2 hu0 _
      rw [hQ u, P.loop_eq_row h (n := n) (by simpa using And.intro hu1 hu2) (by simpa using hU u)]
      refine fun hm => hm.elim (hu' ?_) hu
      simp [hR, rowParam, cornerPhase_ne_zero, hV0 u hu0]
    · -- in the box
      set τ : (ℝ × ℂ) × ℝ → ℝ := fun u => 4 * (T u - n) - 2
      have hτc : Continuous τ :=
        (continuous_const.mul (hTc.sub continuous_const)).sub continuous_const
      set K : (ℝ × ℂ) × ℝ → ℂ × ℂ := fun u => cornerModel (C.sign pq) P.scale
        ((τ u : ℂ) + (U u : ℂ) * I, φc * V u) with hK
      have hKc : Continuous K :=
        (contDiff_cornerModel _ _).continuous.comp (by fun_prop)
      have hK0 : K y = (((P.scale * cornerFoot (τ y) : ℝ) : ℂ),
          ((-(P.scale * cornerFoot (1 - τ y)) : ℝ) : ℂ)) := by
        simp only [hK, hU0, hV00, mul_zero, ofReal_zero, zero_mul, add_zero, cornerModel_axis]
      obtain ⟨hb1, hb2⟩ := P.norm_box_lt (τ := τ y)
        ⟨by simp only [τ]; linarith [hx.1], by simp only [τ]; linarith [hx.2]⟩
      have hw : ∀ u, u.1.2 ≠ 0 → φc * V u ≠ 0 := fun u hu =>
        mul_ne_zero ((map_ne_zero _).2 cornerPhase_ne_zero) (hV0 u hu)
      -- on the interval of the corner the cone gives a height in the fibre
      have hY : 0 ≤ τ y → ∀ᶠ u in 𝓝 y,
          (7 / 16 < Int.fract (T u) → 0 < u.1.2.re ∧ |u.1.2.im| < u.1.2.re) →
            (φc * V u).im < 0 := fun h0 => by
        filter_upwards [(hTn n).continuousAt.eventually_const_lt
            (show (7 / 16 : ℝ) < T y - n by simp only [τ] at h0; linarith),
          (hTn n).continuousAt.eventually_lt_const
            (show T y - n < 1 by linarith [hx.2])] with u hu hu' hcone
        have hf : Int.fract (T u) = T u - n :=
          Int.fract_eq_iff.2 ⟨by linarith, hu', n, by ring⟩
        obtain ⟨-, him⟩ := hcone (by rw [hf]; linarith)
        obtain ⟨k, hk, hke⟩ := exists_univBall_eq_mul hη u.1.2
        rw [show V u = _ from hke, mul_left_comm, im_ofReal_mul]
        exact mul_neg_of_pos_of_neg hk (im_conj_cornerPhase_mul_neg him)
      have hall : ∀ᶠ u in 𝓝 y, u.1.2 ≠ 0 →
          (7 / 16 < Int.fract (T u) → 0 < u.1.2.re ∧ |u.1.2.im| < u.1.2.re) →
          (K u).1 ≠ 0 ∧ (K u).2 ≠ 0 ∧ (P.scale < ‖K u‖ ∨ (K u).1.im ≠ 0 ∨ (K u).2.im ≠ 0) := by
        rcases lt_or_ge (τ y) 0 with h0 | h0
        · filter_upwards [hτc.continuousAt.eventually_lt_const h0] with u hu hu0 _
          have hne := hw u hu0
          have e := cornerModel_of_le (C.sign pq) P.scale
            (p := ((τ u : ℂ) + (U u : ℂ) * I, φc * V u)) (by simpa using hu.le)
          have hre : (K u).2.re = -(P.scale * (1 - τ u)) := by
            rw [hK]; dsimp only; rw [e]
            cases C.sign pq <;> simp [sheetFlip]
          have hlt : P.scale < |(K u).2.re| := by
            rw [hre, abs_neg, abs_of_pos (by nlinarith)]
            nlinarith
          refine ⟨fun e1 => ?_, fun e2 => ?_,
            Or.inl (hlt.trans_le ((abs_re_le_norm _).trans (norm_snd_le _)))⟩
          · rw [hK] at e1; dsimp only at e1; rw [e] at e1
            have := congrArg (sheetFlip (C.sign pq)) e1
            rw [sheetFlip_sheetFlip, sheetFlip_zero] at this
            exact hne (by simpa using this)
          · rw [e2] at hlt; simp at hlt; linarith
        rcases le_or_gt (τ y) 1 with h1 | h1
        swap
        · filter_upwards [hτc.continuousAt.eventually_const_lt h1] with u hu hu0 _
          have hne := hw u hu0
          have e2 := cornerModel_snd_of_ge (C.sign pq) P.scale
            (p := ((τ u : ℂ) + (U u : ℂ) * I, φc * V u)) (by simp; linarith)
          have hre : (K u).1.re = P.scale * τ u := by
            simp [hK, cornerModel, cornerAngle, Real.smoothTransition.one_of_one_le
              (show (1 : ℝ) ≤ 3 * τ u - 1 by linarith), cornerFoot_of_le
              (show (1 / 4 : ℝ) ≤ τ u by linarith)]
          have hlt : P.scale < |(K u).1.re| := by
            rw [hre, abs_of_pos (by nlinarith)]
            nlinarith
          refine ⟨fun e1 => ?_, fun e => ?_,
            Or.inl (hlt.trans_le ((abs_re_le_norm _).trans (norm_fst_le _)))⟩
          · rw [e1] at hlt; simp at hlt; linarith
          · rw [hK] at e; dsimp only at e; rw [e2] at e
            simp [cornerFoot_of_nonpos (show 1 - τ u ≤ 0 by linarith)] at e
            exact hne (by simpa using e)
        filter_upwards [hY h0, hτc.continuousAt.eventually_lt_const
            (show τ y < 9 / 8 by linarith),
          (show ∀ᶠ u in 𝓝 y, τ u < 1 / 3 ∨ (K u).1 ≠ 0 by
            rcases h0.eq_or_lt with h0 | h0
            · exact (hτc.continuousAt.eventually_lt_const
                (show τ y < 1 / 3 by linarith)).mono fun _ => Or.inl
            · refine ((continuous_fst.comp hKc).continuousAt.eventually_ne ?_).mono fun _ => Or.inr
              show (K y).1 ≠ 0
              rw [hK0]
              exact ofReal_ne_zero.2 (mul_pos ht (cornerFoot_pos h0)).ne'),
          (show ∀ᶠ u in 𝓝 y, 2 / 3 < τ u ∨ (K u).2 ≠ 0 by
            rcases h1.eq_or_lt with h1 | h1
            · exact (hτc.continuousAt.eventually_const_lt
                (show 2 / 3 < τ y by linarith)).mono fun _ => Or.inl
            · refine ((continuous_snd.comp hKc).continuousAt.eventually_ne ?_).mono fun _ => Or.inr
              show (K y).2 ≠ 0
              rw [hK0]
              exact ofReal_ne_zero.2
                (neg_ne_zero.2 (mul_pos ht (cornerFoot_pos (sub_pos.2 h1))).ne'))]
          with u hu hu9 hfst hsnd hu0 hcone
        have him := hu hcone
        have hp : ((τ u : ℂ) + (U u : ℂ) * I).re ≤ 9 / 8 := by simpa using hu9.le
        refine ⟨?_, ?_, Or.inr ?_⟩
        · rcases hfst with h | h
          · intro e
            have := congrArg Complex.im e
            rw [hK] at this
            rw [im_cornerModel_fst _ _ (by simpa using h.le), zero_im] at this
            rcases mul_eq_zero.1 (neg_eq_zero.1 this) with h' | h'
            · revert h'
              cases C.sign pq <;> simp [signValue]
            · exact him.ne h'
          · exact h
        · rcases hsnd with h | h
          · intro e
            have := congrArg Complex.im e
            rw [hK] at this
            rw [cornerModel_snd_of_ge _ _ (by simpa using h.le), zero_im] at this
            simp [cornerTurn_of_le hu9.le] at this
            exact him.ne (by rw [mul_im]; linarith)
          · exact h
        · exact not_and_or.1 fun h => him.ne (cornerModel_im_eq_zero _ _ hp h.1 h.2)
      filter_upwards [hall,
        ((continuous_fst.comp hKc).norm.tendsto y).eventually_lt_const
          (show ‖(K y).1‖ < 8 * P.scale by rw [hK0]; exact hb1),
        ((continuous_snd.comp hKc).norm.tendsto y).eventually_lt_const
          (show ‖(K y).2‖ < 8 * P.scale by rw [hK0]; exact hb2),
        (hTn n).continuousAt.eventually_const_lt hx.1,
        (hTn n).continuousAt.eventually_lt_const
          (show T y - n < 17 / 16 by linarith [hx.2])] with u hu hn1 hn2 hT1 hT2 hu0 hcone
      obtain ⟨h1, h2, h3⟩ := hu hu0 hcone
      rw [hQ u, P.loop_eq_box h (n := n) (by simpa using And.intro hT1 hT2) (by simpa using hU u)
        (hV u)]
      have e : P.boxParam pq n ((T u : ℂ) + (U u : ℂ) * I, V u) = K u := by
        simp [hK, boxParam, τ, φc]
      rw [e]
      intro hm
      rcases hm with hm | hm
      · have := box_notMem_support h (hn1.trans_le htr) (hn2.trans_le htr) h1 h2
        exact this (by rwa [Prod.add_def, zero_add] at hm)
      · obtain ⟨hle, him1, him2, -⟩ := P.bounds_of_mem_fins h (max_lt hn1 hn2) hm
        rcases h3 with h3 | h3 | h3
        exacts [h3.not_ge hle, h3 him1, h3 him2]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 key
  refine ⟨r / 2, half_pos hr, fun z w hz hw0 hw hcone => ?_⟩
  have hfloor : z - (⌊z.re⌋ : ℂ) = ⟨Int.fract z.re, z.im⟩ :=
    Complex.ext (by simp [Int.self_sub_floor]) (by simp)
  have hper : P.gatheredCircle η pq (z, w) =
      P.gatheredCircle η pq (⟨Int.fract z.re, z.im⟩, w) :=
    (hA.eq_iff _ _).2 ⟨rfl, mem_circlePeriods.2 ⟨-⌊z.re⌋, by rw [← hfloor]; simp⟩⟩
  rw [hper]
  refine hball (z.im, w) (mem_ball_zero_iff.2 (max_lt ?_ ?_)) _
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ hw0 fun hm => hcone ?_
  · rw [Real.norm_eq_abs]; exact hz.trans_lt (half_lt_self hr)
  · exact hw.trans_lt (half_lt_self hr)
  · rwa [← Int.fract_add_floor z.re, cornerGather_add_int, Int.fract_add_intCast]

/-- **The cone is free** near whole turns. -/
theorem exists_gatheredCircle_notMem [T2Space M] [Finite ι] (h : pq ∈ C.pairs) {η : ℝ}
    (hη : 0 < η) (hηt : η ≤ P.scale) (htube : IsTube J circlePeriods (P.circle η pq)) :
    ∃ r > (0 : ℝ), ∀ z w : ℂ, |z.im| ≤ r → w ≠ 0 → ‖w‖ ≤ r →
      (∀ n : ℤ, |z.re - (n : ℝ)| ≤ 3 / 32 → 0 < w.re ∧ |w.im| < w.re) →
      P.gatheredCircle η pq (z, w) ∉ C.support ∪ P.fins := by
  obtain ⟨r, hr, hfree⟩ := P.exists_gatheredCircle_notMem_of_corner h hη hηt htube
  refine ⟨r, hr, fun z w hz hw0 hw hcone => hfree z w hz hw0 hw fun hc =>
    hcone (⌊z.re⌋ + 1) ?_⟩
  have hs := lt_of_fract_cornerGather hc
  rw [Int.fract] at hs
  push_cast
  rw [abs_le]
  constructor <;> linarith [Int.lt_floor_add_one z.re]

/-- **The middle surface** lies on the discs off the interval of the corner. -/
theorem exists_gatheredCircle_mem (h : pq ∈ C.pairs) {η : ℝ} (hη : 0 < η) (hηt : η ≤ P.scale) :
    ∃ r > (0 : ℝ), ∀ z : ℂ, |z.im| ≤ r → Int.fract z.re ≤ 29 / 32 →
      P.gatheredCircle η pq (z, 0) ∈ C.support := by
  obtain ⟨ht, htr, htl⟩ := P.scale_pos
  set U : ℝ → ℝ := fun t => OpenPartialHomeomorph.univBall (0 : ℝ) η t
  have hUc : Continuous U :=
    (OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).continuous
  have key : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) (1 / 4),
      ‖P.move pq.1.1 (P.start pq + ((stripPos P.scale P.len x : ℝ) + (U u : ℂ) * I))‖ < 1 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x hx => ?_
    have hσ := P.stripPos_mem hx
    have hc : Continuous fun q : ℝ × ℝ =>
        ‖P.move pq.1.1 (P.start pq + ((stripPos P.scale P.len q.2 : ℝ) + (U q.1 : ℂ) * I))‖ := by
      have h1 := (P.contDiff pq.1.1).continuous
      have h2 := (contDiff_stripPos P.scale P.len).continuous
      fun_prop
    refine (hc.tendsto' (0, x) _ rfl).eventually_lt_const ?_
    simpa [U, OpenPartialHomeomorph.univBall_apply_zero] using
      P.norm_lt pq h _ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 key
  refine ⟨r / 2, half_pos hr, fun z hz hf => ?_⟩
  have hU : |U z.im| < P.scale := lt_of_lt_of_le (by
    simpa [U] using univBall_mem_ball (0 : ℝ) hη z.im) hηt
  set x := cornerGather z.re with hxdef
  have hx : Int.fract x ≤ 7 / 16 := not_lt.1 fun hlt => by
    linarith [lt_of_fract_cornerGather hlt]
  have hfl : x - (⌊x⌋ : ℤ) = Int.fract x := rfl
  rw [gatheredCircle, circle, bandCircle, gatherPlace_re, gatherPlace_im, ← hxdef,
    OpenPartialHomeomorph.univBall_apply_zero]
  rcases le_or_gt (Int.fract x) (1 / 4) with hle | hlt
  · rw [P.loop_eq_row h (n := ⌊x⌋) (by simp; constructor <;> linarith [Int.fract_nonneg x])
      (by simpa using hU)]
    refine mem_iUnion.2 ⟨pq.1.1, _, mem_closedBall_zero_iff.2 (hball z.im (mem_ball_zero_iff.2
      (by rw [Real.norm_eq_abs]; linarith)) _ ⟨Int.fract_nonneg x, hle⟩).le, ?_⟩
    simp [rowParam, U]
  · rw [P.loop_eq_box h (n := ⌊x⌋) (by simp; constructor <;> linarith) (by simpa using hU)
      (by simpa using ht), boxParam, cornerModel_of_le _ _ (by simp; linarith)]
    simp only [mul_zero, map_zero, sheetFlip_zero]
    refine mem_support_of_snd h (lt_of_lt_of_le ?_ htr)
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_sheetFlip, norm_real, Real.norm_eq_abs, abs_neg]
    simp [abs_mul, abs_of_pos ht]
    nlinarith [abs_le.2 (show -(3 : ℝ) ≤ 1 - (4 * Int.fract x - 2) ∧
      1 - (4 * Int.fract x - 2) ≤ 3 from ⟨by linarith, by linarith⟩)]

end PlumbedDiscs.CornerPlan

end DiscEmbedding
