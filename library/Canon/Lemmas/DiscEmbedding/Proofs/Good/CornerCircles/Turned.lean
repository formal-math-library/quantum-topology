/-
Turning the fibres of discs along the rows of the corners.
-/
import Canon.Lemmas.DiscEmbedding.Good.CollarPhase
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.FinPiece
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Shrink

/-!
# The circles of the corners on turned discs

In the straightening coordinate of a disc the rows are intervals of the real line one after
another, so a staircase in that coordinate makes any numbers of whole turns of the fibres, each in
the middle of its row, constant on all boxes and cut off near the rim.  The turned discs have the
same double points, boxes, rows and filled corners; on them the circle of a corner is the old
circle turned over the middle of its row, by a turn which depends on its own number only.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.rowTurn`: the turn over the row.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_turned`: the turned discs and their circles.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding.PlumbedDiscs.CornerPlan

open PairTube

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq : (ι × ℂ) × (ι × ℂ)}

/-- One whole turn over the middle of a row, as a function of the place along it. -/
def rowStep (σ : ℝ) : ℝ :=
  Real.smoothTransition ((σ - 8 * P.scale) / (P.len - 16 * P.scale))

/-- One turn for each passage along the row, made in its middle. -/
def rowTurn (s : ℝ) : ℝ := ⌊s⌋ + P.rowStep (stripPos P.scale P.len (Int.fract s))

theorem rowStep_eq_zero {σ : ℝ} (h : σ ≤ 8 * P.scale) : P.rowStep σ = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [P.scale_pos.2.2]))

theorem rowStep_eq_one {σ : ℝ} (h : P.len - 8 * P.scale ≤ σ) : P.rowStep σ = 1 :=
  Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith [P.scale_pos.2.2])).2 (by linarith))

theorem contDiff_rowStep : ContDiff ℝ ∞ P.rowStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem rowTurn_add_int (s : ℝ) (n : ℤ) : P.rowTurn (s + n) = P.rowTurn s + n := by
  simp only [rowTurn, Int.floor_add_intCast, Int.fract_add_intCast]
  push_cast
  ring

/-- From the end of the row on the turn is made. -/
theorem rowTurn_of_le {s : ℝ} (h : 7 / 32 ≤ Int.fract s) : P.rowTurn s = ⌊s⌋ + 1 := by
  rw [rowTurn, stripPos_of_ge _ _ h, P.rowStep_eq_one]
  nlinarith [P.scale_pos.1]

/-- Near the crossing nothing is turned. -/
theorem rowTurn_of_abs_le {s : ℝ} {n : ℤ} (h : |s - n| ≤ 1 / 16) : P.rowTurn s = n := by
  obtain ⟨ha, hb⟩ := abs_le.1 h
  rcases le_or_gt 0 (s - n) with hn | hn
  · have hf : ⌊s⌋ = n := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
    rw [rowTurn, Int.fract, hf, stripPos_of_le _ _ (by linarith), P.rowStep_eq_zero, add_zero]
    nlinarith [P.scale_pos.1]
  · have hf : ⌊s⌋ = n - 1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [P.rowTurn_of_le (by rw [Int.fract, hf]; push_cast; linarith), hf]
    push_cast
    ring

theorem contDiff_rowTurn : ContDiff ℝ ∞ P.rowTurn := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  set m : ℤ := ⌊s⌋ with hm
  have hlin : ContDiff ℝ ∞ fun y : ℝ => (m : ℝ) + P.rowStep (stripPos P.scale P.len (y - m)) :=
    contDiff_const.add (P.contDiff_rowStep.comp
      ((contDiff_stripPos _ _).comp (contDiff_id.sub contDiff_const)))
  refine hlin.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (show (m : ℝ) - 1 / 32 < s by linarith [Int.floor_le s, hm])
    (show s < (m : ℝ) + 1 by linarith [Int.lt_floor_add_one s, hm])] with y hy
  rcases lt_or_ge y m with hlt | hle
  · rw [P.rowTurn_of_abs_le (n := m) (abs_le.2 ⟨by linarith [hy.1], by linarith⟩),
      stripPos_of_le _ _ (by linarith), P.rowStep_eq_zero, add_zero]
    nlinarith [P.scale_pos.1]
  · rw [rowTurn, Int.fract, show ⌊y⌋ = m from Int.floor_eq_iff.2 ⟨hle, hy.2⟩]

/-- In the box the place in the first sheet is small. -/
theorem norm_cornerModel_fst_lt (b : Bool) {τ u : ℝ} {v : ℂ} (hτ : τ ≤ 2) (hu : |u| < P.scale)
    (hv : ‖v‖ < P.scale) :
    ‖(cornerModel b P.scale ((τ : ℂ) + (u : ℂ) * I, v)).1‖ < 8 * P.scale := by
  obtain ⟨ht, htr, -⟩ := P.scale_pos
  have hre := (abs_re_le_norm v).trans_lt hv
  have him := (abs_im_le_norm v).trans_lt hv
  have hb : ∀ x y θ : ℝ, |x| < P.scale → |y| < P.scale →
      |x * Real.cos θ - y * Real.sin θ| < 2 * P.scale ∧
      |x * Real.sin θ + y * Real.cos θ| < 2 * P.scale := fun x y θ hx hy => by
    have h1 := mul_le_of_le_one_right (abs_nonneg x) (Real.abs_cos_le_one θ)
    have h2 := mul_le_of_le_one_right (abs_nonneg y) (Real.abs_sin_le_one θ)
    have h3 := mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one θ)
    have h4 := mul_le_of_le_one_right (abs_nonneg y) (Real.abs_cos_le_one θ)
    refine ⟨(abs_sub _ _).trans_lt ?_, (abs_add_le _ _).trans_lt ?_⟩ <;>
      rw [abs_mul, abs_mul] <;> linarith
  obtain ⟨h1, h2⟩ := hb v.re v.im (cornerTurn τ) hre him
  have hf : cornerFoot τ ≤ 2 := by
    rcases le_or_gt τ 0 with h | h
    · rw [cornerFoot_of_nonpos h]; norm_num
    · exact (mul_le_of_le_one_right h.le (Real.smoothTransition.le_one _)).trans hτ
  have h3 := mul_le_mul_of_nonneg_left hf ht.le
  have h4 := mul_nonneg ht.le (cornerFoot_nonneg τ)
  have h5 := abs_mul (Real.cos (cornerAngle τ))
    (v.re * Real.cos (cornerTurn τ) - v.im * Real.sin (cornerTurn τ))
  have h6 := mul_le_of_le_one_left (abs_nonneg
    (v.re * Real.cos (cornerTurn τ) - v.im * Real.sin (cornerTurn τ)))
    (Real.abs_cos_le_one (cornerAngle τ))
  have h7 : |Real.sin (cornerAngle τ) * u| ≤ |u| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  have h8 : |signValue b * Real.cos (cornerAngle τ) *
      (v.re * Real.sin (cornerTurn τ) + v.im * Real.cos (cornerTurn τ))| ≤
      |v.re * Real.sin (cornerTurn τ) + v.im * Real.cos (cornerTurn τ)| := by
    rw [abs_mul, abs_mul, show |signValue b| = 1 by cases b <;> simp [signValue], one_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
  simp only [cornerModel, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
    mul_zero, mul_one, sub_self, zero_add, add_zero]
  refine lt_of_lt_of_le (add_lt_add_of_le_of_lt ((abs_add_le _ _).trans
    (add_le_add (abs_of_nonneg h4).le (h5.trans_le h6))) ((abs_sub _ _).trans_lt
      (add_lt_add_of_le_of_lt h7 (h8.trans_lt h2)))) ?_
  linarith

/-- The straightening coordinates of the discs. -/
theorem exists_moveInverse :
    ∃ ψ : ι → ℂ → ℂ, (∀ i, ContDiff ℝ ∞ (ψ i)) ∧ (∀ i x, ψ i (P.move i x) = x) ∧
      ∀ i x, P.move i (ψ i x) = x := by
  have hloc : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P.move i) := fun i x =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun y => (P.contDiff i).contMDiff y)
      (by rw [mfderiv_eq_fderiv]; exact P.bijective_fderiv i x)
  set φ := fun i => (hloc i).diffeomorphOfBijective ⟨P.injective i, P.surjective i⟩
  exact ⟨fun i => (φ i).symm, fun i => (φ i).symm.contMDiff.contDiff,
    fun i x => (φ i).symm_apply_apply x, fun i x => (φ i).apply_symm_apply x⟩

/-- **The turned discs.**  For every choice of turns there are discs with the fibres turned, with
the same double points, boxes, rims, rows and filled corners; on them the thin circles of the
corners are the old ones turned over the middle of their rows. -/
theorem exists_turned :
    ∃ η₀ ∈ Ioc 0 P.scale, ∀ j : (ι × ℂ) × (ι × ℂ) → ℤ,
    ∃ (C' : PlumbedDiscs J M ι) (P' : C'.CornerPlan),
      (C'.pairs = C.pairs ∧ C'.sign = C.sign ∧ C'.radius = 8 * P.scale) ∧
      (P'.move = P.move ∧ P'.start = P.start ∧ P'.len = P.len ∧ P'.scale = P.scale) ∧
      (∀ i x, ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ v, C'.toFun i (x, v) = C.toFun i (x, u * v)) ∧
      (∀ pq ∈ C.pairs, ∀ a b : ℂ, ‖a‖ < 8 * P.scale →
        C'.toFun pq.1.1 ((pq.1.2, 0) + (a, b)) = C.toFun pq.1.1 ((pq.1.2, 0) + (a, b))) ∧
      (∀ i C₀, C.HasCollar i C₀ → C'.HasCollar i C₀) ∧
      (∀ i, C'.toFun i =ᶠ[𝓝 ((1 : ℂ), (0 : ℂ))] C.toFun i) ∧
      P'.fins = P.fins ∧ (∀ pq ∈ C.pairs, ∀ x : ℝ, P'.loop pq (x, 0) = P.loop pq (x, 0)) ∧
      ∀ η ∈ Ioc 0 η₀, ∀ pq ∈ C.pairs, (∀ k, P'.crossCircle η k pq = P.crossCircle η k pq) ∧
        ∀ z w, P'.circle η pq (z, w) = P.circle η pq
          (z, exp ((2 * Real.pi * j pq * P.rowTurn z.re : ℝ) * I) * w) := by
  classical
  obtain ⟨ht, htr, htl⟩ := P.scale_pos
  obtain ⟨ψ, hψ, hψm, hmψ⟩ := P.exists_moveInverse
  have hout : ∀ i y, 1 ≤ ‖y‖ → 1 ≤ ‖P.move i y‖ := fun i y hy => by rwa [P.fixed i y hy]
  -- rows and boxes keep off the rim in the coordinates
  have hK : ∀ pq ∈ C.pairs, ∃ R < (1 : ℝ), (∀ σ ∈ Icc (0 : ℝ) P.len, ‖P.start pq + σ‖ < R) ∧
      ∀ b : ℂ, ‖b‖ < 8 * P.scale → ‖P.start pq + b‖ < R ∧ ‖P.start pq + P.len + b‖ < R := by
    intro pq h
    obtain ⟨h1, h2⟩ := C.norm_pairs pq h
    obtain ⟨R₀, hR₀, hR₀1, h1', h2'⟩ : ∃ R₀, 0 ≤ R₀ ∧ R₀ < 1 ∧
        ‖pq.1.2‖ + 8 * P.scale ≤ R₀ ∧ ‖pq.2.2‖ + 8 * P.scale ≤ R₀ :=
      ⟨max (‖pq.1.2‖ + 8 * P.scale) (‖pq.2.2‖ + 8 * P.scale),
        le_max_of_le_left (by linarith [norm_nonneg pq.1.2]),
        max_lt (by linarith) (by linarith), le_max_left _ _, le_max_right _ _⟩
    set K := ψ pq.1.1 '' closedBall 0 R₀ ∪ (fun σ : ℝ => P.start pq + σ) '' Icc 0 P.len with hKdef
    have hKc : IsClosed K := (((isCompact_closedBall _ _).image (hψ _).continuous).union
      (isCompact_Icc.image (continuous_const.add continuous_ofReal))).isClosed
    obtain ⟨R, hR, hsub⟩ := exists_lt_subset_ball hKc (x := (0 : ℂ)) (r := 1) (by
      rintro y (⟨x, hx, rfl⟩ | ⟨σ, hσ, rfl⟩) <;> rw [mem_ball_zero_iff] <;>
        refine not_le.1 fun hle => ?_
      · have := hout pq.1.1 _ hle
        rw [hmψ] at this
        linarith [mem_closedBall_zero_iff.1 hx]
      · linarith [hout pq.1.1 _ hle, P.norm_lt pq h σ hσ])
    refine ⟨R, hR, fun σ hσ => mem_ball_zero_iff.1 (hsub (Or.inr ⟨σ, hσ, rfl⟩)), fun b hb => ⟨?_, ?_⟩⟩
      <;> refine mem_ball_zero_iff.1 (hsub (Or.inl ⟨_, ?_, hψm pq.1.1 _⟩))
    · rw [P.move_fst pq h b hb, mem_closedBall_zero_iff]
      linarith [norm_add_le pq.1.2 b]
    · rw [P.move_snd pq h b hb, mem_closedBall_zero_iff]
      linarith [norm_add_le pq.2.2 b]
  choose! R hR1 hRrow hRbox using hK
  obtain ⟨R₁, hR₁0, hR₁1, hRle⟩ : ∃ R₁, 0 ≤ R₁ ∧ R₁ < 1 ∧ ∀ pq ∈ C.pairs, R pq ≤ R₁ := by
    rcases C.pairs.eq_empty_or_nonempty with he | hne
    · exact ⟨0, le_rfl, one_pos, by simp [he]⟩
    · obtain ⟨p, hp, hmax⟩ := C.pairs.exists_max_image R hne
      exact ⟨max (R p) 0, le_max_right _ _, max_lt (hR1 p hp) one_pos,
        fun q hq => (hmax q hq).trans (le_max_left _ _)⟩
  let χ : ContDiffBump (0 : ℂ) :=
    ⟨(R₁ + 1) / 2, (R₁ + 3) / 4, by linarith, by linarith⟩
  refine ⟨min P.scale ((1 - R₁) / 2), ⟨lt_min ht (by linarith), min_le_left _ _⟩, fun j => ?_⟩
  set e : ι → ℂ → ℂ := fun i x => exp (-((2 * Real.pi * χ (ψ i x) *
    ∑ q ∈ C.pairs.filter (fun q => q.1.1 = i),
      j q * P.rowStep ((ψ i x).re - (P.start q).re) : ℝ)) * I) with he
  have hes : ∀ i, ContDiff ℝ ∞ (e i) := fun i =>
    (((ofRealCLM.contDiff.comp ((contDiff_const.mul (χ.contDiff.comp (hψ i))).mul
      (ContDiff.sum fun q _ => contDiff_const.mul (P.contDiff_rowStep.comp
        ((reCLM.contDiff.comp (hψ i)).sub contDiff_const))))).neg).mul contDiff_const).cexp
  have he1 : ∀ i x, ‖e i x‖ = 1 := fun i x => by
    simp only [he]
    rw [← ofReal_neg]
    exact norm_exp_ofReal_mul_I _
  -- beside its own row a staircase turns as its own step
  have hval : ∀ pq ∈ C.pairs, ∀ σ u : ℝ, ‖P.start pq + ((σ : ℂ) + (u : ℂ) * I)‖ ≤ (R₁ + 1) / 2 →
      σ ∈ Ioo (-(8 * P.scale)) (P.len + 8 * P.scale) →
      e pq.1.1 (P.move pq.1.1 (P.start pq + ((σ : ℂ) + (u : ℂ) * I))) =
        exp (-((2 * Real.pi * (j pq * P.rowStep σ) : ℝ)) * I) := by
    intro pq h σ u hy hσ
    have hother : ∀ q ∈ C.pairs.filter (fun q => q.1.1 = pq.1.1), q ≠ pq →
        P.rowStep ((P.start pq).re + σ - (P.start q).re) =
          ((if (P.start q).re < (P.start pq).re then (1 : ℤ) else 0 : ℤ) : ℝ) := fun q hq hne => by
      obtain ⟨hq, hi⟩ := Finset.mem_filter.1 hq
      have := P.rows pq h q hq hi.symm hne.symm
      rw [sub_re] at this
      split_ifs with hlt
      · rw [abs_of_pos (sub_pos.2 hlt)] at this
        rw [P.rowStep_eq_one (by linarith [hσ.1]), Int.cast_one]
      · rw [abs_of_nonpos (by linarith [not_lt.1 hlt])] at this
        rw [P.rowStep_eq_zero (by linarith [hσ.2]), Int.cast_zero]
    simp only [he, hψm]
    rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy), mul_one]
    have hre : (P.start pq + ((σ : ℂ) + (u : ℂ) * I)).re = (P.start pq).re + σ := by simp
    rw [hre]
    set S := C.pairs.filter fun q => q.1.1 = pq.1.1
    have hmem : pq ∈ S := Finset.mem_filter.2 ⟨h, rfl⟩
    rw [← Finset.add_sum_erase _ _ hmem, add_sub_cancel_left]
    rw [Finset.sum_congr rfl fun q hq => by
      rw [hother q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq), ← Int.cast_mul],
      ← Int.cast_sum]
    generalize (∑ q ∈ S.erase pq,
      j q * (if (P.start q).re < (P.start pq).re then (1 : ℤ) else 0)) = N
    refine exp_eq_exp_iff_exists_int.2 ⟨-N, ?_⟩
    push_cast
    ring
  -- whole turns on the boxes
  have hone : ∀ pq ∈ C.pairs, ∀ b : ℂ, ‖b‖ < 8 * P.scale →
      e pq.1.1 (pq.1.2 + b) = 1 ∧ e pq.2.1 (pq.2.2 + b) = 1 := by
    intro pq h b hb
    have hre := abs_lt.1 ((abs_re_le_norm b).trans_lt hb)
    have hb' : ((b.re : ℂ) + (b.im : ℂ) * I) = b := re_add_im b
    have hlen : (((P.len + b.re : ℝ)) : ℂ) + (b.im : ℂ) * I = P.len + b := by
      rw [ofReal_add, add_assoc, hb']
    constructor
    · rw [← P.move_fst pq h b hb, ← hb', hval pq h b.re b.im
        (by rw [hb']; linarith [(hRbox pq h b hb).1, hRle pq h]) ⟨hre.1, by linarith [hre.2]⟩,
        P.rowStep_eq_zero hre.2.le]
      simp
    · rw [← P.self pq h, ← P.move_snd pq h b hb, add_assoc, ← hlen,
        hval pq h (P.len + b.re) b.im
          (by rw [hlen, ← add_assoc]; linarith [(hRbox pq h b hb).2, hRle pq h])
          ⟨by linarith [hre.1], by linarith [hre.2]⟩, P.rowStep_eq_one (by linarith [hre.1])]
      exact exp_eq_one_iff.2 ⟨-j pq, by push_cast; ring⟩
  obtain ⟨C', hrad, hpairs, hsign, hfun, -⟩ :=
    C.rephase e hes he1 (by linarith : (0 : ℝ) < 8 * P.scale) htr hone
  have hboxes : ∀ pq ∈ C.pairs, ∀ x y : ℂ, ‖x‖ < 8 * P.scale →
      C'.toFun pq.1.1 ((pq.1.2, 0) + (x, y)) = C.toFun pq.1.1 ((pq.1.2, 0) + (x, y)) :=
    fun pq h x y hx => by
      rw [Prod.mk_add_mk, hfun, (hone pq h x hx).1, one_mul]
  let P' : C'.CornerPlan :=
    { move := P.move
      start := P.start
      len := P.len
      scale := P.scale
      scale_pos := ⟨ht, hrad.ge, htl⟩
      self := fun pq h => P.self pq (hpairs ▸ h)
      contDiff := P.contDiff
      bijective_fderiv := P.bijective_fderiv
      injective := P.injective
      norm_lt := fun pq h => P.norm_lt pq (hpairs ▸ h)
      move_fst := fun pq h => P.move_fst pq (hpairs ▸ h)
      move_snd := fun pq h => P.move_snd pq (hpairs ▸ h)
      real := fun pq h => P.real pq (hpairs ▸ h)
      rows := fun pq h pq' h' => P.rows pq (hpairs ▸ h) pq' (hpairs ▸ h')
      surjective := P.surjective
      fixed := P.fixed }
  have hbox : ∀ pq ∈ C.pairs, ∀ (z : ℝ) (u : ℝ) (w : ℂ), |u| < P.scale → ‖w‖ < P.scale →
      C'.toFun pq.1.1 ((pq.1.2, 0) + cornerModel (C.sign pq) P.scale
          (((4 * Int.fract z - 2 : ℝ) : ℂ) + (u : ℂ) * I, (starRingEnd ℂ) cornerPhase * w)) =
        C.toFun pq.1.1 ((pq.1.2, 0) + cornerModel (C.sign pq) P.scale
          (((4 * Int.fract z - 2 : ℝ) : ℂ) + (u : ℂ) * I, (starRingEnd ℂ) cornerPhase * w)) :=
    fun pq h z u w hu hw => hboxes pq h _ _ (P.norm_cornerModel_fst_lt _
      (by linarith [Int.fract_lt_one z]) hu
      (by rwa [norm_mul, norm_conj, norm_cornerPhase, one_mul]))
  have hline : ∀ pq ∈ C.pairs, ∀ x : ℝ, P'.loop pq (x, 0) = P.loop pq (x, 0) := fun pq h x => by
    simp only [loop, ofReal_re, ofReal_im]
    split_ifs with hf
    · show C'.toFun pq.1.1 _ = _
      simp [hfun, P']
    · show C'.toFun pq.1.1 ((pq.1.2, 0) + cornerModel (C'.sign pq) P.scale _) = _
      rw [hsign]
      simpa using hbox pq h x 0 0 (by simpa using ht) (by simpa using ht)
  have hfins : P'.fins = P.fins := by
    simp only [fins, fin, hpairs]
    refine iUnion₂_congr fun pq h => image_congr fun u hu => ?_
    refine hboxes pq h _ _ ?_
    have := (norm_fst_le _).trans (P.smul_cornerPlace_bounds hu.1 hu.2).1
    exact this.trans_lt (by linarith)
  have hrim : ∀ i, ∃ ρ < (1 : ℝ), ∀ x : ℂ, ρ < ‖x‖ → e i x = 1 := fun i => by
    obtain ⟨ρ, hρ, hsub⟩ := exists_lt_subset_ball
      ((isCompact_closedBall (0 : ℂ) χ.rOut).image (P.contDiff i).continuous).isClosed
      (x := (0 : ℂ)) (r := 1) (by
        rintro _ ⟨y, hy, rfl⟩
        rw [mem_ball_zero_iff]
        refine not_le.1 fun hle => ?_
        have h1 := P.injective i (P.fixed i _ hle)
        rw [h1] at hle
        have h2 : ‖y‖ ≤ (R₁ + 3) / 4 := mem_closedBall_zero_iff.1 hy
        linarith)
    refine ⟨ρ, hρ, fun x hx => ?_⟩
    have hχ : χ (ψ i x) = 0 := χ.zero_of_le_dist (not_lt.1 fun hlt =>
      hx.not_ge (mem_ball_zero_iff.1 (hsub ⟨_, mem_closedBall.2 hlt.le, hmψ i x⟩)).le)
    simp [he, hχ]
  refine ⟨C', P', ⟨hpairs, hsign, hrad⟩, ⟨rfl, rfl, rfl, rfl⟩,
    fun i x => ⟨_, he1 i x, hfun i x⟩, hboxes, fun i C₀ hC => ?_, fun i => ?_, hfins, hline,
    fun η hη pq h => ⟨fun k => funext fun p => ?_, fun z w => ?_⟩⟩
  · -- the rims
    obtain ⟨ρ, hρ, hone'⟩ := hrim i
    obtain ⟨ε, hε, hC⟩ := hC
    refine ⟨min ε (1 - ρ), lt_min hε (sub_pos.2 hρ), fun s r v hr hv => ?_⟩
    rw [← hC s r v (hr.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _)), hfun,
      hone' _ ?_, one_mul]
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs]
    linarith [le_abs_self (1 - r), le_abs_self r, hr.trans_le (min_le_right ε (1 - ρ))]
  · obtain ⟨ρ, hρ, hone'⟩ := hrim i
    filter_upwards [continuous_fst.norm.continuousAt.eventually_const_lt
      (show ρ < ‖((1 : ℂ), (0 : ℂ)).1‖ by simpa using hρ)] with q hq
    obtain ⟨x, v⟩ := q
    rw [hfun, hone' x hq, one_mul]
  · set u := OpenPartialHomeomorph.univBall (0 : ℝ) η p.1.im with hu
    have hu' : |u| < η := by simpa [hu] using univBall_mem_ball (0 : ℝ) hη.1 p.1.im
    have hp := P.norm_crossPlace (z := (p.1.re : ℂ) + (u : ℂ) * I)
      (by simpa using hu'.trans_le (hη.2.trans (min_le_left _ _)))
    refine hboxes pq h _ _ ?_
    show ‖P.crossPlace ((p.1.re : ℂ) + (u : ℂ) * I)‖ < 8 * P.scale
    linarith [hp.2.2]
  set u := OpenPartialHomeomorph.univBall (0 : ℝ) η z.im with hu0
  set v := OpenPartialHomeomorph.univBall (0 : ℂ) η w with hv
  have hu' : |u| < η := by simpa [hu0] using univBall_mem_ball (0 : ℝ) hη.1 z.im
  have hv' : ‖v‖ < P.scale := lt_of_lt_of_le
    (by simpa [hv] using univBall_mem_ball (0 : ℂ) hη.1 w) (hη.2.trans (min_le_left _ _))
  have hsq : ∀ g : ℂ, ‖g‖ = 1 → OpenPartialHomeomorph.univBall (0 : ℂ) η (g * w) = g * v := by
    intro g hg
    simp only [hv, HandleCalculus.Wall.univBall_eq_squash hη.1, HandleCalculus.Wall.squash,
      norm_mul, hg, one_mul, real_smul]
    ring
  show P'.loop pq ((z.re : ℂ) + (u : ℂ) * I, v) = P.loop pq ((z.re : ℂ) + (u : ℂ) * I,
    OpenPartialHomeomorph.univBall (0 : ℂ) η (_ * w))
  rw [hsq _ (norm_exp_ofReal_mul_I _)]
  have hre : ((z.re : ℂ) + (u : ℂ) * I).re = z.re := by simp
  have him : ((z.re : ℂ) + (u : ℂ) * I).im = u := by simp
  simp only [loop, hre, him]
  split_ifs with hf
  · set σ := stripPos P.scale P.len (Int.fract z.re) with hσ
    have hmono := strictMono_stripPos ht (show 5 * P.scale ≤ P.len by linarith)
    have hσ0 : σ ∈ Icc 0 P.len := by
      refine ⟨?_, ?_⟩
      · refine le_trans ?_ (hmono.monotone (Int.fract_nonneg z.re))
        rw [stripPos_of_le _ _ (by norm_num)]
        linarith
      · refine (hmono.monotone hf.le).trans ?_
        rw [stripPos_of_ge _ _ (by norm_num)]
        linarith
    have hnorm : ‖P.start pq + ((σ : ℂ) + (u : ℂ) * I)‖ ≤ (R₁ + 1) / 2 := by
      rw [← add_assoc]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
      linarith [hRrow pq h σ hσ0, hRle pq h, hη.2, min_le_right P.scale ((1 - R₁) / 2)]
    show C'.toFun pq.1.1 _ = _
    rw [hfun, hval pq h σ u hnorm ⟨by linarith [hσ0.1], by linarith [hσ0.2]⟩]
    congr 2
    simp only [map_mul, conj_conj, ← exp_conj, conj_ofReal, conj_I]
    rw [show exp (((2 * Real.pi * j pq * P.rowTurn z.re : ℝ) : ℂ) * -I) =
      exp (-((2 * Real.pi * (j pq * P.rowStep σ) : ℝ)) * I) from
        exp_eq_exp_iff_exists_int.2 ⟨-(j pq * ⌊z.re⌋), by
          rw [rowTurn, ← hσ]; push_cast; ring⟩]
    ring
  · show C'.toFun pq.1.1 ((pq.1.2, 0) + cornerModel (C'.sign pq) P.scale _) = _
    rw [show exp (((2 * Real.pi * j pq * P.rowTurn z.re : ℝ) : ℂ) * I) = 1 from
      exp_eq_one_iff.2 ⟨j pq * (⌊z.re⌋ + 1), by
        rw [P.rowTurn_of_le (by linarith [not_lt.1 hf])]; push_cast; ring⟩, one_mul, hsign]
    exact hbox pq h z.re u v (hu'.trans_le (hη.2.trans (min_le_left _ _))) hv'

end DiscEmbedding.PlumbedDiscs.CornerPlan
