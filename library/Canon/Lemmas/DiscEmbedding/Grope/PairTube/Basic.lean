import Canon.Lemmas.DiscEmbedding.Grope.PairTube.Profile
import Canon.Lemmas.DiscEmbedding.Grope.StageSet

/-!
# First stages: opposite double points joined by tubes

Plumbed discs are paired when their double points come in couples of opposite signs, each couple
lying in both sheets at the ends of horizontal segments of one length, in rows of their own.
A tube round the segment of the second sheet joins the first sheets.  The stage of a disc is what
is left of it outside the holes, with its tubes: a surface without corners.

## Main results

* `DiscEmbedding.PairedDiscs.eq_cases_of_segment`: what meets the tube of a couple.
* `DiscEmbedding.PairedDiscs.disjoint_stage`: the stages are disjoint.
* `DiscEmbedding.PairedDiscs.stage_inter_eq_rim`: they meet what lies below in their rims.
-/

open Set Metric Function Complex
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM]

/-- The end of a segment of half length `l`: the right one for `true`. -/
def endShift (l : ℝ) (b : Bool) : ℂ := if b then (l : ℂ) else -(l : ℂ)

/-- The pair of double points at one end of a couple. -/
def endPair {ι : Type*} (l : ℝ) (k : (ι × ℂ) × (ι × ℂ)) (b : Bool) : (ι × ℂ) × (ι × ℂ) :=
  ((k.1.1, k.1.2 + endShift l b), (k.2.1, k.2.2 + endShift l b))

/-- Plumbed discs whose double points lie in couples of opposite signs, each couple at the ends of
horizontal segments in both sheets, the segments in separate rows. -/
structure PairedDiscs (J : ModelWithCorners ℝ EM HM) (M : Type*) [TopologicalSpace M]
    [ChartedSpace HM M] (ι : Type*) extends PlumbedDiscs J M ι where
  /-- The midpoints of the couples, the sheet with the holes first. -/
  couples : Finset ((ι × ℂ) × (ι × ℂ))
  /-- Half the length of the segments. -/
  halfLength : ℝ
  /-- The segments are not points. -/
  halfLength_pos : 0 < halfLength
  /-- The ends of a couple are pairs, positive on the right and negative on the left. -/
  mem_pairs : ∀ k ∈ couples, ∀ b,
    endPair halfLength k b ∈ pairs ∧ sign (endPair halfLength k b) = b
  /-- All pairs are such ends. -/
  exists_couple : ∀ pq ∈ pairs, ∃ k ∈ couples, ∃ b, pq = endPair halfLength k b
  /-- The segments lie inside the discs. -/
  norm_couples : ∀ k ∈ couples,
    ‖k.1.2‖ + halfLength + radius < 1 ∧ ‖k.2.2‖ + halfLength + radius < 1
  /-- The segments of one disc lie in separate rows. -/
  rows : ∀ k ∈ couples, ∀ k' ∈ couples,
    (k.1.1 = k'.1.1 → k ≠ k' → 2 * radius < |(k.1.2 - k'.1.2).im|) ∧
      (k.2.1 = k'.2.1 → k ≠ k' → 2 * radius < |(k.2.2 - k'.2.2).im|) ∧
      (k.1.1 = k'.2.1 → 2 * radius < |(k.1.2 - k'.2.2).im|)

namespace PairedDiscs

variable {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {ι : Type*}

/-- The tube of a couple, of width `ε`, with its normal coordinate. -/
def tubeMap (P : PairedDiscs J M ι) (ε : ℝ) (k : (ι × ℂ) × (ι × ℂ)) (p : ℂ × ℂ) : M :=
  P.toFun k.2.1 ((k.2.2, 0) + PairTube.tubeModel ε P.halfLength p)

/-- The part of a disc left outside the holes. -/
def kept (P : PairedDiscs J M ι) (ε : ℝ) (i : ι) : Set ℂ :=
  {x | ‖x‖ ≤ 1 ∧ ∀ k ∈ P.couples, k.1.1 = i → ∀ b,
    2 * ε ≤ ‖x - (k.1.2 + endShift P.halfLength b)‖}

/-- The core of the tube of a couple. -/
def tubeCore (P : PairedDiscs J M ι) (ε : ℝ) (k : (ι × ℂ) × (ι × ℂ)) : Set M :=
  (fun z => P.tubeMap ε k (z, 0)) '' {z | |z.im| ≤ 1}

/-- The stage of a disc: what is left of it, with the tubes of its couples. -/
def stage (P : PairedDiscs J M ι) (ε : ℝ) (i : ι) : Set M :=
  (fun x => P.toFun i (x, 0)) '' P.kept ε i ∪
    ⋃ k ∈ P.couples, ⋃ (_ : k.1.1 = i), P.tubeCore ε k

variable (P : PairedDiscs J M ι) {k k' : (ι × ℂ) × (ι × ℂ)} {ε : ℝ}

theorem im_endShift (l : ℝ) (b : Bool) : (endShift l b).im = 0 := by
  cases b <;> simp [endShift]

theorem norm_endShift {l : ℝ} (hl : 0 ≤ l) (b : Bool) : ‖endShift l b‖ = l := by
  cases b <;> simp [endShift, abs_of_nonneg hl]

/-- The axis of a tube is over the segment of the second sheet. -/
theorem add_mem_closedBall_snd (h : k ∈ P.couples) {y : ℂ}
    (hy : ‖y‖ < P.halfLength + P.radius) : k.2.2 + y ∈ closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 ((norm_add_le _ _).trans (by linarith [(P.norm_couples k h).2]))

/-- **What meets the tube of a couple.** A point over the segment of the second sheet is a point
of a disc only as itself, or as the swapped point in a box at one of the two ends. -/
theorem eq_cases_of_segment (h : k ∈ P.couples) {m : ι} {y v x w : ℂ}
    (hy : ‖y‖ < P.halfLength + P.radius) (hy' : |y.im| < P.radius) (hv : ‖v‖ < P.radius)
    (hx : x ∈ closedBall (0 : ℂ) 1) (hw : ‖w‖ < P.radius)
    (he : P.toFun k.2.1 (k.2.2 + y, v) = P.toFun m (x, w)) :
    (m = k.2.1 ∧ x = k.2.2 + y ∧ w = v) ∨ ∃ b, m = k.1.1 ∧
      x = k.1.2 + endShift P.halfLength b + sheetFlip b v ∧
      y = endShift P.halfLength b + sheetFlip b w ∧
      endPair P.halfLength k b ∈ P.pairs := by
  obtain ⟨h1, h2, h3⟩ | ⟨pq, hpq, ⟨h1, -, h3, -⟩ | ⟨h1, h2, h3, h4⟩⟩ :=
    PlumbedDiscs.eq_cases (P.add_mem_closedBall_snd h hy) hx hv hw he
  · exact Or.inl ⟨h1.symm, h2.symm, h3.symm⟩
  · obtain ⟨k', h', b, rfl⟩ := P.exists_couple pq hpq
    have h5 := ((P.rows k' h' k h).2.2) h1
    have h6 := congrArg Complex.im h3
    simp only [endPair, add_im, im_endShift] at h6
    have h7 : |(sheetFlip (P.sign (endPair P.halfLength k' b)) w).im| < P.radius :=
      (abs_im_le_norm _).trans_lt (by rwa [PlumbedDiscs.norm_sheetFlip])
    simp only [endPair] at h7
    rw [sub_im, lt_abs] at h5
    rw [abs_lt] at h7 hy'
    rcases h5 with h5 | h5 <;> linarith
  · obtain ⟨k', h', b, rfl⟩ := P.exists_couple pq hpq
    obtain rfl : k' = k := by
      by_contra hne
      have h5 := (P.rows k' h' k h).2.1 h1 hne
      have h6 := congrArg Complex.im h4
      simp only [endPair, add_im, im_endShift] at h6
      have h7 : |(sheetFlip (P.sign (endPair P.halfLength k' b)) w).im| < P.radius :=
        (abs_im_le_norm _).trans_lt (by rwa [PlumbedDiscs.norm_sheetFlip])
      simp only [endPair] at h7
      rw [sub_im, lt_abs] at h5
      rw [abs_lt] at h7 hy'
      rcases h5 with h5 | h5 <;> linarith
    obtain ⟨hb, hs⟩ := P.mem_pairs k' h b
    refine Or.inr ⟨b, h2.symm, ?_, ?_, hb⟩
    · rw [hs] at h3
      simpa [endPair] using h3
    · rw [hs] at h4
      simp only [endPair] at h4
      linear_combination h4

/-- The height of a point of the axis over the middle. -/
theorem norm_ofReal_mul_step_le (h : ℝ) :
    ‖((P.halfLength * PairTube.step h : ℝ) : ℂ)‖ ≤ P.halfLength := by
  rw [norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos P.halfLength_pos]
  exact mul_le_of_le_one_right P.halfLength_pos.le (PairTube.abs_step_le_one h)

/-- A point of the axis of a tube, in the second sheet. -/
theorem tubeMap_zero (z : ℂ) :
    P.tubeMap ε k (z, 0) = P.toFun k.2.1
      (k.2.2 + ((P.halfLength * PairTube.step z.im : ℝ) : ℂ),
        polarPoint (ε * (1 + z.im ^ 2), z.re + (1 - PairTube.step z.im) / 4)) := by
  simp [tubeMap, PairTube.tubeModel_zero]

theorem norm_tubeFibre (hε : 0 < ε) (h θ : ℝ) :
    ‖polarPoint (ε * (1 + h ^ 2), θ)‖ = ε * (1 + h ^ 2) :=
  norm_polarPoint (by positivity)

theorem norm_tubeFibre_lt (hε : 0 < ε) (hεr : 16 * ε ≤ P.radius) {h : ℝ} (hh : |h| ≤ 2) (θ : ℝ) :
    ‖polarPoint (ε * (1 + h ^ 2), θ)‖ < P.radius := by
  have h2 : h ^ 2 ≤ 4 := by nlinarith [abs_nonneg h, sq_abs h]
  rw [norm_tubeFibre hε]
  nlinarith

theorem norm_ofReal_mul_step_lt (h : ℝ) :
    ‖((P.halfLength * PairTube.step h : ℝ) : ℂ)‖ < P.halfLength + P.radius :=
  (P.norm_ofReal_mul_step_le h).trans_lt (lt_add_of_pos_right _ P.radius_pos)

/-- **What meets the core of a tube.** -/
theorem eq_cases_of_tubeCore (hε : 0 < ε) (hεr : 16 * ε ≤ P.radius) (h : k ∈ P.couples) {z : ℂ}
    (hz : |z.im| ≤ 2) {m : ι} {x w : ℂ} (hx : x ∈ closedBall (0 : ℂ) 1) (hw : ‖w‖ < P.radius)
    (he : P.tubeMap ε k (z, 0) = P.toFun m (x, w)) :
    (m = k.2.1 ∧ x = k.2.2 + ((P.halfLength * PairTube.step z.im : ℝ) : ℂ) ∧
        w = polarPoint (ε * (1 + z.im ^ 2), z.re + (1 - PairTube.step z.im) / 4)) ∨
      ∃ b, m = k.1.1 ∧ ‖x - (k.1.2 + endShift P.halfLength b)‖ = ε * (1 + z.im ^ 2) ∧
        ((P.halfLength * PairTube.step z.im : ℝ) : ℂ) = endShift P.halfLength b + sheetFlip b w := by
  rw [tubeMap_zero] at he
  rcases P.eq_cases_of_segment h (P.norm_ofReal_mul_step_lt z.im) (by simpa using P.radius_pos)
    (P.norm_tubeFibre_lt hε hεr hz _) hx hw he with h1 | ⟨b, h1, h2, h3, -⟩
  · exact Or.inl h1
  · refine Or.inr ⟨b, h1, ?_, h3⟩
    rw [h2, add_sub_cancel_left, PlumbedDiscs.norm_sheetFlip, norm_tubeFibre hε]

/-- A kept point lies on the core of a tube only at a foot, in the first sheet. -/
theorem eq_of_kept_tube (hε : 0 < ε) (hεr : 16 * ε ≤ P.radius) (h : k ∈ P.couples) {i : ι}
    {x z : ℂ} (hx : x ∈ P.kept ε i) (hz : |z.im| ≤ 1)
    (he : P.tubeMap ε k (z, 0) = P.toFun i (x, 0)) : i = k.1.1 ∧ |z.im| = 1 := by
  rcases P.eq_cases_of_tubeCore hε hεr h (hz.trans one_le_two)
      (mem_closedBall_zero_iff.2 hx.1) (by simpa using P.radius_pos) he
    with ⟨-, -, h3⟩ | ⟨b, h1, h2, -⟩
  · have h4 := congrArg norm h3
    rw [norm_zero, norm_tubeFibre hε] at h4
    nlinarith [sq_nonneg z.im]
  · refine ⟨h1, le_antisymm hz ?_⟩
    have h4 := hx.2 k h h1.symm b
    rw [h2] at h4
    have h5 : 2 ≤ 1 + z.im ^ 2 := le_of_mul_le_mul_left (by linarith) hε
    nlinarith [abs_nonneg z.im, sq_abs z.im]

/-- The cores of the tubes are embedded and disjoint. -/
theorem eq_of_tube_tube (hε : 0 < ε) (hεr : 16 * ε ≤ P.radius) (h : k ∈ P.couples)
    (h' : k' ∈ P.couples) {z z' : ℂ} (hz : |z.im| ≤ 2) (hz' : |z'.im| ≤ 2)
    (he : P.tubeMap ε k (z, 0) = P.tubeMap ε k' (z', 0)) :
    k = k' ∧ z' - z ∈ circlePeriods := by
  rw [P.tubeMap_zero z'] at he
  rcases P.eq_cases_of_tubeCore hε hεr h hz
      (P.add_mem_closedBall_snd h' (P.norm_ofReal_mul_step_lt z'.im))
      (P.norm_tubeFibre_lt hε hεr hz' _) he with ⟨h1, h2, h3⟩ | ⟨b, h1, h2, -⟩
  · obtain rfl : k = k' := by
      by_contra hne
      have h5 := (P.rows k h k' h').2.1 h1.symm hne
      have h6 := congrArg Complex.im h2
      simp only [add_im, ofReal_im, add_zero] at h6
      rw [sub_im, h6, sub_self, abs_zero] at h5
      linarith [P.radius_pos]
    refine ⟨rfl, (PairTube.tubeModel_zero_eq_iff hε P.halfLength_pos z z').1 ?_⟩
    rw [PairTube.tubeModel_zero, PairTube.tubeModel_zero]
    exact Prod.ext (add_left_cancel h2).symm h3.symm
  · exfalso
    have h5 := (P.rows k h k' h').2.2 h1.symm
    have h6 : |(k'.2.2 + ((P.halfLength * PairTube.step z'.im : ℝ) : ℂ) -
        (k.1.2 + endShift P.halfLength b)).im| < P.radius :=
      (abs_im_le_norm _).trans_lt (h2 ▸ by
        have : z.im ^ 2 ≤ 4 := by nlinarith [abs_nonneg z.im, sq_abs z.im]
        nlinarith)
    simp only [sub_im, add_im, ofReal_im, im_endShift, add_zero] at h5 h6
    rw [abs_sub_comm] at h5
    linarith [P.radius_pos]

theorem mem_stage_iff {i : ι} {y : M} :
    y ∈ P.stage ε i ↔ (∃ x ∈ P.kept ε i, P.toFun i (x, 0) = y) ∨
      ∃ k ∈ P.couples, k.1.1 = i ∧ ∃ z : ℂ, |z.im| ≤ 1 ∧ P.tubeMap ε k (z, 0) = y := by
  simp [stage, tubeCore]

/-- **The stages are pairwise disjoint.** -/
theorem disjoint_stage (hε : 0 < ε) (hεr : 16 * ε ≤ P.radius) {i j : ι} (hij : i ≠ j) :
    Disjoint (P.stage ε i) (P.stage ε j) := by
  refine disjoint_left.2 fun y hy hy' => hij ?_
  obtain ⟨x, hx, rfl⟩ | ⟨k, h, rfl, z, hz, rfl⟩ := P.mem_stage_iff.1 hy
  · obtain ⟨x', hx', he⟩ | ⟨k', h', rfl, z', hz', he⟩ := P.mem_stage_iff.1 hy'
    · have hr : ‖(0 : ℂ)‖ < P.radius := by simpa using P.radius_pos
      obtain ⟨h1, -⟩ | ⟨pq, hpq, ⟨h1, -, h3, -⟩ | ⟨-, h2, h3, -⟩⟩ := PlumbedDiscs.eq_cases
        (mem_closedBall_zero_iff.2 hx'.1) (mem_closedBall_zero_iff.2 hx.1) hr hr he
      · exact h1.symm
      · obtain ⟨k, hk, b, rfl⟩ := P.exists_couple pq hpq
        have := hx'.2 k hk h1 b
        simp [h3, endPair, sheetFlip_zero] at this
        linarith
      · obtain ⟨k, hk, b, rfl⟩ := P.exists_couple pq hpq
        have := hx.2 k hk h2 b
        simp [h3, endPair, sheetFlip_zero] at this
        linarith
    · exact (P.eq_of_kept_tube hε hεr h' hx hz' he).1
  · obtain ⟨x', hx', he⟩ | ⟨k', h', rfl, z', hz', he⟩ := P.mem_stage_iff.1 hy'
    · exact (P.eq_of_kept_tube hε hεr h hx' hz he.symm).1.symm
    · rw [(P.eq_of_tube_tube hε hεr h' h (hz'.trans one_le_two) (hz.trans one_le_two) he).1]

theorem mem_domain_tube (hε : 0 < ε) (hεr : 16 * ε ≤ P.radius) (h : k ∈ P.couples) {z : ℂ}
    (hz : |z.im| ≤ 2) :
    (k.2.2, 0) + PairTube.tubeModel ε P.halfLength (z, 0) ∈
      ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) P.radius := by
  rw [PairTube.tubeModel_zero]
  refine ⟨closedBall_subset_ball one_lt_two
    (P.add_mem_closedBall_snd h (P.norm_ofReal_mul_step_lt z.im)), mem_ball_zero_iff.2 ?_⟩
  simpa using P.norm_tubeFibre_lt hε hεr hz (z.re + (1 - PairTube.step z.im) / 4)

/-- The core of a tube is compact. -/
theorem isCompact_tubeCore (hε : 0 < ε) (hεr : 16 * ε ≤ P.radius) (h : k ∈ P.couples) :
    IsCompact (P.tubeCore ε k) := by
  set K : Set ℂ := (fun q : ℝ × ℝ => (q.1 : ℂ) + q.2 * I) '' (Icc 0 1 ×ˢ Icc (-1) 1)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have he : P.tubeCore ε k = (fun z => P.tubeMap ε k (z, 0)) '' K := by
    refine Subset.antisymm ?_ (image_mono ?_)
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨_, ⟨(Int.fract z.re, z.im), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        abs_le.1 hz⟩, rfl⟩, ?_⟩
      simp only [tubeMap]
      rw [show ((Int.fract z.re : ℝ) : ℂ) + (z.im : ℂ) * I = z + ((-⌊z.re⌋ : ℤ) : ℂ) from
        Complex.ext (by simp [Int.fract, sub_eq_add_neg]) (by simp),
        PairTube.tubeModel_add _ _ (mem_circlePeriods.2 ⟨_, rfl⟩)]
    · rintro _ ⟨q, hq, rfl⟩
      simpa [abs_le] using hq.2
  rw [he]
  refine hK.image_of_continuousOn ((P.contMDiffOn k.2.1).continuousOn.comp
    ((continuous_const.add ((PairTube.contDiff_tubeModel ε P.halfLength).continuous.comp
      (continuous_id.prodMk continuous_const))).continuousOn) fun z hz => ?_)
  obtain ⟨q, hq, rfl⟩ := hz
  exact P.mem_domain_tube hε hεr h
    ((show |((q.1 : ℂ) + q.2 * I).im| ≤ 1 by simpa [abs_le] using hq.2).trans one_le_two)

theorem mk_zero_mem_domain {x : ℂ} (hx : ‖x‖ ≤ 1) :
    (x, (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) P.radius :=
  ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_self P.radius_pos⟩

theorem isClosed_kept (i : ι) : IsClosed (P.kept ε i) := by
  simp only [kept, ofPred_and, ofPred_forall]
  exact (isClosed_le continuous_norm continuous_const).inter
    (isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun b => isClosed_le continuous_const (by fun_prop))

/-- A stage is compact. -/
theorem isCompact_stage (hε : 0 < ε) (hεr : 16 * ε ≤ P.radius) (i : ι) :
    IsCompact (P.stage ε i) := by
  refine (((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (P.isClosed_kept i)
    fun x hx => mem_closedBall_zero_iff.2 hx.1).image_of_continuousOn ?_).union
    (P.couples.isCompact_biUnion fun k hk => ?_)
  · exact (P.contMDiffOn i).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => P.mk_zero_mem_domain hx.1
  · by_cases hi : k.1.1 = i
    · simpa [hi] using P.isCompact_tubeCore hε hεr hk
    · simp [hi]

/-- The stages lie in the interior. -/
theorem stage_subset_interior (hε : 0 < ε) (hεr : 16 * ε ≤ P.radius) (i : ι) :
    P.stage ε i ⊆ J.interior M := fun y hy => by
  obtain ⟨x, hx, rfl⟩ | ⟨k, h, -, z, hz, rfl⟩ := P.mem_stage_iff.1 hy
  · exact P.mem_interior i _ (P.mk_zero_mem_domain hx.1)
  · exact P.mem_interior _ _ (P.mem_domain_tube hε hεr h (hz.trans one_le_two))

/-- The boundary circle of a disc is kept. -/
theorem mem_kept_of_norm_eq_one (hεr : 2 * ε < P.radius) {i : ι} {x : ℂ} (hx : ‖x‖ = 1) :
    x ∈ P.kept ε i :=
  ⟨hx.le, fun k h _ b => by
    linarith [norm_le_norm_add_norm_sub' x (k.1.2 + endShift P.halfLength b),
      norm_add_le k.1.2 (endShift P.halfLength b), norm_endShift P.halfLength_pos.le b,
      (P.norm_couples k h).1]⟩

/-- A stage of discs attached to `X`, whose tubes miss `X`, meets `X` in its rim. -/
theorem stage_inter_eq_rim {X : Set M} (hX : P.AttachedTo X) (hεr : 2 * ε < P.radius)
    (htube : ∀ k ∈ P.couples, Disjoint (P.tubeCore ε k) X) (i : ι) :
    P.stage ε i ∩ X = P.rim i := by
  refine Subset.antisymm ?_ ?_
  · rintro y ⟨hy, hyX⟩
    obtain ⟨x, hx, rfl⟩ | ⟨k, h, -, z, hz, rfl⟩ := P.mem_stage_iff.1 hy
    · exact ⟨x, mem_sphere_zero_iff_norm.2
        ((hX i x (mem_closedBall_zero_iff.2 hx.1)).1 hyX), rfl⟩
    · exact absurd hyX (disjoint_left.1 (htube k h) ⟨z, hz, rfl⟩)
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hx
    exact ⟨P.mem_stage_iff.2 (Or.inl ⟨x, P.mem_kept_of_norm_eq_one hεr hx, rfl⟩),
      (hX i x (mem_closedBall_zero_iff.2 hx.le)).2 hx⟩

end PairedDiscs

end DiscEmbedding
