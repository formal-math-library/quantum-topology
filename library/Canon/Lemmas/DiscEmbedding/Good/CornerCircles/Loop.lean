/-
The loop through a double point with a smoothed corner.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Model
import Canon.Lemmas.DiscEmbedding.Grope.PairTube.Circles
import Canon.Lemmas.DiscEmbedding.Plumbing.Thin

/-!
# The loop through a double point

Self-plumbed discs are given, in each disc an interval of the real line from a place `start pq` to
`len` further on for every pair, the row, carried into the disc by a diffeomorphism fixed outside
the disc which is a translation near the ends, onto the two preimages of the double point.  The loop of the pair runs along the row and back
through the smoothed corner in the box.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan`: the rows.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.loop`: the loop with its frame.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.mem_interior_regularSet_loop`: it is regular.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.eq_of_loop_line`: the loops are embedded and disjoint.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

open PairTube

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}

/-- The direction on which the normal coordinate of a corner circle is turned. -/
def cornerPhase : ℂ := exp ((Real.pi / 4 : ℝ) * I)

theorem norm_cornerPhase : ‖cornerPhase‖ = 1 := norm_exp_ofReal_mul_I _

theorem cornerPhase_ne_zero : cornerPhase ≠ 0 := exp_ne_zero _

theorem conj_cornerPhase_mul : (starRingEnd ℂ) cornerPhase * cornerPhase = 1 := by
  rw [mul_comm, mul_conj, normSq_eq_norm_sq, norm_cornerPhase]
  norm_num

namespace PlumbedDiscs

variable {C : PlumbedDiscs J M ι}

/-- At a pair the second sheet, read in the box. -/
theorem toFun_box_eq_snd {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ C.pairs) {a b : ℂ}
    (ha : ‖a‖ < C.radius) (hb : ‖b‖ < C.radius) :
    C.toFun pq.1.1 ((pq.1.2, 0) + (a, b)) = C.toFun pq.2.1
      (pq.2.2 + sheetFlip (C.sign pq) b, sheetFlip (C.sign pq) a) := by
  rw [Prod.mk_add_mk, zero_add]
  exact C.plumbed pq h a b ha hb

/-- A point of a box on a disc is on one of the two sheets of the box. -/
theorem box_eq_disc_cases {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ C.pairs) {a b x : ℂ} {i : ι}
    (ha : ‖a‖ < C.radius) (hb : ‖b‖ < C.radius) (hx : ‖x‖ ≤ 1)
    (he : C.toFun pq.1.1 ((pq.1.2, 0) + (a, b)) = C.toFun i (x, 0)) :
    (b = 0 ∧ i = pq.1.1 ∧ x = pq.1.2 + a) ∨
      (a = 0 ∧ i = pq.2.1 ∧ x = pq.2.2 + sheetFlip (C.sign pq) b) := by
  have hmem : C.toFun pq.1.1 (pq.1.2 + a, b) ∈ C.support := by
    rw [Prod.mk_add_mk, zero_add] at he
    exact mem_iUnion.2 ⟨i, x, mem_closedBall_zero_iff.2 hx, he.symm⟩
  have h0 : ‖(0 : ℂ)‖ < C.radius := by simpa using C.radius_pos
  have hab : a = 0 ∨ b = 0 := by
    by_contra hne
    rw [not_or] at hne
    exact box_notMem_support h ha hb hne.1 hne.2 hmem
  rcases hab with rfl | rfl
  · -- on the second sheet
    have he' : C.toFun pq.2.1 (pq.2.2 + sheetFlip (C.sign pq) b, 0) = C.toFun i (x, 0) := by
      rw [← he, toFun_box_eq_snd h ha hb]
      simp [sheetFlip]
    have hb' : ‖sheetFlip (C.sign pq) b‖ < C.radius := by rwa [norm_sheetFlip]
    rcases C.eq_imp _ _ _ (add_mem_closedBall_snd h hb') x (mem_closedBall_zero_iff.2 hx)
        0 0 h0 h0 he' with ⟨e1, e2, -⟩ | ⟨pq', h', ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩⟩
    · exact Or.inr ⟨rfl, e1.symm, e2.symm⟩
    · exact (false_of_norm_sub_lt h' h e1 e3 (by simpa using hb')).elim
    · obtain rfl : pq' = pq := by
        by_contra hne
        have := (C.separated pq' h' pq h).2.1 e1 hne
        linarith [norm_sub_le_norm_sub_add_norm_sub pq'.2.2 (pq.2.2 + sheetFlip (C.sign pq) b)
          pq.2.2, norm_sub_rev (pq.2.2 + sheetFlip (C.sign pq) b) pq'.2.2,
          show ‖pq.2.2 + sheetFlip (C.sign pq) b - pq.2.2‖ < C.radius by simpa using hb']
      rw [← e2, Prod.mk_add_mk, zero_add] at he
      have := injOn_box h' (x₁ := (x, 0)) (x₂ := (pq'.1.2 + 0, b))
        (mk_mem_prod (by simpa [dist_eq_norm] using e4) (by simpa using C.radius_pos))
        (mk_mem_prod (by simpa using C.radius_pos) (by simpa using hb)) he.symm
      simp at this
      exact Or.inl ⟨this.2.symm, e2.symm, by simpa using this.1⟩
  · -- on the first sheet
    rw [Prod.mk_add_mk, zero_add] at he
    rcases C.eq_imp _ _ _ (add_mem_closedBall_fst h ha) x (mem_closedBall_zero_iff.2 hx)
        0 0 h0 h0 he with ⟨e1, e2, -⟩ | ⟨pq', h', ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩⟩
    · exact Or.inl ⟨rfl, e1.symm, e2.symm⟩
    · obtain rfl : pq = pq' := eq_of_norm_sub_lt h h' e1.symm (x := pq.1.2 + a) (by simpa) e3
      have hy : ‖sheetFlip (C.sign pq) (x - pq.2.2)‖ < C.radius := by rwa [norm_sheetFlip]
      have hp := toFun_box_eq_snd h (a := 0) (b := sheetFlip (C.sign pq) (x - pq.2.2)) h0 hy
      rw [sheetFlip_sheetFlip, sheetFlip_zero, add_sub_cancel, e2, ← he, Prod.mk_add_mk,
        zero_add] at hp
      have := injOn_box h (x₁ := (pq.1.2 + 0, sheetFlip (C.sign pq) (x - pq.2.2)))
        (x₂ := (pq.1.2 + a, 0)) (mk_mem_prod (by simpa using C.radius_pos) (by simpa using hy))
        (mk_mem_prod (by simpa using ha) (by simpa using C.radius_pos)) hp
      simp at this
      obtain ⟨h1, h2⟩ := this
      refine Or.inr ⟨h1, e2.symm, ?_⟩
      have := congrArg (sheetFlip (C.sign pq)) h2
      rw [sheetFlip_sheetFlip, sheetFlip_zero] at this
      simpa [sheetFlip_zero] using sub_eq_zero.1 this
    · exact (false_of_norm_sub_lt h h' e1.symm (x := pq.1.2 + a) (by simpa) e3).elim

/-- Rows for the self pairs of plumbed discs, carried into the discs by diffeomorphisms which are
translations near the ends of the rows. -/
structure CornerPlan (C : PlumbedDiscs J M ι) where
  /-- The diffeomorphisms. -/
  move : ι → ℂ → ℂ
  /-- The starting places. -/
  start : (ι × ℂ) × (ι × ℂ) → ℂ
  /-- The length of the rows. -/
  len : ℝ
  /-- The size of the corners. -/
  scale : ℝ
  /-- The corners are small. -/
  scale_pos : 0 < scale ∧ 8 * scale ≤ C.radius ∧ 16 * scale < len
  /-- All pairs are self pairs. -/
  self : ∀ pq ∈ C.pairs, pq.1.1 = pq.2.1
  /-- The diffeomorphisms are smooth. -/
  contDiff : ∀ i, ContDiff ℝ ∞ (move i)
  /-- Their differentials are bijective. -/
  bijective_fderiv : ∀ i x, Bijective (fderiv ℝ (move i) x)
  /-- They are injective. -/
  injective : ∀ i, Injective (move i)
  /-- The rows stay in the open discs. -/
  norm_lt : ∀ pq ∈ C.pairs, ∀ σ ∈ Icc (0 : ℝ) len, ‖move pq.1.1 (start pq + σ)‖ < 1
  /-- Near the start they translate to the first preimage. -/
  move_fst : ∀ pq ∈ C.pairs, ∀ z : ℂ, ‖z‖ < 8 * scale →
    move pq.1.1 (start pq + z) = pq.1.2 + z
  /-- Near the end they translate to the second preimage. -/
  move_snd : ∀ pq ∈ C.pairs, ∀ z : ℂ, ‖z‖ < 8 * scale →
    move pq.1.1 (start pq + len + z) = pq.2.2 + z
  /-- The rows lie on the real line. -/
  real : ∀ pq ∈ C.pairs, (start pq).im = 0
  /-- The rows of one disc are apart. -/
  rows : ∀ pq ∈ C.pairs, ∀ pq' ∈ C.pairs, pq.1.1 = pq'.1.1 → pq ≠ pq' →
    len + 16 * scale ≤ |(start pq - start pq').re|
  /-- The diffeomorphisms are onto. -/
  surjective : ∀ i, Surjective (move i)
  /-- The diffeomorphisms fix everything outside the open disc. -/
  fixed : ∀ i x, 1 ≤ ‖x‖ → move i x = x

namespace CornerPlan

variable (P : C.CornerPlan) {pq pq' : (ι × ℂ) × (ι × ℂ)}

/-- The loop of a pair: along the row, then back through the corner. -/
def loop (pq : (ι × ℂ) × (ι × ℂ)) (p : ℂ × ℂ) : M :=
  if Int.fract p.1.re < 5 / 16 then
    C.toFun pq.1.1 (P.move pq.1.1 (P.start pq + ((stripPos P.scale P.len (Int.fract p.1.re) : ℝ) +
      (p.1.im : ℂ) * I)), (starRingEnd ℂ) ((starRingEnd ℂ) cornerPhase * p.2))
  else C.toFun pq.1.1 ((pq.1.2, 0) + cornerModel (C.sign pq) P.scale
    (((4 * Int.fract p.1.re - 2 : ℝ) : ℂ) + (p.1.im : ℂ) * I, (starRingEnd ℂ) cornerPhase * p.2))

theorem loop_add (p : ℂ × ℂ) {n : ℂ} (hn : n ∈ circlePeriods) :
    P.loop pq (p.1 + n, p.2) = P.loop pq p := by
  obtain ⟨m, rfl⟩ := mem_circlePeriods.1 hn
  simp [loop, Int.fract_add_intCast]

/-- The parameters on the row. -/
def rowParam (pq : (ι × ℂ) × (ι × ℂ)) (n : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (P.move pq.1.1 (P.start pq + ((stripPos P.scale P.len (p.1.re - n) : ℝ) + (p.1.im : ℂ) * I)),
    (starRingEnd ℂ) ((starRingEnd ℂ) cornerPhase * p.2))

/-- The parameters in the box. -/
def boxParam (pq : (ι × ℂ) × (ι × ℂ)) (n : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  cornerModel (C.sign pq) P.scale
    (((4 * (p.1.re - n) - 2 : ℝ) : ℂ) + (p.1.im : ℂ) * I, (starRingEnd ℂ) cornerPhase * p.2)

theorem norm_fibre (w : ℂ) : ‖(starRingEnd ℂ) ((starRingEnd ℂ) cornerPhase * w)‖ = ‖w‖ := by
  rw [norm_conj, norm_mul, norm_conj, norm_cornerPhase, one_mul]

/-- Where the row and the box overlap they agree. -/
theorem row_eq_box (h : pq ∈ C.pairs) {n : ℤ} {p : ℂ × ℂ}
    (hn : p.1.re - n ∈ Icc (1 / 4 : ℝ) (5 / 16))
    (hη : |p.1.im| < P.scale) (hw : ‖p.2‖ < P.scale) :
    C.toFun pq.1.1 (P.rowParam pq n p) = C.toFun pq.1.1 ((pq.1.2, 0) + P.boxParam pq n p) := by
  obtain ⟨hn1, hn2⟩ := hn
  obtain ⟨ht, htr, -⟩ := P.scale_pos
  rw [boxParam, cornerModel_of_le _ _ (by simp; linarith), rowParam,
    stripPos_of_ge _ _ (by linarith)]
  have hb : ‖((-(P.scale * (1 - (4 * (p.1.re - n) - 2))) : ℝ) : ℂ) +
      sheetFlip (C.sign pq) ((p.1.im : ℂ) * I)‖ < 8 * P.scale := by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_real, norm_sheetFlip, norm_mul, norm_I, norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_neg, mul_one, abs_of_nonneg (mul_nonneg ht.le (by linarith))]
    nlinarith
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  rw [toFun_box_eq_snd h (by rw [norm_sheetFlip, norm_fibre]; linarith) (by linarith),
    sheetFlip_sheetFlip, ← P.self pq h]
  have hflip : sheetFlip (C.sign pq) (((-(P.scale * (1 - (4 * (p.1.re - n) - 2))) : ℝ) : ℂ) +
      sheetFlip (C.sign pq) ((p.1.im : ℂ) * I)) =
      ((P.scale * (4 * (p.1.re - n) - 3) : ℝ) : ℂ) + (p.1.im : ℂ) * I := by
    cases C.sign pq <;> simp [sheetFlip, Complex.ext_iff] <;> ring
  rw [hflip]
  congr 2
  rw [← P.move_snd pq h _ (by
    rw [← hflip, norm_sheetFlip]
    exact hb)]
  congr 1
  push_cast
  ring

/-- Where the box meets the next row they agree. -/
theorem box_eq_row (h : pq ∈ C.pairs) {n : ℤ} {p : ℂ × ℂ} (hn : |p.1.re - n| ≤ 3 / 32)
    (hη : |p.1.im| < P.scale) :
    C.toFun pq.1.1 ((pq.1.2, 0) + P.boxParam pq ((n - 1 : ℤ) : ℝ) p) =
      C.toFun pq.1.1 (P.rowParam pq n p) := by
  obtain ⟨hn1, hn2⟩ := abs_le.1 hn
  obtain ⟨ht, htr, -⟩ := P.scale_pos
  rw [boxParam, cornerModel_of_ge _ _ (by simp; linarith), rowParam, stripPos_of_le _ _ hn2]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add, Prod.mk_add_mk]
  rw [← P.move_fst pq h _ ?_]
  · congr 3
    push_cast
    ring
  · refine (norm_add_le _ _).trans_lt ?_
    rw [norm_real, norm_mul (↑p.1.im : ℂ), norm_I, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_one, Int.cast_sub, Int.cast_one, abs_of_nonneg (mul_nonneg ht.le (by linarith))]
    nlinarith

/-- Near the row the loop is the row. -/
theorem loop_eq_row (h : pq ∈ C.pairs) {n : ℤ} {p : ℂ × ℂ}
    (hn : p.1.re - n ∈ Ioo (-(1 / 16) : ℝ) (5 / 16)) (hη : |p.1.im| < P.scale) :
    P.loop pq p = C.toFun pq.1.1 (P.rowParam pq n p) := by
  rcases le_or_gt 0 (p.1.re - n) with h0 | h0
  · rw [loop, show Int.fract p.1.re = p.1.re - n from
      Int.fract_eq_iff.2 ⟨h0, by linarith [hn.2], n, by ring⟩, if_pos hn.2]
    rfl
  · rw [loop, show Int.fract p.1.re = p.1.re - ((n - 1 : ℤ) : ℝ) from
      Int.fract_eq_iff.2 ⟨by push_cast; linarith [hn.1], by push_cast; linarith, n - 1, by ring⟩,
      if_neg (by push_cast; linarith [hn.1])]
    exact P.box_eq_row h (abs_le.2 ⟨by linarith [hn.1], by linarith⟩) hη

/-- Near the corner the loop is the corner. -/
theorem loop_eq_box (h : pq ∈ C.pairs) {n : ℤ} {p : ℂ × ℂ}
    (hn : p.1.re - n ∈ Ioo (1 / 4 : ℝ) (17 / 16)) (hη : |p.1.im| < P.scale)
    (hw : ‖p.2‖ < P.scale) :
    P.loop pq p = C.toFun pq.1.1 ((pq.1.2, 0) + P.boxParam pq n p) := by
  rcases lt_or_ge (p.1.re - n) 1 with h1 | h1
  · rw [loop, show Int.fract p.1.re = p.1.re - n from
      Int.fract_eq_iff.2 ⟨by linarith [hn.1], h1, n, by ring⟩]
    split_ifs with h2
    · exact P.row_eq_box h ⟨hn.1.le, h2.le⟩ hη hw
    · rfl
  · rw [P.loop_eq_row h (n := n + 1) (by push_cast; constructor <;> linarith [hn.2]) hη,
      ← P.box_eq_row h (n := n + 1) (by
        push_cast; exact abs_le.2 ⟨by linarith, by linarith [hn.2]⟩) hη, add_sub_cancel_right]

/-- The curve of the loop on the row. -/
theorem loop_line_row (h : pq ∈ C.pairs) {n : ℤ} {x : ℝ}
    (hn : x - n ∈ Ioo (-(1 / 16) : ℝ) (5 / 16)) :
    P.loop pq ((x : ℂ), 0) =
      C.toFun pq.1.1 (P.move pq.1.1 (P.start pq + (stripPos P.scale P.len (x - n) : ℝ)), 0) := by
  rw [P.loop_eq_row h (n := n) (by simpa using hn) (by simpa using P.scale_pos.1)]
  simp [rowParam]

/-- The curve of the loop in the box. -/
theorem loop_line_box (h : pq ∈ C.pairs) {n : ℤ} {x : ℝ}
    (hn : x - n ∈ Ioo (1 / 4 : ℝ) (17 / 16)) :
    P.loop pq ((x : ℂ), 0) = C.toFun pq.1.1 ((pq.1.2, 0) +
      (((P.scale * cornerFoot (4 * (x - n) - 2) : ℝ) : ℂ),
        ((-(P.scale * cornerFoot (1 - (4 * (x - n) - 2))) : ℝ) : ℂ))) := by
  rw [P.loop_eq_box h (n := n) (by simpa using hn) (by simpa using P.scale_pos.1)
    (by simpa using P.scale_pos.1), boxParam, ← cornerModel_axis (C.sign pq)]
  simp

theorem norm_foot_le {τ : ℝ} (hτ : τ ≤ 3) : ‖((P.scale * cornerFoot τ : ℝ) : ℂ)‖ ≤ 3 * P.scale := by
  rw [norm_real, Real.norm_of_nonneg (mul_nonneg P.scale_pos.1.le (cornerFoot_nonneg τ)), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ P.scale_pos.1.le
  rcases le_or_gt τ 0 with h | h
  · rw [cornerFoot_of_nonpos h]; norm_num
  · exact (mul_le_of_le_one_right h.le (Real.smoothTransition.le_one _)).trans hτ

theorem stripPos_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 4)) :
    stripPos P.scale P.len s ∈ Icc (2 * P.scale) (P.len - 2 * P.scale) := by
  have hm := (strictMono_stripPos P.scale_pos.1
    (by linarith [P.scale_pos.1, P.scale_pos.2.2] : 5 * P.scale ≤ P.len)).monotone
  have h1 := hm hs.1
  have h2 := hm hs.2
  rw [stripPos_of_le _ _ (by norm_num : (0 : ℝ) ≤ 3 / 32)] at h1
  rw [stripPos_of_ge _ _ (by norm_num : (7 / 32 : ℝ) ≤ 1 / 4)] at h2
  constructor <;> linarith

/-- A place on a row near an end of a row is that end, on the same row. -/
theorem eq_of_move_eq (h : pq ∈ C.pairs) (h' : pq' ∈ C.pairs) (hi : pq.1.1 = pq'.1.1) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) P.len) {z : ℂ}
    (hz : z.re ∈ Ioo (-(8 * P.scale)) (P.len + 8 * P.scale))
    (he : P.move pq.1.1 (P.start pq + σ) = P.move pq.1.1 (P.start pq' + z)) :
    pq = pq' ∧ z.im = 0 ∧ σ = z.re := by
  have h1 := P.injective _ he
  have hpq : pq = pq' := by
    by_contra hne
    have h2 := P.rows pq h pq' h' hi hne
    have h3 := congrArg Complex.re h1
    simp only [add_re, ofReal_re] at h3
    rw [sub_re, show (P.start pq).re - (P.start pq').re = z.re - σ by linarith] at h2
    have h4 : |z.re - σ| < P.len + 16 * P.scale := abs_lt.2
      ⟨by linarith [hz.1, hσ.2, P.scale_pos.1], by linarith [hz.2, hσ.1, P.scale_pos.1]⟩
    linarith
  subst hpq
  have h2 := add_left_cancel h1
  exact ⟨rfl, by rw [← h2]; simp, by rw [← h2]; simp⟩

/-- The middle of a row is off all boxes of corners. -/
theorem box_ne_row (h : pq ∈ C.pairs) (h' : pq' ∈ C.pairs) {σ : ℝ}
    (hσ : σ ∈ Icc (2 * P.scale) (P.len - 2 * P.scale)) {a b : ℂ} (ha : ‖a‖ < 8 * P.scale)
    (hb : ‖b‖ < 8 * P.scale)
    (he : C.toFun pq'.1.1 ((pq'.1.2, 0) + (a, b)) =
      C.toFun pq.1.1 (P.move pq.1.1 (P.start pq + σ), 0)) :
    pq = pq' ∧ ((b = 0 ∧ a = (σ : ℂ)) ∨
      (a = 0 ∧ sheetFlip (C.sign pq) b = ((σ - P.len : ℝ) : ℂ))) := by
  obtain ⟨ht, htr, htl⟩ := P.scale_pos
  rcases box_eq_disc_cases h' (by linarith) (by linarith)
      (P.norm_lt pq h σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩).le he with
    ⟨hb0, hi, hx⟩ | ⟨ha0, hi, hx⟩
  · rw [← P.move_fst pq' h' a ha, ← hi] at hx
    obtain ⟨ha1, ha2⟩ := abs_lt.1 ((abs_re_le_norm a).trans_lt ha)
    obtain ⟨rfl, him, hre⟩ := P.eq_of_move_eq h h' hi
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ ⟨ha1, by linarith⟩ hx
    exact ⟨rfl, Or.inl ⟨hb0, Complex.ext hre.symm him⟩⟩
  · rw [← P.self pq' h'] at hi
    have hz : ‖sheetFlip (C.sign pq') b‖ < 8 * P.scale := by rwa [norm_sheetFlip]
    rw [← P.move_snd pq' h' _ hz, ← hi, add_assoc] at hx
    obtain ⟨hz1, hz2⟩ := abs_lt.1 ((abs_re_le_norm _).trans_lt hz)
    obtain ⟨rfl, him, hre⟩ := P.eq_of_move_eq h h' hi
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      ⟨by simp; linarith, by simp; linarith⟩ hx
    exact ⟨rfl, Or.inr ⟨ha0, Complex.ext (by simp at hre ⊢; linarith) (by simpa using him)⟩⟩

/-- A point of the middle of a row is no other point of a disc. -/
theorem row_eq_cases (h : pq ∈ C.pairs) {σ : ℝ}
    (hσ : σ ∈ Icc (2 * P.scale) (P.len - 2 * P.scale)) {i : ι} {x : ℂ} (hx : ‖x‖ ≤ 1)
    (he : C.toFun pq.1.1 (P.move pq.1.1 (P.start pq + σ), 0) = C.toFun i (x, 0)) :
    i = pq.1.1 ∧ x = P.move pq.1.1 (P.start pq + σ) := by
  obtain ⟨ht, htr, htl⟩ := P.scale_pos
  set y := P.move pq.1.1 (P.start pq + σ)
  have hy : ‖y‖ ≤ 1 := (P.norm_lt pq h σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩).le
  have h0 : ‖(0 : ℂ)‖ < C.radius := by simpa using C.radius_pos
  -- no preimage of a double point is in the middle of a row
  have hno : ∀ pq' ∈ C.pairs, pq.1.1 = pq'.1.1 → y ≠ pq'.1.2 ∧ y ≠ pq'.2.2 := fun pq' h' hi => by
    constructor <;> intro e
    · have e' : C.toFun pq'.1.1 ((pq'.1.2, 0) + ((0 : ℂ), (0 : ℂ))) = C.toFun pq.1.1 (y, 0) := by
        simp [e, hi]
      obtain ⟨-, ⟨-, h1⟩ | ⟨-, h1⟩⟩ := P.box_ne_row h h' hσ (by simpa using ht)
        (by simpa using ht) e'
      · have := congrArg Complex.re h1
        simp at this
        linarith [hσ.1]
      · have := congrArg Complex.re h1
        simp [sheetFlip] at this
        linarith [hσ.2]
    · have e' : C.toFun pq'.1.1 ((pq'.1.2, 0) + ((0 : ℂ), (0 : ℂ))) = C.toFun pq.1.1 (y, 0) := by
        rw [toFun_box_eq_snd h' h0 h0, e, ← P.self pq' h', hi]
        simp [sheetFlip]
      obtain ⟨-, ⟨-, h1⟩ | ⟨-, h1⟩⟩ := P.box_ne_row h h' hσ (by simpa using ht)
        (by simpa using ht) e'
      · have := congrArg Complex.re h1
        simp at this
        linarith [hσ.1]
      · have := congrArg Complex.re h1
        simp [sheetFlip] at this
        linarith [hσ.2]
  rcases C.eq_imp _ _ y (mem_closedBall_zero_iff.2 hy) x (mem_closedBall_zero_iff.2 hx) 0 0 h0 h0 he
    with ⟨e1, e2, -⟩ | ⟨pq', h', ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩⟩
  · exact ⟨e1.symm, e2.symm⟩
  · have e5 : C.toFun pq'.1.1 ((pq'.1.2, 0) + (y - pq'.1.2, (0 : ℂ))) = C.toFun i (x, 0) := by
      rw [Prod.mk_add_mk, zero_add, add_sub_cancel, e1]
      exact he
    rcases box_eq_disc_cases h' e3 h0 hx e5 with ⟨-, h1, h2⟩ | ⟨h1, -, -⟩
    · exact ⟨by rw [h1, e1], by rw [h2, add_sub_cancel]⟩
    · exact absurd (sub_eq_zero.1 h1) (hno pq' h' e1.symm).1
  · have hy' : ‖sheetFlip (C.sign pq') (y - pq'.2.2)‖ < C.radius := by rwa [norm_sheetFlip]
    have e5 : C.toFun pq'.1.1 ((pq'.1.2, 0) + ((0 : ℂ), sheetFlip (C.sign pq') (y - pq'.2.2))) =
        C.toFun i (x, 0) := by
      rw [toFun_box_eq_snd h' h0 hy', sheetFlip_sheetFlip, sheetFlip_zero, add_sub_cancel, e1]
      exact he
    rcases box_eq_disc_cases h' h0 hy' hx e5 with ⟨h1, -, -⟩ | ⟨-, h1, h2⟩
    · have := congrArg (sheetFlip (C.sign pq')) h1
      rw [sheetFlip_sheetFlip, sheetFlip_zero] at this
      exact absurd (sub_eq_zero.1 this) (hno pq' h' (by rw [P.self pq' h', e1])).2
    · exact ⟨by rw [h1, e1], by rw [h2, sheetFlip_sheetFlip, add_sub_cancel]⟩

/-- Every place of the loop is in the middle of the row or in the box. -/
theorem row_or_box (x : ℝ) :
    (∃ n : ℤ, x - n ∈ Icc (0 : ℝ) (1 / 4)) ∨ ∃ n : ℤ, x - n ∈ Ioo (1 / 4 : ℝ) 1 := by
  rcases le_or_gt (Int.fract x) (1 / 4) with h | h
  · exact Or.inl ⟨⌊x⌋, by rw [Int.self_sub_floor]; exact ⟨Int.fract_nonneg x, h⟩⟩
  · exact Or.inr ⟨⌊x⌋, by rw [Int.self_sub_floor]; exact ⟨h, Int.fract_lt_one x⟩⟩

theorem norm_box_lt {τ : ℝ} (hτ : τ ∈ Ioo (-1 : ℝ) 3) :
    ‖((P.scale * cornerFoot τ : ℝ) : ℂ)‖ < 8 * P.scale ∧
      ‖((-(P.scale * cornerFoot (1 - τ)) : ℝ) : ℂ)‖ < 8 * P.scale := by
  refine ⟨(P.norm_foot_le hτ.2.le).trans_lt (by linarith [P.scale_pos.1]), ?_⟩
  rw [ofReal_neg, norm_neg]
  exact (P.norm_foot_le (by linarith [hτ.1])).trans_lt (by linarith [P.scale_pos.1])

/-- The middle line of the loop is embedded, and the loops of two pairs are disjoint. -/
theorem eq_of_loop_line (h : pq ∈ C.pairs) (h' : pq' ∈ C.pairs) {x y : ℝ}
    (he : P.loop pq ((x : ℂ), 0) = P.loop pq' ((y : ℂ), 0)) :
    pq = pq' ∧ ∃ m : ℤ, (m : ℝ) = y - x := by
  obtain ⟨ht, htr, htl⟩ := P.scale_pos
  have hmix : ∀ pq ∈ C.pairs, ∀ pq' ∈ C.pairs, ∀ x y : ℝ, ∀ n m : ℤ,
      x - n ∈ Icc (0 : ℝ) (1 / 4) → y - m ∈ Ioo (1 / 4 : ℝ) 1 →
      P.loop pq ((x : ℂ), 0) ≠ P.loop pq' ((y : ℂ), 0) := fun pq h pq' h' x y n m hx hy he => by
    rw [P.loop_line_row h (n := n) ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      P.loop_line_box h' (n := m) ⟨hy.1, by linarith [hy.2]⟩] at he
    set τ := 4 * (y - m) - 2
    obtain ⟨ha, hb⟩ := P.norm_box_lt (τ := τ)
      ⟨by simp only [τ]; linarith [hy.1], by simp only [τ]; linarith [hy.2]⟩
    obtain ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := P.box_ne_row h h' (P.stripPos_mem hx) ha hb he.symm
    · have hσ : P.scale * cornerFoot τ = stripPos P.scale P.len (x - n) := ofReal_injective h2
      have h3 := (P.stripPos_mem hx).1
      rcases le_or_gt τ (1 / 4) with h4 | h4
      · have : cornerFoot τ ≤ 1 / 4 := by
          rcases le_or_gt τ 0 with h5 | h5
          · rw [cornerFoot_of_nonpos h5]; norm_num
          · exact (mul_le_of_le_one_right h5.le (Real.smoothTransition.le_one _)).trans h4
        nlinarith
      · rw [cornerFoot_of_le h4.le] at hσ
        nlinarith [hy.2]
    · have h3 := congrArg Complex.re h2
      have h4 := (P.stripPos_mem hx).2
      have h5 : cornerFoot (1 - τ) < 2 := by
        rcases le_or_gt (1 - τ) 0 with h6 | h6
        · rw [cornerFoot_of_nonpos h6]; norm_num
        · refine (mul_le_of_le_one_right h6.le (Real.smoothTransition.le_one _)).trans_lt ?_
          simp only [τ]; linarith [hy.1]
      cases C.sign pq <;> simp [sheetFlip] at h3 <;> nlinarith
  rcases row_or_box x with ⟨n, hx⟩ | ⟨n, hx⟩ <;> rcases row_or_box y with ⟨m, hy⟩ | ⟨m, hy⟩
  · rw [P.loop_line_row h (n := n) ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      P.loop_line_row h' (n := m) ⟨by linarith [hy.1], by linarith [hy.2]⟩] at he
    have hσ := P.stripPos_mem hy
    obtain ⟨e1, e2⟩ := P.row_eq_cases h (P.stripPos_mem hx)
      (P.norm_lt pq' h' _ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩).le he
    rw [e1] at e2
    have hσ' := P.stripPos_mem hx
    obtain ⟨hpq, -, h2⟩ := P.eq_of_move_eq h h' e1.symm
      ⟨by linarith [hσ'.1], by linarith [hσ'.2]⟩
      (z := ((stripPos P.scale P.len (y - m) : ℝ) : ℂ))
      ⟨by simp; linarith [hσ.1], by simp; linarith [hσ.2]⟩ e2.symm
    subst hpq
    have := (strictMono_stripPos ht (by linarith : 5 * P.scale ≤ P.len)).injective
      (h2.trans (ofReal_re _))
    exact ⟨rfl, m - n, by push_cast; linarith⟩
  · exact absurd he (hmix pq h pq' h' x y n m hx hy)
  · exact absurd he.symm (hmix pq' h' pq h y x m n hy hx)
  · rw [P.loop_line_box h (n := n) ⟨hx.1, by linarith [hx.2]⟩,
      P.loop_line_box h' (n := m) ⟨hy.1, by linarith [hy.2]⟩] at he
    obtain ⟨ha, hb⟩ := P.norm_box_lt (τ := 4 * (x - n) - 2)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨ha', hb'⟩ := P.norm_box_lt (τ := 4 * (y - m) - 2)
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    simp only [Prod.mk_add_mk, zero_add] at he
    obtain rfl : pq = pq' := by
      by_contra hne
      exact box_ne_box h h' hne (by linarith) (by linarith) (by linarith) (by linarith) he
    have he' := injOn_box h
      (mk_mem_prod (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith)
        (mem_ball_zero_iff.2 (by linarith)))
      (mk_mem_prod (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith)
        (mem_ball_zero_iff.2 (by linarith))) he
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 he'
    have e1' := congrArg Complex.re e1
    have e2' := congrArg Complex.re e2
    simp at e1' e2'
    have hsum : cornerFoot (4 * (x - n) - 2) - cornerFoot (1 - (4 * (x - n) - 2)) =
        cornerFoot (4 * (y - m) - 2) - cornerFoot (1 - (4 * (y - m) - 2)) := by
      rcases e1' with e1' | e1' <;> rcases e2' with e2' | e2' <;> linarith
    have := strictMono_cornerSum.injective hsum
    exact ⟨rfl, m - n, by push_cast; linarith⟩

/-- The loop is regular near its middle line. -/
theorem mem_interior_regularSet_loop (h : pq ∈ C.pairs) (x : ℝ) :
    ((x : ℂ), (0 : ℂ)) ∈ interior (regularSet J (P.loop pq)) := by
  obtain ⟨ht, htr, htl⟩ := P.scale_pos
  have hsmall : ∀ᶠ q : ℂ × ℂ in 𝓝 ((x : ℂ), 0), |q.1.im| < P.scale ∧ ‖q.2‖ < P.scale :=
    ((continuous_abs.comp (continuous_im.comp continuous_fst)).tendsto' _ _ (by simp)
      |>.eventually_lt_const ht).and
      ((continuous_snd.norm.tendsto' _ _ norm_zero).eventually_lt_const ht)
  have hre : Tendsto (fun q : ℂ × ℂ => q.1.re) (𝓝 ((x : ℂ), 0)) (𝓝 x) :=
    (continuous_re.comp continuous_fst).tendsto' _ _ (by simp)
  have hz : ∀ c n : ℝ, ContDiff ℝ ∞ fun q : ℂ × ℂ => c * (q.1.re - n) := fun c n =>
    contDiff_const.mul ((reCLM.contDiff.comp contDiff_fst).sub contDiff_const)
  have him : ContDiff ℝ ∞ fun q : ℂ × ℂ => (q.1.im : ℂ) * I :=
    (ofRealCLM.contDiff.comp (imCLM.contDiff.comp contDiff_fst)).mul contDiff_const
  have hfib : ContDiff ℝ ∞ fun q : ℂ × ℂ => (starRingEnd ℂ) cornerPhase * q.2 :=
    contDiff_const.mul contDiff_snd
  have hk : ∀ v : ℂ × ℂ, (starRingEnd ℂ) cornerPhase * v.2 = 0 → v.2 = 0 := fun v hv =>
    (mul_eq_zero.1 hv).resolve_left ((map_ne_zero _).2 cornerPhase_ne_zero)
  have key : ∀ L : ℂ × ℂ →L[ℝ] ℂ × ℂ, Injective L → Bijective L := fun L hinj =>
    ⟨hinj, (LinearMap.injective_iff_surjective (K := ℝ) (V := ℂ × ℂ)
      (f := (L : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ))).1 hinj⟩
  have hfst : HasFDerivAt (fun q : ℂ × ℂ => q.1.re)
      (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) ((x : ℂ), 0) :=
    (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
  have hsnd : HasFDerivAt (fun q : ℂ × ℂ => q.1.im)
      (imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) ((x : ℂ), 0) :=
    (imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
  have hfib' := (hasFDerivAt_snd (𝕜 := ℝ) (p := (((x : ℂ), 0) : ℂ × ℂ))).const_mul
    ((starRingEnd ℂ) cornerPhase)
  rcases row_or_box x with ⟨n, hx⟩ | ⟨n, hx⟩
  · have hσ : stripPos P.scale P.len (x - n) ∈ Icc 0 P.len :=
      Icc_subset_Icc (by linarith) (by linarith) (P.stripPos_mem hx)
    have hφ : ContDiff ℝ ∞ (P.rowParam pq n) := by
      refine ((P.contDiff _).comp (contDiff_const.add ((ofRealCLM.contDiff.comp
        ((contDiff_stripPos _ _).comp ?_)).add him))).prodMk
        (Complex.conjCLE.contDiff.comp hfib)
      simpa using hz 1 n
    refine mem_interior_regularSet (isOpen_ball.prod isOpen_ball) (C.contMDiffOn pq.1.1)
      (C.bijective_mfderiv pq.1.1) (C.mem_interior pq.1.1) hφ ?_ ?_ ?_
    · refine ⟨mem_ball_zero_iff.2 ?_, by simpa [rowParam] using C.radius_pos⟩
      simpa [rowParam] using (P.norm_lt pq h _ hσ).trans one_lt_two
    · have hS := (hasDerivAt_stripPos P.scale P.len (x - n)).comp_hasFDerivAt
        (((x : ℂ), 0) : ℂ × ℂ) (hfst.sub_const (n : ℝ))
      have hin := ((ofRealCLM.hasFDerivAt.comp _ hS).add
        ((ofRealCLM.hasFDerivAt.comp _ hsnd).mul_const I)).const_add (P.start pq)
      have hA := ((((P.contDiff pq.1.1).differentiable (by simp)) _).hasFDerivAt.comp
        (((x : ℂ), 0) : ℂ × ℂ) hin)
      have hall := hA.prodMk (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp _ hfib')
      have hF := hall.congr_of_eventuallyEq (f₁ := P.rowParam pq n) (.of_forall fun q => by
        simp [rowParam])
      rw [hF.fderiv]
      refine key _ ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
      rw [Prod.ext_iff] at hv
      obtain ⟨h1, h2⟩ := hv
      have h2' : v.2 = 0 := hk v (by simpa using h2)
      have h1' := (P.bijective_fderiv pq.1.1 _).1 (h1.trans (map_zero _).symm)
      have hd := deriv_stripPos_pos ht (by linarith : 5 * P.scale ≤ P.len) (x - n)
      rw [(hasDerivAt_stripPos P.scale P.len (x - n)).deriv] at hd
      simp [Complex.ext_iff] at h1'
      exact Prod.ext (Complex.ext (h1'.1.resolve_left hd.ne') h1'.2) h2'
    · filter_upwards [hsmall, (hre.sub_const (n : ℝ)).eventually
        (Ioo_mem_nhds (show -(1 / 16) < x - n by linarith [hx.1])
          (show x - n < 5 / 16 by linarith [hx.2]))] with q hq hq'
      exact P.loop_eq_row h hq' hq.1
  · set τ := 4 * (x - n) - 2 with hτ
    have hφ : ContDiff ℝ ∞ fun q => (pq.1.2, (0 : ℂ)) + P.boxParam pq n q :=
      contDiff_const.add ((contDiff_cornerModel _ _).comp
        (((ofRealCLM.contDiff.comp ((hz 4 n).sub contDiff_const)).add him).prodMk hfib))
    have he : P.boxParam pq n ((x : ℂ), 0) =
        (((P.scale * cornerFoot τ : ℝ) : ℂ), ((-(P.scale * cornerFoot (1 - τ)) : ℝ) : ℂ)) := by
      rw [boxParam, ← cornerModel_axis (C.sign pq)]
      simp [τ]
    obtain ⟨ha, hb⟩ := P.norm_box_lt (τ := τ) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine mem_interior_regularSet (isOpen_ball.prod isOpen_ball) (C.contMDiffOn pq.1.1)
      (C.bijective_mfderiv pq.1.1) (C.mem_interior pq.1.1) hφ ?_ ?_ ?_
    · rw [he, Prod.mk_add_mk, zero_add]
      exact ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 (add_mem_closedBall_fst h
        (by linarith))).trans_lt one_lt_two), mem_ball_zero_iff.2 (by linarith)⟩
    · rw [fderiv_const_add]
      have hlin := ((ofRealCLM.hasFDerivAt.comp _
        (((hfst.sub_const (n : ℝ)).const_mul 4).sub_const 2)).add
          ((ofRealCLM.hasFDerivAt.comp _ hsnd).mul_const I)).prodMk hfib'
      have hP : (((4 * (x - n) - 2 : ℝ) : ℂ), (0 : ℂ)) =
          (((4 * ((((x : ℂ), (0 : ℂ)) : ℂ × ℂ).1.re - n) - 2 : ℝ) : ℂ) +
            (((((x : ℂ), (0 : ℂ)) : ℂ × ℂ).1.im : ℝ) : ℂ) * I,
            (starRingEnd ℂ) cornerPhase * (((x : ℂ), (0 : ℂ)) : ℂ × ℂ).2) := by simp
      have hd : HasFDerivAt (cornerModel (C.sign pq) P.scale) _
          (((4 * (x - n) - 2 : ℝ) : ℂ), (0 : ℂ)) :=
        ((contDiff_cornerModel _ _).differentiable (by simp) _).hasFDerivAt
      rw [hP] at hd
      have hF := (hd.comp (((x : ℂ), 0) : ℂ × ℂ) hlin).congr_of_eventuallyEq
        (f₁ := P.boxParam pq n) (.of_forall fun q => by simp [boxParam])
      rw [hF.fderiv]
      refine key _ ?_
      rw [ContinuousLinearMap.coe_comp]
      refine Injective.comp ?_ ?_
      · rw [← hP]
        exact (bijective_fderiv_cornerModel _ ht _).1
      · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
        rw [Prod.ext_iff] at hv
        obtain ⟨h1, h2⟩ := hv
        simp [Complex.ext_iff] at h1
        exact Prod.ext (Complex.ext h1.1 h1.2) (hk v (by simpa using h2))
    · filter_upwards [hsmall, (hre.sub_const (n : ℝ)).eventually
        (Ioo_mem_nhds hx.1 (show x - n < 17 / 16 by linarith [hx.2]))] with q hq hq'
      exact P.loop_eq_box h hq' hq.1 hq.2

end CornerPlan

end PlumbedDiscs

end DiscEmbedding
