/-
Pushing the ceiling of the cube around the square top hooks down onto the floor.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Block
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Collar

/-!
# Pushing down

The block of each slab, after levelling its graph to the height `3/10`, gives a homeomorphism of
space which moves nothing on the square top tubes or near the ceiling, keeps the cube, and carries
the part of the cube below the height `3/10` off the fattened top hooks onto the floor with the
fattened bottom hooks.

## Main results

* `FiniteTypeFoundations.Clasp.exists_pushDown`.
-/

open Set Topology

noncomputable section

namespace FiniteTypeFoundations

namespace Clasp

theorem inIv_odd {i : ℤ × ℤ} {a b : ℤ} {x : ℝ} (ha : i.1 = 2 * a + 1) :
    (i.2 = 2 * b - 1 → (InIv i x ↔ (a : ℝ) < x ∧ x < b)) ∧
      (i.2 = 2 * b → (InIv i x ↔ (a : ℝ) < x ∧ x ≤ b)) := by
  constructor <;> intro hb <;> rw [InIv, ha, hb, Int.add_one_le_iff, two_mul_lt_cls]
  · rw [Int.le_sub_one_iff, cls_lt_two_mul]
  · rw [cls_le_two_mul]

theorem mem_boxes_fatBottom {p : ℝ × ℝ × ℝ} (hX : |p.1| ≤ 120) (hy : |p.2.1| ≤ 240)
    (hz : |p.2.2| ≤ 240) :
    p ∈ boxes (fatBottom.map double) ↔ p.2.2 ≤ -72 ∨ hookDist (turnHalf p) ≤ 10 := by
  rw [abs_le] at hX hy hz
  simp only [fatBottom, boxes_double_cons, boxSet_double, List.map_nil, mem_union, mem_prod,
    mem_Icc, hookDist, turnHalf_apply, max_le_iff, Int.cast_neg, Int.cast_ofNat]
  rw [abs_le, abs_le, squareGauge,
    show -(5 / 3 : ℝ) * -p.2.2 = 5 / 3 * p.2.2 by ring]
  constructor
  · rintro (⟨-, -, -, h⟩ | h | h | h | ⟨b, hb, -⟩)
    · exact Or.inl h
    rotate_right
    · simp at hb
    all_goals
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := h
      refine Or.inr ⟨⟨?_, ?_⟩, h3, h4⟩
      · rcases max_cases |p.1| (5 / 3 * p.2.2) with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
          rcases abs_cases p.1 with ⟨e₂, se⟩ | ⟨e₂, se⟩ <;> linarith
      · rcases max_cases |p.1| (5 / 3 * p.2.2) with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
          rcases abs_cases p.1 with ⟨e₂, se⟩ | ⟨e₂, se⟩ <;> linarith
  · rintro (h | ⟨⟨h1, h2⟩, h3, h4⟩)
    · exact Or.inl ⟨hX, hy, hz.1, h⟩
    by_cases hlow : p.2.2 ≤ -72
    · exact Or.inl ⟨hX, hy, hz.1, hlow⟩
    rw [not_le] at hlow
    refine Or.inr ?_
    rcases max_cases |p.1| (5 / 3 * p.2.2) with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e] at h1 h2 <;>
      rcases abs_cases p.1 with ⟨e₂, se⟩ | ⟨e₂, se⟩
    · exact Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, ⟨h3, h4⟩, by linarith, by linarith⟩)
    · exact Or.inl ⟨⟨by linarith, by linarith⟩, ⟨h3, h4⟩, by linarith, by linarith⟩
    all_goals
      exact Or.inr (Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, ⟨h3, h4⟩, by linarith,
        by linarith⟩))

theorem mem_boxes_fatTop {p : ℝ × ℝ × ℝ} :
    p ∈ boxes fatTop ↔ hookDist p < 10 ∧ p.2.2 ≤ 73 := by
  simp only [fatTop, boxes, boxSet, mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    or_and_right, exists_or, exists_eq_left, hookDist, max_lt_iff, squareGauge,
    (inIv_odd (i := (-19, 19)) (a := -10) (b := 10) rfl).1 rfl,
    (inIv_odd (i := (-139, 139)) (a := -70) (b := 70) rfl).1 rfl,
    (inIv_odd (i := (101, 139)) (a := 50) (b := 70) rfl).1 rfl,
    (inIv_odd (i := (-139, -101)) (a := -70) (b := -50) rfl).1 rfl,
    (inIv_odd (i := (-83, -61)) (a := -42) (b := -30) rfl).1 rfl,
    (inIv_odd (i := (-83, 146)) (a := -42) (b := 73) rfl).2 rfl]
  rw [abs_lt, abs_lt]
  push_cast
  constructor
  · rintro (h | h | h) <;> obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := h <;>
      refine ⟨⟨⟨?_, ?_⟩, h1, h2⟩, by linarith⟩ <;>
      rcases max_cases |p.2.1| (-(5 / 3) * p.2.2) with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
      rcases abs_cases p.2.1 with ⟨e₂, se⟩ | ⟨e₂, se⟩ <;> linarith
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h73⟩
    rcases max_cases |p.2.1| (-(5 / 3) * p.2.2) with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e] at h1 h2 <;>
      rcases abs_cases p.2.1 with ⟨e₂, se⟩ | ⟨e₂, se⟩
    · exact Or.inr (Or.inl ⟨⟨h3, h4⟩, ⟨by linarith, by linarith⟩, by linarith, h73⟩)
    · exact Or.inr (Or.inr ⟨⟨h3, h4⟩, ⟨by linarith, by linarith⟩, by linarith, h73⟩)
    all_goals
      exact Or.inl ⟨⟨h3, h4⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem mem_boxes_topObstacle {p : ℝ × ℝ × ℝ} (hz : p.2.2 ≤ 240)
    (h : hookDist p ≤ 5 ∨ |p.1| ≤ 120 ∧ |p.2.1| ≤ 240 ∧ 76 ≤ p.2.2) :
    p ∈ boxes (topObstacle.map double) := by
  simp only [topObstacle, boxes_double_cons, boxSet_double, List.map_nil, mem_union, mem_prod,
    mem_Icc, Int.cast_neg, Int.cast_ofNat]
  rcases h with h | ⟨hX, hy, h76⟩
  swap
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨abs_le.1 hX, abs_le.1 hy, h76, hz⟩)))
  simp only [hookDist, max_le_iff, squareGauge, abs_le] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  rcases max_cases |p.2.1| (-(5 / 3) * p.2.2) with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e] at h1 h2 <;>
    rcases abs_cases p.2.1 with ⟨e₂, se⟩ | ⟨e₂, se⟩
  · exact Or.inr (Or.inl ⟨⟨h3, h4⟩, ⟨by linarith, by linarith⟩, by linarith, hz⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨⟨h3, h4⟩, ⟨by linarith, by linarith⟩, by linarith, hz⟩))
  all_goals
    exact Or.inl ⟨⟨h3, h4⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem blockTop_mem (P : ℝ) : blockTop P ∈ Icc (-72 : ℝ) 72 := by
  have h0 : (0 : ℝ) ≤ max 0 (min 1 (3 - 2 * P)) := le_max_left _ _
  have h1 : max (0 : ℝ) (min 1 (3 - 2 * P)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  simp only [blockTop, mem_Icc]
  constructor <;> linarith

theorem blockTop_of_le {P : ℝ} (h : P ≤ 1) : blockTop P = 72 := by
  rw [blockTop, min_eq_left (by linarith), max_eq_right zero_le_one]; norm_num

theorem blockTop_of_ge {P : ℝ} (h : 3 / 2 ≤ P) : blockTop P = -72 := by
  rw [blockTop, max_eq_left ((min_le_right _ _).trans (by linarith))]; norm_num

theorem rectGauge_of_far {v : ℝ × ℝ} (h : 120 ≤ |v.1| ∨ 150 ≤ |v.2|) : 3 / 2 ≤ rectGauge v := by
  rcases h with h | h
  exacts [le_max_of_le_left (by linarith), le_max_of_le_right (by linarith)]

variable {g : ℕ}

/-- The height of the blocks over the square. -/
def blockGraph (g : ℕ) (q : Space) : ℝ :=
  -(3 / 10) + ∑ i : Fin g, (blockTop (rectGauge ((chart i q).1, (chart i q).2.1)) / 240 + 3 / 10)

theorem blockGraph_eq {i : Fin g} {q : Space} (h : |(chart i q).1| ≤ 120) :
    blockGraph g q = blockTop (rectGauge ((chart i q).1, (chart i q).2.1)) / 240 := by
  rw [blockGraph, Finset.sum_eq_single i (fun j _ hj => ?_)
    fun hi => absurd (Finset.mem_univ i) hi]
  · ring
  · rw [blockTop_of_ge (rectGauge_of_far (Or.inl (le_abs_chart_of_ne hj.symm h)))]; norm_num

theorem blockGraph_of_far {q : Space}
    (h : ∀ i : Fin g, 120 ≤ |(chart i q).1| ∨ 150 ≤ |(chart i q).2.1|) :
    blockGraph g q = -(3 / 10) := by
  rw [blockGraph, Finset.sum_eq_zero fun i _ => ?_, add_zero]
  rw [blockTop_of_ge (rectGauge_of_far (h i))]; norm_num

theorem blockGraph_mem (g : ℕ) (q : Space) :
    blockGraph g q ∈ Icc (-(3 / 10) : ℝ) (3 / 10) := by
  by_cases h : ∃ i : Fin g, |(chart i q).1| ≤ 120
  · obtain ⟨i, hi⟩ := h
    obtain ⟨h1, h2⟩ := blockTop_mem (rectGauge ((chart i q).1, (chart i q).2.1))
    rw [blockGraph_eq hi, mem_Icc]
    constructor <;> linarith
  · rw [not_exists] at h
    rw [blockGraph_of_far fun i => Or.inl (not_le.1 (h i)).le]
    norm_num

theorem blockGraph_of_near {i : Fin g} {q : Space}
    (h : hookDist (chart i q) ≤ 14) : blockGraph g q = 3 / 10 := by
  have hy : |(chart i q).2.1| ≤ 74 :=
    (abs_le_of_hookDist (top := true) (p := chart i q) h).2
  have hX' : |(chart i q).1| ≤ 14 := (max_le_iff.1 h).2
  have hP : rectGauge ((chart i q).1, (chart i q).2.1) ≤ 1 :=
    max_le (show |(chart i q).1| / 70 ≤ 1 by linarith)
      (show |(chart i q).2.1| / 100 ≤ 1 by linarith)
  rw [blockGraph_eq (show |(chart i q).1| ≤ 120 by linarith), blockTop_of_le hP]
  norm_num

theorem blockGraph_setHeight (q : Space) (z : ℝ) :
    blockGraph g (setHeight q z) = blockGraph g q := by
  simp only [blockGraph, chart_apply, handleCoord, (setHeight_apply q z).1,
    (setHeight_apply q z).2.1]

theorem continuous_blockGraph : Continuous (blockGraph g) := by
  refine continuous_const.add (continuous_finsetSum _ fun i _ => ?_)
  have hg : Continuous rectGauge := by unfold rectGauge; fun_prop
  have ht : Continuous blockTop := by unfold blockTop; fun_prop
  exact ((ht.comp (hg.comp ((continuous_fst.comp (chart i).continuous).prodMk
    (continuous_fst.comp (continuous_snd.comp (chart i).continuous))))).div_const _).add
      continuous_const

/-- The floor of the cube with the fattened bottom hooks. -/
def floorSide (g : ℕ) : Set Space :=
  {q | q ∈ standardCube ∧ (q 2 ≤ -(3 / 10) ∨ q ∈ closedSquares g false 10)}

/-- **The ceiling is pushed down.** -/
theorem exists_pushDown (g : ℕ) :
    ∃ Φ : Space ≃ₜ Space,
      (∀ q ∈ standardCube, q ∈ closedSquares g true 5 ∨ 1 / 3 ≤ q 2 → Φ q = q) ∧
      (∀ q, Φ q ∈ standardCube ↔ q ∈ standardCube) ∧
      (∀ q ∈ standardCube, Φ q ∈ floorSide g ↔ q 2 ≤ 3 / 10 ∧ q ∉ openSquares g true 10) ∧
      ∀ q, max |q 0| |q 1| = 1 →
        Φ q = setHeight q (pinch (-(73 / 240)) (3 / 10) (-(3 / 10)) (73 / 240) (q 2)) := by
  obtain ⟨φ, hout, hobs, hrange, hiff⟩ := exists_homeomorph_block
  have hφ : ∀ p : ℝ × ℝ × ℝ, 120 ≤ |p.1| → φ p = p := fun p hp =>
    hout p fun h => absurd h.1 (not_lt.2 hp)
  obtain ⟨L, hL, hLfix⟩ := exists_slabLift g φ hφ
  have hb : ∀ q, -(73 / 240 : ℝ) < blockGraph g q ∧ blockGraph g q < 73 / 240 := fun q =>
    ⟨by linarith [(blockGraph_mem g q).1], by linarith [(blockGraph_mem g q).2]⟩
  have hmid : -(73 / 240 : ℝ) < 3 / 10 ∧ (3 / 10 : ℝ) < 73 / 240 := by norm_num
  let R : Space ≃ₜ Space :=
    { toFun := fun q => setHeight q
        (pinch (-(73 / 240)) (3 / 10) (blockGraph g q) (73 / 240) (q 2))
      invFun := fun q => setHeight q
        (pinch (-(73 / 240)) (blockGraph g q) (3 / 10) (73 / 240) (q 2))
      left_inv := fun q => by
        beta_reduce
        rw [blockGraph_setHeight, (setHeight_apply _ _).2.2,
          pinch_pinch hmid.1 hmid.2 (hb q).1 (hb q).2, setHeight_setHeight, setHeight_self]
      right_inv := fun q => by
        beta_reduce
        rw [blockGraph_setHeight, (setHeight_apply _ _).2.2,
          pinch_pinch (hb q).1 (hb q).2 hmid.1 hmid.2, setHeight_setHeight, setHeight_self]
      continuous_toFun := continuous_setHeight continuous_id (continuous_pinch continuous_const
        continuous_const continuous_blockGraph continuous_const (PiLp.continuous_apply 2 _ 2)
        (fun _ => hmid.1) fun _ => hmid.2)
      continuous_invFun := continuous_setHeight continuous_id (continuous_pinch continuous_const
        continuous_blockGraph continuous_const continuous_const (PiLp.continuous_apply 2 _ 2)
        (fun q => (hb q).1) fun q => (hb q).2) }
  have hR : ∀ q, R q = setHeight q
      (pinch (-(73 / 240)) (3 / 10) (blockGraph g q) (73 / 240) (q 2)) := fun _ => rfl
  have hR' : ∀ q (i : Fin g), (chart i (R q)).1 = (chart i q).1 ∧
      (chart i (R q)).2.1 = (chart i q).2.1 := fun q i => by
    simp only [hR, chart_apply, handleCoord, (setHeight_apply _ _).1, (setHeight_apply _ _).2.1,
      and_self]
  have hRnear : ∀ q (i : Fin g), hookDist (chart i q) ≤ 14 → R q = q := fun q i h => by
    rw [hR, blockGraph_of_near h, pinch_self, setHeight_self]
  have hRcube : ∀ q, R q ∈ standardCube ↔ q ∈ standardCube := fun q => by
    have hiff : |pinch (-(73 / 240)) (3 / 10) (blockGraph g q) (73 / 240) (q 2)| ≤ 1 ↔
        |q 2| ≤ 1 := by
      have hm := strictMono_pinch hmid.1 hmid.2 (hb q).1 (hb q).2
      have h1 : ∀ t : ℝ, t = -1 ∨ t = 1 →
          pinch (-(73 / 240)) (3 / 10) (blockGraph g q) (73 / 240) t = t := fun t ht => by
        rcases ht with rfl | rfl
        exacts [pinch_of_le (by norm_num) hmid.1, pinch_of_ge (by norm_num) hmid.2]
      have a := hm.le_iff_le (a := -1) (b := q 2)
      have b := hm.le_iff_le (a := q 2) (b := 1)
      rw [h1 _ (Or.inl rfl)] at a
      rw [h1 _ (Or.inr rfl)] at b
      rw [abs_le, abs_le, a, b]
    obtain ⟨e0, e1, e2⟩ :=
      setHeight_apply q (pinch (-(73 / 240)) (3 / 10) (blockGraph g q) (73 / 240) (q 2))
    show |_| ≤ 1 ∧ |_| ≤ 1 ∧ |_| ≤ 1 ↔ |_| ≤ 1 ∧ |_| ≤ 1 ∧ |_| ≤ 1
    rw [hR, e0, e1, e2, hiff]
  refine ⟨R.trans L, fun q hq h => ?_, fun q => ?_, fun q hq => ?_, fun q hw => ?_⟩
  · have e : R q = q := by
      rcases h with ⟨i, hi⟩ | h
      · exact hRnear q i (le_trans hi (by norm_num))
      · rw [hR, pinch_of_ge (by linarith) hmid.2, setHeight_self]
    show L (R q) = q
    rw [e]
    refine hLfix q fun i => ?_
    rcases le_or_gt 120 |(chart i q).1| with hX | hX
    · exact hφ _ hX
    have hz : (chart i q).2.2 ≤ 240 := by
      simp only [chart_apply]; linarith [(abs_le.1 hq.2.2).2]
    refine hobs _ (mem_boxes_topObstacle hz ?_)
    rcases h with ⟨j, hj⟩ | h
    · by_cases hij : j = i
      · subst hij; exact Or.inl hj
      · linarith [le_abs_chart_of_ne hij ((abs_chart_le_of_hookDist (top := true)
          (hj.trans (by norm_num))).1.trans (by norm_num))]
    · refine Or.inr ⟨hX.le, ?_, ?_⟩ <;>
        simp only [chart_apply, abs_mul, abs_of_pos (show (0 : ℝ) < 240 by norm_num)] <;>
        linarith [hq.2.1]
  · show L (R q) ∈ _ ↔ _
    rw [← hRcube q]
    by_cases h : ∀ i : Fin g, chart i (R q) ∉ slabRoom
    · rw [hLfix _ fun i => hout _ (h i)]
    rw [not_forall] at h
    obtain ⟨i, hi⟩ := h
    rw [not_not] at hi
    obtain ⟨-, e⟩ := hL i (R q) hi.1.le
    have hi' : φ (chart i (R q)) ∈ slabRoom := by
      by_contra hc
      rw [φ.injective (hout _ hc)] at hc
      exact hc hi
    have hz := hrange (chart i (R q))
    rw [← e] at hi' hz
    simp only [chart_apply, slabRoom, mem_ofPred_eq, abs_mul,
      abs_of_pos (show (0 : ℝ) < 240 by norm_num)] at hi hi' hz
    have h0 : ∀ x : Space, 240 * |handleCoord g i x| < 120 → |x 0| ≤ 1 := fun x hx =>
      (abs_zero_lt_one (i := i) (by linarith)).le
    exact ⟨fun h => ⟨h0 _ hi.1, by linarith [hi.2], by linarith [hz.1 (by linarith [h.2.2])]⟩,
      fun h => ⟨h0 _ hi'.1, by linarith [hi'.2], by linarith [hz.2 (by linarith [h.2.2])]⟩⟩
  · show L (R q) ∈ _ ↔ _
    have hp := (hRcube q).2 hq
    have hgraph : (R q) 2 ≤ blockGraph g q ↔ q 2 ≤ 3 / 10 := by
      have := (strictMono_pinch hmid.1 hmid.2 (hb q).1 (hb q).2).le_iff_le
        (a := q 2) (b := (3 / 10 : ℝ))
      rw [pinch_apply_knot hmid.1 hmid.2] at this
      rw [hR, (setHeight_apply _ _).2.2, this]
    by_cases h : ∀ i : Fin g, 120 < |(chart i q).1|
    · rw [hLfix _ fun i => hφ _ (by rw [(hR' q i).1]; exact (h i).le)]
      rw [blockGraph_of_far fun i => Or.inl (h i).le] at hgraph
      simp only [floorSide, mem_ofPred_eq, hp, true_and]
      rw [← hgraph, or_iff_left, iff_self_and]
      · rintro - ⟨i, hi⟩
        linarith [(abs_chart_le_of_hookDist (top := true) (hi.le.trans (by norm_num))).1, h i]
      · rintro ⟨i, hi⟩
        linarith [(abs_chart_le_of_hookDist (top := false) (hi.trans (by norm_num))).1, h i,
          congrArg abs (hR' q i).1]
    rw [not_forall] at h
    obtain ⟨i, hi⟩ := h
    rw [not_lt] at hi
    have hi2 : |(chart i (R q)).1| ≤ 120 := by rwa [(hR' q i).1]
    obtain ⟨hX', e⟩ := hL i (R q) hi2
    have hcoord : |(chart i (R q)).2.1| ≤ 240 ∧ |(chart i (R q)).2.2| ≤ 240 := by
      simp only [chart_apply, abs_mul, abs_of_pos (show (0 : ℝ) < 240 by norm_num)]
      exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    have hy' : |(φ (chart i (R q))).2.1| ≤ 240 := by
      by_cases hr : chart i (R q) ∈ slabRoom
      · by_contra hc
        have : φ (chart i (R q)) ∉ slabRoom := fun h => hc (h.2.trans (by norm_num))
        rw [φ.injective (hout _ this)] at this
        exact this hr
      · rw [hout _ hr]; exact hcoord.1
    have hz' := (hrange (chart i (R q))).2 hcoord.2
    have key := hiff (chart i (R q)) hi2 hcoord.1 hcoord.2
    rw [mem_boxes_fatBottom (e ▸ hX') hy' hz', mem_boxes_fatTop, (hR' q i).1, (hR' q i).2, ← e]
      at key
    have hmem : L (R q) ∈ standardCube := by
      rw [← e] at hy' hz'
      simp only [chart_apply, abs_mul, abs_of_pos (show (0 : ℝ) < 240 by norm_num)] at hX' hy' hz'
      exact ⟨(abs_zero_lt_one (i := i) (by linarith)).le, by linarith, by linarith⟩
    have hfl : L (R q) ∈ floorSide g ↔
        ((chart i (L (R q))).2.2 ≤ -72 ∨ hookDist (turnHalf (chart i (L (R q)))) ≤ 10) := by
      simp only [floorSide, mem_ofPred_eq, hmem, true_and]
      refine or_congr ?_ ⟨?_, fun h => ⟨i, h⟩⟩
      · simp only [chart_apply]; constructor <;> intro h <;> linarith
      · rintro ⟨j, hj⟩
        by_cases hij : j = i
        · subst hij; exact hj
        · linarith [le_abs_chart_of_ne (Ne.symm hij) hX',
            (abs_chart_le_of_hookDist (top := false) (hj.trans (by norm_num))).1]
    rw [blockGraph_eq hi] at hgraph
    rw [hfl, key]
    have hz2 : (chart i (R q)).2.2 = 240 * R q 2 := rfl
    rw [hz2]
    refine ⟨fun ⟨hle, hn⟩ => ⟨hgraph.1 (by linarith), ?_⟩,
      fun ⟨hle, hn⟩ => ⟨by linarith [hgraph.2 hle], ?_⟩⟩
    · rintro ⟨j, hj⟩
      obtain rfl : j = i := by
        by_contra hij
        linarith [le_abs_chart_of_ne (Ne.symm hij) hi,
          (abs_chart_le_of_hookDist (top := true) (hj.le.trans (by norm_num))).1]
      have e' : R q = q := hRnear q j (le_trans hj.le (by norm_num))
      rw [e'] at hle hn
      exact hn ⟨hj, by linarith [(blockTop_mem
        (rectGauge ((chart j q).1, (chart j q).2.1))).2]⟩
    · rintro ⟨hd, -⟩
      have e' : R q = q := R.injective (hRnear (R q) i (hd.le.trans (by norm_num)))
      rw [e'] at hd
      exact hn ⟨i, hd⟩
  · have hfar : ∀ i : Fin g, 120 ≤ |(chart i q).1| ∨ 240 ≤ |(chart i q).2.1| := fun i => by
      simp only [chart_apply, abs_mul, abs_of_pos (show (0 : ℝ) < 240 by norm_num)]
      rcases max_cases |q 0| |q 1| with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [hw] at e
      · left
        by_contra hc
        linarith [abs_zero_lt_one (i := i) (q := q) (by linarith)]
      · right; linarith
    have hg : blockGraph g q = -(3 / 10) :=
      blockGraph_of_far fun i => (hfar i).imp id fun h => le_trans (by norm_num) h
    show L (R q) = _
    rw [hLfix (R q) fun i => hout _ fun h => ?_, hR, hg]
    obtain ⟨h1, h2⟩ := h
    rw [(hR' q i).1] at h1
    rw [(hR' q i).2] at h2
    rcases hfar i with h' | h' <;> linarith

end Clasp

end FiniteTypeFoundations

end
