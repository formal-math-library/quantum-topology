/-
The circle of a corner and the loop of its double point.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Fins
import Canon.Lemmas.FundamentalGroup.FreeLoopBased

/-!
# The circle of a corner is the loop of its double point

Shrinking the corner to the double point and the row to the straight segment moves the circle of a
corner, inside the disc and the filled corner, to the loop through the double point along the
segment between its two preimages.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_homotopic_doubleLoop`: the free homotopy.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace DiscEmbedding.PlumbedDiscs.CornerPlan

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq : (ι × ℂ) × (ι × ℂ)}

/-- The place along the row while the corner shrinks. -/
def rowPlace (u s : ℝ) : ℝ := (1 - u) * stripPos P.scale P.len s + u * (4 * s * P.len)

/-- The place in the box while the corner shrinks. -/
def boxPlace (u s : ℝ) : ℂ × ℂ :=
  ((((1 - u) * (P.scale * cornerFoot (4 * s - 2)) : ℝ) : ℂ),
    (((1 - u) * (-(P.scale * cornerFoot (1 - (4 * s - 2)))) : ℝ) : ℂ))

/-- The place in the disc while the row straightens. -/
def straightPlace (pq : (ι × ℂ) × (ι × ℂ)) (v s : ℝ) : ℂ :=
  (1 - v) • P.move pq.1.1 (P.start pq + (min (4 * s) 1 * P.len : ℝ)) +
    v • ((1 - s) • pq.1.2 + s • pq.2.2)

theorem norm_straightPlace_lt (h : pq ∈ C.pairs) {v s : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) : ‖P.straightPlace pq v s‖ < 1 := by
  obtain ⟨h1, h2⟩ := C.norm_pairs pq h
  have hr := C.radius_pos
  have hm : P.move pq.1.1 (P.start pq + (min (4 * s) 1 * P.len : ℝ)) ∈ ball (0 : ℂ) 1 := by
    have hl : 0 ≤ P.len := by linarith [P.scale_pos.1, P.scale_pos.2.2]
    exact mem_ball_zero_iff.2 (P.norm_lt pq h _
      ⟨mul_nonneg (le_min (by linarith [hs.1]) zero_le_one)
      hl, mul_le_of_le_one_left hl (min_le_right _ _)⟩)
  have hseg : (1 - s) • pq.1.2 + s • pq.2.2 ∈ ball (0 : ℂ) 1 :=
    convex_ball 0 1 (mem_ball_zero_iff.2 (by linarith)) (mem_ball_zero_iff.2 (by linarith))
      (by linarith [hs.2]) hs.1 (by ring)
  exact mem_ball_zero_iff.1 (convex_ball 0 1 hm hseg (by linarith [hv.2]) hv.1 (by ring))

theorem norm_boxPlace_lt {u s : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (1 / 4 : ℝ) 1) :
    ‖(P.boxPlace u s).1‖ < 8 * P.scale ∧ ‖(P.boxPlace u s).2‖ < 8 * P.scale := by
  obtain ⟨ht, -, -⟩ := P.scale_pos
  have hf : ∀ τ : ℝ, τ ≤ 2 → cornerFoot τ ≤ 2 := fun τ hτ => by
    rcases le_or_gt τ 0 with h | h
    · rw [cornerFoot_of_nonpos h]; norm_num
    · exact (mul_le_of_le_one_right h.le (Real.smoothTransition.le_one _)).trans hτ
  have hb : ∀ τ : ℝ, τ ≤ 2 → |(1 - u) * (P.scale * cornerFoot τ)| < 8 * P.scale := fun τ hτ => by
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.2 hu.2) (mul_nonneg ht.le (cornerFoot_nonneg τ)))]
    calc (1 - u) * (P.scale * cornerFoot τ) ≤ 1 * (P.scale * cornerFoot τ) :=
          mul_le_mul_of_nonneg_right (by linarith [hu.1])
            (mul_nonneg ht.le (cornerFoot_nonneg τ))
      _ < 8 * P.scale := by nlinarith [hf τ hτ]
  constructor
  · simp only [boxPlace, norm_real, Real.norm_eq_abs]
    exact hb _ (by linarith [hs.2])
  · simp only [boxPlace, norm_real, Real.norm_eq_abs, mul_neg, abs_neg]
    exact hb _ (by linarith [hs.1])

/-- **The circle of a corner is freely homotopic to the loop of its double point** in every set
holding the open disc and the filled corner. -/
theorem exists_homotopic_doubleLoop (h : pq ∈ C.pairs) {S : Set M}
    (hdisc : ∀ x : ℂ, ‖x‖ < 1 → C.toFun pq.1.1 (x, 0) ∈ S) (hfin : P.fin pq ⊆ S) :
    ∃ α β : C(Circle, ↥S),
      (∀ s : ℝ, (α (Circle.exp (2 * Real.pi * s)) : M) = P.loop pq ((s : ℂ), 0)) ∧
      (∀ t : I, (β (Circle.exp (2 * Real.pi * t)) : M) =
        C.toFun pq.1.1 ((1 - (t : ℝ)) • pq.1.2 + (t : ℝ) • pq.2.2, 0)) ∧
      α.Homotopic β := by
  obtain ⟨ht, htr, htl⟩ := P.scale_pos
  have h0 : ‖(0 : ℂ)‖ < C.radius := by simpa using C.radius_pos
  have hsheet : ∀ z : ℂ, ‖z‖ < C.radius → ‖pq.1.2 + z‖ < 1 ∧ ‖pq.2.2 + z‖ < 1 := fun z hz =>
    ⟨(norm_add_le _ _).trans_lt (by linarith [(C.norm_pairs pq h).1]),
      (norm_add_le _ _).trans_lt (by linarith [(C.norm_pairs pq h).2])⟩
  have hcorner : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (1 / 4 : ℝ) 1,
      C.toFun pq.1.1 ((pq.1.2, 0) + P.boxPlace u s) ∈ S := fun u hu s hs => by
    obtain ⟨ha, hb⟩ := P.norm_boxPlace_lt hu hs
    rw [show P.boxPlace u s = (((P.boxPlace u s).1, (P.boxPlace u s).2) : ℂ × ℂ) from rfl]
    rcases le_or_gt (4 * s - 2) 0 with h1 | h1
    · rw [show (P.boxPlace u s).1 = 0 by simp [boxPlace, cornerFoot_of_nonpos h1],
        toFun_box_eq_snd h h0 (hb.trans_le htr), sheetFlip_zero, ← P.self pq h]
      exact hdisc _ (hsheet _ (by rw [norm_sheetFlip]; exact hb.trans_le htr)).2
    rcases le_or_gt 1 (4 * s - 2) with h2 | h2
    · rw [show (P.boxPlace u s).2 = 0 by
        simp [boxPlace, cornerFoot_of_nonpos (show 1 - (4 * s - 2) ≤ 0 by linarith)],
        Prod.mk_add_mk, add_zero]
      exact hdisc _ (hsheet _ (ha.trans_le htr)).1
    refine hfin ⟨(1 - u, 4 * s - 2), ⟨⟨sub_nonneg.2 hu.2, by linarith [hu.1]⟩, h1.le, h2.le⟩, ?_⟩
    simp [boxPlace, cornerPlace]
  have hcdisc : ContinuousOn (fun x : ℂ => C.toFun pq.1.1 (x, 0)) (ball 0 1) :=
    (C.contMDiffOn pq.1.1).continuousOn.comp (by fun_prop) fun x hx =>
      ⟨ball_subset_ball one_le_two hx, mem_ball_self C.radius_pos⟩
  have hcbox : ContinuousOn (fun q : ℂ × ℂ => C.toFun pq.1.1 ((pq.1.2, 0) + q))
      (ball 0 (8 * P.scale) ×ˢ ball 0 (8 * P.scale)) := by
    refine (C.contMDiffOn pq.1.1).continuousOn.comp (by fun_prop) fun q hq => ?_
    obtain ⟨h1, h2⟩ := hq
    rw [mem_ball_zero_iff] at h1 h2
    refine ⟨mem_ball_zero_iff.2 ?_, mem_ball_zero_iff.2 ?_⟩
    · simpa using (mem_closedBall_zero_iff.1 (add_mem_closedBall_fst h (a := q.1)
        (by linarith))).trans_lt one_lt_two
    · simpa using h2.trans_le htr
  -- the corner shrinks
  set f₁ : I × I → M := fun q => C.toFun pq.1.1
    (P.move pq.1.1 (P.start pq + (P.rowPlace q.1 q.2 : ℝ)), 0)
  set g₁ : I × I → M := fun q => C.toFun pq.1.1 ((pq.1.2, 0) + P.boxPlace q.1 q.2)
  have hsigma : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) (1 / 4),
      P.rowPlace u s ∈ Icc (0 : ℝ) P.len := fun u hu s hs => by
    obtain ⟨h1, h2⟩ := P.stripPos_mem hs
    refine (convex_Icc (0 : ℝ) P.len) ⟨by linarith, by linarith⟩ ⟨?_, ?_⟩ (sub_nonneg.2 hu.2) hu.1
      (by ring)
    · exact mul_nonneg (by linarith [hs.1]) (by linarith)
    · exact mul_le_of_le_one_left (by linarith) (by linarith [hs.2])
  have hrowc : Continuous fun q : I × I => P.rowPlace q.1 q.2 := by
    unfold rowPlace
    exact ((continuous_const.sub (by fun_prop)).mul ((contDiff_stripPos _ _).continuous.comp
      (by fun_prop))).add (by fun_prop)
  have hboxc : Continuous fun q : I × I => P.boxPlace q.1 q.2 := by
    unfold boxPlace
    have := contDiff_cornerFoot.continuous
    fun_prop
  have hjoin : ∀ q : I × I, (q.2 : ℝ) = 1 / 4 → f₁ q = g₁ q := fun q hq => by
    have hstrip : stripPos P.scale P.len (1 / 4) = P.len - 2 * P.scale := by
      rw [stripPos_of_ge _ _ (by norm_num)]; ring
    have hw : ‖((-((1 - (q.1 : ℝ)) * (2 * P.scale)) : ℝ) : ℂ)‖ < 8 * P.scale := by
      rw [norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg
        (mul_nonneg (sub_nonneg.2 q.1.2.2) (by linarith))]
      nlinarith [q.1.2.1]
    simp only [f₁, g₁, hq, boxPlace, rowPlace, hstrip]
    norm_num [cornerFoot_of_nonpos, cornerFoot_of_le]
    rw [show P.start pq +
        ((1 - (q.1 : ℂ)) * ((P.len : ℂ) - 2 * (P.scale : ℂ)) + (q.1 : ℂ) * P.len) =
      P.start pq + P.len + ((-((1 - (q.1 : ℝ)) * (2 * P.scale)) : ℝ) : ℂ) by push_cast; ring,
      P.move_snd pq h _ hw]
    have e := toFun_box_eq_snd h (a := 0) (b := ((-((1 - (q.1 : ℝ)) * (2 * P.scale)) : ℝ) : ℂ)) h0
      (hw.trans_le htr)
    rw [sheetFlip_zero, ← P.self pq h] at e
    have hfl : ∀ r : ℝ, sheetFlip (C.sign pq) (r : ℂ) = (r : ℂ) := fun r => by
      cases C.sign pq <;> simp [sheetFlip]
    rw [hfl] at e
    convert e.symm using 2
    push_cast
    ring_nf
    rw [Prod.mk_add_mk, add_zero, zero_add]
  set G₁ : I × I → M := fun q => if (q.2 : ℝ) ≤ 1 / 4 then f₁ q else g₁ q
  have hmem₁ : ∀ q, G₁ q ∈ S := fun q => by
    simp only [G₁]
    split_ifs with hq
    · exact hdisc _ (P.norm_lt pq h _ (hsigma _ q.1.2 _ ⟨q.2.2.1, hq⟩))
    · exact hcorner _ q.1.2 _ ⟨(not_le.1 hq).le, q.2.2.2⟩
  have hs2 : Continuous fun q : I × I => (q.2 : ℝ) := by fun_prop
  have hc₁ : Continuous G₁ := by
    refine continuous_if_le hs2 continuous_const ?_ ?_ hjoin
    · refine hcdisc.comp ((P.contDiff _).continuous.comp
        (continuous_const.add (continuous_ofReal.comp hrowc))).continuousOn fun q hq => ?_
      exact mem_ball_zero_iff.2 (P.norm_lt pq h _ (hsigma _ q.1.2 _ ⟨q.2.2.1, hq⟩))
    · refine hcbox.comp hboxc.continuousOn fun q hq => ?_
      obtain ⟨h1, h2⟩ := P.norm_boxPlace_lt q.1.2 ⟨hq, q.2.2.2⟩
      exact ⟨mem_ball_zero_iff.2 h1, mem_ball_zero_iff.2 h2⟩
  let F₁ : C(I × I, ↥S) := ⟨fun q => ⟨G₁ q, hmem₁ q⟩, hc₁.subtype_mk _⟩
  have hper₁ : ∀ u, F₁ (u, 0) = F₁ (u, 1) := fun u => Subtype.ext (by
    have hw : ‖(((1 - (u : ℝ)) * (2 * P.scale) : ℝ) : ℂ)‖ < 8 * P.scale := by
      rw [norm_real, Real.norm_of_nonneg (mul_nonneg (sub_nonneg.2 u.2.2) (by linarith))]
      nlinarith [u.2.1]
    show G₁ (u, 0) = G₁ (u, 1)
    simp only [G₁, f₁, g₁, Set.Icc.coe_zero, Set.Icc.coe_one]
    rw [if_pos (by norm_num), if_neg (by norm_num), rowPlace, boxPlace,
      stripPos_of_le _ _ (by norm_num)]
    norm_num [cornerFoot_of_nonpos, cornerFoot_of_le]
    rw [show P.start pq + (1 - (u : ℂ)) * ((P.scale : ℂ) * 2) =
      P.start pq + (((1 - (u : ℝ)) * (2 * P.scale) : ℝ) : ℂ) by push_cast; ring,
      P.move_fst pq h _ hw]
    push_cast
    ring_nf)
  -- the row straightens
  have hc₂ : Continuous fun q : I × I => C.toFun pq.1.1 (P.straightPlace pq q.1 q.2, 0) := by
    refine hcdisc.comp_continuous ?_ fun q => mem_ball_zero_iff.2
      (P.norm_straightPlace_lt h q.1.2 q.2.2)
    unfold straightPlace
    have := (P.contDiff pq.1.1).continuous
    fun_prop
  let F₂ : C(I × I, ↥S) := ⟨fun q => ⟨C.toFun pq.1.1 (P.straightPlace pq q.1 q.2, 0),
    hdisc _ (P.norm_straightPlace_lt h q.1.2 q.2.2)⟩, hc₂.subtype_mk _⟩
  have he1 : P.move pq.1.1 (P.start pq) = pq.1.2 := by
    simpa using P.move_fst pq h 0 (by simpa using ht)
  have he2 : P.move pq.1.1 (P.start pq + P.len) = pq.2.2 := by
    simpa using P.move_snd pq h 0 (by simpa using ht)
  have hcentre : C.toFun pq.1.1 (pq.1.2, 0) = C.toFun pq.1.1 (pq.2.2, 0) := by
    have e := toFun_box_eq_snd h (a := 0) (b := 0) h0 h0
    simpa [P.self pq h, sheetFlip_zero] using e
  have hper₂ : ∀ v, F₂ (v, 0) = F₂ (v, 1) := fun v => Subtype.ext (by
    show C.toFun pq.1.1 (_, 0) = C.toFun pq.1.1 (_, 0)
    simp [straightPlace, he1, he2, ← add_smul, -Complex.real_smul, hcentre])
  have hmid : ∀ t : I, F₁ (1, t) = F₂ (0, t) := fun t => Subtype.ext (by
    show G₁ (1, t) = C.toFun pq.1.1 (_, 0)
    simp only [G₁, f₁, g₁, straightPlace, rowPlace, boxPlace, Set.Icc.coe_one, Set.Icc.coe_zero]
    split_ifs with hq
    · rw [min_eq_left (by linarith)]
      simp
    · rw [min_eq_right (by linarith [not_le.1 hq])]
      simp [he2, hcentre])
  obtain ⟨K₁, hK₁⟩ := FundamentalGroup.exists_cylinder_of_square F₁ hper₁
  obtain ⟨K₂, hK₂⟩ := FundamentalGroup.exists_cylinder_of_square F₂ hper₂
  let at₁ : I → C(Circle, ↥S) := fun u =>
    K₁.comp ((ContinuousMap.const _ u).prodMk (ContinuousMap.id _))
  let at₂ : I → C(Circle, ↥S) := fun u =>
    K₂.comp ((ContinuousMap.const _ u).prodMk (ContinuousMap.id _))
  refine ⟨at₁ 0, at₂ 1, fun s => ?_, fun t => ?_,
    (FundamentalGroup.homotopic_of_square (γ₁ := at₁ 1) F₁ hper₁ (fun t => hK₁ 0 t)
      fun t => hK₁ 1 t).trans
    (FundamentalGroup.homotopic_of_square (γ₀ := at₁ 1) F₂ hper₂
      (fun t => (hK₁ 1 t).trans (hmid t)) fun t => hK₂ 1 t)⟩
  · have hfr : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * Int.fract s) := by
      rw [Circle.exp_eq_exp]
      exact ⟨⌊s⌋, by rw [Int.fract]; ring⟩
    have hk := congrArg Subtype.val
      (hK₁ 0 ⟨Int.fract s, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩)
    rw [hfr]
    refine hk.trans ?_
    show G₁ (0, _) = _
    have hs : Int.fract s = s - ((⌊s⌋ : ℤ) : ℝ) := rfl
    simp only [G₁, f₁, g₁, rowPlace, boxPlace, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul,
      add_zero]
    split_ifs with hq
    · rw [P.loop_line_row h (n := ⌊s⌋)
        (by rw [← hs]; constructor <;> linarith [Int.fract_nonneg s]),
        hs]
    · rw [P.loop_line_box h (n := ⌊s⌋)
        (by rw [← hs]; constructor <;> linarith [Int.fract_lt_one s]),
        hs]
  · refine (congrArg Subtype.val (hK₂ 1 t)).trans ?_
    show C.toFun pq.1.1 (_, 0) = _
    simp [straightPlace]

end DiscEmbedding.PlumbedDiscs.CornerPlan
