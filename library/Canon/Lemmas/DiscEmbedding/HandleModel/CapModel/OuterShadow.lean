/-
Where the planar part of a cap model meets the chart of a row and the tubes of the corners.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.ChartMeet
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.OuterMeet

/-!
# The planar part and the chart of a row

A thin fibre over a place outside the windows is not at a place of the chart which is thin about
the quadrant, it is in the plumbed disc about a row over the closed fill only over the outline,
and in the tube of a corner circle it is no further across than it is thin.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_place_of_quadrant_eq`: a thin fibre in the chart.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.quadrant_ne_toFun`: none is thin about the quadrant.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_kinkOutline_eq_of_rowPlumbing_eq`: the outline.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.le_of_toFun_eq_loop`: the tube of a corner.
-/

open Set Metric Complex

noncomputable section

namespace DiscEmbedding

namespace StageHandle

/-- **The fill holds a strip about the segment from `-4` to `4`.** -/
theorem strip_mem_kinkFill {x : ℂ} (hre : |x.re| ≤ 4) (him : |x.im| ≤ 1 / 8) :
    x ∈ kinkFill := by
  obtain ⟨hr1, hr2⟩ := abs_le.1 hre
  have hray : ∀ y : ℂ, -4 ≤ y.re → y.re ≤ 0 → |y.im| ≤ 1 / 8 →
      ∀ k : ℝ, 0 < k → k ≤ 1 → k • y ∉ leftOutline := by
    intro y hy hy0 hyi k hk hk1
    obtain ⟨c1, c2, -, -⟩ := endCos_spec
    rintro (⟨h, h'⟩ | ⟨l, hl, φ, hφ, hl'⟩)
    · have h2 := congrArg (· ^ 2) h
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.re_ofNat, Complex.im_ofNat, add_zero, Complex.smul_re, Complex.smul_im,
        smul_eq_mul] at h2 h'
      obtain ⟨i1, i2⟩ := abs_le.1 hyi
      have hk2 : (k * y.im) * (k * y.im) ≤ 1 / 64 := by
        nlinarith [mul_le_mul_of_nonneg_left i1 hk.le, mul_le_mul_of_nonneg_left i2 hk.le]
      nlinarith [mul_le_mul_of_nonneg_left hy hk.le]
    · obtain ⟨hg, -, hi, -, -⟩ := side_spec hl hφ
      rw [← hl', Complex.smul_im, smul_eq_mul, abs_mul, abs_of_pos hk] at hi
      nlinarith [abs_nonneg y.im]
  rcases le_total x.re 0 with h | h
  · exact mem_kinkFill_left h (hray x hr1 h him)
  · refine mem_kinkFill_right h (hray _ ?_ ?_ ?_)
    · simpa using hr2
    · simpa using h
    · simpa using him

/-- The closed discs about `-4` and `4` are in the closure of the fill. -/
theorem closedDisc_mem_closure_kinkFill {u : ℂ} (hu : ‖u‖ ≤ 1) :
    -4 + u ∈ closure kinkFill ∧ 4 + u ∈ closure kinkFill := by
  have key : ∀ m : ℂ, ball m 1 ⊆ kinkFill → m + u ∈ closure kinkFill := fun m hm => by
    refine closure_mono hm ?_
    rw [closure_ball m one_ne_zero, mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hu
  refine ⟨key _ fun z hz => disc_mem_kinkFill (Or.inl ?_),
    key _ fun z hz => disc_mem_kinkFill (Or.inr ?_)⟩
  · rwa [mem_ball, dist_eq_norm, sub_neg_eq_add] at hz
  · rwa [mem_ball, dist_eq_norm, norm_sub_rev] at hz

end StageHandle

namespace PlumbedDiscs.CornerPlan

open CapModel StageHandle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq : (ι × ℂ) × (ι × ℂ)} {R e c : ℝ} {y v : ℂ}

omit P in
/-- A turned complex number bounds both of its coordinates. -/
theorem abs_le_norm_turnPhase_mul (τ a b : ℝ) :
    |a| ≤ ‖turnPhase τ * (-(a : ℂ) + (b : ℂ) * I)‖ ∧
      |b| ≤ ‖turnPhase τ * (-(a : ℂ) + (b : ℂ) * I)‖ := by
  rw [norm_mul, norm_turnPhase, one_mul]
  refine ⟨le_trans ?_ (abs_re_le_norm _), le_trans ?_ (abs_im_le_norm _)⟩ <;> simp

/-- **A thin fibre in the chart of a pair** is over the place of the chart along one of the axes,
and is at least as thick as that place is off the axis. -/
theorem exists_place_of_quadrant_eq (hR : R ≤ P.scale) (hc : c ≤ P.scale) (hrow : P.RowsIn R)
    (h : pq ∈ C.pairs) {x : (ℝ × ℝ) × ℂ} (hx : x ∈ P.quadrantDom R) (hy : ‖y‖ ≤ 1)
    (hv : ‖v‖ < C.radius)
    (hthin : ∀ pq' ∈ C.pairs, pq'.1.1 = pq.1.1 → ‖y - pq'.1.2‖ < C.radius ∨
      ‖y - pq'.2.2‖ < C.radius → ‖v‖ ≤ c)
    (heq : C.toFun pq.1.1 (y, v) = P.quadrant pq x) :
    (y = P.move pq.1.1 (P.start pq + ((x.1.1 : ℂ) + (x.2.re : ℂ) * I)) ∧
        |x.1.2| ≤ ‖v‖ ∧ |x.2.im| ≤ ‖v‖ ∧ ‖v‖ ≤ c) ∨
      (y = P.move pq.1.1 (P.start pq + (((P.len - x.1.2 : ℝ) : ℂ) +
          ((signValue (C.sign pq) * x.2.im : ℝ) : ℂ) * I)) ∧
        |x.1.1| ≤ ‖v‖ ∧ |x.2.re| ≤ ‖v‖ ∧ (4 * P.scale < x.1.2 ∨ ‖v‖ ≤ c)) := by
  obtain ⟨ht, htr, hlen⟩ := P.scale_pos
  have hy1 := mem_closedBall_zero_iff.2 hy
  by_cases hq : x.1.2 ≤ 4 * P.scale
  · obtain ⟨b1, b2⟩ := P.box_bounds hR hx hq
    rw [quadrant, if_pos hq, Prod.mk_add_mk, zero_add] at heq
    set a : ℂ := (x.1.1 : ℂ) + (x.2.re : ℂ) * I with ha
    set b : ℂ := turnPhase (x.1.1 / P.scale) * (-(x.1.2 : ℂ) + (x.2.im : ℂ) * I) with hb
    have ha8 : ‖a‖ < 8 * P.scale := by linarith
    obtain ⟨-, e1, e2⟩ | ⟨pq', h', ⟨-, i2, -, hX⟩ | ⟨i1, i2, hX, hy'⟩⟩ :=
      C.eq_cases hy1 (add_mem_closedBall_fst h (by linarith)) hv (by linarith) heq
    · left
      have hvc : ‖v‖ ≤ c := hthin pq h rfl (Or.inl (by rw [e1, add_sub_cancel_left]; linarith))
      obtain ⟨g1, g2⟩ := abs_le_norm_turnPhase_mul (x.1.1 / P.scale) x.1.2 x.2.im
      rw [← hb, ← e2] at g1 g2
      exact ⟨by rw [P.move_fst pq h _ ha8, e1], g1, g2, hvc⟩
    · exact (false_of_norm_sub_lt h h' i2.symm (x := pq.1.2 + a)
        (by rw [add_sub_cancel_left]; linarith)
        (by rw [hX, add_sub_cancel_left, norm_sheetFlip]; exact hv)).elim
    · right
      obtain rfl : pq = pq' := eq_of_norm_sub_lt h h' i2.symm (x := pq.1.2 + a)
        (by rw [add_sub_cancel_left]; linarith)
        (by rw [hX, add_sub_cancel_left, norm_sheetFlip]; exact hv)
      have hvc : ‖v‖ ≤ c :=
        hthin pq h rfl (Or.inr (by rw [hy', add_sub_cancel_left, norm_sheetFlip]; linarith))
      have hav : ‖a‖ = ‖v‖ := by rw [add_left_cancel hX, norm_sheetFlip]
      have hp : |x.1.1| ≤ ‖v‖ := hav ▸ le_trans (by simp [ha]) (abs_re_le_norm a)
      have hA : |x.2.re| ≤ ‖v‖ := hav ▸ le_trans (by simp [ha]) (abs_im_le_norm a)
      refine ⟨?_, hp, hA, Or.inr hvc⟩
      have hb' : sheetFlip (C.sign pq) b =
          ((-x.1.2 : ℝ) : ℂ) + ((signValue (C.sign pq) * x.2.im : ℝ) : ℂ) * I := by
        rw [hb, turnPhase_of_le ((div_le_iff₀ ht).2 (by linarith [le_abs_self x.1.1])), one_mul,
          ← ofReal_neg, sheetFlip_add_mul_I]
      rw [hy', show P.start pq + (((P.len - x.1.2 : ℝ) : ℂ) +
          ((signValue (C.sign pq) * x.2.im : ℝ) : ℂ) * I) = P.start pq + P.len +
          sheetFlip (C.sign pq) b by rw [hb']; push_cast; ring,
        P.move_snd pq h _ (by rw [norm_sheetFlip]; linarith)]
  · obtain ⟨r1, r2, r3⟩ := P.row_bounds hR hx (not_le.1 hq) (C.sign pq)
    rw [quadrant, if_neg hq] at heq
    set V : ℂ := turnPhase ((P.len - x.1.2) / P.scale) *
      (-(x.1.1 : ℂ) + ((-(signValue (C.sign pq) * x.2.re) : ℝ) : ℂ) * I) with hV
    obtain ⟨-, e1, e2⟩ | ⟨pq', h', ⟨i1, i2, hy', hX⟩ | ⟨i1, i2, hX, hy'⟩⟩ :=
      C.eq_cases hy1 (P.row_mem hrow h r2 r1) hv (by linarith) heq
    · right
      obtain ⟨g1, g2⟩ := abs_le_norm_turnPhase_mul ((P.len - x.1.2) / P.scale) x.1.1
        (-(signValue (C.sign pq) * x.2.re))
      rw [← hV, ← e2] at g1 g2
      rw [abs_neg, abs_mul, abs_signValue, one_mul] at g2
      exact ⟨e1, g1, g2, Or.inl (not_le.1 hq)⟩
    all_goals
      exfalso
      have hi : pq'.1.1 = pq.1.1 := (P.self pq' h').trans (by first | exact i2 | exact i1)
      have hz : ‖sheetFlip (C.sign pq') v‖ ≤ c := by
        rw [norm_sheetFlip]
        refine hthin pq' h' hi ?_
        first
          | exact Or.inl (by rw [hy', add_sub_cancel_left, norm_sheetFlip]; linarith)
          | exact Or.inr (by rw [hy', add_sub_cancel_left, norm_sheetFlip]; linarith)
      obtain ⟨z1, z2⟩ := abs_le.1 ((abs_re_le_norm _).trans hz)
      have hz8 : ‖sheetFlip (C.sign pq') v‖ < 8 * P.scale := by linarith
      obtain ⟨s1, s2⟩ := id r2
      simp only [middle] at s1
    · rw [← P.move_snd pq' h' _ hz8, hi, add_assoc] at hX
      obtain ⟨-, e⟩ := P.eq_of_row_eq_row h h' hi.symm (P.middle_re_mem r2)
        (P.len_add_re_mem hz8) hX
      have := congrArg Complex.re e
      simp at this
      linarith
    · rw [← P.move_fst pq' h' _ hz8, hi] at hX
      obtain ⟨-, e⟩ := P.eq_of_row_eq_row h h' hi.symm (P.middle_re_mem r2)
        (P.re_mem_of_norm_lt hz8) hX
      have := congrArg Complex.re e
      simp at this
      linarith

/-- A place within `e / 8` of the row is in its window. -/
theorem move_mem_window (he : 0 < e) (h6 : 6 * e ≤ P.scale) {σ τ : ℝ}
    (hσ : σ ∈ Icc 0 P.len) (hτ : |τ| ≤ e / 8) :
    P.move pq.1.1 (P.start pq + ((σ : ℂ) + (τ : ℂ) * I)) ∈
      (fun x => P.move pq.1.1 (rowMove (P.start pq) P.scale P.len e x)) '' kinkFill := by
  obtain ⟨a, ha⟩ := surjective_rowCoord (t := P.scale) (L := P.len) he σ
  have hm := strictMono_rowCoord he h6 P.scale_pos.2.2.le
  refine ⟨⟨a, τ / e⟩, strip_mem_kinkFill (abs_le.2 ⟨?_, ?_⟩) ?_, ?_⟩
  · refine hm.le_iff_le.1 ?_
    show rowCoord _ _ _ _ ≤ rowCoord _ _ _ a
    rw [rowCoord_of_le (y := -4) (by norm_num), ha]
    linarith [hσ.1]
  · refine hm.le_iff_le.1 ?_
    show rowCoord _ _ _ a ≤ rowCoord _ _ _ _
    rw [rowCoord_of_ge (y := 4) (by norm_num), ha]
    linarith [hσ.2]
  · show |τ / e| ≤ 1 / 8
    rw [abs_div, abs_of_pos he, div_le_iff₀ he]
    linarith
  · show P.move pq.1.1 (rowMove (P.start pq) P.scale P.len e ⟨a, τ / e⟩) = _
    rw [rowMove]
    simp only [ha, mul_div_cancel₀ τ he.ne']

/-- **No thin fibre over a place outside the windows is thin about the quadrant.** -/
theorem quadrant_ne_toFun (he : 0 < e) (h6 : 6 * e ≤ P.scale) (hR : R ≤ P.scale)
    (hrow : P.RowsIn R) (h : pq ∈ C.pairs) {x : (ℝ × ℝ) × ℂ} (hx : x ∈ P.quadrantDom R)
    (hp : 0 ≤ x.1.1) (hq : 0 ≤ x.1.2) (hA : |x.2.re| ≤ e / 8) (hB : |x.2.im| ≤ e / 8)
    (hy : ‖y‖ ≤ 1) (hv : ‖v‖ < C.radius)
    (hout : y ∉ (fun x => P.move pq.1.1 (rowMove (P.start pq) P.scale P.len e x)) '' kinkFill)
    (hthin : ∀ pq' ∈ C.pairs, pq'.1.1 = pq.1.1 → ‖y - pq'.1.2‖ < C.radius ∨
      ‖y - pq'.2.2‖ < C.radius → ‖v‖ ≤ e / 4) :
    P.quadrant pq x ≠ C.toFun pq.1.1 (y, v) := fun heq => by
  obtain ⟨ht, -, hlen⟩ := P.scale_pos
  obtain ⟨-, h2, -, h4, -⟩ := id hx
  simp only [middle] at h2 h4
  obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ :=
    P.exists_place_of_quadrant_eq hR (c := e / 4) (by linarith) hrow h hx hy hv hthin heq.symm
  · exact hout (P.move_mem_window he h6 ⟨hp, by linarith⟩ hA)
  · exact hout (P.move_mem_window he h6 ⟨by linarith, by linarith⟩
      (by rwa [abs_mul, abs_signValue, one_mul]))

/-- **Over the closed fill a thin fibre is in the plumbed disc about a row only over the
outline.** -/
theorem exists_kinkOutline_eq_of_rowPlumbing_eq (he : 0 < e) (h6 : 6 * e ≤ R)
    (hR : R ≤ P.scale) (hrow : P.RowsIn R) (h : pq ∈ C.pairs) (r : Bool) (hy : ‖y‖ ≤ 1)
    (hv : ‖v‖ < C.radius)
    (hout : y ∉ (fun x => P.move pq.1.1 (rowMove (P.start pq) P.scale P.len e x)) '' kinkFill)
    (hthin : ∀ pq' ∈ C.pairs, pq'.1.1 = pq.1.1 → ‖y - pq'.1.2‖ < C.radius ∨
      ‖y - pq'.2.2‖ < C.radius → ‖v‖ ≤ e)
    {z : ℂ × ℂ} (hz : z ∈ closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : ℂ) 1)
    (hfill : z.1 ∈ closure kinkFill) (heq : C.toFun pq.1.1 (y, v) = P.rowPlumbing pq e r z) :
    ∃ a : ℂ, ‖a‖ = 1 ∧
      y = P.move pq.1.1 (rowMove (P.start pq) P.scale P.len e (kinkOutline a)) := by
  obtain ⟨x, -, hxy, -, hcase⟩ :=
    P.exists_rowMove_eq_of_rowPlumbing_eq he h6 hR hrow h r hy hv hthin hz heq
  have hcl : x ∈ closure kinkFill := by
    rcases hcase with rfl | ⟨u, hu, rfl | rfl⟩
    exacts [hfill, (closedDisc_mem_closure_kinkFill hu).1, (closedDisc_mem_closure_kinkFill hu).2]
  obtain ⟨a, ha, rfl⟩ := exists_kinkOutline_eq hcl fun hf => hout ⟨x, hf, hxy.symm⟩
  exact ⟨a, ha, hxy⟩

/-- **In the tube of a corner circle** a thin fibre is no further across than it is thin. -/
theorem le_of_toFun_eq_loop (hR : 8 * R ≤ P.scale) (hc : 8 * c ≤ P.scale)
    (hrow : P.RowsIn (2 * R)) (h : pq ∈ C.pairs) {s t X Y : ℝ} (ht : |t| ≤ R) (hX : |X| ≤ R)
    (hY : |Y| ≤ R) (hy : ‖y‖ ≤ 1) (hv : ‖v‖ < C.radius)
    (hthin : ∀ pq' ∈ C.pairs, pq'.1.1 = pq.1.1 → ‖y - pq'.1.2‖ < C.radius ∨
      ‖y - pq'.2.2‖ < C.radius → ‖v‖ ≤ c)
    (hthin' : ∀ σ ∈ Icc (0 : ℝ) P.len, ∀ τ : ℝ, |τ| ≤ 2 * R →
      y = P.move pq.1.1 (P.start pq + ((σ : ℂ) + (τ : ℂ) * I)) → ‖v‖ ≤ c)
    (heq : C.toFun pq.1.1 (y, v) =
      P.loop pq ((s : ℂ) + (t : ℂ) * I, cornerPhase * ((X : ℂ) + (Y : ℂ) * I))) :
    X ≤ c ∧ |Y| ≤ c := by
  have h0 := P.scale_pos.1
  obtain ⟨s', hs, hquad⟩ := P.exists_quadrant_eq_loop h hR s hX ht hY
  have hdom := P.cornerPlaces_mem (b := C.sign pq) hR hs hX ht hY
  obtain ⟨-, hq, hB, hvc⟩ | ⟨hy', hp, hA, hvc⟩ :=
    P.exists_place_of_quadrant_eq (R := 2 * R) (by linarith) (c := c) (by linarith) hrow h hdom hy
      hv hthin (heq.trans hquad.symm)
  · obtain ⟨g1, g2⟩ := P.le_of_cornerPlaces_snd_le (h := t) (Y := Y) (C.sign pq) hR hc hs hX
      (((le_abs_self _).trans hq).trans hvc)
    exact ⟨g1, g2 ▸ hB.trans hvc⟩
  · replace hvc : ‖v‖ ≤ c := by
      refine hvc.elim (fun hq => ?_) id
      obtain ⟨-, -, -, h4, -, -, h6⟩ := id hdom
      dsimp only at hq h4 h6
      simp only [middle] at h4
      exact hthin' _ ⟨by linarith, by linarith⟩ _
        (by rwa [abs_mul, abs_signValue, one_mul]) hy'
    obtain ⟨g1, g2⟩ := P.le_of_cornerPlaces_fst_le (h := t) (Y := Y) (C.sign pq) hR hc hX
      (((le_abs_self _).trans hp).trans hvc)
    exact ⟨g1, g2 ▸ hA.trans hvc⟩

end PlumbedDiscs.CornerPlan

end DiscEmbedding
