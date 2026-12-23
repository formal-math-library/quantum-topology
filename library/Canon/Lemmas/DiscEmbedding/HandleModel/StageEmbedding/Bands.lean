import Canon.Lemmas.DiscEmbedding.HandleModel.RamifiedHandle

/-!
# The strips of a stage and the faces of its children

The lower strip of the middle surface is an annulus: the boundary circle of the section of the
hole times the width.  The upper strip is its mirror image.  In these coordinates we write down
the point of the stage model at which a child handle is attached and see that at radial levels
above `1 / 2` the stage keeps out of the channels over the strips.

## Main results

* `DiscEmbedding.StageHandle.stage_attach`: the face of a child in the stage.
* `DiscEmbedding.StageHandle.level_le_of_mem_stageDomain`: the channels are left free.
-/

open Set Metric Topology Function

namespace DiscEmbedding

namespace StageHandle

open SaddleBlock

noncomputable section

/-- The point of the lower strip at a point of the boundary circle of the section, across at `y`. -/
def rimPoint (c : ℂ) (y : ℝ) : ℝ × ℝ × ℝ :=
  (bend 4 (sectionPoint c).re, y, 4 * (sectionPoint c).im - 1)

theorem abs_sectionPoint_im_le {c : ℂ} (hc : ‖c‖ ≤ 1) : |(sectionPoint c).im| ≤ 1 / 4 := by
  have h := (sectionGauge_sectionPoint c).trans_le hc
  simp only [sectionGauge, max_le_iff] at h
  linarith [h.1]

/-- At the bottom level a point of the strip is a point of the rim of the hole. -/
theorem move_rimPoint {c : ℂ} (hc : ‖c‖ ≤ 1) (y : ℝ) (hy : |y| ≤ 1) :
    move (-1) (rimPoint c y) = holePoint (sectionPoint c) y := by
  have h := abs_le.1 (abs_sectionPoint_im_le hc)
  have hs : slope (-1) = 1 / 4 := by norm_num [slope]
  have hz : 4 * (sectionPoint c).im - 1 ≤ 0 := by linarith
  refine Prod.ext ?_ (Prod.ext (bend_of_abs_le _ hy) ?_)
  · show bend (slope (-1)) (bend 4 (sectionPoint c).re) = (sectionPoint c).re
    rw [hs, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
    simpa using bend_bend_inv (inv_pos.2 (by norm_num : (0 : ℝ) < 4)) (sectionPoint c).re
  · show -1 + slope (-1) * min (4 * (sectionPoint c).im - 1) 0 +
      slope (- -1) * max (4 * (sectionPoint c).im - 1) 0 = (sectionPoint c).im - 5 / 4
    rw [min_eq_left hz, max_eq_right hz, hs]
    ring

theorem rimPoint_mem {c : ℂ} (hc : ‖c‖ = 1) {y : ℝ} (hy : |y| ≤ 1) : rimPoint c y ∈ stripA := by
  have hd := depth_holePoint_of_eq (y := y) ((sectionGauge_sectionPoint c).trans hc)
  obtain ⟨p, hp, he⟩ := exists_stripA_move (q := holePoint (sectionPoint c) y) hy
    (by rw [hd]; norm_num)
  rw [hd, ← move_rimPoint hc.le y hy] at he
  rwa [← move_injective (by norm_num) he]

/-- Every point of the lower strip is such a point. -/
theorem exists_rimPoint_eq {p : ℝ × ℝ × ℝ} (hp : p ∈ stripA) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ rimPoint c p.2.1 = p := by
  have hI : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨⟨w, y⟩, ⟨hw, hy⟩, he⟩ :=
    holeA_eq.subset ((move_mem_holeA_iff hI (Or.inl hp)).2 ⟨rfl, hp⟩)
  obtain ⟨c, rfl⟩ := exists_sectionPoint_eq w
  dsimp only at he hw hy
  have hcy : y = p.2.1 := (congrArg (fun q => q.2.1) he).trans (move_snd_fst_of_stripA _ hp)
  subst hcy
  rw [sectionGauge_sectionPoint] at hw
  have hc : ‖c‖ = 1 := by
    refine le_antisymm hw (le_of_not_gt fun hlt => ?_)
    have hd := depth_move_of_stripA hI hp
    rw [← he] at hd
    have hlt' := hlt
    rw [← sectionGauge_sectionPoint] at hlt'
    simp only [depth, tail, holePoint, ← max_add_add_left, add_zero] at hd
    simp only [sectionGauge, max_lt_iff] at hlt'
    obtain ⟨h3, h4⟩ := abs_lt.1 (show |(sectionPoint c).im| < 1 / 4 by linarith [hlt'.1])
    linarith [max_lt (max_lt (show (sectionPoint c).im - 5 / 4 < -1 by linarith)
      (show (sectionPoint c).im - 5 / 4 + (|(sectionPoint c).re| - 1) < -1 by linarith))
      (show -2 * ((sectionPoint c).im - 5 / 4) - 4 < -1 by linarith)]
  exact ⟨c, hc, move_injective hI ((move_rimPoint hw _ hp.1).trans he)⟩

theorem rimPoint_injective {c c' : ℂ} {y y' : ℝ} (h : rimPoint c y = rimPoint c' y') :
    c = c' ∧ y = y' := by
  simp only [rimPoint, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨sectionPoint_injective
    (Complex.ext (bend_injective (by norm_num) h1) (by linarith)), h2⟩

theorem continuous_rimPoint : Continuous fun q : ℂ × ℝ => rimPoint q.1 q.2 := by
  have h := continuous_sectionPoint.comp (continuous_fst (X := ℂ) (Y := ℝ))
  have h1 := Complex.continuous_re.comp h
  have h2 := Complex.continuous_im.comp h
  unfold rimPoint bend
  fun_prop

/-- The direction of the point of the rim above the place `x` of the crossing square. -/
def squareDir (x : ℝ) : ℂ := ‖(⟨x, 1 / 4⟩ : ℂ)‖⁻¹ • (⟨x, 1 / 4⟩ : ℂ)

/-- On the crossing square the coordinates are the coordinates of the square. -/
theorem rimPoint_squareDir {x : ℝ} (hx : |x| ≤ 1) (y : ℝ) :
    rimPoint (squareDir x) y = (x, y, 0) := by
  set w : ℂ := ⟨x, 1 / 4⟩ with hw
  have hg : sectionGauge w = 1 := by
    simp only [sectionGauge, hw]
    rw [max_eq_left] <;> norm_num
    linarith
  have hn : ‖w‖ ≠ 0 := fun h => by simpa [hw] using congrArg Complex.im (norm_eq_zero.1 h)
  have hs : sectionPoint (squareDir x) = w := by
    have hsg : ∀ a : ℝ, 0 ≤ a → sectionGauge (a • w) = a := fun a ha => by
      rw [isGauge_sectionGauge.smul a ha, hg, mul_one]
    rw [show squareDir x = ‖w‖⁻¹ • w from rfl]
    simp only [sectionPoint, rescale, ContinuousLinearEquiv.refl_apply]
    rw [hsg _ (by positivity), norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn, smul_smul,
      one_div, inv_inv, mul_inv_cancel₀ hn, one_smul]
  simp [rimPoint, hs, hw, bend_of_abs_le _ hx]

/-- The coordinates of a child across its face. -/
def faceCoord (ε : Bool) (b : ℂ) : ℝ × ℝ := square (turn ε b)

theorem abs_faceCoord_le (ε : Bool) {b : ℂ} (hb : ‖b‖ ≤ 1) :
    |(faceCoord ε b).1| ≤ 1 ∧ |(faceCoord ε b).2| ≤ 1 :=
  abs_square_le ((norm_turn ε b).trans_le hb)

theorem max_abs_faceCoord (ε : Bool) (b : ℂ) :
    max (1 / 2) (max |(faceCoord ε b).1| |(faceCoord ε b).2|) = levelRadius b := by
  rw [levelRadius, ← norm_turn ε b, ← norm_square (turn ε b)]
  rfl

theorem levelBase_round {r : ℝ} (hr : 1 / 2 ≤ r) {v : ℝ × ℝ} (hv : max |v.1| |v.2| = r) :
    levelRadius (round v) = r ∧ square (levelBase (round v)) = r⁻¹ • v := by
  have h1 : levelRadius (round v) = r := by
    rw [levelRadius, norm_round, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, hv,
      max_eq_right hr]
  refine ⟨h1, ?_⟩
  rw [levelBase, h1, square_smul (by positivity), square_round]

/-- **The face of a child in the stage.** -/
theorem stage_attach {n : ℕ} (j : Fin n) (ε : Bool) {c : ℂ} (hc : ‖c‖ = 1) {b : ℂ}
    (hb : ‖b‖ ≤ 1) :
    (sheet ε (rimPoint c ((faceCoord ε b).1 / levelRadius b)),
        round (holeLevel ε * levelRadius b, (faceCoord ε b).2)) ∈ stageDomain ∧
      stage n j (sheet ε (rimPoint c ((faceCoord ε b).1 / levelRadius b)),
        round (holeLevel ε * levelRadius b, (faceCoord ε b).2)) = child n (j, ε) (c, b) := by
  set r := levelRadius b with hr_def
  have hr : 1 / 2 ≤ r := le_max_left _ _
  have hr0 : 0 < r := levelRadius_pos b
  set Y := (faceCoord ε b).1
  set U := (faceCoord ε b).2
  have hY : |Y| ≤ r ∧ |U| ≤ r := by
    rw [hr_def, ← max_abs_faceCoord ε b]
    exact ⟨(le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hlev : |holeLevel ε| = 1 := by cases ε <;> simp [holeLevel]
  obtain ⟨hrad, hsq⟩ := levelBase_round hr (v := (holeLevel ε * r, U)) (by
    simp only [abs_mul, hlev, one_mul, abs_of_pos hr0]
    exact max_eq_left hY.2)
  have hyr : |Y / r| ≤ 1 := by rw [abs_div, abs_of_pos hr0, div_le_one hr0]; exact hY.1
  have hp : sheet ε (rimPoint c (Y / r)) ∈ surface := by
    cases ε
    · exact Or.inl (rimPoint_mem hc hyr)
    · exact swap_mem_surface (Or.inl (rimPoint_mem hc hyr))
  have hbase : square (turn ε (levelBase b)) = (Y / r, U / r) := by
    have hturn : turn ε (levelBase b) = r⁻¹ • turn ε b := by
      cases ε
      · simp [turn, levelBase, hr_def]
      · rfl
    rw [hturn, square_smul (by positivity)]
    ext <;> simp [Y, U, faceCoord, div_eq_inv_mul]
  have hcore : stageCore (sheet ε (rimPoint c (Y / r)), levelBase (round (holeLevel ε * r, U))) =
      childCore ε (c, levelBase b) := by
    simp only [stageCore, stagePoint, childCore, childPoint, hsq, hbase, Prod.smul_mk,
      smul_eq_mul]
    refine congrArg toHandle (Prod.ext ?_ (by simp [div_eq_inv_mul]))
    rw [show r⁻¹ * (holeLevel ε * r) = holeLevel ε by field_simp]
    rw [← move_rimPoint hc.le _ hyr]
    cases ε
    · rfl
    · show move 1 (swap _) = swap (move (-1) _)
      rw [swap_move, neg_neg]
  refine ⟨⟨hp, ?_, fun h => ?_⟩, ?_⟩
  · show ‖round (holeLevel ε * r, U)‖ ≤ 1
    rw [norm_round, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hlev, one_mul,
      abs_of_pos hr0]
    have hr1 : r ≤ 1 := max_le (by norm_num) hb
    exact max_le hr1 (hY.2.trans hr1)
  · show ‖(stageCore (_, _)).2‖ = 1
    rw [hcore, norm_childCore_snd_eq_one_iff ε (z := (c, levelBase b)) hc.le (norm_levelBase_le b)]
    have hlt : 1 / 2 < r := by
      rw [← hrad, levelRadius]
      exact h.trans_le (le_max_right _ _)
    have hb' : r = ‖b‖ := by
      rw [hr_def, levelRadius] at hlt ⊢
      exact max_eq_right (le_of_lt (by
        rcases lt_max_iff.1 hlt with h | h
        · exact absurd h (lt_irrefl _)
        · exact h))
    show ‖levelBase b‖ = 1
    rw [levelBase, ← hr_def, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, ← hb',
      inv_mul_cancel₀ hr0.ne']
  · show parallelHandle n j (levels stageCore _) = parallelHandle n j (levels (childCore ε) (c, b))
    simp only [levels]
    rw [hcore, hrad, hr_def]

/-- **The channels are left free.** Over the inside of a strip the stage does not reach beyond
the level `max (1 / 2) |U|` towards that child. -/
theorem level_le_of_mem_stageDomain (ε : Bool) {p : ℝ × ℝ × ℝ} {b : ℂ} (h : (p, b) ∈ stageDomain)
    (hp : sheet ε p ∈ stripA) (hy : |(sheet ε p).2.1| < 1) :
    holeLevel ε * (square b).1 ≤ max (1 / 2) |(square b).2| := by
  set T := holeLevel ε * (square b).1
  set U := (square b).2
  by_contra! hcon
  obtain ⟨hT, hU⟩ := max_lt_iff.1 hcon
  have hlev : |holeLevel ε| = 1 := by cases ε <;> simp [holeLevel]
  have hTabs : |(square b).1| = T := by
    have hh : |T| = |(square b).1| := by simp [T, abs_mul, hlev]
    rw [← hh, abs_of_pos (by linarith)]
  have hnorm : ‖b‖ = T := by
    rw [← norm_square, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, hTabs,
      max_eq_left hU.le]
  have hT0 : 0 < T := by linarith
  have hback := h.2.2 (show 1 / 2 < ‖b‖ by rw [hnorm]; exact hT)
  have hbase : levelBase b = T⁻¹ • b := by
    rw [levelBase, levelRadius, hnorm, max_eq_right hT.le]
  obtain ⟨c, hc, hcp⟩ := exists_rimPoint_eq hp
  set y := (sheet ε p).2.1
  have hu : |U / T| < 1 := by rw [abs_div, abs_of_pos hT0, div_lt_one hT0]; exact hU
  -- the point is the attaching point of an inner point of the child
  set e' : ℂ := turn ε (round (y, U / T))
  have he' : ‖e'‖ < 1 := by
    rw [norm_turn, norm_round, Prod.norm_def]
    exact max_lt hy hu
  have hcore : stageCore (p, levelBase b) = childCore ε (c, e') := by
    have hsq : square (levelBase b) = (holeLevel ε, U / T) := by
      rw [hbase, square_smul (by positivity)]
      refine Prod.ext ?_ (by simp [U, div_eq_inv_mul])
      simp only [Prod.smul_fst, smul_eq_mul]
      have hmul : holeLevel ε * holeLevel ε = 1 := by cases ε <;> simp [holeLevel]
      have : holeLevel ε * T = (square b).1 := by simp only [T]; rw [← mul_assoc, hmul, one_mul]
      rw [← this]
      field_simp
    simp only [stageCore, stagePoint, childCore, childPoint, hsq, e', turn_turn, square_round]
    refine congrArg toHandle (Prod.ext ?_ rfl)
    rw [← move_rimPoint hc.le _ hy.le, hcp]
    cases ε
    · rfl
    · show move 1 p = swap (move (-1) (swap p))
      rw [swap_move, neg_neg, swap_swap]
  simp only at hback
  rw [hcore, norm_childCore_snd_eq_one_iff ε (z := (c, e')) hc.le he'.le] at hback
  exact he'.ne hback

end

end StageHandle

end DiscEmbedding
