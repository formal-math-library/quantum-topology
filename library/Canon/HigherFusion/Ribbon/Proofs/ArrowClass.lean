import Canon.HigherFusion.Ribbon.Proofs.TangleColumn
import Canon.Lemmas.HigherFusion.Ribbon.EndedSimplex

/-!
# The classes of arrows between straightened ends

Over the standard intervals, with the rectangle of the standard box, the height may climb at once
or evenly: a family that is vertical lines next to the ends has, between its two intervals of
heights, the class of its own curves in the box.  Any straightened configurations at the ends of a
vertex may replace the chosen ones, at the cost of one isomorphism at each end that depends on the
end only.

## Main definitions

* `HigherFusion.Ribbon.gridPath`: the paths over a point with the coordinates of the standard box.
* `HigherFusion.Ribbon.changeIso`: from the chosen word of a vertex to that of a straightening of
  its configuration.

## Main results

* `HigherFusion.Ribbon.JoinsPlaces.of_gridPath`, `HigherFusion.Ribbon.JoinsPlaces.of_boxChart`:
  the class between the two intervals of heights is that of the family in the box.
* `HigherFusion.Ribbon.IsPlaceHom.change`: the class between chosen data.
-/

open CategoryTheory Simplicial Opposite Set Filter Topology Function HigherBord
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.Ribbon

open TangleB

variable {l : ℕ}

/-- The path over a point with the coordinates of the standard box, a level and a speed. -/
def gridPath (p : ExtSimplex l) (L v : ℝ × ℝ → ℝ) : PathChart l where
  level := L
  speed := v
  point _ := p
  left j _ := ![0, -1] j
  width j _ := ![1, 2] j

/-- The coordinates along such a path. -/
theorem boxTotal_gridPath (p : ExtSimplex l) (L v : ℝ × ℝ → ℝ) (y : EuclideanThree × ℝ) :
    boxTotal (gridPath p L v) y = (0, ![y.1 0, y.1 1, L (paramHeight y)], p) := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  show boxCoord (gridPath p L v) i y = _
  fin_cases i <;> simp [boxCoord, gridPath]
  ring

/-- The factors along such a path. -/
theorem pathFactor_gridPath (p : ExtSimplex l) (L v : ℝ × ℝ → ℝ) (y : EuclideanThree × ℝ) :
    pathFactor (gridPath p L v) y = ![1, 1, v (paramHeight y)] := by
  funext i
  fin_cases i <;> simp [pathFactor, gridPath]

/-- The standard frame and middles of the standard intervals. -/
theorem sweep_endedGrid (p : ExtSimplex l) :
    (∀ j : Fin 2, frameLeft (constGrid endedGrid l j.castSucc) p = ![0, -1] j ∧
      frameWidth (constGrid endedGrid l j.castSucc) p = ![1, 2] j) ∧
    middle (constGrid endedGrid l 2) 0 p = -1 / 2 ∧ middle (constGrid endedGrid l 2) 1 p = 3 / 2 :=
      by
  have h1 : Real.smoothTransition (1 : ℝ) = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have h3 : Real.smoothTransition (3 : ℝ) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  refine ⟨fun j => ?_, ?_, ?_⟩
  · fin_cases j <;>
      simp [frameLeft, frameWidth, frameShift, endedGrid] <;>
      norm_num [h1, h3]
  · simp [middle, endedGrid]
  · simp [middle, endedGrid]
    norm_num

/-- The level of the sweep between the two standard intervals. -/
def gridClimb (z : ℝ × ℝ) : ℝ :=
  -1 / 2 + 2 * step (fun _ => 8) (fun _ => 9 / 2) z

/-- The sweep between the two standard intervals at a point. -/
theorem placeSweep_endedGrid (p : ExtSimplex l) :
    placeSweep (constGrid endedGrid l) p p 0 1 = gridPath p gridClimb
      fun z => 2 * fderiv ℝ (step (fun _ => 8) fun _ => 9 / 2) z (0, 1) := by
  obtain ⟨hf, m0, m1⟩ := sweep_endedGrid p
  have hp : ∀ a, wayPoint p p p a 0 = p := fun a => ExtSimplex.ext (by simp [wayPoint])
  simp only [placeSweep, sweep, gridPath, hp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, m0, m1, fun j => (hf j).1, fun j => (hf j).2, sub_self, zero_mul,
    add_zero, PathChart.mk.injEq, and_true]
  refine ⟨funext fun z => ?_, funext fun z => ?_⟩ 
  · simp only [gridClimb]
    ring
  · ring

/-- Paths whose levels wait in the two intervals or climb are paths over the standard intervals. -/
theorem isPathChart_gridPath (p : ExtSimplex l) {L v : ℝ × ℝ → ℝ} (hL : ContDiff ℝ ∞ L)
    (hv : Continuous v)
    (h : ∀ u, ∀ t ∈ Ioo (-1 : ℝ) 2, L (u, t) ∈ Ioo (-1 : ℝ) 2 ∧
      ((0 < v (u, t) ∧ fderiv ℝ L (u, t) (0, 1) = v (u, t)) ∨
        v (u, t) = 0 ∧ L (u, t) ∉ Ioo (0 : ℝ) 1) ∧
      (t ∉ Ioo (0 : ℝ) 1 → L (u, t) ∉ Ioo (0 : ℝ) 1)) :
    IsPathChart (constGrid endedGrid l) (gridPath p L v) := by
  have mem : ∀ x ∈ Ioo (-1 : ℝ) 2, x ∉ Ioo (0 : ℝ) 1 →
      ∃ m, x ∈ Icc ((constGrid endedGrid l 2).a m p) ((constGrid endedGrid l 2).b m p) := by
    intro x hx hx'
    rcases not_and_or.1 hx' with h | h
    · refine ⟨0, ?_⟩
      rw [constGrid_a, constGrid_b]
      simpa [endedGrid] using And.intro hx.1.le (not_lt.1 h)
    · refine ⟨1, ?_⟩
      rw [constGrid_a, constGrid_b]
      simpa [endedGrid] using And.intro (not_lt.1 h) hx.2.le
  exact
    { smooth := hL
      smooth_point := contDiff_const (c := p.1)
      smooth_left := fun _ => contDiff_const
      smooth_width := fun _ => contDiff_const
      continuous_speed := hv
      width_pos := fun j _ => by fin_cases j <;> simp [gridPath]
      contains := fun u t _ j => by
        rw [constGrid_b, constGrid_a]
        fin_cases j <;> simp [gridPath, endedGrid]
        norm_num
      climb_or_wait := fun u t ht => (h u t ht).2.1.imp
        (fun h => ⟨h.1, h.2, by simp [gridPath], fun _ => by simp [gridPath]⟩)
        fun h' => ⟨h'.1, mem _ (h u t ht).1 h'.2⟩
      between := fun u t ht => by
        rw [constGrid_a, constGrid_b]
        simpa [gridPath, endedGrid] using (h u t ht).1
      waits := fun u t ht ht' => mem _ (h u t ht).1 ((h u t ht).2.2 ht') }

/-- The path at the unit speed. -/
theorem isPathChart_gridPath_snd (p : ExtSimplex l) :
    IsPathChart (constGrid endedGrid l) (gridPath p Prod.snd fun _ => 1) :=
  isPathChart_gridPath p contDiff_snd continuous_const fun u t ht =>
    ⟨ht, .inl ⟨one_pos, by rw [fderiv_snd]; rfl⟩, id⟩

variable {σ : OrientedTangSimplex (fun _ => 1) l} {p : ExtSimplex l} {L v : ℝ × ℝ → ℝ}

/-- **Vertical lines stay vertical lines at other levels.** -/
theorem isAlong_gridPath (hI : σ.I = constGrid endedGrid l)
    (hD : IsPathChart σ.I (gridPath p L v)) {J : Set ℝ} (hJ : IsOpen J)
    (hJ' : J ⊆ Ioo (-1) 2) (hLJ : ∀ u, ∀ t ∈ J, L (u, t) ∈ J) {m : ℕ} {P : PointConfig m}
    (hP : P.IsAlong J (chartFamily (gridPath p Prod.snd fun _ => 1) σ.M)
      (readTangent σ (gridPath p Prod.snd fun _ => 1))
      (readFraming σ (gridPath p Prod.snd fun _ => 1))) :
    P.IsAlong J (chartFamily (gridPath p L v) σ.M) (readTangent σ (gridPath p L v))
      (readFraming σ (gridPath p L v)) := by
  set B := gridPath p Prod.snd fun _ => 1
  have hB : IsPathChart σ.I B := hI ▸ isPathChart_gridPath_snd p
  -- the point at the new level
  let z : EuclideanThree × ℝ → EuclideanThree × ℝ := fun y =>
    (toBox.symm (y.1 0, y.1 1, L (paramHeight y)), y.2)
  have hz : ∀ y, height (z y).1 = L (paramHeight y) := fun y => rfl
  have hzJ : ∀ y, height y.1 ∈ J → height (z y).1 ∈ J := fun y hy => hLJ y.2 _ hy
  have hbox : ∀ y, boxTotal B (z y) = boxTotal (gridPath p L v) y := fun y => by
    rw [boxTotal_gridPath, boxTotal_gridPath]
    rfl
  have hmem : ∀ y : EuclideanThree × ℝ, height y.1 ∈ J →
      (y ∈ chartFamily (gridPath p L v) σ.M ↔ ∃ i, y.1 = P.above i (height y.1)) := by
    intro y hy
    refine (and_congr (by rw [hbox]) (iff_of_true (hJ' hy) (hJ' (hzJ y hy)))).trans
      ((hP.1 (z y) (hzJ y hy)).trans (exists_congr fun i => ?_))
    simp only [z, PointConfig.above, ← toBox.injective.eq_iff, toBox.apply_symm_apply]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact Prod.ext (congrArg Prod.fst h :) (Prod.ext (congrArg (fun q => q.2.1) h :) rfl)
    · exact Prod.ext (congrArg Prod.fst h :) (Prod.ext (congrArg (fun q => q.2.1) h :) rfl)
  refine ⟨hmem, fun y hy hyJ i hi => ?_⟩
  have hr := isNormalRows_tangleRows σ
  set ez : EuclideanThree := toBox.symm (0, 0, 1)
  have hyB : y ∈ chartFamily B σ.M := (hP.1 y hyJ).2 ⟨i, hi⟩
  have hzi : (z y).1 = P.above i (height (z y).1) := by
    simp only [z, PointConfig.above]
    rw [hi]
    rfl
  have hzB : z y ∈ chartFamily B σ.M := (hP.1 _ (hzJ y hyJ)).2 ⟨i, hzi⟩
  obtain ⟨tv, tν⟩ := hP.2 _ hzB (hzJ y hyJ) i hzi
  obtain ⟨ht, h1⟩ := (hB.isCurveFamily rfl).unitTangent_spec (hr.orientsFibres hB rfl) hzB
  -- at the new level the rows kill the vertical
  have h0 : ∀ j, tangleRows σ (boxTotal B (z y)) j 2 = 0 := fun j => by
    have h := hr.rows_eq_zero hB rfl hzB ht (by simp [B, gridPath])
      (.inl (by simp [B, gridPath, fderiv_snd])) (fun a => by simp [B, gridPath]) j
    rw [show unitTangent (chartFamily B σ.M) (rowCovector B (tangleRows σ)) (z y) =
      P.speed i • ez from tv] at h
    simpa [chartRow, pathFactor_gridPath, B, dotProduct, Fin.sum_univ_three, ez, toBox,
      P.speed_ne i] using h
  have hrow : chartRow (gridPath p L v) (tangleRows σ) y = chartRow B (tangleRows σ) (z y) := by
    funext j a
    simp only [chartRow, ← hbox y, pathFactor_gridPath, B]
    fin_cases a <;> simp
    simp [show tangleRows σ (boxTotal (gridPath p Prod.snd fun _ => 1) (z y)) j 2 = 0 from h0 j]
  constructor
  · refine ((hD.isCurveFamily rfl).eq_unitTangent (hr.orientsFibres hD rfl) hy
      (fun c F hF => ?_) ?_).symm
    · obtain ⟨ht', -⟩ := (hB.isCurveFamily rfl).unitTangent_spec (hr.orientsFibres hB rfl) hyB
      rw [show unitTangent (chartFamily B σ.M) (rowCovector B (tangleRows σ)) y =
        P.speed i • ez from (hP.2 y hyB hyJ i hi).1] at ht'
      exact ht' c F (hF.congr_inter (isOpen_height J hJ) hyJ
        (Set.ext fun w => and_congr_left fun hw => (hmem w hw).trans (hP.1 w hw).symm))
    · show rowCovector (gridPath p L v) (tangleRows σ) y _ = 1
      rw [show rowCovector (gridPath p L v) (tangleRows σ) y = rowCovector B (tangleRows σ) (z y)
        by simp only [rowCovector, hrow]]
      rw [show unitTangent (chartFamily B σ.M) (rowCovector B (tangleRows σ)) (z y) =
        P.speed i • ez from tv] at h1
      exact h1
  · rw [← tν]
    simp only [readFraming, rowFraming, hrow]

/-- Along every path that keeps next to the ends below and above, a family has the same ends. -/
theorem isEnded_gridPath (hI : σ.I = constGrid endedGrid l)
    (hD : IsPathChart σ.I (gridPath p L v))
    (h₀ : ∀ u, ∀ t ∈ Ioo (-1 : ℝ) (1 / 4), L (u, t) ∈ Ioo (-1 : ℝ) (1 / 4))
    (h₁ : ∀ u, ∀ t ∈ Ioo (3 / 4 : ℝ) 2, L (u, t) ∈ Ioo (3 / 4 : ℝ) 2)
    {a b : ℕ} {P₀ : PointConfig a} {P₁ : PointConfig b}
    (hM : IsEnded (chartFamily (gridPath p Prod.snd fun _ => 1) σ.M)
      (readTangent σ (gridPath p Prod.snd fun _ => 1))
      (readFraming σ (gridPath p Prod.snd fun _ => 1)) P₀ P₁) :
    IsEnded (chartFamily (gridPath p L v) σ.M) (readTangent σ (gridPath p L v))
      (readFraming σ (gridPath p L v)) P₀ P₁ :=
  ⟨(isNormalRows_tangleRows σ).isRawFamily hD rfl,
    isAlong_gridPath hI hD isOpen_Ioo (Ioo_subset_Ioo le_rfl (by norm_num)) h₀ hM.along₀,
    isAlong_gridPath hI hD isOpen_Ioo (Ioo_subset_Ioo (by norm_num) le_rfl) h₁ hM.along₁⟩

variable {a b : ℕ} {P₀ : PointConfig a} {P₁ : PointConfig b} {S₀ : Straightening P₀}
  {S₁ : Straightening P₁} {f : FramedHom S₀.word S₁.word}

/-- **The class between the two standard intervals** is the class of the curves in the box. -/
theorem JoinsPlaces.of_gridPath (hI : σ.I = constGrid endedGrid l)
    (hf : IsEndsClass (chartFamily (gridPath p Prod.snd fun _ => 1) σ.M)
      (readTangent σ (gridPath p Prod.snd fun _ => 1))
      (readFraming σ (gridPath p Prod.snd fun _ => 1)) S₀ S₁ 0 f) :
    JoinsPlaces σ p p 0 1 S₀ S₁ f := by
  set st := Real.smoothTransition
  set c := step (fun _ => 8) fun _ => 9 / 2
  have hw := isWindow_climb
  let rate : ℝ × ℝ → ℝ := fun z => 2 * fderiv ℝ c z (0, 1)
  let L : ℝ × ℝ → ℝ := fun z => (1 - st z.1) * gridClimb z + st z.1 * z.2
  let v : ℝ × ℝ → ℝ := fun z => (1 - st z.1) * rate z + st z.1
  have hst : ∀ u, 0 ≤ st u ∧ 0 ≤ 1 - st u := fun u =>
    ⟨Real.smoothTransition.nonneg u, sub_nonneg.2 (Real.smoothTransition.le_one u)⟩
  have hst0 : st 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hst1 : st 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hc : ∀ z, c z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hlow : ∀ u t, t ≤ 1 / 4 → gridClimb (u, t) = -1 / 2 := fun u t ht => by
    simp [gridClimb, (hw.step_before ht).2]
  have hhigh : ∀ u t, 3 / 4 ≤ t → gridClimb (u, t) = 3 / 2 := fun u t ht => by
    simp [gridClimb, (hw.step_after ht).2]
    norm_num
  have hgc : ContDiff ℝ ∞ gridClimb := contDiff_const.add (contDiff_const.mul hw.smooth_step.1)
  have hs : ContDiff ℝ ∞ fun z : ℝ × ℝ => st z.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hL : ContDiff ℝ ∞ L := ((contDiff_const.sub hs).mul hgc).add (hs.mul contDiff_snd)
  have hv : Continuous v := ((continuous_const.sub hs.continuous).mul (continuous_const.mul
    ((hw.smooth_step.1.continuous_fderiv (by simp)).clm_apply continuous_const))).add hs.continuous
  have hd : ∀ u t, fderiv ℝ L (u, t) (0, 1) = v (u, t) := fun u t => by
    have key : ∀ F : ℝ × ℝ → ℝ, ContDiff ℝ ∞ F →
        HasDerivAt (fun t => F (u, t)) (fderiv ℝ F (u, t) (0, 1)) t := fun F hF =>
      (hF.differentiable (by simp) (u, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))
    refine (key L hL).unique ?_
    simpa [L, v, rate, gridClimb, Pi.add_def] using
      ((((key c hw.smooth_step.1).const_mul 2).const_add (-1 / 2)).const_mul (1 - st u)).add
        ((hasDerivAt_id t).const_mul (st u))
  -- every intermediate level keeps below, above and between
  have h₀ : ∀ u, ∀ t ∈ Ioo (-1 : ℝ) (1 / 4), L (u, t) ∈ Ioo (-1 : ℝ) (1 / 4) := fun u t ht => by
    simp only [L, hlow u t ht.2.le]
    exact convex_Ioo (-1 : ℝ) (1 / 4) (by norm_num) ht (hst u).2 (hst u).1 (sub_add_cancel 1 _)
  have h₁ : ∀ u, ∀ t ∈ Ioo (3 / 4 : ℝ) 2, L (u, t) ∈ Ioo (3 / 4 : ℝ) 2 := fun u t ht => by
    simp only [L, hhigh u t ht.1.le]
    exact convex_Ioo (3 / 4 : ℝ) 2 (by norm_num) ht (hst u).2 (hst u).1 (sub_add_cancel 1 _)
  have hD : IsPathChart σ.I (gridPath p L v) := by
    rw [hI]
    refine isPathChart_gridPath p hL hv fun u t ht => ⟨?_, ?_, fun ht' => ?_⟩
    · simp only [L]
      exact convex_Ioo (-1 : ℝ) 2 ⟨by simp only [gridClimb]; linarith [(hc (u, t)).1],
        by simp only [gridClimb]; linarith [(hc (u, t)).2]⟩ ht (hst u).2 (hst u).1
        (sub_add_cancel 1 _)
    · have hnn : 0 ≤ rate (u, t) := by
        show 0 ≤ 2 * fderiv ℝ (step _ _) (u, t) (0, 1)
        rw [hw.smooth_step.2]
        exact mul_nonneg zero_le_two (mul_nonneg (Real.deriv_smoothTransition_nonneg _)
          (by norm_num))
      by_cases hz : v (u, t) = 0
      · refine .inr ⟨hz, ?_⟩
        have hs0 : st u = 0 := by
          simp only [v] at hz
          nlinarith [hst u, mul_nonneg (hst u).2 hnn]
        have hr0 : rate (u, t) = 0 := by simpa [v, hs0] using hz
        have : lineTime (fun _ => 8) (fun _ => 9 / 2) (u, t) ≤ 0 ∨
            1 ≤ lineTime (fun _ => 8) (fun _ => 9 / 2) (u, t) := by
          by_contra hne
          rw [not_or, not_le, not_le] at hne
          simp [rate, c, hw.smooth_step.2,
            (Real.deriv_smoothTransition_pos hne.1 hne.2).ne'] at hr0
        simp only [L, hs0, sub_zero, one_mul, zero_mul, add_zero, gridClimb, step]
        rcases this with h | h
        · norm_num [Real.smoothTransition.zero_of_nonpos h]
        · norm_num [Real.smoothTransition.one_of_one_le h]
      · refine .inl ⟨lt_of_le_of_ne ?_ (Ne.symm hz), hd u t⟩
        exact add_nonneg (mul_nonneg (hst u).2 hnn) (hst u).1
    · rcases not_and_or.1 ht' with h | h
      · intro hm
        simp only [L, hlow u t (by linarith [not_lt.1 h])] at hm
        nlinarith [hm.1, hst u, not_lt.1 h]
      · intro hm
        simp only [L, hhigh u t (by linarith [not_lt.1 h])] at hm
        nlinarith [hm.2, hst u, not_lt.1 h]
  obtain ⟨g, hg⟩ := (isEnded_gridPath hI hD h₀ h₁ hf.1).exists_isEndsClass S₀ S₁
    (u := 0) (by simp)
  -- where the level does not depend on the parameter it is a member of the deformation
  have hsame : ∀ {L' v' : ℝ × ℝ → ℝ}, IsPathChart σ.I (gridPath p L' v') → ∀ s : ℝ,
      (∀ w t, L' (w, t) = L (s, t) ∧ v' (w, t) = v (s, t)) → ∀ x : EuclideanThree,
      ((x, s) ∈ chartFamily (gridPath p L v) σ.M ↔
          (x, (0 : ℝ)) ∈ chartFamily (gridPath p L' v') σ.M) ∧
        ((x, s) ∈ chartFamily (gridPath p L v) σ.M →
          readTangent σ (gridPath p L' v') (x, 0) = readTangent σ (gridPath p L v) (x, s) ∧
            readFraming σ (gridPath p L' v') (x, 0) = readFraming σ (gridPath p L v) (x, s)) := by
    intro L' v' hD' s h x
    obtain ⟨hm, hfl⟩ := (isNormalRows_tangleRows σ).rowFields_congr hD hD' rfl
      (g := fun _ => s) isOpen_univ (x := x) (u := (0 : ℝ)) (fun y w _ => by
        rw [boxTotal_gridPath, boxTotal_gridPath, pathFactor_gridPath, pathFactor_gridPath,
          paramHeight_apply, paramHeight_apply]
        simp only [(h w (y 2)).1, (h w (y 2)).2]
        exact ⟨trivial, trivial⟩) (mem_univ _)
    exact ⟨hm.symm, fun hx => hfl (hm.2 hx)⟩
  have hB : IsPathChart σ.I (gridPath p Prod.snd fun _ => 1) := hI ▸ isPathChart_gridPath_snd p
  have hend := hsame hB 1 fun w t => by simp [L, v, hst1]
  have hg1 : IsEndsClass _ _ _ S₀ S₁ 0 g := hg.of_family.congr_mod hf.1 (fun x _ => (hend x).1)
    (fun x hx _ => ⟨1, one_pos, by rw [one_smul]; exact ((hend x).2 hx).1⟩)
    fun x hx _ => ⟨0, by rw [zero_smul, add_zero]; exact ((hend x).2 hx).2⟩
  obtain rfl : f = g := hf.unique hg1
  have hR : IsReading σ.I (placeSweep σ.I p p 0 1) := isReading_placeSweep (by simp)
  refine ⟨hR, ?_⟩
  have hpath := hR.toIsPathChart
  rw [hI, placeSweep_endedGrid] at hpath ⊢
  have hstart := hsame (hI ▸ hpath) 0 fun w t => by
    simp [L, v, rate, hst0, c, gridClimb, step, lineTime, hw.smooth_step.2]
  have hE := isEnded_gridPath hI (hI ▸ hpath)
    (fun u t ht => by rw [hlow u t ht.2.le]; norm_num)
    (fun u t ht => by rw [hhigh u t ht.1.le]; norm_num) hf.1
  exact hg.congr_mod hE (fun x _ => (hstart x).1)
    (fun x hx _ => ⟨1, one_pos, by rw [one_smul]; exact ((hstart x).2 hx).1⟩)
    fun x hx _ => ⟨0, by rw [zero_smul, add_zero]; exact ((hstart x).2 hx).2⟩

/-- Reading along the standard path, at the first end of the parameters, is reading at unit
speed at that point. -/
theorem JoinsPlaces.of_boxChart {τ : OrientedTangSimplex (fun _ => 1) 1}
    (hI : τ.I = constGrid endedGrid 1)
    (hf : IsEndsClass (chartFamily boxChart τ.M) (readTangent τ boxChart) (readFraming τ boxChart)
      S₀ S₁ 0 f) : JoinsPlaces τ (ExtSimplex.vertex 0) (ExtSimplex.vertex 0) 0 1 S₀ S₁ f := by
  rw [show ExtSimplex.vertex (0 : Fin 2) = intervalPoint 0 from ExtSimplex.ext (funext fun i => by
    fin_cases i <;> simp [intervalPoint, ExtSimplex.vertex])]
  have hD : IsPathChart τ.I boxChart := hI ▸ isPathChart_boxChart
  have hB : IsPathChart τ.I (gridPath (intervalPoint 0) Prod.snd fun _ => 1) :=
    hI ▸ isPathChart_gridPath_snd _
  have key := fun (x : EuclideanThree) (w : ℝ) =>
    (isNormalRows_tangleRows τ).rowFields_congr hD hB rfl (g := fun _ => 0) isOpen_univ
      (x := x) (u := w) (fun _ _ _ => ⟨rfl, rfl⟩) (mem_univ _)
  have along : ∀ {m : ℕ} {P : PointConfig m} {J : Set ℝ},
      P.IsAlong J (chartFamily boxChart τ.M) (readTangent τ boxChart) (readFraming τ boxChart) →
      P.IsAlong J (chartFamily (gridPath (intervalPoint 0) Prod.snd fun _ => 1) τ.M)
        (readTangent τ (gridPath (intervalPoint 0) Prod.snd fun _ => 1))
        (readFraming τ (gridPath (intervalPoint 0) Prod.snd fun _ => 1)) := by
    intro m P J hP
    refine ⟨fun ⟨x, w⟩ hy => (key x w).1.trans (hP.1 (x, 0) hy), fun ⟨x, w⟩ hy hh i hi => ?_⟩
    obtain ⟨e1, e2⟩ := hP.2 (x, 0) ((key x w).1.1 hy) hh i hi
    exact ⟨(((key x w).2 hy).1).trans e1, (((key x w).2 hy).2).trans e2⟩
  refine JoinsPlaces.of_gridPath hI (hf.congr_mod
    ⟨(isNormalRows_tangleRows τ).isRawFamily hB rfl, along hf.1.along₀, along hf.1.along₁⟩
    (fun x _ => (key x 0).1.symm) (fun x hx _ => ⟨1, one_pos, ?_⟩) fun x hx _ => ⟨0, ?_⟩)
  · rw [one_smul]
    exact ((key x 0).2 ((key x 0).1.2 hx)).1
  · rw [zero_smul, add_zero]
    exact ((key x 0).2 ((key x 0).1.2 hx)).2

section Change

variable {k k' : Fin 3 → ℕ} {m : ℕ}

/-- A configuration of a family at an image place is one of the pullback. -/
theorem HasConfig.to_spatial {σ : OrientedTangSimplex k l} {g : Fin (m + 1) → Fin (l + 1)}
    {q : ExtSimplex m} {i : Fin (k 2 + 1)} (h : HasConfig σ (ExtSimplex.map g q) i P₀) :
    HasConfig (σ.spatial g) q i P₀ := by
  set D := restAt (σ.spatial g).I q i
  have hr : ∀ y ∈ chartFamily ((D.rest (0, 0)).push g) σ.M,
      chartRow (D.rest (0, 0)) (tangleRows (σ.spatial g)) y =
        chartRow ((D.rest (0, 0)).push g) (tangleRows σ) y := fun y hy => by
    funext j a
    show tangleRows (σ.spatial g) (boxTotal (D.rest (0, 0)) y) j a *
      pathFactor (D.rest (0, 0)) y a = _
    rw [tangleRows_spatial g σ (show Total.map g (boxTotal (D.rest (0, 0)) y) ∈ σ.M from hy.1)]
    rfl
  have he := readFields_congr (σ := σ) (σ' := σ.spatial g) (D := (D.rest (0, 0)).push g) rfl hr
  have h' : IsEndOf σ ((restAt (σ.spatial g).I q i).push g) (0, 0) P₀ := h
  refine ⟨h'.1, fun y hy hh a ha => ?_⟩
  rw [(he y hy).1, (he y hy).2]
  exact h'.2 y hy hh a ha

variable {A B n : SimplexCategory} {τ : OrientedTangSimplex (columnLevel A B n) l}
  {x y : OrientedTangSimplex (columnLevel A B ⦋0⦌) 0}

/-- At a vertex of the level `0` straightened configurations are joined to the chosen one by
inverse classes. -/
theorem exists_changeIso (hP : HasConfig x (ExtSimplex.vertex 0) 0 P₀) (S : Straightening P₀) :
    ∃ c : endWord x ≅ (S.word : FT),
      JoinsPlaces x (ExtSimplex.vertex 0) (ExtSimplex.vertex 0) 0 0 (endData x).straightening S
          c.hom ∧
        JoinsPlaces x (ExtSimplex.vertex 0) (ExtSimplex.vertex 0) 0 0 S (endData x).straightening
          c.inv := by
  obtain ⟨c, hc⟩ := (endData x).hasConfig.exists_joinsPlaces le_rfl hP (endData x).straightening S
  obtain ⟨d, hd⟩ := hP.exists_joinsPlaces le_rfl (endData x).hasConfig S (endData x).straightening
  exact ⟨⟨c, d, (hc.comp le_rfl le_rfl hd).eq_strands, (hd.comp le_rfl le_rfl hc).eq_strands⟩,
    hc, hd⟩

/-- From the chosen word of a vertex to that of a straightening of its configuration. -/
def changeIso (hP : HasConfig x (ExtSimplex.vertex 0) 0 P₀) (S : Straightening P₀) :
    endWord x ≅ (S.word : FT) :=
  (exists_changeIso hP S).choose

/-- Classes at a vertex are classes at its places. -/
theorem JoinsPlaces.of_placeVertex {v : Fin (l + 1)} {i : Fin (n.len + 1)} {S : Straightening P₀}
    {T : Straightening P₁} {c : FramedHom S.word T.word}
    (h : JoinsPlaces (Ribbon.placeVertex τ v i) (ExtSimplex.vertex 0) (ExtSimplex.vertex 0) 0 0
      S T c) :
    JoinsPlaces τ (ExtSimplex.vertex v) (ExtSimplex.vertex v) i i S T c := by
  have h' := JoinsPlaces.of_spatial (h.of_reindex (keepsFrame_heightSelect _) le_rfl)
  rwa [ExtSimplex.map_vertex] at h'

/-- **Changing the data.**  A class between straightened configurations at two places, conjugated
by the isomorphisms of the two vertices, is the class between their chosen data. -/
theorem IsPlaceHom.change {v w : Fin (l + 1)} {i j : Fin (n.len + 1)}
    (hx : Ribbon.placeVertex τ v i = x) (hy : Ribbon.placeVertex τ w j = y) (hij : i ≤ j)
    (hP : HasConfig x (ExtSimplex.vertex 0) 0 P₀) (hQ : HasConfig y (ExtSimplex.vertex 0) 0 P₁)
    (hf : JoinsPlaces τ (ExtSimplex.vertex v) (ExtSimplex.vertex w) i j S₀ S₁ f) :
    IsPlaceHom τ v w i j x y ((changeIso hP S₀).hom ≫ f ≫ (changeIso hQ S₁).inv) := by
  subst hx hy
  exact ⟨rfl, rfl, hij, (exists_changeIso hP S₀).choose_spec.1.of_placeVertex.comp le_rfl hij
    (hf.comp hij le_rfl (exists_changeIso hQ S₁).choose_spec.2.of_placeVertex)⟩

end Change

end HigherFusion.Ribbon
