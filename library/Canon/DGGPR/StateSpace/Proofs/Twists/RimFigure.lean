/-
The turn in a hole seen on the sliding feet of a closing.
-/
import Canon.DGGPR.StateSpace.Proofs.Twists.TurnedTrack
import Canon.DefectTQFT.Proofs.RT.Handlebody.Rim.TurnedLink

/-!
# The sliding feet turned in a hole

The turn in a hole meets the sliding feet only in the front foot of that hole, late in the slide.
It fixes that ribbon and rotates its framing once.  So the turned slide is, in the coordinates of
the slide, the slide with a full turn of that framing, with a positive scale given by the rate of
descent of the foot.

## Main definitions

* `FieldTheoryResults.DGGPR.slideTurnScale`, `FieldTheoryResults.DGGPR.rimPhase`: scale and time of the turn in the
  coordinates of the slide.

## Main results

* `FieldTheoryResults.DGGPR.rimTurn_eventuallyEq_of_slide`: the turn is trivial on the other feet.
* `FieldTheoryResults.DGGPR.map_rimTurn_slideLanes`: the turned slide.
-/

open scoped ContDiff Topology
open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open DGGPR.StateSpace.Handlebody (solid)
open DefectTQFT.HandlebodyModel
open LatticeConjectures.Skein.LabelledLanes

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

/-- Curves carried by two maps that agree along them, with framings that correspond, sweep out
one figure. -/
theorem curveFigureOn_map_congr {C : Type u} [Category.{v} C] {F G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {γ ν ν' : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (σ : ℝ) (X : C)
    (h : ∀ s ∈ I, F (γ s) = G (γ s) ∧
      fderiv ℝ F (γ s) (deriv γ s) = fderiv ℝ G (γ s) (deriv γ s) ∧ ∃ α > (0 : ℝ), ∃ β : ℝ,
        fderiv ℝ F (γ s) (ν s) =
          α • fderiv ℝ G (γ s) (ν' s) + β • fderiv ℝ G (γ s) (deriv γ s)) :
    (curveFigureOn I γ ν σ X).map F = (curveFigureOn I γ ν' σ X).map G := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (by simp [Figure.map, curveFigureOn])
  · rintro ⟨_, ⟨s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    obtain ⟨e, ev, α, hα, β, en⟩ := h s hs
    refine ⟨_, ⟨s, hs, a, ha, b * α, mul_pos hb hα, b * β + c, rfl⟩, ?_⟩
    simp only [map_add, map_smul, e, ev, en, smul_add, smul_smul, add_smul, ← add_assoc]
  · rintro ⟨_, ⟨s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    obtain ⟨e, ev, α, hα, β, en⟩ := h s hs
    refine ⟨_, ⟨s, hs, a, ha, b / α, div_pos hb hα, c - b / α * β, rfl⟩, ?_⟩
    simp only [map_add, map_smul, e, ev, en, smul_add, smul_smul, div_mul_cancel₀ _ hα.ne']
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    dsimp only
    module

variable {g : ℕ} (j : Fin (g + 1))

/-- The parameter of the window at a time of the slide. -/
def rimPhase (j : ℕ) (t : ℝ) : ℝ :=
  (t - rimStart j) / rimRate j - 2

theorem rimTime_eq (j : ℕ) (h : ℝ) : rimTime j h = rimStart j + rimRate j * (h + 2) := by
  rw [rimTime, rimRate]
  ring

theorem rimTime_rimPhase (j : ℕ) (t : ℝ) : rimTime j (rimPhase j t) = t := by
  have h := (rimRate_pos j).ne'
  rw [rimTime_eq, rimPhase]
  field_simp
  ring

theorem rimPhase_rimTime (j : ℕ) (h : ℝ) : rimPhase j (rimTime j h) = h := by
  have hk := (rimRate_pos j).ne'
  rw [rimTime_eq, rimPhase]
  field_simp
  ring

theorem strictMono_rimTime (j : ℕ) : StrictMono (rimTime j) :=
  strictMono_of_deriv_pos fun h => (hasDerivAt_rimTime j h).deriv ▸ rimRate_pos j

/-- A share that is one in the middle of the window and vanishes outside it. -/
def rimShare (j : ℕ) (t : ℝ) : ℝ :=
  smoothStep (rimTime j (-1)) (rimTime j 0) t * (1 - smoothStep (rimTime j 1) (rimTime j 2) t)

/-- The rate of descent of the front foot, made positive outside the window. -/
def rimDescent (j : ℕ) (t : ℝ) : ℝ :=
  rimShare j t * -(((j : ℝ) + 3 / 2) * deriv stepOut t) + (1 - rimShare j t)

/-- The scale of the turn in the coordinates of the slide. -/
def slideTurnScale (g j : ℕ) (t : ℝ) : ℝ :=
  3 / 8 * (4 * g + 12) / ((6 * g + 12) * rimDescent j t)

theorem deriv_rimHeight_eq (j : ℕ) (h : ℝ) :
    deriv (rimHeight j) h = ((j : ℝ) + 3 / 2) * (deriv stepOut (rimTime j h) * rimRate j) := by
  have h1 := contDiff_smoothStep (1 / 20) (3 / 10)
  have h2 := contDiff_smoothStep (23 / 25) (49 / 50)
  exact ((((h1.mul (contDiff_const.sub h2)).differentiable (by simp) _).hasDerivAt.comp h
    (hasDerivAt_rimTime j h)).const_mul ((j : ℝ) + 3 / 2)).deriv

theorem descent_pos {j : ℕ} {h : ℝ} (hh : h ∈ Ioo (-2 : ℝ) 3) :
    0 < -(((j : ℝ) + 3 / 2) * deriv stepOut (rimTime j h)) := by
  have := deriv_rimHeight_neg (j := j) hh
  rw [deriv_rimHeight_eq] at this
  nlinarith [rimRate_pos j]

theorem rimDescent_pos (j : ℕ) (t : ℝ) : 0 < rimDescent j t := by
  have h0 : 0 ≤ rimShare j t :=
    mul_nonneg (smoothStep_nonneg _ _ _) (sub_nonneg.2 (smoothStep_le_one _ _ _))
  have h1 : rimShare j t ≤ 1 :=
    mul_le_one₀ (smoothStep_le_one _ _ _) (sub_nonneg.2 (smoothStep_le_one _ _ _))
      (sub_le_self _ (smoothStep_nonneg _ _ _))
  rcases h0.eq_or_lt with hs | hs
  · simp [rimDescent, ← hs]
  have hlo : rimTime j (-1) < t := by
    by_contra! hle
    simp [rimShare,
      smoothStep_of_le (strictMono_rimTime j (show (-1 : ℝ) < 0 by norm_num)) hle] at hs
  have hhi : t < rimTime j 2 := by
    by_contra! hle
    simp [rimShare,
      smoothStep_of_ge (strictMono_rimTime j (show (1 : ℝ) < 2 by norm_num)) hle] at hs
  rw [← rimTime_rimPhase j t] at hlo hhi
  have hp := descent_pos (j := j) (h := rimPhase j t)
    ⟨by linarith [(strictMono_rimTime j).lt_iff_lt.1 hlo],
      by linarith [(strictMono_rimTime j).lt_iff_lt.1 hhi]⟩
  rw [rimTime_rimPhase] at hp
  unfold rimDescent
  nlinarith [mul_pos hs hp]

theorem contDiff_rimDescent (j : ℕ) : ContDiff ℝ ∞ (rimDescent j) := by
  have h1 := contDiff_smoothStep (1 / 20) (3 / 10)
  have h2 := contDiff_smoothStep (23 / 25) (49 / 50)
  have hd : ContDiff ℝ ∞ (deriv stepOut) :=
    (contDiff_infty_iff_deriv.1 (h1.mul (contDiff_const.sub h2))).2
  have hs : ContDiff ℝ ∞ (rimShare j) :=
    (contDiff_smoothStep _ _).mul (contDiff_const.sub (contDiff_smoothStep _ _))
  exact (hs.mul (contDiff_const.mul hd).neg).add (contDiff_const.sub hs)

/-- **The turn of the front foot in the coordinates of the slide.** -/
theorem isTurning_rimPhase (g j : ℕ) :
    IsTurning (slideTurnScale g j) fun t => rimAngle (rimPhase j t) := by
  have hk := rimRate_pos j
  have hr : rimTime j 0 ∈ Ioo (23 / 25 : ℝ) (49 / 50) := rimTime_mem ⟨by norm_num, by norm_num⟩
  have hr' : rimTime j 1 ∈ Ioo (23 / 25 : ℝ) (49 / 50) := rimTime_mem ⟨by norm_num, by norm_num⟩
  have hp : ∀ t, (t ≤ 1 / 100 → rimAngle (rimPhase j t) = 0) ∧
      (1 - 1 / 100 ≤ t → rimAngle (rimPhase j t) = 2 * Real.pi) := fun t => by
    refine ⟨fun ht => ?_, fun ht => ?_⟩
    · have h := (strictMono_rimTime j).le_iff_le.1
        (show rimTime j (rimPhase j t) ≤ rimTime j 0 by rw [rimTime_rimPhase]; linarith [hr.1])
      rw [rimAngle, smoothStep_of_le (by norm_num) (by linarith), mul_zero]
    · have h := (strictMono_rimTime j).le_iff_le.1
        (show rimTime j 1 ≤ rimTime j (rimPhase j t) by rw [rimTime_rimPhase]; linarith [hr'.2])
      rw [rimAngle, smoothStep_of_ge (by norm_num) (by linarith), mul_one]
  have hφ : ContDiff ℝ ∞ fun t => rimAngle (rimPhase j t) :=
    contDiff_rimAngle.comp (((contDiff_id.sub contDiff_const).div_const _).sub contDiff_const)
  refine ⟨contDiff_const.div (contDiff_const.mul (contDiff_rimDescent j)) fun t =>
      (mul_pos (by positivity) (rimDescent_pos j t)).ne', fun t =>
      div_pos (by positivity) (mul_pos (by positivity) (rimDescent_pos j t)),
    ⟨hφ, 1 / 100, by norm_num, fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩,
    (hp 0).1 (by norm_num), (hp 1).2 (by norm_num)⟩
  · exact ⟨((hp t).1 ht).trans ((hp 0).1 (by norm_num)).symm, by simp [(hp t).1 ht]⟩
  · exact ⟨((hp t).2 ht).trans ((hp 1).2 (by norm_num)).symm, by simp [(hp t).2 ht]⟩

/-- **The turn in a hole is trivial on the other sliding feet**, and on the front foot of the hole
outside the times of the turn. -/
theorem rimTurn_eventuallyEq_of_slide {x : HoleFoot} (hx : x.1 = .back ∨ x.1 = .front)
    (hxj : x.2 < g + 1) {t : ℝ}
    (ht : ¬(x = (Foot.front, (j : ℕ)) ∧ t ∈ rimTime j '' Icc (4 / 9) (5 / 9))) :
    rimTurn g j (-rimAngle) =ᶠ[𝓝 (slideCurve g x t)] id := by
  by_cases hK : (slideCurve g x t).2.2 ∈ rimHeight j '' Icc (4 / 9) (5 / 9)
  swap
  · exact rimTurn_eventuallyEq_id (fun _ => neg_rimAngle_int) hK
  obtain ⟨h', hh', e⟩ := hK
  have hh : h' ∈ Ioo (-2 : ℝ) 3 := ⟨by linarith [hh'.1], by linarith [hh'.2]⟩
  have hw : (slideCurve g x t).2.2 ∈ rimWindow j := ⟨h', hh, e⟩
  rcases le_or_gt (Complex.normSq (rimReading j (slideCurve g x t))) (3 / 2) with hn | hn
  · exfalso
    obtain ⟨rfl, h, hmem, rfl⟩ := slide_mem_window hx hxj hw hn
    have e' := congrArg (fun p => p.2.2) (deriv_slideCurve (g := g) (j := j) hmem).1
    obtain rfl : h' = h := strictAntiOn_rimHeight.injOn hh hmem (e.trans (e'.trans (by
      simp [rimCentre])))
    exact ht ⟨rfl, h', hh', rfl⟩
  · have hb := (rimWindow_bounds hw).2
    have hc : ContinuousAt (fun x : ℝ × ℝ × ℝ =>
        rimRadiusSq g x.2.2 - Complex.normSq (rimReading j x)) (slideCurve g x t) :=
      ((contDiffAt_rimRadiusSq hb).continuousAt.comp (f := fun x : ℝ × ℝ × ℝ => x.2.2)
        (by fun_prop)).sub (Complex.continuous_normSq.comp continuous_rimReading).continuousAt
    filter_upwards [hc.eventually (eventually_lt_nhds
      (show rimRadiusSq g (slideCurve g x t).2.2 -
          Complex.normSq (rimReading j (slideCurve g x t)) < 0 by
        linarith [(rimRadiusSq_mem (g := g) hb).2]))] with x hx
    exact rimTurn_of_far (Or.inr (by linarith))

theorem fderiv_slideSpace (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (slideSpace g) p v =
      ((6 * (g : ℝ) + 12) * v.2.1, 3 / 8 * v.2.2, (4 * (g : ℝ) + 12) * v.1) := by
  have e : slideSpace g = fun q : ℝ × ℝ × ℝ =>
      ((6 * (g : ℝ) + 12) * q.2.1 - (3 * g + 15 / 2), 3 / 8 * q.2.2 - 6 / 5,
        (4 * (g : ℝ) + 12) * q.1 - (2 * g + 6)) := by
    funext q
    simp only [slideSpace, closeMap, layerMap, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  have h1 := (((hasFDerivAt_fst (𝕜 := ℝ) (p := p.2)).comp p
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).const_mul (6 * (g : ℝ) + 12)).sub_const
      (3 * (g : ℝ) + 15 / 2)
  have h2 := (((hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)).comp p
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).const_mul (3 / 8 : ℝ)).sub_const (6 / 5 : ℝ)
  have h3 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (4 * (g : ℝ) + 12)).sub_const
    (2 * (g : ℝ) + 6)
  rw [((h1.prodMk (h2.prodMk h3)).congr_of_eventuallyEq (f₁ := slideSpace g)
    (Eventually.of_forall fun q => congrFun e q)).fderiv]
  rfl

variable {C : Type u} [Category.{v} C]

/-- **The slide turned in a hole**: in its own coordinates the framing of the front foot of that
hole makes one turn, and nothing else changes. -/
theorem map_rimTurn_slideLanes {l : List HoleFoot} (hl : ∀ x ∈ l, x.2 < g + 1) (hnd : l.Nodup)
    (hfeet : ∀ x ∈ l, x.1 = .back ∨ x.1 = .front) (col : Fin l.length → C)
    (dir : Fin l.length → Bool) {i₀ : Fin l.length} (hi₀ : l.get i₀ = (Foot.front, (j : ℕ))) :
    ((slideLanes hl hnd).tracks col dir).figure.map (rimTurn g j (-rimAngle) ∘ slideSpace g) =
      (turnedTracks (slideLanes hl hnd) col dir i₀ (isTurning_rimPhase g j)).figure.map
        (slideSpace g) := by
  rw [MovingPoints.figure_eq_iSup_curveFigure, MovingPoints.figure_eq_iSup_curveFigure,
    Figure.map_iSup, Figure.map_iSup]
  refine iSup_congr fun i => ?_
  set x := l.get i with hx
  set W := (slideLanes hl hnd).tracks col dir
  refine curveFigureOn_map_congr (γ := W.curve i) _ _ fun t _ => ?_
  have hcur : slideSpace g (W.curve i t) = slideCurve g x t := rfl
  have hWd : Differentiable ℝ (W.curve i) := (W.contDiff_curve i).differentiable (by simp)
  have hG : HasDerivAt (fun s => slideSpace g (W.curve i s))
      (fderiv ℝ (slideSpace g) (W.curve i t) (deriv (W.curve i) t)) t :=
    (differentiable_slideSpace _).hasFDerivAt.comp_hasDerivAt t (hWd t).hasDerivAt
  by_cases ht : x = (Foot.front, (j : ℕ)) ∧ t ∈ rimTime j '' Icc (4 / 9) (5 / 9)
  swap
  · have hev := rimTurn_eventuallyEq_of_slide j (hfeet x (l.get_mem i)) (hl x (l.get_mem i)) ht
    rw [← hcur] at hev
    have hcomp : rimTurn g j (-rimAngle) ∘ slideSpace g =ᶠ[𝓝 (W.curve i t)] slideSpace g :=
      (differentiable_slideSpace _).continuousAt.eventually hev
    refine ⟨hcomp.eq_of_nhds, by rw [hcomp.fderiv_eq], 1, one_pos, 0, ?_⟩
    rw [hcomp.fderiv_eq, one_smul, zero_smul, add_zero]
    congr 1
    simp only [W, MovingPoints.normal, turnedTracks, Lanes.tracks]
    split_ifs with hi
    · have hnot : rimPhase j t ∉ Icc (4 / 9 : ℝ) (5 / 9) := fun hm =>
        ht ⟨by rw [hx, hi, hi₀], _, hm, rimTime_rimPhase j t⟩
      obtain ⟨n, hn⟩ := rimAngle_int hnot
      have hsin : Real.sin (n * (2 * Real.pi)) = 0 := by
        simpa using Real.sin_add_int_mul_two_pi 0 n
      simp [turnFrame, hn, Real.cos_int_mul_two_pi, hsin]
    · rfl
  obtain ⟨hxe, h, hh, rfl⟩ := ht
  have hh' : h ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hwin : h ∈ Ioo (-2 : ℝ) 3 := ⟨by linarith [hh'.1], by linarith [hh'.2]⟩
  obtain rfl : i = i₀ := hnd.injective_get (hxe.trans hi₀.symm)
  obtain ⟨hc, hv⟩ := deriv_slideCurve (g := g) (j := j) hwin
  have hcur' : slideSpace g (W.curve i (rimTime j h)) = rimCentre j h := by rw [hcur, hxe, hc]
  have hoff : rimCentre j h ∉ solid g := by
    rw [← linkColumn_centre]
    exact linkColumn_notMem_solid g j ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      by linarith [hh'.1], by linarith [hh'.2]⟩
  have hd : DifferentiableAt ℝ (rimTurn g j (-rimAngle)) (slideSpace g (W.curve i (rimTime j h))) :=
    hcur' ▸ differentiableAt_rimTurn j contDiff_rimAngle.neg (fun _ => neg_rimAngle_int) hoff
  have hvel : fderiv ℝ (slideSpace g) (W.curve i (rimTime j h))
      (deriv (W.curve i) (rimTime j h)) = (rimRate j)⁻¹ • rimVelocity j h := by
    rw [← hv, ← hxe]
    exact hG.deriv.symm
  have hF : ∀ v, fderiv ℝ (rimTurn g j (-rimAngle) ∘ slideSpace g) (W.curve i (rimTime j h)) v =
      fderiv ℝ (rimTurn g j (-rimAngle)) (rimCentre j h)
        (fderiv ℝ (slideSpace g) (W.curve i (rimTime j h)) v) := fun v => by
    rw [fderiv_comp _ hd (differentiable_slideSpace _), ContinuousLinearMap.comp_apply, hcur']
  have hV : ∀ w, fderiv ℝ (rimTurn g j (-rimAngle)) (rimCentre j h) (w • rimVelocity j h) =
      w • rimVelocity j h := fun w => by
    have := fderiv_rimTurn_linkColumn j hh' 0 w
    simp only [zero_mul, zero_div, Prod.mk_zero_zero, add_zero] at this
    exact this
  set K := deriv (rimHeight j) h with hK
  have hKneg := deriv_rimHeight_neg (j := j) hwin
  have hk := rimRate_pos j
  have hK0 : K ≠ 0 := hKneg.ne
  set c : ℝ := -(3 / 8 * rimRate j * (4 * (g : ℝ) + 12)) / K
  refine ⟨by simp only [Function.comp_apply, hcur']; exact rimTurn_rimCentre j _ hwin,
    by rw [hF, hvel, hV], 1, one_pos,
    c * Real.cos (rimAngle h) / (3 / 8) + (4 * (g : ℝ) + 12) / K * rimRate j, ?_⟩
  have hframe : fderiv ℝ (slideSpace g) (W.curve i (rimTime j h))
      (W.normal i (rimTime j h)) =
      ((4 * (g : ℝ) + 12) / K) • rimVelocity j h + (0, c * 100 / 100, 0) := by
    simp only [W, MovingPoints.normal, Lanes.tracks, fderiv_slideSpace, rimVelocity, ← hK, c]
    refine Prod.ext (by simp) (Prod.ext ?_ ?_)
    · simp
      field_simp
      ring
    · simp [hK0]
  have hshare : rimShare j (rimTime j h) = 1 := by
    rw [rimShare, smoothStep_of_ge (strictMono_rimTime j (by norm_num))
        ((strictMono_rimTime j).monotone (by linarith [hh.1])),
      smoothStep_of_le (strictMono_rimTime j (by norm_num))
        ((strictMono_rimTime j).monotone (by linarith [hh.2]))]
    norm_num
  rw [hF, hframe, fderiv_rimTurn_linkColumn j hh', hvel]
  simp only [W, MovingPoints.normal, turnedTracks, if_true, turnFrame,
    rimPhase_rimTime, fderiv_slideSpace, rimVelocity, slideTurnScale, rimDescent, hshare, c,
    hK, deriv_rimHeight_eq]
  have h6 : (6 * (g : ℝ) + 12) ≠ 0 := by positivity
  have hD : deriv stepOut (rimTime j h) ≠ 0 := fun e => by
    simpa [e] using descent_pos (j := (j : ℕ)) hwin
  have hj : (((j : ℕ) : ℝ) + 3 / 2) ≠ 0 := by positivity
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> field_simp <;> ring

end FieldTheoryResults.DGGPR

end
