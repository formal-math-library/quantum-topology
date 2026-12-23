/-
The standard arcs of a bottom-top tangle in the cube, with tubes around them.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Surgery
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.EndDiscs
import Canon.Lemmas.FiniteTypeFoundations.Topology.Stack.StraightPresentation

/-!
# The standard arcs

Arcs under the top pairs and over the bottom pairs of points of the cube, two vertical legs
joined by a half turn, thickened to smooth tubes with the standard end discs.

## Main results

* `FiniteTypeFoundations.standardArc`: the tube around the standard arc of a component.
* `FiniteTypeFoundations.standardArc_of_le`, `standardArc_of_ge`: its ends are straight.
* `FiniteTypeFoundations.standardArc_zero`, `standardArc_one`: its end discs are the standard ones.
* `FiniteTypeFoundations.standardArc_mem_openCube`, `injOn_standardArc`,
  `bijective_fderiv_standardArc`: they are disjoint smoothly embedded tubes in the cube.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ} (a : ArcIndex g f)

namespace ArcIndex

/-- The sign of the height of the face of a component. -/
def height : ArcIndex g f → ℝ
  | .inl _ => 1
  | .inr _ => -1

/-- The first coordinate of the middle of the pair of a component. -/
def midX : ArcIndex g f → ℝ
  | .inl j => 2 * (((j : ℕ) : ℝ) + 1) / ((g : ℝ) + 1) - 1
  | .inr j => 2 * (((j : ℕ) : ℝ) + 1) / ((f : ℝ) + 1) - 1

theorem footWidth_pos : 0 < ArcIndex.footWidth a := by
  cases a <;> exact div_pos one_pos (by positivity)

theorem abs_midX_add_le : |ArcIndex.midX a| + 12 * ArcIndex.footWidth a ≤ 1 := by
  suffices h : ∀ (n : ℕ) (j : Fin n), |2 * (((j : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) - 1| +
      12 * (1 / (6 * ((n : ℝ) + 1))) ≤ 1 by
    cases a with
    | inl j => exact h g j
    | inr j => exact h f j
  intro n j
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have e : 2 * (((j : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) - 1 =
      (2 * ((j : ℕ) : ℝ) + 1 - n) / ((n : ℝ) + 1) := by field_simp; ring
  have e' : 12 * (1 / (6 * ((n : ℝ) + 1))) = 2 / ((n : ℝ) + 1) := by field_simp; ring
  rw [e, e', abs_div, abs_of_pos hn, ← add_div, div_le_one hn]
  have : |2 * ((j : ℕ) : ℝ) + 1 - n| ≤ (n : ℝ) - 1 :=
    abs_le.2 ⟨by linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)], by linarith⟩
  linarith

end ArcIndex

/-- How far a standard arc has turned from its first leg to its second, as a part of the half
turn: `0` until `1 / 6` and `1` from `5 / 6` on. -/
def arcTurning (t : ℝ) : ℝ :=
  smoothTransition ((6 * t - 1) / 4)

/-- How deep the centre of the turn of a standard arc is: `t` on the first leg and `1 - t` on the
second. -/
def arcLevel (t : ℝ) : ℝ :=
  t + arcTurning t * (1 - 2 * t)

open ArcIndex in
/-- The tube around the standard arc of a component, in the plane of the first and third axes:
two vertical legs run at unit speed and joined by a half turn, the disc coordinate moving the
radius and the depth. -/
def standardArc (p : ℝ × ℂ) : Space :=
  !₂[midX a - height a * (12 * footWidth a) * ((1 / 4 + p.2.im / 12) * cos (π * arcTurning p.1)),
    -(p.2.re / 12),
    height a * (1 - (arcLevel p.1 + (1 / 4 + p.2.im / 12) * sin (π * arcTurning p.1)))]

theorem contDiff_arcTurning : ContDiff ℝ ∞ arcTurning :=
  smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _)

theorem contDiff_arcLevel : ContDiff ℝ ∞ arcLevel :=
  contDiff_id.add (contDiff_arcTurning.mul (contDiff_const.sub (contDiff_const.mul contDiff_id)))

theorem monotone_arcTurning : Monotone arcTurning := fun _ _ h =>
  smoothTransition.monotone (by linarith)

theorem arcTurning_mem_Icc (t : ℝ) : arcTurning t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem arcTurning_of_le {t : ℝ} (h : t ≤ 1 / 6) : arcTurning t = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem arcTurning_of_ge {t : ℝ} (h : 5 / 6 ≤ t) : arcTurning t = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem arcTurning_half : arcTurning (1 / 2) = 1 / 2 := by
  rw [arcTurning, show (6 * (1 / 2 : ℝ) - 1) / 4 = 1 / 2 by norm_num, smoothTransition_half]

theorem arcTurning_lt_half {t : ℝ} (h : t < 1 / 2) : arcTurning t < 1 / 2 :=
  smoothTransition_lt_half (by linarith)

theorem half_lt_arcTurning {t : ℝ} (h : 1 / 2 < t) : 1 / 2 < arcTurning t :=
  half_lt_smoothTransition (by linarith)

theorem arcLevel_of_le {t : ℝ} (h : t ≤ 1 / 6) : arcLevel t = t := by
  simp [arcLevel, arcTurning_of_le h]

theorem arcLevel_of_ge {t : ℝ} (h : 5 / 6 ≤ t) : arcLevel t = 1 - t := by
  rw [arcLevel, arcTurning_of_ge h]
  ring

/-- The level is positive between the ends, not positive outside, and at most `1 / 2`. -/
theorem arcLevel_le_half (t : ℝ) : arcLevel t ≤ 1 / 2 := by
  rw [arcLevel]
  rcases lt_trichotomy t (1 / 2) with h | rfl | h
  · nlinarith [arcTurning_lt_half h]
  · norm_num
  · nlinarith [half_lt_arcTurning h]

theorem arcLevel_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < arcLevel t := by
  rw [arcLevel]
  have h := arcTurning_mem_Icc t
  rcases h.1.eq_or_lt with e | e
  · rw [← e]; linarith [ht.1]
  · nlinarith [mul_pos e (sub_pos.2 ht.2), mul_nonneg (sub_nonneg.2 h.2) ht.1.le]

/-- Along each leg the level is strictly monotone. -/
theorem arcLevel_lt_arcLevel {t s : ℝ} (hts : t < s) :
    (s < 1 / 2 → arcLevel t < arcLevel s) ∧ (1 / 2 < t → arcLevel s < arcLevel t) := by
  have hm := monotone_arcTurning hts.le
  constructor <;> intro h <;> rw [arcLevel, arcLevel]
  · nlinarith [mul_nonneg (sub_nonneg.2 hm) (show (0 : ℝ) ≤ 1 - 2 * s by linarith),
      mul_pos (sub_pos.2 hts)
        (show (0 : ℝ) < 1 - 2 * arcTurning t by linarith [arcTurning_lt_half (hts.trans h)])]
  · nlinarith [mul_nonneg (sub_nonneg.2 hm) (show (0 : ℝ) ≤ 2 * s - 1 by linarith),
      mul_pos (sub_pos.2 hts)
        (show (0 : ℝ) < 2 * arcTurning t - 1 by linarith [half_lt_arcTurning h])]

theorem contDiff_standardArc : ContDiff ℝ ∞ (standardArc a) := by
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hθ : ContDiff ℝ ∞ fun p : ℝ × ℂ => arcTurning p.1 := contDiff_arcTurning.comp contDiff_fst
  have hl : ContDiff ℝ ∞ fun p : ℝ × ℂ => arcLevel p.1 := contDiff_arcLevel.comp contDiff_fst
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;>
    simp only [standardArc, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    fun_prop

variable {a}

theorem ArcIndex.endX_eq_midX_add (b : Bool) : ArcIndex.endX a b = ArcIndex.midX a +
    (if b then ArcIndex.height a else -ArcIndex.height a) * (3 * ArcIndex.footWidth a) := by
  cases a <;> cases b <;>
    simp [ArcIndex.endX, ArcIndex.midX, ArcIndex.height, ArcIndex.footWidth, ArcIndex.rightEnd,
      pairPoint] <;> field_simp <;> ring

/-- The first leg is straight, of unit speed. -/
theorem standardArc_of_le {t : ℝ} (ht : t ≤ 1 / 6) (w : ℂ) :
    standardArc a (t, w) = flatEnd a false w + t • inward a := by
  rw [standardArc, flatEnd, inward, ArcIndex.endX_eq_midX_add, arcTurning_of_le ht,
    arcLevel_of_le ht, mul_zero, cos_zero, sin_zero]
  cases a <;>
  · ext i
    fin_cases i <;>
      simp [ArcIndex.height, ArcIndex.rightEnd, ArcIndex.isTop, faceHeight] <;> ring

/-- The second leg is straight, of unit speed. -/
theorem standardArc_of_ge {t : ℝ} (ht : 5 / 6 ≤ t) (w : ℂ) :
    standardArc a (t, w) = flatEnd a true w - (t - 1) • inward a := by
  rw [standardArc, flatEnd, inward, ArcIndex.endX_eq_midX_add, arcTurning_of_ge ht,
    arcLevel_of_ge ht, mul_one, cos_pi, sin_pi]
  cases a <;>
  · ext i
    fin_cases i <;>
      simp [ArcIndex.height, ArcIndex.rightEnd, ArcIndex.isTop, faceHeight] <;> ring

theorem standardArc_zero {w : ℂ} (hw : ‖w‖ ≤ 2) :
    standardArc a (0, w) = (endPoint a false w : Space) := by
  rw [standardArc_of_le (by norm_num), flatEnd_eq a _ (hw.trans (by norm_num)), zero_smul,
    add_zero]

theorem standardArc_one {w : ℂ} (hw : ‖w‖ ≤ 2) :
    standardArc a (1, w) = (endPoint a true w : Space) := by
  rw [standardArc_of_ge (by norm_num), flatEnd_eq a _ (hw.trans (by norm_num)), sub_self,
    zero_smul, sub_zero]

/-- The radius of a point of the tube is positive. -/
theorem standardArc_radius_mem {w : ℂ} (hw : ‖w‖ ≤ 2) :
    1 / 4 + w.im / 12 ∈ Icc (1 / 12 : ℝ) (5 / 12) := by
  have := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  exact ⟨by linarith, by linarith⟩

theorem standardArc_mem_openCube {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    standardArc a (t, w) ∈ openCube := by
  obtain ⟨hR, hR'⟩ := standardArc_radius_mem hw
  have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have hθ := arcTurning_mem_Icc t
  have hs : 0 ≤ sin (π * arcTurning t) :=
    sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hθ.1) (by nlinarith [pi_pos, hθ.2])
  have hs' := sin_le_one (π * arcTurning t)
  have hc := abs_cos_le_one (π * arcTurning t)
  have hl := arcLevel_pos ht
  have hl' := arcLevel_le_half t
  have hx := ArcIndex.abs_midX_add_le a
  have hf := ArcIndex.footWidth_pos a
  have hh : |ArcIndex.height a| = 1 := by cases a <;> simp [ArcIndex.height]
  refine ⟨?_, ?_, ?_⟩
  · show |ArcIndex.midX a - ArcIndex.height a * (12 * ArcIndex.footWidth a) *
      ((1 / 4 + w.im / 12) * cos (π * arcTurning t))| < 1
    refine lt_of_le_of_lt (abs_sub _ _) (lt_of_lt_of_le ?_ hx)
    rw [abs_mul, abs_mul (ArcIndex.height a), hh, one_mul, abs_mul (1 / 4 + w.im / 12),
      abs_of_pos (show (0 : ℝ) < 12 * ArcIndex.footWidth a by linarith),
      abs_of_pos (show (0 : ℝ) < 1 / 4 + w.im / 12 by linarith)]
    have : (1 / 4 + w.im / 12) * |cos (π * arcTurning t)| ≤ 5 / 12 * 1 :=
      mul_le_mul hR' hc (abs_nonneg _) (by norm_num)
    nlinarith
  · show |-(w.re / 12)| < 1
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · show |ArcIndex.height a *
      (1 - (arcLevel t + (1 / 4 + w.im / 12) * sin (π * arcTurning t)))| < 1
    rw [abs_mul, hh, one_mul, abs_lt]
    exact ⟨by nlinarith, by nlinarith⟩

/-- Outside the parameters between the ends, the standard arcs are outside the cube. -/
theorem standardArc_notMem_openCube {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) (w : ℂ) :
    standardArc a (t, w) ∉ openCube := by
  have h : sin (π * arcTurning t) = 0 ∧ arcLevel t ≤ 0 := by
    rcases le_or_gt t 0 with h | h
    · simp [arcTurning_of_le (h.trans (by norm_num)), arcLevel_of_le (h.trans (by norm_num)), h]
    · have h' : 1 ≤ t := not_lt.1 fun h' => ht ⟨h, h'⟩
      simp [arcTurning_of_ge (le_trans (by norm_num) h'),
        arcLevel_of_ge (le_trans (by norm_num) h'), h']
  rintro ⟨-, -, h2⟩
  have h2' : |ArcIndex.height a *
      (1 - (arcLevel t + (1 / 4 + w.im / 12) * sin (π * arcTurning t)))| < 1 := h2
  rw [h.1, abs_mul, show |ArcIndex.height a| = 1 by cases a <;> simp [ArcIndex.height], one_mul,
    abs_lt] at h2'
  linarith [h2'.2, h.2]

/-- The tube of one arc has no double points in its plane. -/
theorem arcPlane_ne {R S t s : ℝ} (hR : 0 < R) (hS : 0 < S) (hts : t < s)
    (hc : R * cos (π * arcTurning t) = S * cos (π * arcTurning s)) :
    arcLevel t + R * sin (π * arcTurning t) ≠ arcLevel s + S * sin (π * arcTurning s) := by
  have hπ := pi_pos
  have ht0 := arcTurning_mem_Icc t
  have hs0 := arcTurning_mem_Icc s
  have hm := monotone_arcTurning hts.le
  have hpos : ∀ x : ℝ, x < 1 / 2 → 0 < cos (π * arcTurning x) := fun x hx =>
    cos_pos_of_mem_Ioo ⟨by nlinarith [(arcTurning_mem_Icc x).1],
      by nlinarith [arcTurning_lt_half hx]⟩
  have hneg : ∀ x : ℝ, 1 / 2 < x → cos (π * arcTurning x) < 0 := fun x hx =>
    cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [half_lt_arcTurning hx])
      (by nlinarith [(arcTurning_mem_Icc x).2])
  have hcs : cos (π * arcTurning s) ≤ cos (π * arcTurning t) :=
    cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hπ.le ht0.1) (mul_le_of_le_one_right hπ.le hs0.2)
      (mul_le_mul_of_nonneg_left hm hπ.le)
  have hsin : ∀ x, 0 ≤ sin (π * arcTurning x) := fun x => sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg hπ.le (arcTurning_mem_Icc x).1) (by nlinarith [(arcTurning_mem_Icc x).2])
  rcases lt_trichotomy t (1 / 2) with h | rfl | h
  · have hs : s < 1 / 2 := by
      by_contra hn
      rcases (not_lt.1 hn).eq_or_lt with rfl | hn
      · rw [arcTurning_half, show π * (1 / 2) = π / 2 by ring, cos_pi_div_two] at hc
        nlinarith [hpos t h]
      · nlinarith [hpos t h, hneg s hn]
    have hRS : R ≤ S := by nlinarith [hpos t h, hpos s hs]
    have hss : sin (π * arcTurning t) ≤ sin (π * arcTurning s) :=
      sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [mul_nonneg hπ.le ht0.1])
        (by nlinarith [arcTurning_lt_half hs])
        (mul_le_mul_of_nonneg_left hm hπ.le)
    exact (add_lt_add_of_lt_of_le ((arcLevel_lt_arcLevel hts).1 hs)
      (mul_le_mul hRS hss (hsin t) hS.le)).ne
  · rw [arcTurning_half, show π * (1 / 2) = π / 2 by ring, cos_pi_div_two] at hc
    nlinarith [hneg s hts]
  · have hRS : S ≤ R := by nlinarith [hneg t h, hneg s (h.trans hts)]
    have hss : sin (π * arcTurning s) ≤ sin (π * arcTurning t) := by
      rw [← sin_pi_sub (π * arcTurning s), ← sin_pi_sub (π * arcTurning t)]
      exact sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [mul_le_of_le_one_right hπ.le hs0.2])
        (by nlinarith [half_lt_arcTurning h])
        (by nlinarith)
    exact (add_lt_add_of_lt_of_le ((arcLevel_lt_arcLevel hts).2 h)
      (mul_le_mul hRS hss (hsin s) hR.le)).ne'

/-- Different pairs are far apart. -/
theorem ArcIndex.eq_of_close {b : ArcIndex g f} (hh : height a = height b) {u v : ℝ}
    (hu : |u| < 1 / 2) (hv : |v| < 1 / 2)
    (h : midX a + 12 * footWidth a * u = midX b + 12 * footWidth b * v) : a = b := by
  have key : ∀ (n : ℕ) (i j : Fin n), 2 * (((i : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) - 1 +
      12 * (1 / (6 * ((n : ℝ) + 1))) * u = 2 * (((j : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) - 1 +
      12 * (1 / (6 * ((n : ℝ) + 1))) * v → i = j := fun n i j e => by
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have e' : ((i : ℕ) : ℝ) + u = ((j : ℕ) : ℝ) + v := by
      field_simp at e
      linarith
    have h1 := abs_lt.1 hu
    have h2 := abs_lt.1 hv
    have hi : ((i : ℕ) : ℝ) < (j : ℕ) + 1 := by linarith
    have hj : ((j : ℕ) : ℝ) < (i : ℕ) + 1 := by linarith
    refine Fin.ext (le_antisymm ?_ ?_) <;> apply Nat.lt_succ_iff.1
    · exact_mod_cast hi
    · exact_mod_cast hj
  rcases a with i | i <;> rcases b with j | j <;> simp only [height] at hh
  · exact congrArg _ (key g i j h)
  · norm_num at hh
  · norm_num at hh
  · exact congrArg _ (key f i j h)

theorem injOn_standardArc : InjOn (fun p : ArcIndex g f × ℝ × ℂ => standardArc p.1 p.2)
    {p | p.2.1 ∈ Ioo (-(1 / 2) : ℝ) (3 / 2) ∧ ‖p.2.2‖ ≤ 2} := by
  rintro ⟨a, t, w⟩ ⟨-, hw⟩ ⟨b, s, v⟩ ⟨-, hv⟩ e
  simp only at hw hv e
  obtain ⟨hR, hR'⟩ := standardArc_radius_mem hw
  obtain ⟨hS, hS'⟩ := standardArc_radius_mem hv
  set R := 1 / 4 + w.im / 12 with hRd
  set S := 1 / 4 + v.im / 12 with hSd
  have e0 := congrArg (fun q : Space => q 0) e
  have e1 := congrArg (fun q : Space => q 1) e
  have e2 := congrArg (fun q : Space => q 2) e
  simp only [standardArc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ] at e0 e1 e2
  rw [← hRd, ← hSd] at e0 e2
  have hlt : ∀ {r x y : ℝ}, 0 ≤ r → r ≤ 5 / 12 → arcLevel y + r * sin x < 1 :=
    fun {r x y} h0 h5 => by
    linarith [arcLevel_le_half y, mul_le_of_le_one_right h0 (sin_le_one x)]
  have hh : ArcIndex.height a = ArcIndex.height b := by
    have h1 := hlt (x := π * arcTurning t) (r := R) (y := t) (by linarith) hR'
    have h2 := hlt (x := π * arcTurning s) (r := S) (y := s) (by linarith) hS'
    rcases a with i | i <;> rcases b with j | j <;>
      simp only [ArcIndex.height] at e2 ⊢ <;> linarith
  have hhne : ArcIndex.height b ≠ 0 := by cases b <;> simp [ArcIndex.height]
  have hb : ∀ {r x : ℝ}, 0 ≤ r → r ≤ 5 / 12 →
      |-(ArcIndex.height b * (r * cos x))| < 1 / 2 := fun h0 h5 => by
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg h0,
      show |ArcIndex.height b| = 1 by cases b <;> simp [ArcIndex.height], one_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right h0 (abs_cos_le_one _)) (by linarith)
  obtain rfl : a = b := ArcIndex.eq_of_close hh
    (u := -(ArcIndex.height b * (R * cos (π * arcTurning t))))
    (v := -(ArcIndex.height b * (S * cos (π * arcTurning s)))) (hb (by linarith) hR')
    (hb (by linarith) hS') (by rw [hh] at e0; linear_combination e0)
  have hf := ArcIndex.footWidth_pos a
  have hc : R * cos (π * arcTurning t) = S * cos (π * arcTurning s) :=
    mul_left_cancel₀ (mul_ne_zero hhne (show (12 * ArcIndex.footWidth a) ≠ 0 by positivity))
      (by linear_combination -e0)
  have hd : arcLevel t + R * sin (π * arcTurning t) = arcLevel s + S * sin (π * arcTurning s) :=
    mul_left_cancel₀ hhne (by linear_combination -e2)
  obtain rfl : t = s := by
    rcases lt_trichotomy t s with h | h | h
    · exact absurd hd (arcPlane_ne (by linarith) (by linarith) h hc)
    · exact h
    · exact absurd hd.symm (arcPlane_ne (by linarith) (by linarith) h hc.symm)
  have hRS : R = S := by
    linear_combination cos (π * arcTurning t) * hc + sin (π * arcTurning t) * hd -
      (R - S) * sin_sq_add_cos_sq (π * arcTurning t)
  exact Prod.ext rfl (Prod.ext rfl (Complex.ext (by linarith) (by rw [hRd, hSd] at hRS; linarith)))

/-- The arcs are immersed in their planes. -/
theorem arcPlane_det_pos {R : ℝ} (hR : 0 < R) (t : ℝ) :
    0 < R * π * deriv arcTurning t + deriv arcLevel t * cos (π * arcTurning t) := by
  have hd : HasDerivAt arcTurning (deriv arcTurning t) t :=
    (contDiff_arcTurning.differentiable (by simp) t).hasDerivAt
  have hl : deriv arcLevel t = 1 - 2 * arcTurning t + deriv arcTurning t * (1 - 2 * t) := by
    refine (HasDerivAt.deriv ?_)
    have h : HasDerivAt (fun s => s + arcTurning s * (1 - 2 * s))
        (1 + (deriv arcTurning t * (1 - 2 * t) + arcTurning t * -2)) t :=
      (hasDerivAt_id t).add (hd.mul (by
        simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub 1))
    exact h.congr_deriv (by ring)
  have h0 : 0 ≤ deriv arcTurning t := monotone_arcTurning.deriv_nonneg
  have hπ := pi_pos
  rw [hl]
  rcases lt_trichotomy t (1 / 2) with h | rfl | h
  · have hc : 0 < cos (π * arcTurning t) := cos_pos_of_mem_Ioo
      ⟨by nlinarith [(arcTurning_mem_Icc t).1], by nlinarith [arcTurning_lt_half h]⟩
    have := mul_nonneg h0 (show (0 : ℝ) ≤ 1 - 2 * t by linarith)
    nlinarith [mul_nonneg (mul_pos hR hπ).le h0, arcTurning_lt_half h]
  · have hp : 0 < deriv arcTurning (1 / 2) := by
      have he : HasDerivAt arcTurning (deriv smoothTransition (1 / 2) * (6 / 4)) (1 / 2) := by
        have h1 : HasDerivAt smoothTransition (deriv smoothTransition (1 / 2))
            ((6 * (1 / 2 : ℝ) - 1) / 4) := by
          rw [show (6 * (1 / 2 : ℝ) - 1) / 4 = 1 / 2 by norm_num]
          exact ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt
        exact h1.comp (1 / 2 : ℝ) (by
          simpa using (((hasDerivAt_id (1 / 2 : ℝ)).const_mul (6 : ℝ)).sub_const 1).div_const 4)
      rw [he.deriv]
      exact mul_pos (deriv_smoothTransition_pos (by norm_num) (by norm_num)) (by norm_num)
    rw [arcTurning_half, show π * (1 / 2) = π / 2 by ring, cos_pi_div_two]
    nlinarith [mul_pos (mul_pos hR hπ) hp]
  · have hc : cos (π * arcTurning t) < 0 := cos_neg_of_pi_div_two_lt_of_lt
      (by nlinarith [half_lt_arcTurning h]) (by nlinarith [(arcTurning_mem_Icc t).2])
    have := mul_nonneg h0 (show (0 : ℝ) ≤ 2 * t - 1 by linarith)
    nlinarith [mul_nonneg (mul_pos hR hπ).le h0, half_lt_arcTurning h]

theorem bijective_fderiv_standardArc (a : ArcIndex g f) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    Function.Bijective (fderiv ℝ (standardArc a) (t, w)) := by
  have hf : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ Space := by simp
  suffices hinj : Function.Injective (fderiv ℝ (standardArc a) (t, w)).toLinearMap from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf).1 hinj⟩
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨hR, -⟩ := standardArc_radius_mem hw
  set R := 1 / 4 + w.im / 12 with hRd
  have hline : HasDerivAt (fun s : ℝ => standardArc a (t + s * v.1, w + (s : ℂ) * v.2)) 0 0 := by
    have h := ((contDiff_standardArc a).differentiable (by simp) (t, w)).hasFDerivAt
    have hl : HasDerivAt (fun s : ℝ => ((t, w) : ℝ × ℂ) + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (t, w)
    have h' := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h hl (by simp)
    rw [show fderiv ℝ (standardArc a) (t, w) v = 0 from hv] at h'
    simpa [Function.comp_def, Prod.smul_def] using h'
  have hcoord : ∀ i, HasDerivAt
      (fun s : ℝ => standardArc a (t + s * v.1, w + (s : ℂ) * v.2) i) 0 0 := fun i => by
    simpa [Function.comp_def] using (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 _ i).comp_hasDerivAt 0 hline
  have hs : HasDerivAt (fun s : ℝ => t + s * v.1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add t
  have ha : HasDerivAt (fun s : ℝ => π * arcTurning (t + s * v.1))
      (π * (deriv arcTurning t * v.1)) 0 :=
    ((contDiff_arcTurning.differentiable (by simp) t).hasDerivAt.comp_of_eq (0 : ℝ) hs
      (by simp)).const_mul π
  have hlev : HasDerivAt (fun s : ℝ => arcLevel (t + s * v.1)) (deriv arcLevel t * v.1) 0 :=
    (contDiff_arcLevel.differentiable (by simp) t).hasDerivAt.comp_of_eq (0 : ℝ) hs (by simp)
  have hr : HasDerivAt (fun s : ℝ => 1 / 4 + (w + (s : ℂ) * v.2).im / 12) (v.2.im / 12) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const v.2.im).const_add w.im).div_const 12).const_add
      (1 / 4 : ℝ)
  have hy : HasDerivAt (fun s : ℝ => -((w + (s : ℂ) * v.2).re / 12)) (-(v.2.re / 12)) 0 := by
    simpa [Pi.neg_def] using
      ((((hasDerivAt_id (0 : ℝ)).mul_const v.2.re).const_add w.re).div_const 12).neg
  have h0 := (((hr.mul ha.cos).const_mul
    (ArcIndex.height a * (12 * ArcIndex.footWidth a))).const_sub (ArcIndex.midX a)).unique (by simpa [standardArc] using hcoord 0)
  have h1 : -(v.2.re / 12) = 0 := hy.unique (by simpa [standardArc] using hcoord 1)
  have h2 := (((hlev.add (hr.mul ha.sin)).const_sub (1 : ℝ)).const_mul (ArcIndex.height a)).unique
    (by simpa [standardArc] using hcoord 2)
  simp only [zero_mul, add_zero, Complex.ofReal_zero] at h0 h2
  rw [← hRd] at h0 h2
  have hh : ArcIndex.height a ≠ 0 := by cases a <;> simp [ArcIndex.height]
  have hfw := ArcIndex.footWidth_pos a
  set θ := π * arcTurning t with hθ
  have ec : v.2.im / 12 * cos θ + R * (-sin θ * (π * (deriv arcTurning t * v.1))) = 0 :=
    mul_left_cancel₀ (mul_ne_zero hh (show (12 * ArcIndex.footWidth a) ≠ 0 by positivity))
      (by linear_combination -h0)
  have es : deriv arcLevel t * v.1 +
      (v.2.im / 12 * sin θ + R * (cos θ * (π * (deriv arcTurning t * v.1)))) = 0 :=
    mul_left_cancel₀ hh (by linear_combination -h2)
  have hv' : (R * π * deriv arcTurning t + deriv arcLevel t * cos θ) * v.1 = 0 := by
    linear_combination -sin θ * ec + cos θ * es -
      R * π * deriv arcTurning t * v.1 * sin_sq_add_cos_sq θ
  have hv1 : v.1 = 0 := (mul_eq_zero.1 hv').resolve_left (arcPlane_det_pos (by linarith) t).ne'
  rw [hv1] at ec es
  have him : v.2.im / 12 = 0 := by
    linear_combination cos θ * ec + sin θ * es - v.2.im / 12 * sin_sq_add_cos_sq θ
  exact Prod.ext hv1 (Complex.ext (by simp; linarith) (by simp; linarith))

end FiniteTypeFoundations

end
