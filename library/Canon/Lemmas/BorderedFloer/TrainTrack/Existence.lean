import Canon.Lemmas.BorderedFloer.CurveClassification.Smoothing
import Canon.Lemmas.BorderedFloer.TrainTrack.Basic

/-!
# Existence of train tracks

The rounded curve of a reduced word crosses `α` and `β` once in each step, so it has the fewest
crossings in its free homotopy class.  Parallel copies of it form a train track, with any crossover
arrows between them.  So every closed curve that is not null-homotopic has train tracks.

## Main definitions

* `BorderedFloer.ParallelTrack.ofWord`: the train track of a reduced word and of given arrows.

## Main results

* `BorderedFloer.ParallelTrack.exists_isFreelyHomotopic`: every closed curve that is not
  null-homotopic has a train track with given arrows.
-/

open Set

noncomputable section

namespace BorderedFloer

open PuncturedTorus

variable {k : ℕ}

namespace CurveClassification

/-! ### Distances on the rounded curve -/

/-- The rounded curve turns by at most a third of a step. -/
theorem turn_one_mem : turn 1 ∈ Icc (0 : ℝ) (1 / 3) :=
  turn_mem_Icc le_rfl

/-- The distance that is covered in the direction of the old step grows. -/
theorem monotone_sub_turn : Monotone fun x => x - turn x :=
  have hd (y : ℝ) : HasDerivAt (fun z => z - turn z) (1 - turnRate y) y :=
    (hasDerivAt_id y).sub (hasDerivAt_turn y)
  monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt) fun y => by
    rw [(hd y).deriv]
    exact sub_nonneg.2 (Real.smoothTransition.le_one _)

/-- Between two crossings the rounded curve is less than half a step away from a vertex. -/
theorem turn_bounds {x : ℝ} (h : 1 / 2 - turn 1 < x) (h' : x < 3 / 2 - turn 1) :
    x + turn 1 - turn x ∈ Ioc (1 / 2 : ℝ) 1 ∧ turn x ∈ Ico (0 : ℝ) (1 / 2) := by
  obtain ⟨h0, h1⟩ := turn_one_mem
  rcases le_or_gt x (2 / 3) with hx | hx
  · rw [turn_eq_zero hx]
    exact ⟨⟨by linarith, by linarith⟩, le_rfl, by norm_num⟩
  rcases le_or_gt x 1 with hx' | hx'
  · have h2 := monotone_sub_turn hx.le
    have h3 := monotone_sub_turn hx'
    have h4 := turn_mem_Icc hx'
    simp only [turn_eq_zero le_rfl] at h2
    exact ⟨⟨by linarith, by linarith⟩, h4.1, by linarith [h4.2]⟩
  · have h2 := turn_one_add (x := x - 1) (by linarith)
    rw [add_sub_cancel] at h2
    rw [h2]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-! ### Crossings -/

/-- Half a step before a vertex the path lies on an axis. -/
theorem center_add_half_mem_axes (p : ℤ × ℤ) (d : ZMod 4) :
    ((1 / 2, 1 / 2) + latticePoint p : ℝ × ℝ) + (1 / 2 : ℝ) • stepVector d ∈ axes := by
  have hc : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
  rcases hc d with rfl | rfl | rfl | rfl
  · exact .inr ⟨p.2, by simp [stepVector, latticePoint]⟩
  · exact .inl ⟨p.1, by simp +decide [stepVector, latticePoint]⟩
  · exact .inr ⟨p.2 + 1, by simp +decide [stepVector, latticePoint]; ring⟩
  · exact .inl ⟨p.1 + 1, by simp +decide [stepVector, latticePoint]; ring⟩

/-- Less than half a step away from a vertex the path lies on no axis. -/
theorem center_add_notMem_axes (p : ℤ × ℤ) {a b : ℝ} (ha : a ∈ Ioc (1 / 2 : ℝ) 1)
    (hb : b ∈ Ico (0 : ℝ) (1 / 2)) (d e : ZMod 4) (hde : e ≠ d + 2) :
    ((1 / 2, 1 / 2) + latticePoint p : ℝ × ℝ) + a • stepVector d + b • stepVector e ∉ axes := by
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  refine (notMem_axes_of_mem_square (p := p + stepShift d) ?_).1
  have hc : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
  rcases hc d with rfl | rfl | rfl | rfl <;> rcases hc e with rfl | rfl | rfl | rfl <;>
    first
      | exact absurd (by decide) hde
      | refine ⟨?_, ?_, ?_, ?_⟩ <;> simp +decide [stepVector, latticePoint, stepShift] <;> linarith

variable (w : Fin (k + 1) → ZMod 4)

/-- The parameter at which the rounded curve of a word with `k + 1` steps crosses an axis in the
step `j`. -/
def wordCrossing (k : ℕ) (j : ℤ) : ℝ :=
  (j + 1 / 2 - turn 1) / (k + 1)

/-- The crossings are in order. -/
theorem strictMono_wordCrossing : StrictMono (wordCrossing k) := fun i j h => by
  have h' : (i : ℝ) < j := by exact_mod_cast h
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- The crossings repeat with the period of the curve. -/
theorem wordCrossing_add (i : ℤ) : wordCrossing k (i + (k + 1)) = wordCrossing k i + 1 := by
  rw [wordCrossing, wordCrossing, div_add_one (by positivity)]
  push_cast
  ring

/-- Near a crossing the rounded curve runs in the direction of the step. -/
theorem roundedCurve_eq_line {j : ℤ} {t : ℝ} (h : 0 < (k + 1 : ℝ) * t - j)
    (h' : (k + 1 : ℝ) * t - j ≤ 2 / 3) :
    roundedCurve w t = wordVertex w j + ((k + 1 : ℝ) * t - j + turn 1) • wordStep w j := by
  rw [roundedCurve, roundedPath_eq_roundedArc w (j := j) ⟨by linarith, by linarith⟩, roundedArc,
    turn_eq_zero h', zero_smul, add_zero, sub_zero]

/-- The rounded curve at a crossing. -/
theorem roundedCurve_wordCrossing (j : ℤ) :
    roundedCurve w (wordCrossing k j) = wordVertex w j + (1 / 2 : ℝ) • wordStep w j ∧
      deriv (roundedCurve w) (wordCrossing k j) = (k + 1 : ℝ) • wordStep w j := by
  obtain ⟨h0, h1⟩ := turn_one_mem
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hj : (k + 1 : ℝ) * wordCrossing k j - j = 1 / 2 - turn 1 := by
    rw [wordCrossing, mul_div_cancel₀ _ hk.ne']
    ring
  have hnear : ∀ᶠ t in nhds (wordCrossing k j), (k + 1 : ℝ) * t - j ∈ Ioo (0 : ℝ) (2 / 3) :=
    (by fun_prop : Continuous fun t : ℝ => (k + 1 : ℝ) * t - j).continuousAt.eventually_mem
      (isOpen_Ioo.mem_nhds (by rw [hj]; constructor <;> linarith))
  have hline : HasDerivAt (fun t : ℝ => wordVertex w j + ((k + 1 : ℝ) * t - j + turn 1) •
      wordStep w j) ((k + 1 : ℝ) • wordStep w j) (wordCrossing k j) := by
    simpa using ((((hasDerivAt_id (wordCrossing k j)).const_mul (k + 1 : ℝ)).sub_const
      (j : ℝ)).add_const (turn 1)).smul_const (wordStep w j) |>.const_add (wordVertex w j)
  refine ⟨?_, (hline.congr_of_eventuallyEq (hnear.mono fun t ht =>
    roundedCurve_eq_line w ht.1 ht.2.le)).deriv⟩
  rw [roundedCurve_eq_line w hnear.self_of_nhds.1 hnear.self_of_nhds.2.le, hj, sub_add_cancel]

variable {w} (hw : IsReducedWord w)
include hw

/-- The rounded curve meets `α` and `β` exactly once in each step. -/
theorem mem_axes_iff (t : ℝ) : roundedCurve w t ∈ axes ↔ t ∈ range (wordCrossing k) := by
  constructor
  · intro h
    by_contra hne
    have hk : (0 : ℝ) < k + 1 := by positivity
    obtain ⟨h0, h1⟩ := turn_one_mem
    set j := ⌊(k + 1 : ℝ) * t - 1 / 2 + turn 1⌋ with hj
    have h2 := Int.floor_le ((k + 1 : ℝ) * t - 1 / 2 + turn 1)
    have h3 := Int.lt_floor_add_one ((k + 1 : ℝ) * t - 1 / 2 + turn 1)
    rw [← hj] at h2 h3
    rcases h2.lt_or_eq with h2 | h2
    · obtain ⟨p, hp⟩ := exists_wordVertex_eq w j
      obtain ⟨d, e, hde, hd, he⟩ := exists_wordStep_eq w hw j
      obtain ⟨ha, hb⟩ := turn_bounds (x := (k + 1 : ℝ) * t - j) (by linarith) (by linarith)
      refine center_add_notMem_axes p ha hb d e hde ?_
      rwa [← hp, ← hd, ← he, ← roundedArc,
        ← roundedPath_eq_roundedArc w (j := j) ⟨by linarith, by linarith⟩]
    · refine hne ⟨j, ?_⟩
      rw [wordCrossing, h2, div_eq_iff hk.ne']
      ring
  · rintro ⟨j, rfl⟩
    obtain ⟨p, hp⟩ := exists_wordVertex_eq w j
    rw [(roundedCurve_wordCrossing w j).1, hp]
    exact center_add_half_mem_axes p _

/-- The rounded curve is transverse to `α` and `β`. -/
theorem transverse (t : ℝ) (m : ℤ) :
    ((roundedCurve w t).1 = m → (deriv (roundedCurve w) t).1 ≠ 0) ∧
      ((roundedCurve w t).2 = m → (deriv (roundedCurve w) t).2 ≠ 0) := by
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  have key (p : ℤ) {c : ℝ} (h : 1 / 2 + (p : ℝ) + 1 / 2 * c = m) : (k + 1 : ℝ) * c ≠ 0 := by
    refine mul_ne_zero hk fun hc => ?_
    rw [hc, mul_zero] at h
    have h1 : ((2 * (m - p) : ℤ) : ℝ) = (1 : ℤ) := by push_cast; linarith
    have h2 : 2 * (m - p) = 1 := by exact_mod_cast h1
    omega
  constructor <;> intro h
  · obtain ⟨j, rfl⟩ := (mem_axes_iff hw t).1 (.inl ⟨m, h⟩)
    obtain ⟨p, hp⟩ := exists_wordVertex_eq w j
    rw [(roundedCurve_wordCrossing w j).1, hp] at h
    rw [(roundedCurve_wordCrossing w j).2]
    exact key p.1 h
  · obtain ⟨j, rfl⟩ := (mem_axes_iff hw t).1 (.inr ⟨m, h⟩)
    obtain ⟨p, hp⟩ := exists_wordVertex_eq w j
    rw [(roundedCurve_wordCrossing w j).1, hp] at h
    rw [(roundedCurve_wordCrossing w j).2]
    exact key p.2 h

/-- The rounded curve has the fewest crossings in its free homotopy class. -/
theorem encard_axisCrossings_le {γ : ℝ → ℝ × ℝ} (h : IsFreelyHomotopic (roundedCurve w) γ) :
    (axisCrossings (roundedCurve w)).encard ≤ (axisCrossings γ).encard := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  obtain ⟨h0, h1⟩ := turn_one_mem
  refine le_trans ?_ ((isReducedWord_iff_encard_le w).1 hw γ
    (isFreelyHomotopic_trans (isFreelyHomotopic_symm (isFreelyHomotopic_roundedCurve w hw)) h))
  have hsub : axisCrossings (roundedCurve w) ⊆
      (fun j : ℕ => wordCrossing k j) '' (Finset.range (k + 1) : Set ℕ) := by
    rintro t ⟨ht, hax⟩
    obtain ⟨j, rfl⟩ := (mem_axes_iff hw t).1 hax
    obtain ⟨h2, h3⟩ := ht
    rw [wordCrossing, le_div_iff₀ hk] at h2
    rw [wordCrossing, div_lt_iff₀ hk] at h3
    have h4 : ((-1 : ℤ) : ℝ) < j := by push_cast; linarith
    have h5 : (j : ℝ) < ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
    have h6 : -1 < j := by exact_mod_cast h4
    have h7 : j < k + 1 := by exact_mod_cast h5
    lift j to ℕ using by omega
    exact ⟨j, Finset.mem_coe.2 (Finset.mem_range.2 (by omega)), rfl⟩
  rw [encard_axisCrossings_wordCurve]
  refine (encard_le_encard hsub).trans ((encard_image_le _ _).trans ?_)
  rw [encard_coe_eq_coe_finsetCard, Finset.card_range]
  push_cast
  rfl

/-- The rounded curve does not meet itself between two crossings. -/
theorem injOn_roundedCurve (i : ℤ) :
    InjOn (roundedCurve w) (Icc (wordCrossing k i) (wordCrossing k (i + 1))) := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  obtain ⟨h0, h1⟩ := turn_one_mem
  have hpiece {t : ℝ} (ht : t ∈ Icc (wordCrossing k i) (wordCrossing k (i + 1))) :
      roundedCurve w t = roundedArc w i ((k + 1 : ℝ) * t) := by
    obtain ⟨h2, h3⟩ := ht
    rw [wordCrossing, div_le_iff₀' hk] at h2
    rw [wordCrossing, le_div_iff₀' hk] at h3
    push_cast at h3
    exact roundedPath_eq_roundedArc w ⟨by linarith, by linarith⟩
  obtain ⟨d, e, hde, hd, he⟩ := exists_wordStep_eq w hw i
  -- a linear form with the value one on both steps
  obtain ⟨a, b, h2, h3⟩ : ∃ a b : ℝ, a * (stepVector d).1 + b * (stepVector d).2 = 1 ∧
      a * (stepVector e).1 + b * (stepVector e).2 = 1 := by
    have hc : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
    rcases hc d with rfl | rfl | rfl | rfl <;> rcases hc e with rfl | rfl | rfl | rfl <;>
      first
        | exact absurd (by decide) hde
        | refine ⟨1, 1, ?_, ?_⟩ <;> simp +decide [stepVector]; done
        | refine ⟨1, -1, ?_, ?_⟩ <;> simp +decide [stepVector]; done
        | refine ⟨-1, 1, ?_, ?_⟩ <;> simp +decide [stepVector]; done
        | refine ⟨-1, -1, ?_, ?_⟩ <;> simp +decide [stepVector]
  have hform (u : ℝ) : a * (roundedArc w i u).1 + b * (roundedArc w i u).2 =
      a * (wordVertex w i).1 + b * (wordVertex w i).2 + (u - i + turn 1) := by
    simp only [roundedArc, hd, he, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    linear_combination (u - i + turn 1 - turn (u - i)) * h2 + turn (u - i) * h3
  intro t ht t' ht' h
  rw [hpiece ht, hpiece ht'] at h
  have h4 := hform ((k + 1 : ℝ) * t)
  rw [h, hform] at h4
  exact (mul_left_cancel₀ hk.ne' (by linarith)).symm

end CurveClassification

/-! ### Train tracks -/

namespace ParallelTrack

open CurveClassification

variable {n : ℕ} {w : Fin (k + 1) → ZMod 4}

/-- The train track of a reduced word, with given crossover arrows on each arc. -/
def ofWord (hw : IsReducedWord w) (arrows : Fin (k + 1) → List (Fin n × Fin n))
    (h : ∀ i, ∀ a ∈ arrows i, a.1 ≠ a.2) : ParallelTrack n where
  curve := roundedCurve w
  isImmersed := isImmersedCurve_roundedCurve w hw
  transverse_fst t m := (transverse hw t m).1
  transverse_snd t m := (transverse hw t m).2
  isMinimal _ := encard_axisCrossings_le hw
  last := k
  crossing := wordCrossing k
  strictMono_crossing := strictMono_wordCrossing
  range_crossing := Set.ext fun t => (mem_axes_iff hw t).symm
  crossing_add := wordCrossing_add
  injOn := injOn_roundedCurve hw
  arrows := arrows
  arrow_ne := h

/-- **Every closed curve that is not null-homotopic has train tracks**: parallel copies of a curve
freely homotopic to it, with any crossover arrows between them. -/
theorem exists_isFreelyHomotopic {γ : ℝ → ℝ × ℝ} (hγ : IsClosedCurve γ)
    (hne : ∀ x, ¬ IsFreelyHomotopic γ fun _ => x) (l : List (Fin n × Fin n))
    (hl : ∀ a ∈ l, a.1 ≠ a.2) :
    ∃ T : ParallelTrack n, IsFreelyHomotopic γ T.curve ∧ (List.ofFn T.arrows).flatten = l := by
  obtain ⟨k, w, hw, h⟩ := exists_isReducedWord hγ hne
  refine ⟨ofWord hw (fun i => if i = 0 then l else []) fun i a ha => ?_,
    isFreelyHomotopic_trans h (isFreelyHomotopic_symm (isFreelyHomotopic_roundedCurve w hw)), ?_⟩
  · split_ifs at ha with hi
    · exact hl a ha
    · simp at ha
  · change (List.ofFn fun i : Fin (k + 1) => if i = 0 then l else []).flatten = l
    simp [List.ofFn_succ, Fin.succ_ne_zero]

end ParallelTrack

end BorderedFloer
