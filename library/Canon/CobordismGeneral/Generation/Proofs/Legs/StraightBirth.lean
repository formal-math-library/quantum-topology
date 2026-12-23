import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.StandardSweep
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Tilt
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Member.Inflection
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.GridZoom

/-!
# Straight births in every dimension

The intervals of a straight birth of upper index `k` in `j + 2` dimensions: those of the last two
directions cut a straight fold, the directions without a role avoid zero, where their times are,
and in the direction of a row the critical values over an interval, those of the fold less the
square of the row, stay below the window.  Such data may be tilted when the rows are widened with
it: a row scaled by `c` loses at least `(c ^ 2 - 1)` times the height of the window.

## Main definitions

* `CobordismGeneral.Generation.lastTwoGrid`, `scaleGrid`: the last two directions, and scaled
  intervals.
* `CobordismGeneral.Generation.IsStraightBirth`: straight births.
* `CobordismGeneral.Generation.IsStraightBirth.tiltRate`, `tiltGrid`: the widened intervals.

## Main results

* `CobordismGeneral.Generation.IsStraightBirth.isStraightBirth_tilt`: tilts are straight.
* `CobordismGeneral.Generation.IsStraightBirth.tiltGrid_zero`, `tiltGrid_comap`: the widening
  starts at the given intervals and is natural in the parameters.
-/

open Set Function Canon Canon.Bordism CobordismLow CobordismLow.Sites
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Generation

section Grid

variable {P : Type*} [TopologicalSpace P] {j : ℕ} {k : Fin (j + 2) → ℕ}

/-- The two last directions of `j + 2`. -/
abbrev lastDirections (j : ℕ) : Fin 2 → Fin (j + 2) :=
  ![(Fin.last j).castSucc, Fin.last (j + 1)]

/-- The intervals in the last two directions. -/
def lastTwoGrid (D : MovingGrid P k) : MovingGrid P fun r ↦ k (lastDirections j r) where
  lo r := D.lo (lastDirections j r)
  hi r := D.hi (lastDirections j r)
  lo_lt_hi r := D.lo_lt_hi (lastDirections j r)
  monotone_lo r := D.monotone_lo (lastDirections j r)
  monotone_hi r := D.monotone_hi (lastDirections j r)

/-- The intervals with the ends in each direction multiplied by a positive function. -/
def scaleGrid (D : MovingGrid P k) (c : Fin (j + 2) → C(P, ℝ)) (hc : ∀ r s, 0 < c r s) :
    MovingGrid P k where
  lo r i := c r * D.lo r i
  hi r i := c r * D.hi r i
  lo_lt_hi r i s := mul_lt_mul_of_pos_left (D.lo_lt_hi r i s) (hc r s)
  monotone_lo r s _ _ h := mul_le_mul_of_nonneg_left (D.monotone_lo r s h) (hc r s).le
  monotone_hi r s _ _ h := mul_le_mul_of_nonneg_left (D.monotone_hi r s h) (hc r s).le

/-- A scaled left end. -/
@[simp]
theorem scaleGrid_lo (D : MovingGrid P k) (c : Fin (j + 2) → C(P, ℝ)) (hc : ∀ r s, 0 < c r s)
    (r : Fin (j + 2)) (i : Fin (k r + 1)) (s : P) :
    (scaleGrid D c hc).lo r i s = c r s * D.lo r i s :=
  rfl

/-- A scaled right end. -/
@[simp]
theorem scaleGrid_hi (D : MovingGrid P k) (c : Fin (j + 2) → C(P, ℝ)) (hc : ∀ r s, 0 < c r s)
    (r : Fin (j + 2)) (i : Fin (k r + 1)) (s : P) :
    (scaleGrid D c hc).hi r i s = c r s * D.hi r i s :=
  rfl

/-- Multiplied ends are intervals zoomed about zero. -/
theorem scaleGrid_eq_zoom (D : MovingGrid P k) (c : Fin (j + 2) → C(P, ℝ))
    (hc : ∀ r s, 0 < c r s) : scaleGrid D c hc = D.zoom (ContinuousMap.id P) 0 c hc := by
  unfold scaleGrid MovingGrid.zoom
  congr 1 <;> ext r i s <;> simp

end Grid

/-- A degenerate point of a straight fold over its box is the tilt point. -/
theorem eq_tiltPoint_of_deriv_deriv {P : Type} [TopologicalSpace P] {k : Fin 2 → ℕ}
    {D : MovingGrid P k} {μ : ℝ × P → ℝ} {p q : C(P, ℝ)} (h : IsStraightFold D μ p q) {s : P}
    {x : ℝ} (hx : x ∈ spanFold D μ s) (h₂ : deriv (deriv fun x ↦ μ (x, s)) x = 0) :
    x = h.tiltPoint s := by
  refine h.eq_tiltPoint (Ioo_subset_Icc_self (h.mem_Ioo_of_mem_span hx)) fun y _ ↦ ?_
  change deriv (fun x ↦ μ (x, s)) x ≤ deriv (fun x ↦ μ (x, s)) y
  rcases eq_or_ne y x with rfl | hne
  · exact le_rfl
  · refine le_of_lt ((h.third s).deriv_inflection_lt ?_ ?_ hne)
    · rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact h₂
    · exact ((contDiff_succ_iff_deriv (n := 2)).1 (h.contDiff s)).2.2.differentiable (by norm_num)

variable {P : Type} [TopologicalSpace P] {j : ℕ} {k : Fin (j + 2) → ℕ} {kk : ℕ}

/-- Intervals and critical values of a straight birth of upper index `kk`: the last two directions
cut a straight fold, in a lower direction without a row zero lies between the intervals, and in
one with a row the fold less the square of the row is below the window over the intervals. -/
structure IsStraightBirth (kk : ℕ) (D : MovingGrid P k) (μ : ℝ × P → ℝ) (p q : C(P, ℝ)) :
    Prop where
  /-- The last two directions cut a straight fold. -/
  fold : IsStraightFold (lastTwoGrid D) μ p q
  /-- Zero lies in the span of a lower direction. -/
  centre : ∀ r : Fin (j + 2), (r : ℕ) < j → ∀ s, 0 ∈ Ioo (D.lo r 0 s) (D.hi r (Fin.last _) s)
  /-- A lower direction without a row has no interval at zero. -/
  untimed : ∀ r : Fin (j + 2), (r : ℕ) + kk < j + 1 → ∀ i s, 0 ∉ Icc (D.lo r i s) (D.hi r i s)
  /-- Over the intervals of a row the critical values are below the window. -/
  row : ∀ r : Fin (j + 2), (r : ℕ) < j → j + 1 ≤ (r : ℕ) + kk → ∀ i s,
    ∀ t ∈ Icc (D.lo r i s) (D.hi r i s),
      ∀ X ∈ Ioo ((lastTwoGrid D).lo 0 0 s) ((lastTwoGrid D).hi 0 (Fin.last _) s),
        μ (X, s) ≤ (lastTwoGrid D).lo 1 0 s + t ^ 2

namespace IsStraightBirth

variable {D : MovingGrid P k} {μ : ℝ × P → ℝ} {p q : C(P, ℝ)}
  (h : IsStraightBirth kk D μ p q)
include h

/-- The height of the window. -/
def windowHeight (_ : IsStraightBirth kk D μ p q) (s : P) : ℝ :=
  (lastTwoGrid D).hi 1 (Fin.last _) s - (lastTwoGrid D).lo 1 0 s

/-- The window has positive height. -/
theorem windowHeight_pos (s : P) : 0 < h.windowHeight s :=
  sub_pos.2
    (((lastTwoGrid D).lo_lt_hi 1 0 s).trans_le ((lastTwoGrid D).monotone_hi 1 s (Fin.zero_le _)))

/-- Over an interval of a row the square is at least the height of the window. -/
theorem windowHeight_le_sq {r : Fin (j + 2)} (hr : (r : ℕ) < j) (hr' : j + 1 ≤ (r : ℕ) + kk)
    {i : Fin (k r + 1)} {s : P} {t : ℝ} (ht : t ∈ Icc (D.lo r i s) (D.hi r i s)) :
    h.windowHeight s ≤ t ^ 2 := by
  obtain ⟨h₀, h₁, h₂⟩ := h.fold.inside s
  have ha := h.row r hr hr' i s t ht (q s) ⟨h₀.trans h₁, h₂⟩
  have hb := (h.fold.right s (q s) le_rfl h₂).1
  simp only [windowHeight]
  linarith

/-- The greatest rise of a value in the span during the tilt. -/
def tiltRise (z : P × I) : ℝ :=
  (z.2 : ℝ) * h.fold.tiltBound z.1 *
    ((lastTwoGrid D).hi 0 (Fin.last _) z.1 - h.fold.tiltPoint z.1)

/-- The rise is not negative. -/
theorem tiltRise_nonneg (z : P × I) : 0 ≤ h.tiltRise z :=
  mul_nonneg (mul_nonneg z.2.2.1 (h.fold.tiltBound_pos z.1).le)
    (sub_nonneg.2 ((h.fold.tiltPoint_spec z.1).1.2.trans (h.fold.inside z.1).2.2.le))

/-- The factor by which rows are widened during the tilt. -/
def tiltRate : C(P × I, ℝ) where
  toFun z := Real.sqrt (1 + h.tiltRise z / h.windowHeight z.1)
  continuous_toFun := by
    have := h.fold.continuous_tiltBound
    have := h.fold.continuous_tiltPoint
    have hw : Continuous fun z : P × I ↦ h.windowHeight z.1 := by
      unfold windowHeight
      fun_prop
    refine Real.continuous_sqrt.comp (continuous_const.add (Continuous.div ?_ hw fun z ↦
      (h.windowHeight_pos z.1).ne'))
    unfold tiltRise
    fun_prop

/-- The square of the factor. -/
theorem tiltRate_sq (z : P × I) :
    h.tiltRate z ^ 2 = 1 + h.tiltRise z / h.windowHeight z.1 :=
  Real.sq_sqrt (add_nonneg zero_le_one
    (div_nonneg (h.tiltRise_nonneg z) (h.windowHeight_pos z.1).le))

/-- The factor is positive. -/
theorem tiltRate_pos (z : P × I) : 0 < h.tiltRate z :=
  Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (h.tiltRise_nonneg z) (h.windowHeight_pos z.1).le))

/-- At the start the factor is one. -/
theorem tiltRate_zero (s : P) : h.tiltRate (s, 0) = 1 := by
  simp [tiltRate, tiltRise]

/-- The factors of the directions: that of the rows, one in the others. -/
def tiltScale (r : Fin (j + 2)) : C(P × I, ℝ) :=
  if (r : ℕ) < j ∧ j + 1 ≤ (r : ℕ) + kk then h.tiltRate else ContinuousMap.const _ 1

/-- The factors are positive. -/
theorem tiltScale_pos (r : Fin (j + 2)) (z : P × I) : 0 < h.tiltScale r z := by
  unfold tiltScale
  split_ifs
  · exact h.tiltRate_pos z
  · exact one_pos

/-- Only rows below the fold are widened. -/
theorem tiltScale_of_not {r : Fin (j + 2)} (hr : ¬((r : ℕ) < j ∧ j + 1 ≤ (r : ℕ) + kk))
    (z : P × I) : h.tiltScale r z = 1 := by
  rw [tiltScale, if_neg hr]
  rfl

/-- The intervals during the tilt: the rows are widened. -/
def tiltGrid : MovingGrid (P × I) k :=
  scaleGrid (D.comap ⟨Prod.fst, continuous_fst⟩) h.tiltScale h.tiltScale_pos

/-- A left end during the tilt. -/
theorem tiltGrid_lo (r : Fin (j + 2)) (i : Fin (k r + 1)) (z : P × I) :
    h.tiltGrid.lo r i z = h.tiltScale r z * D.lo r i z.1 :=
  rfl

/-- A right end during the tilt. -/
theorem tiltGrid_hi (r : Fin (j + 2)) (i : Fin (k r + 1)) (z : P × I) :
    h.tiltGrid.hi r i z = h.tiltScale r z * D.hi r i z.1 :=
  rfl

/-- The last two directions are not widened. -/
theorem lastTwo_tiltGrid :
    (lastTwoGrid h.tiltGrid) =
      (lastTwoGrid D).comap (⟨Prod.fst, continuous_fst⟩ : C(P × I, P)) := by
  have e : ∀ r z, h.tiltScale (lastDirections j r) z = 1 := fun r z ↦
    h.tiltScale_of_not (fun hr ↦ by
      fin_cases r <;> simp [lastDirections] at hr) z
  refine MovingGrid.ext_ends (funext₂ fun r i ↦ ContinuousMap.ext fun z ↦ ?_)
    (funext₂ fun r i ↦ ContinuousMap.ext fun z ↦ ?_)
  · exact (h.tiltGrid_lo _ i z).trans ((congrArg (· * _) (e r z)).trans (one_mul _))
  · exact (h.tiltGrid_hi _ i z).trans ((congrArg (· * _) (e r z)).trans (one_mul _))

/-- **The tilt of a straight birth with widened rows is straight.** -/
theorem isStraightBirth_tilt : IsStraightBirth kk h.tiltGrid h.fold.tilt
    (p.comp ⟨Prod.fst, continuous_fst⟩) (q.comp ⟨Prod.fst, continuous_fst⟩) where
  fold := by
    rw [h.lastTwo_tiltGrid]
    exact h.fold.isStraightFold_tilt
  centre r hr z := by
    obtain ⟨h₀, h₁⟩ := h.centre r hr z.1
    exact ⟨mul_neg_of_pos_of_neg (h.tiltScale_pos r z) h₀, mul_pos (h.tiltScale_pos r z) h₁⟩
  untimed r hr i z hz := by
    refine h.untimed r hr i z.1 ?_
    rw [tiltGrid_lo, tiltGrid_hi,
      h.tiltScale_of_not (fun hr' ↦ by omega), one_mul, one_mul] at hz
    exact hz
  row r hr hr' i z t ht X hX := by
    rw [h.lastTwo_tiltGrid] at hX ⊢
    have hc : h.tiltScale r z = h.tiltRate z := by simp [tiltScale, hr, hr']
    obtain ⟨ht₀, ht₁⟩ := ht
    rw [tiltGrid_lo, hc] at ht₀
    rw [tiltGrid_hi, hc] at ht₁
    have hpos := h.tiltRate_pos z
    have ht' : t / h.tiltRate z ∈ Icc (D.lo r i z.1) (D.hi r i z.1) := by
      constructor
      · rw [le_div_iff₀ hpos, mul_comm]
        exact ht₀
      · rw [div_le_iff₀ hpos, mul_comm]
        exact ht₁
    have hold := h.row r hr hr' i z.1 _ ht' X hX
    have hbig := h.windowHeight_le_sq hr hr' ht'
    have hrise : h.fold.tilt (X, z) ≤ μ (X, z.1) + h.tiltRise z := by
      simp only [IsStraightFold.tilt, tiltRise]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hX.2.le _)
        (mul_nonneg z.2.2.1 (h.fold.tiltBound_pos z.1).le)) _
    have hsq : t ^ 2 = h.tiltRate z ^ 2 * (t / h.tiltRate z) ^ 2 := by
      rw [← mul_pow, mul_div_cancel₀ _ hpos.ne']
    have hwid : h.tiltRise z + (t / h.tiltRate z) ^ 2 ≤ t ^ 2 := by
      rw [hsq, h.tiltRate_sq, add_mul, one_mul, add_comm, div_mul_eq_mul_div]
      refine add_le_add_right ((le_div_iff₀ (h.windowHeight_pos z.1)).2 ?_) _
      exact mul_le_mul_of_nonneg_left hbig (h.tiltRise_nonneg z)
    change h.fold.tilt (X, z) ≤ (lastTwoGrid D).lo 1 0 z.1 + t ^ 2
    linarith

/-- The widening starts at the given intervals. -/
theorem tiltGrid_zero :
    h.tiltGrid.comap ((ContinuousMap.id P).prodMk (ContinuousMap.const P 0)) = D := by
  have e : ∀ r s, h.tiltScale r (s, 0) = 1 := fun r s ↦ by
    unfold tiltScale
    split_ifs
    · exact h.tiltRate_zero s
    · rfl
  refine MovingGrid.ext_ends (funext₂ fun r i ↦ ContinuousMap.ext fun s ↦ ?_)
    (funext₂ fun r i ↦ ContinuousMap.ext fun s ↦ ?_)
  · exact (congrArg (· * D.lo r i s) (e r s)).trans (one_mul _)
  · exact (congrArg (· * D.hi r i s) (e r s)).trans (one_mul _)

/-- The widened intervals are natural in the parameters. -/
theorem tiltGrid_comap {P' : Type} [TopologicalSpace P'] {D' : MovingGrid P' k}
    {μ' : ℝ × P' → ℝ} {p' q' : C(P', ℝ)} (h' : IsStraightBirth kk D' μ' p' q') (φ : C(P', P))
    (hD : D' = D.comap φ) (hμ : ∀ x s, μ' (x, s) = μ (x, φ s)) (hp : ∀ s, p' s = p (φ s))
    (hq : ∀ s, q' s = q (φ s)) :
    h'.tiltGrid = h.tiltGrid.comap (φ.prodMap (ContinuousMap.id I)) := by
  subst hD
  have hf : ∀ s, (fun x ↦ μ' (x, s)) = fun x ↦ μ (x, φ s) := fun s ↦ funext fun x ↦ hμ x s
  have hpt : ∀ s, h'.fold.tiltPoint s = h.fold.tiltPoint (φ s) := fun s ↦ by
    refine h.fold.eq_tiltPoint ?_ ?_
    · rw [← hp, ← hq]
      exact (h'.fold.tiltPoint_spec s).1
    · rw [← hp, ← hq, ← hf]
      exact (h'.fold.tiltPoint_spec s).2
  have hrate : ∀ z, h'.tiltRate z = h.tiltRate (φ z.1, z.2) := fun z ↦ by
    simp only [tiltRate, tiltRise, windowHeight, IsStraightFold.tiltBound, hpt, hf,
      ContinuousMap.coe_mk]
    rfl
  have e : ∀ r z, h'.tiltScale r z = h.tiltScale r (φ z.1, z.2) := fun r z ↦ by
    unfold tiltScale
    split_ifs
    · exact hrate z
    · rfl
  refine MovingGrid.ext_ends (funext₂ fun r i ↦ ContinuousMap.ext fun z ↦ ?_)
    (funext₂ fun r i ↦ ContinuousMap.ext fun z ↦ ?_)
  · exact congrArg (· * D.lo r i (φ z.1)) (e r z)
  · exact congrArg (· * D.hi r i (φ z.1)) (e r z)

end IsStraightBirth

end CobordismGeneral.Generation
