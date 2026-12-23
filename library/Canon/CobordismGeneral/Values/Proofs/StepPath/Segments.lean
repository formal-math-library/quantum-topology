import Canon.CobordismGeneral.Generation.Proofs.Exports.ExchangeMember
import Canon.CobordismGeneral.Generation.Proofs.Exports.TurnedProfile
import Canon.CobordismGeneral.Values.Proofs.StepPath.Fold

/-!
# From the box of the exchange to the corner of a pair

The box around the saddle of the exchange at `-1`, with a cut over its upper level at zero, moves
to the corner of the standard cubic of a pair in four segments through corners of saddles.  The
function deforms to `b ^ 2 - a ^ 2`; the intervals grow to those of a pair centred at zero, while
the planar covector turns to the first coordinate; the profile moves down by one and steepens to
the centred profile of turned corners; and that turns to the standard cubic.

## Main definitions

* `CobordismGeneral.Values.edgeGrid`, `linearGrid`: intervals.
* `CobordismGeneral.Values.gammaGrid`, `centredPairGrid`: the intervals of the ends.

## Main results

* `CobordismGeneral.Values.isSaddleCorner_bend`, `isSaddleCorner_grow`,
  `isSaddleCorner_lower`, `isSaddleCorner_turn`: the four segments.
-/

open Set Matrix Canon Canon.Bordism CobordismLow CobordismGeneral.Generation
open CobordismGeneral.Sites.ExchangePlane (bent bentSlope abs_bent_le bent_middle_pos bent_end_pos
  bent_inner_lt)
open scoped ContDiff unitInterval
open CobordismLow.Local (pairIndex)
open CobordismLow.Sites (monotone_quad pairGrid)

noncomputable section

namespace CobordismGeneral.Values

/-- Constant intervals of one direction with two vertices. -/
def edgeGrid (P : Type) [TopologicalSpace P] (lo hi : Fin 2 → ℝ) (h : ∀ x, lo x < hi x)
    (hlo : Monotone lo) (hhi : Monotone hi) : MovingGrid P fun _ : Fin 1 ↦ 1 where
  lo _ x := ContinuousMap.const P (lo x)
  hi _ x := ContinuousMap.const P (hi x)
  lo_lt_hi _ x _ := h x
  monotone_lo _ _ := hlo
  monotone_hi _ _ := hhi

/-- The intervals moving linearly between two. -/
def linearGrid {n : ℕ} {k : Fin n → ℕ} (D D' : MovingGrid Unit k) : MovingGrid I k :=
  (D.mix D').comap ⟨fun t ↦ ((), t), by fun_prop⟩

/-- The left ends of intervals moving linearly. -/
@[simp]
theorem linearGrid_lo {n : ℕ} {k : Fin n → ℕ} (D D' : MovingGrid Unit k) (r : Fin n)
    (x : Fin (k r + 1)) (t : I) :
    (linearGrid D D').lo r x t = (1 - (t : ℝ)) * D.lo r x () + (t : ℝ) * D'.lo r x () :=
  rfl

/-- The right ends of intervals moving linearly. -/
@[simp]
theorem linearGrid_hi {n : ℕ} {k : Fin n → ℕ} (D D' : MovingGrid Unit k) (r : Fin n)
    (x : Fin (k r + 1)) (t : I) :
    (linearGrid D D').hi r x t = (1 - (t : ℝ)) * D.hi r x () + (t : ℝ) * D'.hi r x () :=
  rfl

section Ends

variable (P : Type) [TopologicalSpace P]

/-- The far intervals of the lower directions of the exchange. -/
def exchangeEdge : MovingGrid P fun _ : Fin 1 ↦ 1 :=
  edgeGrid P ![-21, 20] ![-20, 21] (fun x ↦ by fin_cases x <;> norm_num)
    (Sites.Exchange.monotone_pair (by norm_num)) (Sites.Exchange.monotone_pair (by norm_num))

/-- The ends of the box of the exchange in the first direction of the plane. -/
def gammaEdge : MovingGrid P fun _ : Fin 1 ↦ 1 :=
  edgeGrid P ![-7 / 16, 7 / 2] ![-13 / 32, 9 / 2] (fun x ↦ by fin_cases x <;> norm_num)
    (Sites.Exchange.monotone_pair (by norm_num)) (Sites.Exchange.monotone_pair (by norm_num))

/-- The intervals of the lower directions of a pair. -/
def pairEdge : MovingGrid P fun _ : Fin 1 ↦ 1 :=
  edgeGrid P ![-9, 8] ![-8, 9] (fun x ↦ by fin_cases x <;> norm_num)
    (Sites.Exchange.monotone_pair (by norm_num)) (Sites.Exchange.monotone_pair (by norm_num))

/-- The box of the exchange around its saddle, cut at zero. -/
def gammaGrid : MovingGrid P fun r ↦ (pairIndex r).len :=
  Sites.Exchange.boxGrid P
    (fun d ↦ match d with
      | 0 => (![-1, -1 / 16, -1 / 512, 1 / 32] : Fin 4 → ℝ)
      | 1 => (![-1 / 10000, 1 / 20000, 2] : Fin 3 → ℝ))
    (fun d ↦ match d with
      | 0 => (![-1 / 2, -1 / 32, 1 / 512, 1 / 16] : Fin 4 → ℝ)
      | 1 => (![-1 / 20000, 1 / 10000, 3] : Fin 3 → ℝ))
    (fun d ↦ match d with
      | 0 => fun j : Fin 4 ↦ by fin_cases j <;> norm_num
      | 1 => fun j : Fin 3 ↦ by fin_cases j <;> norm_num)
    (fun d ↦ match d with
      | 0 => monotone_quad (by norm_num) (by norm_num) (by norm_num)
      | 1 => Sites.Exchange.monotone_triple (by norm_num) (by norm_num))
    (fun d ↦ match d with
      | 0 => monotone_quad (by norm_num) (by norm_num) (by norm_num)
      | 1 => Sites.Exchange.monotone_triple (by norm_num) (by norm_num))

/-- The intervals of a pair centred at zero: those of the turned corner half way. -/
def centredPairGrid : MovingGrid P fun r ↦ (pairIndex r).len :=
  Sites.Exchange.boxGrid P
    (fun d ↦ match d with
      | 0 => (![-9 / 2, -37 / 16, -1 / 128, 27 / 16] : Fin 4 → ℝ)
      | 1 => (![-3, 1 / 16, 2] : Fin 3 → ℝ))
    (fun d ↦ match d with
      | 0 => (![-7 / 2, -27 / 16, 1 / 128, 37 / 16] : Fin 4 → ℝ)
      | 1 => (![-2, 1 / 8, 3] : Fin 3 → ℝ))
    (fun d ↦ match d with
      | 0 => fun j : Fin 4 ↦ by fin_cases j <;> norm_num
      | 1 => fun j : Fin 3 ↦ by fin_cases j <;> norm_num)
    (fun d ↦ match d with
      | 0 => monotone_quad (by norm_num) (by norm_num) (by norm_num)
      | 1 => Sites.Exchange.monotone_triple (by norm_num) (by norm_num))
    (fun d ↦ match d with
      | 0 => monotone_quad (by norm_num) (by norm_num) (by norm_num)
      | 1 => Sites.Exchange.monotone_triple (by norm_num) (by norm_num))

end Ends

/-! ### Bending the saddle -/

/-- The parameter of the interval as a number, the time of the bending. -/
def bendTime : C(I, ℝ) := ⟨fun t ↦ (t : ℝ), continuous_subtype_val⟩

/-- Critical in the first time near the middle row, the negated bent function is small. -/
theorem neg_bent_le_of_critical {t a b : ℝ} (ht01 : t ∈ Icc (0 : ℝ) 1) (ha : a ≤ 1 / 2)
    (hb₁ : -(1 / 512) ≤ b)
    (hb₂ : b ≤ 1 / 512) (h : bentSlope t a b = 0) : -bent t a b ≤ 1 / 20000 := by
  obtain ⟨ht, ht'⟩ := ht01
  simp only [bent, bentSlope] at h ⊢
  have hfac : 1 / 2 ≤ 2 - 3 * (1 - t) * a := by nlinarith
  have hab : a * (2 - 3 * (1 - t) * a) = -(1 - t) * b := by linarith
  have hsmall : |a| ≤ 1 / 256 := by
    have e := congrArg abs hab
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (le_trans (by norm_num) hfac),
      abs_of_nonneg (sub_nonneg.2 ht')] at e
    nlinarith [abs_nonneg a, abs_nonneg b, abs_le.2 ⟨hb₁, hb₂⟩,
      mul_le_mul_of_nonneg_left hfac (abs_nonneg a), mul_nonneg ht (abs_nonneg b)]
  obtain ⟨ha₁, ha₂⟩ := abs_le.1 hsmall
  have e : -(-(1 - t) * a ^ 3 + a ^ 2 + (1 - t) * a * b - t * b ^ 2) =
      a ^ 2 * (1 - 2 * (1 - t) * a) + t * b ^ 2 := by
    linear_combination (-a) * h
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left (show 1 - 2 * (1 - t) * a ≤ 2 by nlinarith)
    (sq_nonneg a), mul_le_mul_of_nonneg_right ht' (sq_nonneg b),
    sq_le_sq' ha₁ ha₂, sq_le_sq' hb₁ hb₂]

/-- **The first segment**: bending the saddle in its box. -/
theorem isSaddleCorner_bend :
    IsSaddleCorner (gammaGrid I) (exchangeEdge I) (gammaEdge I) (bentProfile (-1) bendTime)
      (exchangeCovector I) := by
  have hbox : ∀ t, ∀ z ∈ cornerPlane (gammaGrid I) (gammaEdge I) t,
      -z 0 - 3 / 16 * (1 - (t : ℝ)) * z 1 ≤ 1 / 2 ∧
        |-z 0 - 3 / 16 * (1 - (t : ℝ)) * z 1| ≤ 5 ∧ |z 1| ≤ 1 / 16 := fun t z hz ↦ by
    obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ := hz
    simp [gammaGrid, gammaEdge, edgeGrid, Sites.Exchange.boxGrid] at h₁ h₂ h₃ h₄
    exact ⟨by nlinarith [t.2.1, t.2.2],
      abs_le.2 ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩,
      abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hval : ∀ (t : I) (z : Coord 2), bentProfile (-1) bendTime (z, t) =
      -bent t (-z 0 - 3 / 16 * (1 - (t : ℝ)) * z 1) (z 1) := fun t z ↦ by
    simp [bentProfile, bendTime]
  have hslope : ∀ (t : I) (z : Coord 2),
      fibreDeriv (bentProfile (-1) bendTime) (z, t) (Pi.single 0 1) = 0 →
        bentSlope t (-z 0 - 3 / 16 * (1 - (t : ℝ)) * z 1) (z 1) = 0 := fun t z h ↦ by
    simpa [fibreDeriv_bentProfile (show (-1 : ℝ) * -1 = 1 by norm_num), bendTime] using h
  have horigin : ∀ (t : I) z, z ∈ cornerPlane (gammaGrid I) (gammaEdge I) t →
      fibreDeriv (bentProfile (-1) bendTime) (z, t) = 0 → z = 0 := fun t z hz h ↦
    bentProfile_eq_zero_of_critical (by norm_num) (show bendTime t ∈ _ from t.2)
      (by simpa [bendTime] using (hbox t z hz).1) h
  refine ⟨isSmoothAlongFibres_bentProfile _ _, fun x t h ↦ ?_, fun x t s hs z hz ↦ ?_,
    fun x t z hz ha ↦ ?_, fun v hv t z hz hb hd ↦ ?_, fun t z hz hb hd ↦ ?_,
    fun y hy t z hz hd hI ↦ ?_, fun _ h ↦ ?_, fun t z hz hd ↦ ?_⟩
  · fin_cases x <;> norm_num [exchangeEdge, edgeGrid] at h
  · have hs2 : 400 ≤ s ^ 2 := by
      fin_cases x <;> simp [exchangeEdge, edgeGrid] at hs <;> nlinarith [hs.1, hs.2]
    obtain ⟨-, ha, hb⟩ := hbox t z hz
    have := abs_le.1 (abs_bent_le t.2 ha hb)
    rw [hval]
    simp [gammaGrid, Sites.Exchange.boxGrid]
    linarith
  · obtain ⟨-, -, hb⟩ := hbox t z hz
    obtain ⟨hb₁, hb₂⟩ := abs_le.1 hb
    rw [hval]
    change _ ≤ (-1 / 10000 : ℝ)
    fin_cases x <;> simp [gammaEdge, edgeGrid] at ha
    · linarith [bent_middle_pos t.2 (a := -z 0 - 3 / 16 * (1 - (t : ℝ)) * z 1)
        ⟨by nlinarith [ha.2, t.2.1, t.2.2], by nlinarith [ha.1, t.2.1, t.2.2]⟩ hb]
    · linarith [bent_end_pos t.2 (a := -z 0 - 3 / 16 * (1 - (t : ℝ)) * z 1)
        (by nlinarith [ha.1, t.2.1, t.2.2]) hb]
  · obtain ⟨ha, -, hb₂⟩ := hbox t z hz
    have hb₁ : 1 / 32 ≤ |z 1| := by
      rcases hv with rfl | rfl <;> simp [gammaGrid, Sites.Exchange.boxGrid] at hb
      · exact le_trans (by linarith [hb.2]) (neg_le_abs _)
      · exact le_trans (by linarith [hb.1]) (le_abs_self _)
    rw [hval]
    change (1 / 10000 : ℝ) ≤ _
    linarith [bent_inner_lt t.2 hb₁ hb₂ ha (hslope t z hd)]
  · obtain ⟨ha, -, -⟩ := hbox t z hz
    have hb' : |z 1| ≤ 1 / 512 := by
      simp [gammaGrid, Sites.Exchange.boxGrid] at hb
      exact abs_le.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩
    obtain ⟨hb₁, hb₂⟩ := abs_le.1 hb'
    have h := hslope t z hd
    rw [hval]
    change _ ≤ (1 / 20000 : ℝ)
    exact neg_bent_le_of_critical t.2 ha hb₁ hb₂ h
  · rw [horigin t z hz hd] at hI
    revert hI hy
    fin_cases y <;> norm_num [gammaGrid, Sites.Exchange.boxGrid, bentProfile, bent]
  · simpa [exchangeCovector] using congrFun h 1
  · obtain rfl := horigin t z hz hd
    have ht := t.2.1
    have ht' := t.2.2
    refine ⟨?_, ![1, 2], ?_, ?_⟩
    · simp [planeForm_bentProfile (show (-1 : ℝ) * -1 = 1 by norm_num), bendTime]
      nlinarith [sq_nonneg (1 - (t : ℝ))]
    · simp [planeForm_bentProfile (show (-1 : ℝ) * -1 = 1 by norm_num), bendTime]
      nlinarith
    · simp [exchangeCovector, dotProduct, Fin.sum_univ_two]

/-! ### Growing, lowering and turning -/

/-- The planar covector turning to the first coordinate. -/
def turnCovector : C(I, Coord 2) :=
  ⟨fun t ↦ ![2 - (t : ℝ), (t : ℝ) - 1], by fun_prop⟩

/-- The left ends of the growing intervals in the second direction of the plane. -/
theorem linearGrid_grow_lo (t : I) (v : Fin 4) :
    (linearGrid (gammaGrid Unit) (centredPairGrid Unit)).lo 0 v t =
      (1 - (t : ℝ)) * (![-1, -1 / 16, -1 / 512, 1 / 32] : Fin 4 → ℝ) v +
        (t : ℝ) * (![-9 / 2, -37 / 16, -1 / 128, 27 / 16] : Fin 4 → ℝ) v :=
  rfl

/-- The right ends of the growing intervals in the second direction of the plane. -/
theorem linearGrid_grow_hi (t : I) (v : Fin 4) :
    (linearGrid (gammaGrid Unit) (centredPairGrid Unit)).hi 0 v t =
      (1 - (t : ℝ)) * (![-1 / 2, -1 / 32, 1 / 512, 1 / 16] : Fin 4 → ℝ) v +
        (t : ℝ) * (![-7 / 2, -27 / 16, 1 / 128, 37 / 16] : Fin 4 → ℝ) v :=
  rfl

/-- The left ends of the growing intervals of the level. -/
theorem linearGrid_grow_level_lo (t : I) (y : Fin 3) :
    (linearGrid (gammaGrid Unit) (centredPairGrid Unit)).lo 1 y t =
      (1 - (t : ℝ)) * (![-1 / 10000, 1 / 20000, 2] : Fin 3 → ℝ) y +
        (t : ℝ) * (![-3, 1 / 16, 2] : Fin 3 → ℝ) y :=
  rfl

/-- The right ends of the growing intervals of the level. -/
theorem linearGrid_grow_level_hi (t : I) (y : Fin 3) :
    (linearGrid (gammaGrid Unit) (centredPairGrid Unit)).hi 1 y t =
      (1 - (t : ℝ)) * (![-1 / 20000, 1 / 10000, 3] : Fin 3 → ℝ) y +
        (t : ℝ) * (![-2, 1 / 8, 3] : Fin 3 → ℝ) y :=
  rfl

/-- **The second segment**: the intervals grow around `b ^ 2 - a ^ 2`. -/
theorem isSaddleCorner_grow :
    IsSaddleCorner (linearGrid (gammaGrid Unit) (centredPairGrid Unit))
      (linearGrid (exchangeEdge Unit) (pairEdge Unit))
      (linearGrid (gammaEdge Unit) (pairEdge Unit)) (foldPlane fun x : ℝ × I ↦ x.1 ^ 2)
      turnCovector := by
  have hspan : ∀ (t : I), ∀ b ∈ Ioo ((linearGrid (gammaGrid Unit) (centredPairGrid Unit)).lo 0
      (1 : Fin 4) t) ((linearGrid (gammaGrid Unit) (centredPairGrid Unit)).hi 0 (3 : Fin 4) t),
      b ^ 2 ≤ (1 / 16 + 9 / 4 * (t : ℝ)) ^ 2 := fun t b hb ↦ by
    simp [linearGrid_grow_lo, linearGrid_grow_hi] at hb
    exact sq_le_sq' (by linarith [hb.1, t.2.1]) (by linarith [hb.2, t.2.1])
  refine isSaddleCorner_foldPlane (IsSmoothAlongFibres.of_contDiff (g := fun b : ℝ ↦ b ^ 2)
    (by fun_prop)) (fun x t h ↦ ?_) (fun x t s hs b hb ↦ ?_) (fun x t a ha b hb ↦ ?_)
    (fun v hv t b hb ↦ ?_) (fun t b hb ↦ ?_) (fun t b _ hd ↦ ?_) fun t h ↦ ?_
  · fin_cases x <;> simp [exchangeEdge, pairEdge, edgeGrid] at h <;>
      linarith [h.1, h.2, t.2.1, t.2.2]
  · have hs2 : 64 ≤ s ^ 2 := by
      fin_cases x <;> simp [exchangeEdge, pairEdge, edgeGrid] at hs <;>
        nlinarith [hs.1, hs.2, t.2.1, t.2.2]
    have := hspan t b hb
    simp [linearGrid_grow_level_lo]
    nlinarith [t.2.1, t.2.2]
  · have ha2 : (13 / 32 + 15 / 2 * (t : ℝ)) ^ 2 ≤ a ^ 2 := by
      fin_cases x <;> simp [gammaEdge, pairEdge, edgeGrid] at ha <;>
        nlinarith [ha.1, ha.2, t.2.1, t.2.2]
    have := hspan t b hb
    simp [linearGrid_grow_level_lo]
    nlinarith [t.2.1, t.2.2]
  · have hb2 : (1 / 32 + 53 / 32 * (t : ℝ)) ^ 2 ≤ b ^ 2 := by
      rcases hv with rfl | rfl <;> simp [linearGrid_grow_lo, linearGrid_grow_hi] at hb <;>
        nlinarith [hb.1, hb.2, t.2.1, t.2.2]
    simp [linearGrid_grow_level_hi]
    nlinarith [t.2.1, t.2.2, sq_nonneg ((t : ℝ) - 1 / 250)]
  · simp [linearGrid_grow_lo, linearGrid_grow_hi,
      linearGrid_grow_level_lo] at hb ⊢
    have hb2 := sq_le_sq' (a := b) (b := 1 / 512 + 3 / 512 * (t : ℝ))
      (by linarith [hb.1]) (by linarith [hb.2])
    nlinarith [t.2.1, t.2.2]
  · have hb0 : b = 0 := by simpa using hd
    subst hb0
    have h2 : deriv (deriv fun x : ℝ ↦ x ^ 2) 0 = 2 := by
      rw [show (deriv fun x : ℝ ↦ x ^ 2) = fun x ↦ 2 * x from
        funext fun x ↦ (hasDerivAt_pow 2 x).deriv.trans (by norm_num)]
      simp
    refine ⟨fun y hy h ↦ ?_, by simp [h2], ![1 - (t : ℝ), 2 - (t : ℝ)], ?_, ?_⟩
    · fin_cases y <;> simp [linearGrid_grow_level_lo, linearGrid_grow_level_hi] at h hy <;>
        linarith [h.1, h.2, t.2.1, t.2.2]
    · simp [h2]
      nlinarith [t.2.2]
    · simp [turnCovector, dotProduct, Fin.sum_univ_two]
      ring
  · have := congrFun h 0
    simp [turnCovector] at this
    linarith [t.2.2]

/-- **The third segment**: the profile moves down by one and steepens. -/
theorem isSaddleCorner_lower :
    IsSaddleCorner (centredPairGrid I) (pairEdge I) (pairEdge I)
      (foldPlane fun x : ℝ × I ↦ (1 + (x.2 : ℝ) / 2) * x.1 ^ 2 - (x.2 : ℝ))
      (ContinuousMap.const I ![1, 0]) := by
  have hspan : ∀ b ∈ Ioo (-37 / 16 : ℝ) (37 / 16), b ^ 2 ≤ 6 := fun b hb ↦ by
    nlinarith [hb.1, hb.2]
  have hdd : ∀ (k m : ℝ), deriv (fun x : ℝ ↦ k * x ^ 2 - m) = fun x ↦ k * (2 * x) := fun k m ↦
    funext fun x ↦ (((hasDerivAt_pow 2 x).const_mul k).sub_const m).deriv.trans (by norm_num)
  refine isSaddleCorner_foldPlane (IsSmoothAlongFibres.of_contDiff_param
    (g := fun x : ℝ × ℝ ↦ (1 + x.2 / 2) * x.1 ^ 2 - x.2) (by fun_prop) (φ := fun t : I ↦ (t : ℝ))
      continuous_subtype_val univ) (fun x t h ↦ ?_) (fun x t s hs b hb ↦ ?_)
    (fun x t a ha b hb ↦ ?_) (fun v hv t b hb ↦ ?_) (fun t b hb ↦ ?_) (fun t b _ hd ↦ ?_)
    fun t h ↦ ?_
  · fin_cases x <;> norm_num [pairEdge, edgeGrid] at h
  · have hs2 : 64 ≤ s ^ 2 := by
      fin_cases x <;> simp [pairEdge, edgeGrid] at hs <;> nlinarith [hs.1, hs.2]
    simp [centredPairGrid, Sites.Exchange.boxGrid] at hb ⊢
    nlinarith [hspan b ⟨by linarith [hb.1], by linarith [hb.2]⟩, t.2.1, t.2.2]
  · have ha2 : 64 ≤ a ^ 2 := by
      fin_cases x <;> simp [pairEdge, edgeGrid] at ha <;> nlinarith [ha.1, ha.2]
    simp [centredPairGrid, Sites.Exchange.boxGrid] at hb ⊢
    nlinarith [hspan b ⟨by linarith [hb.1], by linarith [hb.2]⟩, t.2.1, t.2.2]
  · have hb2 : (27 / 16) ^ 2 ≤ b ^ 2 := by
      rcases hv with rfl | rfl <;> simp [centredPairGrid, Sites.Exchange.boxGrid] at hb <;>
        nlinarith [hb.1, hb.2]
    simp [centredPairGrid, Sites.Exchange.boxGrid]
    nlinarith [t.2.1, t.2.2]
  · simp [centredPairGrid, Sites.Exchange.boxGrid] at hb ⊢
    have hb2 := sq_le_sq' (a := b) (b := 1 / 128) (by linarith [hb.1]) (by linarith [hb.2])
    nlinarith [t.2.1, t.2.2]
  · simp only [hdd] at hd ⊢
    have hb0 : b = 0 := by nlinarith [t.2.1]
    subst hb0
    have h2 : deriv (fun x : ℝ ↦ (1 + (t : ℝ) / 2) * (2 * x)) 0 = (1 + (t : ℝ) / 2) * 2 := by
      simp
    refine ⟨fun y hy h ↦ ?_, by rw [h2]; linarith [t.2.1], ![0, 1], ?_, by simp [dotProduct]⟩
    · fin_cases y <;> simp [centredPairGrid, Sites.Exchange.boxGrid] at h hy <;>
        linarith [h.1, h.2, t.2.1, t.2.2]
    · rw [h2]
      simp
      linarith [t.2.1]
  · simpa using congrFun h 0

/-- The left ends of the turning intervals. -/
theorem linearGrid_turned_lo (t : I) (v : Fin 4) :
    (linearGrid (centredPairGrid Unit) (pairGrid Unit)).lo 0 v t = turnedLo t v := by
  change (1 - (t : ℝ)) * (![-9 / 2, -37 / 16, -1 / 128, 27 / 16] : Fin 4 → ℝ) v +
    (t : ℝ) * (![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ) v = _
  fin_cases v <;> simp [turnedLo] <;> ring

/-- The right ends of the turning intervals. -/
theorem linearGrid_turned_hi (t : I) (v : Fin 4) :
    (linearGrid (centredPairGrid Unit) (pairGrid Unit)).hi 0 v t = turnedHi t v := by
  change (1 - (t : ℝ)) * (![-7 / 2, -27 / 16, 1 / 128, 37 / 16] : Fin 4 → ℝ) v +
    (t : ℝ) * (![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ) v = _
  fin_cases v <;> simp [turnedHi] <;> ring

/-- **The fourth segment**: the centred profile turns to the standard cubic. -/
theorem isSaddleCorner_turn :
    IsSaddleCorner (linearGrid (centredPairGrid Unit) (pairGrid Unit)) (pairEdge I) (pairEdge I)
      (foldPlane fun x : ℝ × I ↦ turnedProfile x.2 x.1) (ContinuousMap.const I ![1, 0]) := by
  have h₁ : ∀ t : I, (-1 : ℝ) ≤ t := fun t ↦ by linarith [t.2.1]
  have hlevel : ∀ (t : I) (y : Fin 3),
      (linearGrid (centredPairGrid Unit) (pairGrid Unit)).lo 1 y t =
          (![-3, 1 / 16, 2] : Fin 3 → ℝ) y ∧
      (linearGrid (centredPairGrid Unit) (pairGrid Unit)).hi 1 y t =
        (![-2, 1 / 8, 3] : Fin 3 → ℝ) y := fun t y ↦ by
    constructor
    · change (1 - (t : ℝ)) * (![-3, 1 / 16, 2] : Fin 3 → ℝ) y +
        (t : ℝ) * (![-3, 1 / 16, 2] : Fin 3 → ℝ) y = _
      ring
    · change (1 - (t : ℝ)) * (![-2, 1 / 8, 3] : Fin 3 → ℝ) y +
        (t : ℝ) * (![-2, 1 / 8, 3] : Fin 3 → ℝ) y = _
      ring
  have hbound : ∀ (t : I), ∀ b ∈ Ioo (turnedLo (t : ℝ) 1) (turnedHi (t : ℝ) 3),
      turnedProfile t b ≤ 40 := fun t b hb ↦ by
    simp [turnedLo, turnedHi] at hb
    have hY : (b - (t : ℝ)) ^ 2 ≤ 9 := by nlinarith [hb.1, hb.2, t.2.1, t.2.2]
    have hY' : b - (t : ℝ) ≤ 3 := by nlinarith [hb.2, t.2.2]
    unfold turnedProfile
    nlinarith [mul_le_mul_of_nonneg_left hY' (mul_nonneg t.2.1 (sq_nonneg (b - (t : ℝ)))),
      mul_le_mul_of_nonneg_right t.2.2 (sq_nonneg (b - (t : ℝ)))]
  refine isSaddleCorner_foldPlane (IsSmoothAlongFibres.of_contDiff_param
    (g := fun x : ℝ × ℝ ↦ turnedProfile x.2 x.1) contDiff_turnedProfile
    (φ := fun t : I ↦ (t : ℝ)) continuous_subtype_val univ) (fun x t h ↦ ?_)
    (fun x t s hs b hb ↦ ?_) (fun x t a ha b hb ↦ ?_) (fun v hv t b hb ↦ ?_) (fun t b hb ↦ ?_)
    (fun t b hb hd ↦ ?_) fun t h ↦ ?_
  · fin_cases x <;> norm_num [pairEdge, edgeGrid] at h
  · have hs2 : 64 ≤ s ^ 2 := by
      fin_cases x <;> simp [pairEdge, edgeGrid] at hs <;> nlinarith [hs.1, hs.2]
    rw [linearGrid_turned_lo, linearGrid_turned_hi] at hb
    rw [(hlevel t 0).1]
    have := hbound t b hb
    norm_num
    linarith
  · have ha2 : 64 ≤ a ^ 2 := by
      fin_cases x <;> simp [pairEdge, edgeGrid] at ha <;> nlinarith [ha.1, ha.2]
    rw [linearGrid_turned_lo, linearGrid_turned_hi] at hb
    rw [(hlevel t 0).1]
    have := hbound t b hb
    norm_num
    linarith
  · rw [linearGrid_turned_lo, linearGrid_turned_hi] at hb
    rw [(hlevel t 1).2]
    simpa using turnedProfile_end (h₁ t) t.2.2 hv hb
  · rw [linearGrid_turned_lo, linearGrid_turned_hi] at hb
    rw [(hlevel t 1).1]
    simpa using turnedProfile_cut (h₁ t) t.2.2 hb
  · rw [linearGrid_turned_lo, linearGrid_turned_hi] at hb
    obtain ⟨rfl, hval⟩ := eq_of_turnedProfile_critical (h₁ t) t.2.2 hb hd
    have h2 : deriv (deriv fun x ↦ turnedProfile t x) (t : ℝ) = 3 := by
      rw [show (deriv fun x ↦ turnedProfile t x) =
        fun x ↦ 3 * (x - (t : ℝ)) * (1 + (t : ℝ) * (x - (t : ℝ)) / 2) from
          funext fun x ↦ (hasDerivAt_turnedProfile t x).deriv]
      have h' := (hasDerivAt_id' (t : ℝ)).sub_const (t : ℝ)
      exact ((h'.const_mul 3).mul (((h'.const_mul (t : ℝ)).div_const 2).const_add 1)).deriv.trans
        (by simp)
    refine ⟨fun y hy hI ↦ ?_, by rw [h2]; norm_num, ![0, 1], ?_, by simp [dotProduct]⟩
    · rw [hval, (hlevel t y).1, (hlevel t y).2] at hI
      revert hI hy
      fin_cases y <;> norm_num
    · rw [h2]
      norm_num
  · simpa using congrFun h 0

end CobordismGeneral.Values
