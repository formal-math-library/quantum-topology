/-
The ratio of the forms at four points around a crossing, and its arguments along the curves.
-/
import Canon.Lemmas.FloerAnalysis.TRI.DivisorPencil

/-!
# The ratio at a crossing

For four points `pencilPoint p (± κ)`, `pencilPoint p (± i κ)` around a crossing `p`, the ratio
of their forms is `(x² - κ² y²) / (x² + κ² y²)`.  It is `-1` at `p` and near `1` away from it.
On a curve through `p` whose squared direction is on one side of `κ²` it avoids a ray, so it has
a continuous argument there, which is `± π` at `p`.

## Main results

* `FloerAnalysis.continuousOn_cornerAngle`: the argument along a curve is continuous.
* `FloerAnalysis.exp_cornerAngle`: it is an argument of the ratio.
* `FloerAnalysis.cornerAngle_self`, `FloerAnalysis.cornerAngle_eq_arg`: its values.
-/

noncomputable section

namespace FloerAnalysis

open HeegaardFloer HeegaardFloer.DivisorLift Complex Metric Set Filter
open scoped Topology Real ComplexConjugate

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S} {κ : ℂ} {δ : ℝ} {ν : ℤ}

/-- The coordinate about `p` of a point, squared. -/
def sqCoord (p s : S) : ℂ := (chartAt ℂ p s - chartAt ℂ p p) ^ 2

/-- The point `s` lies at distance less than `δ` from `p`, in the coordinate about `p`. -/
def IsNear (p : S) (δ : ℝ) (s : S) : Prop :=
  s ∈ (chartAt ℂ p).source ∧ ‖chartAt ℂ p s - chartAt ℂ p p‖ < δ

/-- The curve `C` is on the side `ν` of the direction `κ²` near `p`: for `ν = ± 1` the squares
of its coordinates near `p` are on that side of the line of `κ²`, and for `ν = 0` it does not
come near `p`. -/
def HasCornerSide (p : S) (κ : ℂ) (δ : ℝ) (C : Set S) (ν : ℤ) : Prop :=
  (ν = 0 ∨ ν = 1 ∨ ν = -1) ∧ ∀ s ∈ C, IsNear p δ s →
    ν ≠ 0 ∧ (s ≠ p → 0 < (ν : ℝ) * (sqCoord p s * conj (κ ^ 2)).im)

/-- The ratio of the four forms. -/
def cornerRatio (p : S) (κ : ℂ) (s : S) : ℂ :=
  pencilForm p κ s * pencilForm p (-κ) s /
    (pencilForm p (I * κ) s * pencilForm p (-(I * κ)) s)

/-- The ratio in the coordinates of the vector of the point. -/
theorem cornerRatio_eq (p : S) (κ : ℂ) (s : S) : cornerRatio p κ s =
    ((pointPair p s).1 ^ 2 - κ ^ 2 * (pointPair p s).2 ^ 2) /
      ((pointPair p s).1 ^ 2 + κ ^ 2 * (pointPair p s).2 ^ 2) := by
  simp only [cornerRatio, pencilForm]
  congr 1
  · ring
  · linear_combination (-(κ ^ 2) * (pointPair p s).2 ^ 2) * I_sq

/-- The branch of the argument on the side `ν`. -/
def cornerAngle (p : S) (κ : ℂ) (ν : ℤ) (s : S) : ℝ :=
  Complex.arg (Complex.exp (((-(ν * (π / 2)) : ℝ) : ℂ) * I) * cornerRatio p κ s) + ν * (π / 2)

/-- At the crossing the ratio is `-1`. -/
theorem cornerRatio_self (hκ : κ ≠ 0) : cornerRatio p κ p = -1 := by
  rw [cornerRatio_eq, pointPair_self]
  have h : κ ^ 2 * ((radius p : ℝ) : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hκ) (pow_ne_zero 2 (ofReal_ne_zero.2 (radius_pos p).ne'))
  simp [neg_div, div_self h]

/-- The branch at the crossing. -/
theorem cornerAngle_self (hκ : κ ≠ 0) (hν : ν = 1 ∨ ν = -1) :
    cornerAngle p κ ν p = ν * π := by
  rw [cornerAngle, cornerRatio_self hκ]
  rcases hν with rfl | rfl
  · have : Complex.exp (((-((1 : ℤ) * (π / 2)) : ℝ) : ℂ) * I) * -1 = I := by
      push_cast
      rw [one_mul, neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
      simp
    rw [this, arg_I]
    push_cast
    ring
  · have : Complex.exp (((-((-1 : ℤ) * (π / 2)) : ℝ) : ℂ) * I) * -1 = -I := by
      push_cast
      rw [show -(-1 * ((π : ℂ) / 2)) * I = (π : ℂ) / 2 * I by ring, Complex.exp_pi_div_two_mul_I]
      simp
    rw [this, arg_neg_I]
    push_cast
    ring

/-- Away from the crossing the square of the coordinate dominates. -/
theorem re_cornerRatio_pos (hδ : 0 < δ) (hκ : ‖κ‖ * radius p < δ) {s : S}
    (hs : ¬ IsNear p δ s) : 0 < (cornerRatio p κ s).re := by
  rw [cornerRatio_eq]
  set X := (pointPair p s).1 ^ 2 with hX
  set Y := κ ^ 2 * (pointPair p s).2 ^ 2 with hY
  have hlt : ‖Y‖ < ‖X‖ := by
    rw [hX, hY, ← mul_pow, norm_pow, norm_pow]
    refine pow_lt_pow_left₀ ?_ (norm_nonneg _) two_ne_zero
    by_cases hsrc : s ∈ (chartAt ℂ p).source
    · have hd : δ ≤ ‖chartAt ℂ p s - chartAt ℂ p p‖ := le_of_not_gt fun h => hs ⟨hsrc, h⟩
      simp only [pointPair, if_pos hsrc, norm_mul, Complex.norm_of_nonneg (le_max_right _ (0 : ℝ))]
      refine lt_of_le_of_lt ?_ (hκ.trans_le hd)
      exact mul_le_mul_of_nonneg_left
        (max_le (by linarith) (radius_pos p).le) (norm_nonneg κ)
    · simp [pointPair, hsrc]
  have h2 : normSq Y < normSq X := by
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq]
    gcongr
  have hne : X + Y ≠ 0 := fun h => by
    rw [eq_neg_of_add_eq_zero_left h, norm_neg] at hlt
    exact lt_irrefl _ hlt
  rw [div_re, ← add_div]
  refine div_pos ?_ (normSq_pos.2 hne)
  simp only [normSq_apply] at h2
  simp only [sub_re, sub_im, add_re, add_im]
  nlinarith

/-- Near the crossing the denominator of the ratio is not zero, and the ratio is on the side
of the curve. -/
theorem cornerRatio_side (hκ : κ ≠ 0) {C : Set S} (hC : HasCornerSide p κ δ C ν)
    (hδr : δ ≤ radius p) {s : S} (hsC : s ∈ C) (hs : IsNear p δ s) :
    cornerRatio p κ s ≠ 0 ∧ 0 ≤ (ν : ℝ) * (cornerRatio p κ s).im ∧
      (pointPair p s).1 ^ 2 + κ ^ 2 * (pointPair p s).2 ^ 2 ≠ 0 := by
  obtain ⟨hν, hside⟩ := hC.2 s hsC hs
  obtain rfl | hne := eq_or_ne s p
  · refine ⟨by simp [cornerRatio_self hκ], by simp [cornerRatio_self hκ], ?_⟩
    rw [pointPair_self]
    simpa using ⟨hκ, (radius_pos s).ne'⟩
  have him := hside hne
  have hy : 0 < radius p - ‖chartAt ℂ p s - chartAt ℂ p p‖ := by linarith [hs.2]
  rw [cornerRatio_eq]
  simp only [pointPair, if_pos hs.1, max_eq_left hy.le]
  rw [show (chartAt ℂ p s - chartAt ℂ p p) ^ 2 = sqCoord p s from rfl]
  set X := sqCoord p s
  set e : ℝ := radius p - ‖chartAt ℂ p s - chartAt ℂ p p‖
  set K := κ ^ 2
  rw [show (e : ℂ) ^ 2 = ((e ^ 2 : ℝ) : ℂ) by push_cast; rfl]
  have hK : (X * conj K).im ≠ 0 := fun h => by simp [h] at him
  have hn : ∀ c : ℝ, X + K * (c : ℂ) ≠ 0 := fun c h => hK (by
    rw [eq_neg_of_add_eq_zero_left h]
    simp
    ring)
  have hd := hn (e ^ 2)
  refine ⟨div_ne_zero ?_ hd, ?_, hd⟩
  · rw [sub_eq_add_neg, ← mul_neg, ← ofReal_neg]
    exact hn _
  rw [div_im, ← sub_div, mul_div_assoc']
  refine div_nonneg ?_ (normSq_nonneg _)
  simp only [mul_im, conj_re, conj_im] at him
  simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
  nlinarith [mul_pos (pow_pos hy 2) him]

/-- On a curve with a side the denominator of the ratio has no zero. -/
theorem cornerRatio_den_ne_zero (hκ : κ ≠ 0) (hδ : 0 < δ) (hδr : δ ≤ radius p)
    (hκδ : ‖κ‖ * radius p < δ) {C : Set S} (hC : HasCornerSide p κ δ C ν) {s : S}
    (hsC : s ∈ C) : (pointPair p s).1 ^ 2 + κ ^ 2 * (pointPair p s).2 ^ 2 ≠ 0 := by
  by_cases hs : IsNear p δ s
  · exact (cornerRatio_side hκ hC hδr hsC hs).2.2
  · intro h
    have := re_cornerRatio_pos hδ hκδ hs
    simp [cornerRatio_eq, h] at this

/-- On a curve with a side the rotated ratio is in the slit plane. -/
theorem mul_cornerRatio_mem_slitPlane (hκ : κ ≠ 0) (hδ : 0 < δ) (hδr : δ ≤ radius p)
    (hκδ : ‖κ‖ * radius p < δ) {C : Set S} (hC : HasCornerSide p κ δ C ν) {s : S}
    (hsC : s ∈ C) :
    Complex.exp (((-(ν * (π / 2)) : ℝ) : ℂ) * I) * cornerRatio p κ s ∈ slitPlane := by
  set H := cornerRatio p κ s with hH
  have key : H ≠ 0 ∧ (0 < H.re ∨ (ν ≠ 0 ∧ 0 ≤ (ν : ℝ) * H.im)) := by
    by_cases hs : IsNear p δ s
    · obtain ⟨hne, hside, -⟩ := cornerRatio_side hκ hC hδr hsC hs
      exact ⟨hne, Or.inr ⟨(hC.2 s hsC hs).1, hside⟩⟩
    · have hre := re_cornerRatio_pos hδ hκδ hs
      exact ⟨fun h => by simp [← hH, h] at hre, Or.inl hre⟩
  obtain ⟨hne, hor⟩ := key
  rw [mem_slitPlane_iff]
  rcases hC.1 with rfl | rfl | rfl
  · rcases hor with h | h
    · simp [h]
    · exact absurd rfl h.1
  · have : Complex.exp (((-((1 : ℤ) * (π / 2)) : ℝ) : ℂ) * I) = -I := by
      push_cast
      rw [one_mul, neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
      simp
    rw [this]
    simp only [neg_mul, neg_re, neg_im, I_mul_re, I_mul_im, neg_neg, neg_ne_zero]
    by_cases hre : H.re = 0
    · refine Or.inl ?_
      rcases hor with h | ⟨-, h⟩
      · exact absurd hre h.ne'
      · push_cast at h
        rw [one_mul] at h
        exact lt_of_le_of_ne h fun e => hne (Complex.ext hre e.symm)
    · exact Or.inr hre
  · have : Complex.exp (((-((-1 : ℤ) * (π / 2)) : ℝ) : ℂ) * I) = I := by
      push_cast
      rw [show -(-1 * ((π : ℂ) / 2)) * I = (π : ℂ) / 2 * I by ring, Complex.exp_pi_div_two_mul_I]
    rw [this]
    simp only [I_mul_re, I_mul_im]
    by_cases hre : H.re = 0
    · refine Or.inl ?_
      rcases hor with h | ⟨-, h⟩
      · exact absurd hre h.ne'
      · push_cast at h
        have hlt : H.im < 0 :=
          lt_of_le_of_ne (by linarith) fun e => hne (Complex.ext hre e)
        linarith
    · exact Or.inr hre

/-- The ratio is continuous where its denominator is not zero. -/
theorem continuousAt_cornerRatio [T2Space S] {s : S}
    (hs : (pointPair p s).1 ^ 2 + κ ^ 2 * (pointPair p s).2 ^ 2 ≠ 0) :
    ContinuousAt (cornerRatio p κ) s := by
  rw [show cornerRatio p κ = fun y => ((pointPair p y).1 ^ 2 - κ ^ 2 * (pointPair p y).2 ^ 2) /
      ((pointPair p y).1 ^ 2 + κ ^ 2 * (pointPair p y).2 ^ 2) from funext (cornerRatio_eq p κ)]
  by_cases hsrc : s ∈ (chartAt ℂ p).source
  · have hc := (continuousOn_pointPair p).continuousAt ((chartAt ℂ p).open_source.mem_nhds hsrc)
    exact ((hc.fst.pow 2).sub (continuousAt_const.mul (hc.snd.pow 2))).div
      ((hc.fst.pow 2).add (continuousAt_const.mul (hc.snd.pow 2))) hs
  · refine (continuousAt_const (y := (1 : ℂ))).congr ?_
    filter_upwards [(isClosed_core p).isOpen_compl.mem_nhds fun h => hsrc (core_subset p h)]
      with y hy
    by_cases hy' : y ∈ (chartAt ℂ p).source
    · have hr := radius_lt_of_notMem_core p hy' hy
      have hne : chartAt ℂ p y - chartAt ℂ p p ≠ 0 :=
        norm_pos_iff.1 ((radius_pos p).trans hr)
      simp [pointPair, hy', max_eq_right (show radius p - ‖chartAt ℂ p y - chartAt ℂ p p‖ ≤ 0
        by linarith), hne]
    · simp [pointPair, hy']

/-- The argument along a curve with a side is continuous. -/
theorem continuousOn_cornerAngle [T2Space S] (hκ : κ ≠ 0) (hδ : 0 < δ) (hδr : δ ≤ radius p)
    (hκδ : ‖κ‖ * radius p < δ) {C : Set S} (hC : HasCornerSide p κ δ C ν) :
    ContinuousOn (cornerAngle p κ ν) C := fun s hs => by
  refine (ContinuousAt.add ?_ continuousAt_const).continuousWithinAt
  exact (continuousAt_arg (mul_cornerRatio_mem_slitPlane hκ hδ hδr hκδ hC hs)).comp
    (f := fun y => Complex.exp (((-(ν * (π / 2)) : ℝ) : ℂ) * I) * cornerRatio p κ y)
    (continuousAt_const.mul
      (continuousAt_cornerRatio (cornerRatio_den_ne_zero hκ hδ hδr hκδ hC hs)))

/-- The branch is an argument of the ratio. -/
theorem exp_cornerAngle {s : S} (h : cornerRatio p κ s ≠ 0) :
    Complex.exp (cornerAngle p κ ν s * I) = cornerRatio p κ s / ‖cornerRatio p κ s‖ := by
  set a : ℂ := Complex.exp (((-(ν * (π / 2)) : ℝ) : ℂ) * I) with ha
  have hn : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hinv : Complex.exp ((((ν : ℝ) * (π / 2) : ℝ) : ℂ) * I) = a⁻¹ := by
    rw [ha, ← Complex.exp_neg]
    push_cast
    ring_nf
  rw [cornerAngle, ← ha, ofReal_add, add_mul, Complex.exp_add,
    ModelDisk.exp_arg_mul_I (mul_ne_zero (Complex.exp_ne_zero _) h), norm_mul, hn, one_mul,
    hinv, div_mul_eq_mul_div, mul_comm a, mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _),
    mul_one]

/-- Away from the crossing every branch is the principal argument. -/
theorem cornerAngle_eq_arg (hν : ν = 0 ∨ ν = 1 ∨ ν = -1) {s : S}
    (h : 0 < (cornerRatio p κ s).re) :
    cornerAngle p κ ν s = Complex.arg (cornerRatio p κ s) := by
  set H := cornerRatio p κ s with hH
  have harg := abs_lt.1 ((Complex.abs_arg_lt_pi_div_two_iff).2 (Or.inl h))
  have hν' : (ν : ℝ) = 0 ∨ (ν : ℝ) = 1 ∨ (ν : ℝ) = -1 := by
    rcases hν with rfl | rfl | rfl <;> simp
  have hpi := Real.pi_pos
  have hmem : H.arg - ν * (π / 2) ∈ Ioc (-π) π := by
    rcases hν' with e | e | e <;> rw [e] <;> constructor <;> linarith [harg.1, harg.2]
  have heq : Complex.exp (((-(ν * (π / 2)) : ℝ) : ℂ) * I) * H =
      (‖H‖ : ℂ) * Complex.exp (((H.arg - ν * (π / 2) : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I H]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hnorm : 0 < ‖H‖ := norm_pos_iff.2 fun e => by simp [e] at h
  rw [cornerAngle, ← hH, heq, Complex.arg_real_mul _ hnorm, Complex.arg_exp_mul_I,
    (toIocMod_eq_self _).2 (by rwa [show -π + 2 * π = π by ring])]
  ring

end FloerAnalysis
