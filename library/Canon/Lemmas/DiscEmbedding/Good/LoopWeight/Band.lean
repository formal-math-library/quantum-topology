/-
The loop round the band of a banded square torus has the sum of the weights of the two lines.
-/
import Canon.Lemmas.DiscEmbedding.Good.LoopWeight
import Canon.Lemmas.DiscEmbedding.Good.SquareCircle
import Canon.Lemmas.DiscEmbedding.Grope.TorusLoops
import Canon.Lemmas.FundamentalGroup.ConjLoop
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Weights on a banded torus

The product of a circle and the boundary of a square of radius `p`, less a band of half width `r`
on one side, is a punctured torus.  The loop round the band is a commutator of the square and of
the circle through a point of the square off the band, so its weight is at least the sum of theirs.

## Main definitions

* `DiscEmbedding.bandedSquare r p`: the banded torus, periodic in the first variable.

## Main results

* `DiscEmbedding.LoopWeight.of_bandedSquare`: the weight of the loop round the band.
-/

open Set Complex Function
open FundamentalGroup (RepresentsLoop fromPath fundamentalGroupMulEquivOfPath)
open scoped unitInterval commutatorElement

noncomputable section

namespace DiscEmbedding

/-- The line times the boundary of the square of radius `p`, less the bands of half width `r` at
the integers on the side of real part `p`. -/
def bandedSquare (r p : ℝ) : Set (ℝ × ℂ) :=
  {z | squareNorm z.2 = p ∧ ∀ n : ℤ, ¬(z.2.re = p ∧ |z.2.im| < r ∧ |z.1 - n| < r)}

/-- An equivariant map of the line that pushes away from the integers. -/
def bandStretch (x : ℝ) : ℝ := x + Real.sin (2 * Real.pi * x) / 8

theorem bandStretch_neg (x : ℝ) : bandStretch (-x) = -bandStretch x := by
  simp [bandStretch, mul_neg]
  ring

theorem bandStretch_add_int (x : ℝ) (n : ℤ) : bandStretch (x + n) = bandStretch x + n := by
  rw [bandStretch, bandStretch, show 2 * Real.pi * (x + n) =
    2 * Real.pi * x + n * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi]
  ring

/-- Away from the integers by a sixth is sent away by a quarter. -/
theorem bandStretch_mem {x : ℝ} (h : x ∈ Icc (1 / 6 : ℝ) (5 / 6)) :
    bandStretch x ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  have low : ∀ y : ℝ, 1 / 6 ≤ y → y ≤ 5 / 6 → 1 / 4 ≤ bandStretch y := fun y h1 h2 => by
    rcases le_or_gt y (1 / 4) with h3 | h3
    · have := Real.mul_le_sin (x := 2 * Real.pi * y) (by positivity)
        (by nlinarith [Real.pi_pos])
      rw [show 2 / Real.pi * (2 * Real.pi * y) = 4 * y by field_simp; ring] at this
      unfold bandStretch
      linarith
    · rcases le_or_gt y (1 / 2) with h4 | h4
      · have := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * Real.pi * y) (by positivity)
          (by nlinarith [Real.pi_pos])
        unfold bandStretch
        linarith
      · unfold bandStretch
        linarith [Real.neg_one_le_sin (2 * Real.pi * y)]
  have hsymm : bandStretch (1 - x) = 1 - bandStretch x := by
    have h2 := bandStretch_add_int (-x) 1
    rw [bandStretch_neg, Int.cast_one, neg_add_eq_sub] at h2
    linarith
  exact ⟨low x h.1 h.2, by linarith [low (1 - x) (by linarith [h.2]) (by linarith [h.1])]⟩

variable {r p : ℝ}

/-- A number between `r` and `1 - r` is `r` away from every integer. -/
theorem le_abs_sub_intCast {a : ℝ} (h : r ≤ a) (h' : a ≤ 1 - r) (n : ℤ) : r ≤ |a - n| := by
  rcases le_or_gt n 0 with h0 | h0
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast h0
    exact le_trans (by linarith) (le_abs_self _)
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
    exact le_trans (by linarith) (neg_le_abs _)

/-- From an eighth to half a turn the cosine is below the size of the sine. -/
theorem cos_le_abs_sin {t : ℝ} (h : 1 / 8 ≤ |t|) (h' : |t| ≤ 1 / 2) :
    Real.cos (2 * Real.pi * t) ≤ |Real.sin (2 * Real.pi * t)| := by
  wlog ht : 0 ≤ t generalizing t
  · simpa [mul_neg] using this (t := -t) (by rwa [abs_neg]) (by rwa [abs_neg]) (by linarith)
  rw [abs_of_nonneg ht] at h h'
  rcases le_or_gt t (1 / 4) with h4 | h4
  · refine le_trans ?_ (le_abs_self _)
    calc Real.cos (2 * Real.pi * t) ≤ Real.cos (Real.pi / 4) :=
          Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
            (by nlinarith [Real.pi_pos])
      _ = Real.sin (Real.pi / 4) := by rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
      _ ≤ Real.sin (2 * Real.pi * t) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
            (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  · exact le_trans (Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])) (abs_nonneg _)

/-- The point of the boundary of the square of radius `p` in the direction of `W`. -/
def squareProj (p : ℝ) (W : ℂ) : ℂ := (p / squareNorm W) • W

/-- The radial projection to a square is continuous off the centre. -/
theorem continuousOn_squareProj {α : Type*} [TopologicalSpace α] {g : α → ℂ} {k : Set α}
    (hg : ContinuousOn g k) (h0 : ∀ q ∈ k, g q ≠ 0) :
    ContinuousOn (fun q => squareProj p (g q)) k := by
  have hc : Continuous squareNorm := by
    unfold squareNorm
    fun_prop
  exact ((continuousOn_const.div (hc.comp_continuousOn hg)
    fun q hq => (squareNorm_pos (h0 q hq)).ne').smul hg)

/-- A turn is steep from an eighth to half a turn. -/
theorem steep_of_cos_le_abs_sin (hr : 0 ≤ r) (hrp : r ≤ p) {t : ℝ}
    (ht : Real.cos (2 * Real.pi * t) ≤ |Real.sin (2 * Real.pi * t)|) :
    r * (circlePoint t).re ≤ p * |(circlePoint t).im| := by
  rw [circlePoint_eq]
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
    mul_one, sub_zero, add_zero, zero_add]
  nlinarith [mul_le_mul_of_nonneg_left ht hr,
    mul_le_mul_of_nonneg_right hrp (abs_nonneg (Real.sin (2 * Real.pi * t)))]

/-- The circle as a turn. -/
theorem squareCircle_exp (t : ℝ) : squareCircle p (Circle.exp (2 * Real.pi * t)) =
    squareProj p (circlePoint t) := by
  have h : ((Circle.exp (2 * Real.pi * t) : Circle) : ℂ) = circlePoint t := by
    rw [Circle.coe_exp, circlePoint]
  rw [← h]
  rfl

/-- A point projected radially to the square lies on the banded torus when it is away from the
integers or steep. -/
theorem mem_bandedSquare (hp : 0 < p) {x : ℝ} {W : ℂ} (hW : W ≠ 0)
    (h : (∀ n : ℤ, r ≤ |x - n|) ∨ r * W.re ≤ p * |W.im|) :
    (x, squareProj p W) ∈ bandedSquare r p := by
  have hN := squareNorm_pos hW
  unfold squareProj
  refine ⟨?_, fun n => ?_⟩
  · rw [squareNorm_smul (by positivity), div_mul_cancel₀ _ hN.ne']
  rintro ⟨hre, him, hx⟩
  rcases h with h | h
  · exact absurd (h n) (not_le.2 hx)
  · simp only [real_smul, re_ofReal_mul, im_ofReal_mul, abs_mul] at hre him
    rw [abs_of_pos (div_pos hp hN), div_mul_eq_mul_div, div_lt_iff₀ hN] at him
    rw [div_mul_eq_mul_div, div_eq_iff hN.ne'] at hre
    have : W.re = squareNorm W := mul_left_cancel₀ hp.ne' hre
    rw [this] at h
    linarith

variable {X : Type*} [TopologicalSpace X] {f : ℝ × ℂ → X}

omit [TopologicalSpace X] in
/-- Every integer is a period on the banded torus. -/
theorem apply_add_int_of_mem_bandedSquare
    (hper : ∀ z ∈ bandedSquare r p, f (z.1 + 1, z.2) = f z) {z : ℝ × ℂ}
    (hz : z ∈ bandedSquare r p) (n : ℤ) : f (z.1 + n, z.2) = f z := by
  have hmem : ∀ k : ℤ, (z.1 + k, z.2) ∈ bandedSquare r p := fun k => ⟨hz.1, fun m h =>
    hz.2 (m - k) ⟨h.1, h.2.1, by
      have := h.2.2
      rwa [Int.cast_sub, show z.1 - ((m : ℝ) - k) = z.1 + k - m by ring]⟩⟩
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [← ih, ← hper _ (hmem k)]
    push_cast
    ring_nf
  | pred k ih =>
    rw [← ih, ← hper _ (hmem (-(k : ℤ) - 1))]
    push_cast
    ring_nf

/-- A loop that moves through a family of loops to a circle map represents it. -/
theorem representsLoop_of_family {x : X} {ℓ : Path x x} {γ : C(Circle, X)} (K : ℝ × ℝ → X)
    (hK : ContinuousOn K (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hper : ∀ s ∈ Icc (0 : ℝ) 1, K (s, 0) = K (s, 1)) (h0 : ∀ t : I, ℓ t = K (0, t))
    (h1 : ∀ t : I, γ (Circle.exp (2 * Real.pi * t)) = K (1, t)) :
    RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk ℓ)) γ := by
  obtain ⟨c, hc⟩ := FundamentalGroup.exists_circleMap ℓ
  refine (FundamentalGroup.representsLoop_fromPath ℓ c hc).of_homotopic
    (FundamentalGroup.homotopic_of_square ⟨fun q => K (q.1, q.2), hK.comp_continuous
      (by fun_prop) fun q => ⟨q.1.2, q.2.2⟩⟩ (fun s => hper s s.2) (fun t => ?_) fun t => ?_)
  · rw [hc, h0]
    rfl
  · rw [h1]
    rfl

/-- The punctured plane lies over the banded torus. -/
def bandTorusMap (p : ℝ) (z : ℂ) : ℝ × ℂ :=
  (bandStretch z.re, squareProj p (circlePoint z.im))

/-- Off the discs about the lattice the torus map misses the band. -/
theorem bandTorusMap_mem (hr : 0 < r) (hr4 : r ≤ 1 / 4) (hrp : r ≤ p) {z : ℂ}
    (hz : z ∈ puncturedPlane (1 / 4)) : bandTorusMap p z ∈ bandedSquare r p := by
  have hp : 0 < p := hr.trans_le hrp
  refine mem_bandedSquare hp (circlePoint_ne_zero _) ?_
  by_cases hc : Real.cos (2 * Real.pi * z.im) ≤ |Real.sin (2 * Real.pi * z.im)|
  · exact Or.inr (steep_of_cos_le_abs_sin hr.le hrp hc)
  refine Or.inl fun n => ?_
  have ht := abs_sub_round z.im
  have hperc : ∀ k : ℤ, Real.cos (2 * Real.pi * (z.im - k)) = Real.cos (2 * Real.pi * z.im) ∧
      Real.sin (2 * Real.pi * (z.im - k)) = Real.sin (2 * Real.pi * z.im) := fun k => by
    rw [show 2 * Real.pi * (z.im - k) = 2 * Real.pi * z.im - k * (2 * Real.pi) by ring]
    exact ⟨Real.cos_sub_int_mul_two_pi _ k, Real.sin_sub_int_mul_two_pi _ k⟩
  have ht8 : |z.im - round z.im| < 1 / 8 := by
    by_contra h8
    have := cos_le_abs_sin (not_lt.1 h8) ht
    rw [(hperc _).1, (hperc _).2] at this
    exact hc this
  have hx : ∀ k : ℤ, 1 / 6 ≤ |z.re - k| := fun k => by
    have hb := hz ((k : ℂ) + (round z.im : ℤ) * Complex.I)
      (mem_gaussLattice.2 ⟨⟨k, by simp⟩, round z.im, by simp⟩)
    have hsq := pow_le_pow_left₀ (by norm_num) hb 2
    rw [← Complex.normSq_eq_norm_sq, normSq_apply] at hsq
    simp at hsq
    rw [abs_lt] at ht8
    by_contra h6
    rw [not_le, abs_lt] at h6
    nlinarith
  obtain ⟨h1, h2⟩ : z.re - ⌊z.re⌋ ∈ Icc (1 / 6 : ℝ) (5 / 6) := by
    have e0 := Int.floor_le z.re
    have e1 := Int.lt_floor_add_one z.re
    have h1 := hx ⌊z.re⌋
    have h2 := hx (⌊z.re⌋ + 1)
    rw [abs_of_nonneg (by linarith)] at h1
    rw [Int.cast_add, Int.cast_one, abs_of_neg (by linarith)] at h2
    constructor <;> linarith
  obtain ⟨h3, h4⟩ := bandStretch_mem ⟨h1, h2⟩
  have h5 := bandStretch_add_int (z.re - ⌊z.re⌋) ⌊z.re⌋
  rw [sub_add_cancel] at h5
  have h6 := le_abs_sub_intCast (a := bandStretch (z.re - ⌊z.re⌋)) (r := r) (by linarith)
    (by linarith) (n - ⌊z.re⌋)
  rw [h5]
  push_cast at h6
  rwa [show bandStretch (z.re - ⌊z.re⌋) + (⌊z.re⌋ : ℝ) - n =
    bandStretch (z.re - ⌊z.re⌋) - ((n : ℝ) - ⌊z.re⌋) by ring]

/-- A whole number of turns is none. -/
theorem circlePoint_add_intCast (y : ℝ) (n : ℤ) : circlePoint (y + n) = circlePoint y := by
  simp [circlePoint_add, (circlePoint_eq_one_iff (θ := (n : ℝ))).2 ⟨n, rfl⟩]

variable {x : X} {ℓ : Path x x} {γ : C(Circle, X)}

/-- The first line of the punctured plane is the line at any point of the square off the band
side. -/
theorem representsLoop_periodLine (hr : 0 < r) (hrp : r ≤ p)
    (hf : ContinuousOn f (bandedSquare r p))
    (hper : ∀ z ∈ bandedSquare r p, f (z.1 + 1, z.2) = f z) {w₀ : ℂ} (hw₀ : squareNorm w₀ = p)
    (hw₁ : ¬(w₀.re = p ∧ |w₀.im| < r))
    (hℓ : ∀ t : I, ℓ t = f (bandTorusMap p (-(1 + Complex.I) / 2 + ((t : ℝ) : ℂ))))
    (hv : ∀ t : I, γ (Circle.exp (2 * Real.pi * t)) = f (t, w₀)) :
    RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk ℓ)) γ := by
  have hp : 0 < p := hr.trans_le hrp
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hsteep : r * w₀.re ≤ p * |w₀.im| := by
    have hre : |w₀.re| ≤ p := hw₀ ▸ le_max_left _ _
    rcases eq_or_ne w₀.re p with h | h
    · rw [h, mul_comm r]
      exact mul_le_mul_of_nonneg_left (not_lt.1 fun h' => hw₁ ⟨h, h'⟩) hp.le
    · rcases max_choice |w₀.re| |w₀.im| with hm | hm <;> rw [squareNorm, hm] at hw₀
      · rcases abs_choice w₀.re with h' | h' <;> rw [h'] at hw₀
        · exact absurd hw₀ h
        · nlinarith [abs_nonneg w₀.im, mul_pos hr hp]
      · rw [hw₀]
        nlinarith [(abs_le.1 hre).2]
  set W : ℝ → ℂ := fun s => ((s - 1 : ℝ) : ℂ) + (s : ℂ) * w₀ with hW
  have hWre : ∀ s, (W s).re = s - 1 + s * w₀.re := fun s => by simp [hW]
  have hWim : ∀ s, (W s).im = s * w₀.im := fun s => by simp [hW]
  have hWne : ∀ s ∈ Icc (0 : ℝ) 1, W s ≠ 0 := fun s hs hs0 => by
    have h1 := hWre s
    have h2 := hWim s
    rw [hs0, zero_re] at h1
    rw [hs0, zero_im] at h2
    rcases mul_eq_zero.1 h2.symm with h3 | h3
    · simp [h3] at h1
    · have h4 : w₀.re ≤ 0 := by
        rw [h3, abs_zero, mul_zero] at hsteep
        nlinarith
      have h5 : |w₀.re| = p := by simpa [squareNorm, h3] using hw₀
      rw [abs_of_nonpos h4] at h5
      have h6 : s = 1 := le_antisymm hs.2
        (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.1 h4])
      rw [h6] at h1
      linarith
  set Y : ℝ × ℝ → ℝ × ℂ := fun q => ((1 - q.1) * bandStretch (q.2 - 1 / 2) + q.1 * q.2,
    squareProj p (W q.1)) with hY
  have hYmem : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Y q ∈ bandedSquare r p := fun q hq => by
    refine mem_bandedSquare hp (hWne _ hq.1) (Or.inr ?_)
    rw [hWre, hWim, abs_mul, abs_of_nonneg hq.1.1]
    nlinarith [mul_le_mul_of_nonneg_left hsteep hq.1.1, hq.1.2]
  refine representsLoop_of_family (f ∘ Y) (hf.comp (ContinuousOn.prodMk ?_
    (continuousOn_squareProj ?_ fun q hq => hWne _ hq.1)) hYmem) (fun s hs => ?_)
    (fun t => ?_) fun t => ?_
  · unfold bandStretch
    fun_prop
  · refine Continuous.continuousOn ?_
    exact (continuous_ofReal.comp (continuous_fst.sub continuous_const)).add
      ((continuous_ofReal.comp continuous_fst).mul continuous_const)
  · rw [comp_apply, comp_apply, ← apply_add_int_of_mem_bandedSquare hper
      (hYmem (s, 0) ⟨hs, h0⟩) 1]
    simp only [hY, Int.cast_one, mul_zero, add_zero, mul_one, zero_sub]
    rw [show (1 : ℝ) - 1 / 2 = -(1 / 2) + 1 by ring,
      show bandStretch (-(1 / 2) + 1) = bandStretch (-(1 / 2)) + 1 by
        simpa using bandStretch_add_int (-(1 / 2)) 1]
    congr 2
    ring
  · have e1 : (-(1 + Complex.I) / 2 + ((t : ℝ) : ℂ)).re = (t : ℝ) - 1 / 2 := by simp; ring
    have e2 : (-(1 + Complex.I) / 2 + ((t : ℝ) : ℂ)).im = -(1 / 2) := by simp; norm_num
    have h2 : circlePoint (-(1 / 2)) = -1 := by
      rw [circlePoint_eq, show 2 * Real.pi * -(1 / 2) = -Real.pi by ring]
      simp
    rw [hℓ, bandTorusMap, e1, e2, h2]
    simp [hY, hW]
  · rw [hv, comp_apply]
    simp [hY, hW, squareProj, hw₀, hp.ne']

/-- The second line of the punctured plane is the square at any position away from the band. -/
theorem representsLoop_squareLine (hr : 0 < r) (hr4 : r ≤ 1 / 4) (hrp : r ≤ p)
    (hf : ContinuousOn f (bandedSquare r p))
    (hper : ∀ z ∈ bandedSquare r p, f (z.1 + 1, z.2) = f z) {y₀ : ℝ} (hy : y₀ ∈ Icc r (1 - r))
    (hℓ : ∀ t : I, ℓ t = f (bandTorusMap p (-(1 + Complex.I) / 2 + ((t : ℝ) : ℂ) * Complex.I)))
    (hu : ∀ z, γ z = f (y₀, squareCircle p z)) :
    RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk ℓ)) γ := by
  have hp : 0 < p := hr.trans_le hrp
  have hint := circlePoint_add_intCast
  set Y : ℝ × ℝ → ℝ × ℂ := fun q => ((1 - q.1) * -(1 / 2) + q.1 * (y₀ - 1),
    squareProj p (circlePoint (q.2 - (1 - q.1) / 2))) with hY
  have hYmem : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Y q ∈ bandedSquare r p := fun q hq => by
    refine mem_bandedSquare hp (circlePoint_ne_zero _) (Or.inl fun n => ?_)
    have := le_abs_sub_intCast (a := (1 - q.1) * (1 / 2) + q.1 * y₀) (r := r)
      (by nlinarith [hq.1.1, hq.1.2, hy.1]) (by nlinarith [hq.1.1, hq.1.2, hy.2]) (n + 1)
    convert this using 2
    push_cast
    ring
  refine representsLoop_of_family (f ∘ Y) (hf.comp (ContinuousOn.prodMk ?_
    (continuousOn_squareProj ?_ fun q _ => circlePoint_ne_zero _)) hYmem) (fun s hs => ?_)
    (fun t => ?_)
    fun t => ?_
  · fun_prop
  · unfold circlePoint
    fun_prop
  · rw [comp_apply, comp_apply]
    have := hint (0 - (1 - s) / 2) 1
    rw [Int.cast_one, show (0 : ℝ) - (1 - s) / 2 + 1 = 1 - (1 - s) / 2 by ring] at this
    simp only [hY, this]
  · have h2 : bandStretch (-(1 / 2)) = -(1 / 2) := by
      simp only [bandStretch, show 2 * Real.pi * -(1 / 2) = -Real.pi by ring, Real.sin_neg,
        Real.sin_pi, neg_zero, zero_div, add_zero]
    have e1 : (-(1 + Complex.I) / 2 + ((t : ℝ) : ℂ) * Complex.I).re = -(1 / 2) := by
      simp; norm_num
    have e2 : (-(1 + Complex.I) / 2 + ((t : ℝ) : ℂ) * Complex.I).im = (t : ℝ) - 1 / 2 := by
      simp; ring
    rw [hℓ, bandTorusMap, e1, e2, h2]
    simp [hY]
  · rw [hu, squareCircle_exp, comp_apply,
      ← apply_add_int_of_mem_bandedSquare hper (hYmem (1, t) ⟨⟨zero_le_one, le_rfl⟩, t.2⟩) 1]
    simp [hY]

/-- The homotopy from the circle round the puncture to the band, before projection. -/
def bandHomotopy (r p : ℝ) (q : ℝ × ℝ) : ℂ :=
  ((1 - q.1 : ℝ) : ℂ) * circlePoint (Real.sin (2 * Real.pi * q.2) / 4) +
    ((q.1 : ℝ) : ℂ) * (1 + ((squareProj r (circlePoint q.2)).im / p : ℝ) * Complex.I)

/-- The circle round the puncture is the loop round the band. -/
theorem representsLoop_bandLine (hr : 0 < r) (hr4 : r ≤ 1 / 4) (hrp : r ≤ p)
    (hf : ContinuousOn f (bandedSquare r p))
    (hℓ : ∀ t : I, ℓ t = f (bandTorusMap p (((1 / 4 : ℝ) : ℂ) * circlePoint t)))
    (hμ : ∀ z, γ z = f ((squareCircle r z).re, ⟨p, (squareCircle r z).im⟩)) :
    RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk ℓ)) γ := by
  have hp : 0 < p := hr.trans_le hrp
  have hint := circlePoint_add_intCast
  set Y : ℝ × ℝ → ℝ × ℂ := fun q =>
    ((1 - q.1) * bandStretch (Real.cos (2 * Real.pi * q.2) / 4) +
      q.1 * (squareProj r (circlePoint q.2)).re,
      squareProj p (bandHomotopy r p q)) with hY
  have hWre : ∀ q, (bandHomotopy r p q).re =
      (1 - q.1) * Real.cos (2 * Real.pi * (Real.sin (2 * Real.pi * q.2) / 4)) + q.1 := fun q => by
    simp [bandHomotopy, circlePoint_eq, -ofReal_cos, -ofReal_sin]
  have hWim : ∀ q, (bandHomotopy r p q).im =
      (1 - q.1) * Real.sin (2 * Real.pi * (Real.sin (2 * Real.pi * q.2) / 4)) +
        q.1 * ((squareProj r (circlePoint q.2)).im / p) := fun q => by
    simp [bandHomotopy, circlePoint_eq, -ofReal_cos, -ofReal_sin]
  have hWne : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, bandHomotopy r p q ≠ 0 := fun q hq hq0 => by
    have h1 := hWre q
    rw [hq0, zero_re] at h1
    have h2 := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (x := 2 * Real.pi * (Real.sin (2 * Real.pi * q.2) / 4))
      (by nlinarith [Real.pi_pos, Real.neg_one_le_sin (2 * Real.pi * q.2)])
      (by nlinarith [Real.pi_pos, Real.sin_le_one (2 * Real.pi * q.2)])
    have hs : q.1 = 0 := by nlinarith [hq.1.1, hq.1.2, mul_nonneg (sub_nonneg.2 hq.1.2) h2]
    have : bandHomotopy r p q = circlePoint (Real.sin (2 * Real.pi * q.2) / 4) := by
      simp [bandHomotopy, hs]
    exact circlePoint_ne_zero _ (this ▸ hq0)
  have hYmem : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Y q ∈ bandedSquare r p := by
    intro q hq
    obtain ⟨hs0, hs1⟩ := hq.1
    refine mem_bandedSquare hp (hWne q hq) ?_
    have hZre : (squareProj r (circlePoint q.2)).re =
        r / squareNorm (circlePoint q.2) * Real.cos (2 * Real.pi * q.2) := by
      simp [squareProj, circlePoint_eq, -ofReal_cos, -ofReal_sin]
    have hZim : (squareProj r (circlePoint q.2)).im =
        r / squareNorm (circlePoint q.2) * Real.sin (2 * Real.pi * q.2) := by
      simp [squareProj, circlePoint_eq, -ofReal_cos, -ofReal_sin]
    have hN : squareNorm (circlePoint q.2) =
        max |Real.cos (2 * Real.pi * q.2)| |Real.sin (2 * Real.pi * q.2)| := by
      simp [squareNorm, circlePoint_eq, -ofReal_cos, -ofReal_sin]
    rw [hN] at hZre hZim
    have hsq := Real.sin_sq_add_cos_sq (2 * Real.pi * q.2)
    have hS1 := Real.sin_le_one (2 * Real.pi * q.2)
    have hS2 := Real.neg_one_le_sin (2 * Real.pi * q.2)
    have hC1 := Real.cos_le_one (2 * Real.pi * q.2)
    have hC2 := Real.neg_one_le_cos (2 * Real.pi * q.2)
    rw [hWre q, hWim q, hZre, hZim]
    set C := Real.cos (2 * Real.pi * q.2)
    set D := Real.sin (2 * Real.pi * q.2)
    rcases le_or_gt |D| |C| with hCD | hCD
    · refine Or.inl fun n => ?_
      have hC : 2 / 3 ≤ |C| := by nlinarith [sq_abs C, sq_abs D, abs_nonneg C, abs_nonneg D]
      rw [max_eq_left hCD]
      rcases abs_choice C with h | h <;> rw [h] at hC ⊢
      · obtain ⟨h1, h2⟩ := bandStretch_mem (x := C / 4) ⟨by linarith, by linarith⟩
        rw [div_mul_cancel₀ _ (by linarith)]
        exact le_abs_sub_intCast (by nlinarith) (by nlinarith) n
      · obtain ⟨h1, h2⟩ := bandStretch_mem (x := -C / 4) ⟨by linarith, by linarith⟩
        rw [neg_div, bandStretch_neg] at h1 h2
        rw [div_neg, neg_mul, div_mul_cancel₀ _ (by linarith), ← abs_neg,
          show -((1 - q.1) * bandStretch (C / 4) + q.1 * -r - n) =
            (1 - q.1) * -bandStretch (C / 4) + q.1 * r - ((-n : ℤ) : ℝ) by push_cast; ring]
        exact le_abs_sub_intCast (by nlinarith) (by nlinarith) _
    · refine Or.inr ?_
      have hD : 2 / 3 ≤ |D| := by nlinarith [sq_abs C, sq_abs D, abs_nonneg C, abs_nonneg D]
      have habs : |D / 4| = |D| / 4 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hcs := cos_le_abs_sin (t := D / 4) (by rw [habs]; linarith)
        (by rw [habs]; linarith [abs_le.2 ⟨hS2, hS1⟩])
      rw [max_eq_right hCD.le]
      rcases abs_choice D with h | h <;> rw [h] at hD ⊢
      · have hpos := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * Real.pi * (D / 4))
          (mul_nonneg Real.two_pi_pos.le (by linarith)) (by nlinarith [Real.pi_pos])
        rw [abs_of_nonneg hpos] at hcs
        rw [div_mul_cancel₀ _ (by linarith)]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) hp.le)
        have e : p * (q.1 * (r / p)) = q.1 * r := by field_simp
        rw [mul_add p, e]
        nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs hr.le)
          (sub_nonneg.2 hs1), mul_nonneg (mul_nonneg (sub_nonneg.2 hs1) hpos)
          (sub_nonneg.2 hrp)]
      · have hneg := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := 2 * Real.pi * (D / 4))
          (mul_nonpos_of_nonneg_of_nonpos Real.two_pi_pos.le (by linarith))
          (by nlinarith [Real.pi_pos])
        rw [abs_of_nonpos hneg] at hcs
        rw [div_neg, neg_mul, div_mul_cancel₀ _ (by linarith)]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (neg_le_abs _) hp.le)
        have e : p * (q.1 * (r / p)) = q.1 * r := by field_simp
        rw [neg_add, neg_div, mul_neg q.1, neg_neg, mul_add p, e]
        nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs hr.le)
          (sub_nonneg.2 hs1), mul_nonneg (mul_nonneg (sub_nonneg.2 hs1) (neg_nonneg.2 hneg))
          (sub_nonneg.2 hrp)]
  have hZc : Continuous fun u : ℝ × ℝ => squareProj r (circlePoint u.2) :=
    continuousOn_univ.1 (continuousOn_squareProj (by unfold circlePoint; fun_prop)
      fun u _ => circlePoint_ne_zero u.2)
  refine representsLoop_of_family (f ∘ Y) (hf.comp (ContinuousOn.prodMk ?_
    (continuousOn_squareProj ?_ hWne)) hYmem) (fun s hs => ?_) (fun t => ?_) fun t => ?_
  · refine Continuous.continuousOn ?_
    exact ((continuous_const.sub continuous_fst).mul (by unfold bandStretch; fun_prop)).add
      (continuous_fst.mul (continuous_re.comp hZc))
  · have hcp : Continuous circlePoint := by
      unfold circlePoint
      fun_prop
    refine Continuous.continuousOn ?_
    exact ((continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul
      (hcp.comp (by fun_prop))).add ((continuous_ofReal.comp continuous_fst).mul
        (continuous_const.add ((continuous_ofReal.comp
          ((continuous_im.comp hZc).div_const p)).mul continuous_const)))
  · have hp1 : circlePoint 1 = circlePoint 0 := by simpa using hint 0 1
    simp [hY, bandHomotopy, hp1]
  · rw [hℓ, comp_apply]
    simp [hY, bandTorusMap, bandHomotopy, circlePoint_eq (t : ℝ), -ofReal_cos, -ofReal_sin,
      div_eq_inv_mul]
  · rw [hμ, squareCircle_exp, comp_apply]
    simp only [hY, sub_self, zero_mul, zero_add, one_mul]
    congr 2
    have hW1 : bandHomotopy r p (1, t) = 
        1 + ((squareProj r (circlePoint t)).im / p : ℝ) * Complex.I := by simp [bandHomotopy]
    have him1 : |(squareProj r (circlePoint t)).im| ≤ r := by
      have h := squareNorm_squareCircle hr.le (Circle.exp (2 * Real.pi * t))
      rw [squareCircle_exp, squareNorm] at h
      exact (le_max_right _ _).trans h.le
    have hN1 : squareNorm (bandHomotopy r p (1, t)) = 1 := by
      rw [hW1, squareNorm]
      simp [abs_div, abs_of_pos hp, div_le_one hp, him1.trans hrp]
    conv_rhs => rw [squareProj, hN1, hW1, div_one]
    apply Complex.ext <;> simp [mul_div_cancel₀ _ hp.ne']

namespace LoopWeight

variable {S : Set C(Circle, X)}

/-- **The weight of the loop round a band.**  On a banded torus, the loop round the band at the
origin has weight `a + b`, when the square at a position `y₀` away from the band has weight `a`
and the line at a point `w₀` of the square off the band has weight `b`; either weight may be
zero. -/
theorem of_bandedSquare (hr : 0 < r) (hr4 : r ≤ 1 / 4) (hrp : r ≤ p)
    (hf : ContinuousOn f (bandedSquare r p))
    (hper : ∀ z ∈ bandedSquare r p, f (z.1 + 1, z.2) = f z) {y₀ : ℝ}
    (hy : y₀ ∈ Icc r (1 - r)) {μ u v : C(Circle, X)}
    (hμ : ∀ z, μ z = f ((squareCircle r z).re, ⟨p, (squareCircle r z).im⟩))
    (hu : ∀ z, u z = f (y₀, squareCircle p z))
    {w₀ : ℂ} (hw₀ : squareNorm w₀ = p) (hw₁ : ¬(w₀.re = p ∧ |w₀.im| < r))
    (hv : ∀ t : I, v (Circle.exp (2 * Real.pi * t)) = f (t, w₀)) {a b : ℕ}
    (ha : LoopWeight S a u) (hb : LoopWeight S b v) : LoopWeight S (a + b) μ := by
  have hp : 0 < p := hr.trans_le hrp
  -- the punctured plane over the banded torus
  set G : ℂ → X := fun z => f (bandTorusMap p z)
  have hG : ContinuousOn G (puncturedPlane (1 / 4)) := by
    refine hf.comp (ContinuousOn.prodMk ?_ (continuousOn_squareProj ?_
      fun q _ => circlePoint_ne_zero _)) fun z hz => bandTorusMap_mem hr hr4 hrp hz
    · unfold bandStretch
      fun_prop
    · unfold circlePoint
      fun_prop
  have hGper : ∀ z ∈ puncturedPlane (1 / 4), ∀ l ∈ gaussLattice, G (z + l) = G z := by
    intro z hz l hl
    obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hl
    show f (bandStretch (z + l).re, squareProj p (circlePoint (z + l).im)) = f (bandTorusMap p z)
    rw [add_re, add_im, hm, hn, circlePoint_add_intCast, bandStretch_add_int]
    exact apply_add_int_of_mem_bandedSquare hper (bandTorusMap_mem hr hr4 hrp hz) m
  -- its lines and the circle round the puncture
  set c₀ : ℂ := -(1 + Complex.I) / 2 with hc₀
  have hline : ∀ s t : ℝ, (s = 0 ∨ t = 0) → s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      c₀ + (s : ℂ) + (t : ℂ) * Complex.I ∈ puncturedPlane (1 / 4) := by
    intro s t hst hs ht
    refine mem_puncturedPlane le_rfl ?_ ?_
    · rcases hst with rfl | rfl
      · refine le_trans ?_ (abs_re_le_norm _)
        norm_num [hc₀]
      · refine le_trans ?_ (abs_im_le_norm _)
        norm_num [hc₀]
    · rw [norm_eq_sqrt_sq_add_sq, Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      rcases hst with rfl | rfl <;> simp [hc₀] <;> nlinarith [hs.1, hs.2, ht.1, ht.2]
  have hcont : ∀ (φ : I → ℂ), Continuous φ → (∀ t, φ t ∈ puncturedPlane (1 / 4)) →
      Continuous fun t => G (φ t) := fun φ hφ hmem => hG.comp_continuous hφ hmem
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hcW : c₀ ∈ puncturedPlane (1 / 4) := by simpa using hline 0 0 (Or.inl rfl) h0 h0
  let U : Path (G c₀) (G c₀) :=
    ⟨⟨fun t => G (c₀ + ((t : ℝ) : ℂ)), hcont _ (by fun_prop) fun t => by
        simpa using hline t 0 (Or.inr rfl) t.2 h0⟩, by simp,
      by simpa using hGper c₀ hcW 1 (mem_gaussLattice.2 ⟨⟨1, by simp⟩, 0, by simp⟩)⟩
  let V : Path (G c₀) (G c₀) :=
    ⟨⟨fun t => G (c₀ + ((t : ℝ) : ℂ) * Complex.I), hcont _ (by fun_prop) fun t => by
        simpa using hline 0 t (Or.inl rfl) h0 t.2⟩, by simp,
      by simpa using hGper c₀ hcW Complex.I (mem_gaussLattice.2 ⟨⟨0, by simp⟩, 1, by simp⟩)⟩
  let circ : Path (G ((1 / 4 : ℝ) : ℂ)) (G ((1 / 4 : ℝ) : ℂ)) :=
    ⟨⟨fun t => G (((1 / 4 : ℝ) : ℂ) * circlePoint t), hcont _
      (by unfold circlePoint; fun_prop) fun t => mem_puncturedPlane le_rfl
        (by simp [norm_circlePoint]) (by simp [norm_circlePoint]; norm_num)⟩,
      by simp [circlePoint],
      by simp [(circlePoint_eq_one_iff (θ := (1 : ℝ))).2 ⟨1, by simp⟩]⟩
  obtain ⟨w, hw⟩ := exists_whisker_puncture (by norm_num) le_rfl hG hGper hc₀ (u := U) (v := V)
    (fun t => rfl) (fun t => rfl) (circ := circ) (fun t => rfl)
  have hU := representsLoop_periodLine hr hrp hf hper hw₀ hw₁ (ℓ := U) (fun t => rfl) hv
  have hV := representsLoop_squareLine hr hr4 hrp hf hper hy (ℓ := V) (fun t => rfl) hu
  have hcirc := representsLoop_bandLine hr hr4 hrp hf (ℓ := circ) (fun t => rfl) hμ
  set A := fromPath (Path.Homotopic.Quotient.mk V)
  set B := fromPath (Path.Homotopic.Quotient.mk U)
  have hloop : fromPath (Path.Homotopic.Quotient.mk ((w.trans circ).trans w.symm)) =
      A⁻¹ * B⁻¹ * (A * B) :=
    (congrArg fromPath (Quotient.sound hw)).symm.trans rfl
  have hrep : RepresentsLoop ⁅A⁻¹, B⁻¹⁆ μ := by
    rw [show ⁅A⁻¹, B⁻¹⁆ = A⁻¹ * B⁻¹ * (A * B) by
      rw [commutatorElement_def, inv_inv, inv_inv, mul_assoc], ← hloop,
      FundamentalGroup.mk_trans_trans_symm]
    exact (FundamentalGroup.representsLoop_mulEquivOfPath_iff _).2 hcirc
  exact of_mem hrep (commutator_weightSubgroup_le_add _ a b (Subgroup.commutator_mem_commutator
    (inv_mem (ha.mem_weightSubgroup hV)) (inv_mem (hb.mem_weightSubgroup hU))))

end LoopWeight

end DiscEmbedding
