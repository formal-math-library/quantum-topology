/-
The holomorphic maps of the disc into the first and the second symmetric product of the disc
with the boundary conditions of a bigon and of a square.
-/
import Canon.Lemmas.FloerAnalysis.NICE.ModelArcs
import Canon.Lemmas.HeegaardFloer.BigonUnique
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# The discs of a bigon and of a square

A bigon is the closed disc with two corners on the circle, a square the disc with four.  A disc
of the strip into the bigon is a function `f` with the boundary condition
`FloerAnalysis.NICE.IsDiscMap`; a disc into the symmetric square of the square is given by the
sum `s` and the product `p` of its two points, with `FloerAnalysis.NICE.IsPairMap`.  In both
cases there is exactly one up to translation of the strip.  For the square the product of the
two points winds once, so it is an automorphism of the disc, and in its coordinate `w` the sum
satisfies `S w = w * conj (S w)` on the circle, so it is `a + conj a * w`, where `a` is the point
in which the two diagonals of the corners meet.

## Main results

* `FloerAnalysis.NICE.exists_isDiscMap`, `FloerAnalysis.NICE.IsDiscMap.exists_translate`: the
  bigon.
* `FloerAnalysis.NICE.Corners.exists_isPairMap`,
  `FloerAnalysis.NICE.Corners.IsPairMap.exists_translate`: the square.
* `FloerAnalysis.NICE.Corners.exists_add_mul_eq`: the values lie in the closed disc.
-/

noncomputable section

namespace FloerAnalysis

namespace NICE

open Set Metric Complex
open HeegaardFloer HeegaardFloer.ModelDisk
open scoped Real ComplexConjugate

/-! ### The bigon -/

/-- The function `f` on the closed disc is a disc of the bigon with corners at the angles `φ₀`
and `φ₁`: holomorphic inside, with the two halves of the circle in the two arcs and `-i`, `i` at
the corners. -/
structure IsDiscMap (φ₀ φ₁ : ℝ) (f : ℂ → ℂ) : Prop where
  continuousOn : ContinuousOn f (closedBall 0 1)
  differentiableOn : DifferentiableOn ℂ f (ball 0 1)
  right : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → f z ∈ arc φ₀ φ₁
  left : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → f z ∈ arc φ₁ (φ₀ + 2 * π)
  apply_neg_I : f (-I) = circlePoint φ₀
  apply_I : f I = circlePoint φ₁

/-- A point of an arc has modulus one. -/
theorem norm_of_mem_arc {a b : ℝ} {z : ℂ} (h : z ∈ arc a b) : ‖z‖ = 1 := by
  obtain ⟨t, -, rfl⟩ := h
  exact norm_circlePoint t

variable {φ₀ φ₁ : ℝ}

/-- There is a disc of the bigon. -/
theorem exists_isDiscMap (h01 : φ₀ < φ₁) (h10 : φ₁ < φ₀ + 2 * π) :
    ∃ f, IsDiscMap φ₀ φ₁ f := by
  obtain ⟨a, c, ha, -, hm, hp, hr, hl⟩ := exists_automorphism h01 h10
  exact ⟨fun z => c * blaschke a z, (continuousOn_blaschke ha).const_smul c,
    (differentiableOn_blaschke ha).const_mul c, hr, hl, hm, hp⟩

namespace IsDiscMap

variable {f g : ℂ → ℂ}

/-- A disc of the bigon is an automorphism of the disc. -/
theorem exists_eq_blaschke (hf : IsDiscMap φ₀ φ₁ f) (h01 : φ₀ < φ₁)
    (h10 : φ₁ < φ₀ + 2 * π) :
    ∃ a c : ℂ, ‖a‖ < 1 ∧ ‖c‖ = 1 ∧ ∀ z ∈ closedBall (0 : ℂ) 1, f z = c * blaschke a z :=
  (hasWinding_one_of_arcs (hf.continuousOn.mono sphere_subset_closedBall) h01 h10 hf.right
    hf.left hf.apply_neg_I hf.apply_I).exists_eq_blaschke hf.continuousOn hf.differentiableOn
    fun z hz => (le_total 0 z.re).elim (fun h => norm_of_mem_arc (hf.right z hz h))
      fun h => norm_of_mem_arc (hf.left z hz h)

/-- A disc of the bigon takes its values in the closed disc. -/
theorem norm_le (hf : IsDiscMap φ₀ φ₁ f) (h01 : φ₀ < φ₁) (h10 : φ₁ < φ₀ + 2 * π) {z : ℂ}
    (hz : ‖z‖ ≤ 1) : ‖f z‖ ≤ 1 := by
  obtain ⟨a, c, ha, hc, he⟩ := hf.exists_eq_blaschke h01 h10
  rw [he z (mem_closedBall_zero_iff.2 hz), norm_mul, hc, one_mul]
  exact norm_blaschke_le_one ha hz

/-- The disc of a bigon is unique up to translation. -/
theorem exists_translate (hf : IsDiscMap φ₀ φ₁ f) (hg : IsDiscMap φ₀ φ₁ g) (h01 : φ₀ < φ₁)
    (h10 : φ₁ < φ₀ + 2 * π) :
    ∃ c : ℝ, |c| < 1 ∧ ∀ z ∈ closedBall (0 : ℂ) 1, g z = f (diskTranslationFun c z) := by
  obtain ⟨a, c, ha, hc, he⟩ := hf.exists_eq_blaschke h01 h10
  obtain ⟨a', c', ha', hc', he'⟩ := hg.exists_eq_blaschke h01 h10
  obtain ⟨a₂, c₂, ha₂, hc₂, hq⟩ := exists_forall_eq_comp_blaschke ha ha' hc hc'
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; norm_num)
  have hb : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖c₂ * blaschke a₂ z‖ ≤ 1 := fun z hz => by
    rw [norm_mul, hc₂, one_mul]
    exact norm_blaschke_le_one ha₂ hz
  have hfix : ∀ w : ℂ, ‖w‖ = 1 → g w = f w → c₂ * blaschke a₂ w = w := by
    intro w hw h
    rw [he' w (mem_closedBall_zero_iff.2 hw.le), he w (mem_closedBall_zero_iff.2 hw.le),
      hq w hw.le] at h
    have h2 := congrArg (blaschke (-a)) (mul_left_cancel₀ hc0 h)
    rwa [blaschke_neg_blaschke ha (hb w hw.le), blaschke_neg_blaschke ha hw.le] at h2
  obtain ⟨t, ht, hτ⟩ := exists_eq_diskTranslationFun ha₂
    (hfix I (by simp) (hg.apply_I.trans hf.apply_I.symm))
    (hfix (-I) (by simp) (hg.apply_neg_I.trans hf.apply_neg_I.symm))
  refine ⟨t, ht, fun z hz => ?_⟩
  have hz' := mem_closedBall_zero_iff.1 hz
  rw [he' z hz, hq z hz', hτ z,
    ← he _ (mem_closedBall_zero_iff.2 (norm_diskTranslationFun_le ht hz'))]

end IsDiscMap

/-! ### The square -/

/-- Four angles of corners in counterclockwise order. -/
structure Corners where
  θ₀ : ℝ
  θ₁ : ℝ
  θ₂ : ℝ
  θ₃ : ℝ
  h01 : θ₀ < θ₁
  h12 : θ₁ < θ₂
  h23 : θ₂ < θ₃
  h30 : θ₃ < θ₀ + 2 * π

namespace Corners

variable (K : Corners)

/-- The same corners read from the next one on. -/
def rotate : Corners where
  θ₀ := K.θ₁
  θ₁ := K.θ₂
  θ₂ := K.θ₃
  θ₃ := K.θ₀ + 2 * π
  h01 := K.h12
  h12 := K.h23
  h23 := K.h30
  h30 := by linarith [K.h01]

/-- The sum of the first and the third corner. -/
def sumEven : ℂ := circlePoint K.θ₀ + circlePoint K.θ₂

/-- The sum of the second and the fourth corner. -/
def sumOdd : ℂ := circlePoint K.θ₁ + circlePoint K.θ₃

/-- The pair `s`, `p` is the sum and the product of the two points of a disc of the square: the
right half of the circle goes to the first and third sides, the left half to the others, and
`-i`, `i` to the two pairs of opposite corners. -/
structure IsPairMap (s p : ℂ → ℂ) : Prop where
  continuousOn_sum : ContinuousOn s (closedBall 0 1)
  differentiableOn_sum : DifferentiableOn ℂ s (ball 0 1)
  continuousOn_prod : ContinuousOn p (closedBall 0 1)
  differentiableOn_prod : DifferentiableOn ℂ p (ball 0 1)
  right : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re →
    ∃ ζ ∈ arc K.θ₀ K.θ₁, ∃ η ∈ arc K.θ₂ K.θ₃, s z = ζ + η ∧ p z = ζ * η
  left : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 →
    ∃ ζ ∈ arc K.θ₁ K.θ₂, ∃ η ∈ arc K.θ₃ (K.θ₀ + 2 * π), s z = ζ + η ∧ p z = ζ * η
  sum_neg_I : s (-I) = K.sumEven
  prod_neg_I : p (-I) = circlePoint (K.θ₀ + K.θ₂)
  sum_I : s I = K.sumOdd
  prod_I : p I = circlePoint (K.θ₁ + K.θ₃)

variable {K}

/-- The product of a disc of the square is a disc of the bigon. -/
theorem IsPairMap.isDiscMap {s p : ℂ → ℂ} (h : K.IsPairMap s p) :
    IsDiscMap (K.θ₀ + K.θ₂) (K.θ₁ + K.θ₃) p where
  continuousOn := h.continuousOn_prod
  differentiableOn := h.differentiableOn_prod
  right z hz hre := by
    obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, -, hp⟩ := h.right z hz hre
    exact ⟨u + v, ⟨add_le_add hu.1 hv.1, add_le_add hu.2 hv.2⟩, by rw [circlePoint_add, hp]⟩
  left z hz hre := by
    obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, -, hp⟩ := h.left z hz hre
    refine ⟨u + v, ⟨add_le_add hu.1 hv.1, ?_⟩, by rw [circlePoint_add, hp]⟩
    linarith [hu.2, hv.2]
  apply_neg_I := h.prod_neg_I
  apply_I := h.prod_I

variable (K)

/-- The first product of corners is not the second. -/
theorem prodEven_ne_prodOdd : circlePoint (K.θ₀ + K.θ₂) ≠ circlePoint (K.θ₁ + K.θ₃) :=
  circlePoint_ne (by linarith [K.h01, K.h23]) (by linarith [K.h12, K.h30])

/-- The two products of corners are as far apart as a disc of a bigon requires. -/
theorem prod_lt : K.θ₀ + K.θ₂ < K.θ₁ + K.θ₃ ∧ K.θ₁ + K.θ₃ < K.θ₀ + K.θ₂ + 2 * π :=
  ⟨by linarith [K.h01, K.h23], by linarith [K.h12, K.h30]⟩

/-- The point in which the two diagonals meet. -/
def center : ℂ :=
  conj ((K.sumEven - K.sumOdd) / (circlePoint (K.θ₀ + K.θ₂) - circlePoint (K.θ₁ + K.θ₃)))

/-- The conjugate of a sum of two points of the circle is the sum divided by the product. -/
theorem conj_circlePoint_add (s t : ℝ) :
    conj (circlePoint s + circlePoint t) =
      (circlePoint s + circlePoint t) / circlePoint (s + t) := by
  have h : ∀ r : ℝ, conj (circlePoint r) * circlePoint r = 1 := fun r => by
    rw [mul_comm, Complex.mul_conj, normSq_eq_norm_sq, norm_circlePoint]
    simp
  rw [eq_div_iff (norm_ne_zero_iff.1 (by rw [norm_circlePoint]; norm_num)), circlePoint_add,
    map_add]
  linear_combination circlePoint t * h s + circlePoint s * h t

/-- The pairs of opposite corners satisfy the equation of the centre. -/
theorem center_add_mul :
    K.center + conj K.center * circlePoint (K.θ₀ + K.θ₂) = K.sumEven ∧
      K.center + conj K.center * circlePoint (K.θ₁ + K.θ₃) = K.sumOdd := by
  have hP : ∀ r : ℝ, conj (circlePoint r) = (circlePoint r)⁻¹ := fun r => by
    rw [Complex.inv_def, normSq_eq_norm_sq, norm_circlePoint]
    simp
  have hd := sub_ne_zero.2 K.prodEven_ne_prodOdd
  have hP0 : ∀ r : ℝ, circlePoint r ≠ 0 := fun r =>
    norm_ne_zero_iff.1 (by rw [norm_circlePoint]; norm_num)
  have hd' : circlePoint (K.θ₁ + K.θ₃) - circlePoint (K.θ₀ + K.θ₂) ≠ 0 :=
    sub_ne_zero.2 K.prodEven_ne_prodOdd.symm
  have hX : conj K.sumEven = K.sumEven / circlePoint (K.θ₀ + K.θ₂) := conj_circlePoint_add _ _
  have hY : conj K.sumOdd = K.sumOdd / circlePoint (K.θ₁ + K.θ₃) := conj_circlePoint_add _ _
  have h1 : conj K.center * (circlePoint (K.θ₀ + K.θ₂) - circlePoint (K.θ₁ + K.θ₃)) =
      K.sumEven - K.sumOdd := by
    rw [center, conj_conj, div_mul_cancel₀ _ hd]
  have h2 : K.center * (circlePoint (K.θ₁ + K.θ₃) - circlePoint (K.θ₀ + K.θ₂)) =
      K.sumEven * circlePoint (K.θ₁ + K.θ₃) - K.sumOdd * circlePoint (K.θ₀ + K.θ₂) := by
    have e1 : circlePoint (K.θ₁ + K.θ₃) - circlePoint (K.θ₀ + K.θ₂) =
        circlePoint (K.θ₀ + K.θ₂) * circlePoint (K.θ₁ + K.θ₃) *
          conj (circlePoint (K.θ₀ + K.θ₂) - circlePoint (K.θ₁ + K.θ₃)) := by
      rw [map_sub, hP, hP]
      field_simp [hP0]
    rw [e1, show K.center * (circlePoint (K.θ₀ + K.θ₂) * circlePoint (K.θ₁ + K.θ₃) *
        conj (circlePoint (K.θ₀ + K.θ₂) - circlePoint (K.θ₁ + K.θ₃))) =
        circlePoint (K.θ₀ + K.θ₂) * circlePoint (K.θ₁ + K.θ₃) *
        conj (conj K.center * (circlePoint (K.θ₀ + K.θ₂) - circlePoint (K.θ₁ + K.θ₃))) by
          rw [map_mul, conj_conj]; ring, h1, map_sub, hX, hY]
    field_simp [hP0]
  constructor
  · refine mul_right_cancel₀ hd' ?_
    linear_combination h2 + (-circlePoint (K.θ₀ + K.θ₂)) * h1
  · refine mul_right_cancel₀ hd' ?_
    linear_combination h2 + (-circlePoint (K.θ₁ + K.θ₃)) * h1

/-- A solution of the two equations is the centre. -/
theorem eq_center {A : ℂ} (h0 : A + conj A * circlePoint (K.θ₀ + K.θ₂) = K.sumEven)
    (h1 : A + conj A * circlePoint (K.θ₁ + K.θ₃) = K.sumOdd) : A = K.center := by
  rw [center, ← conj_conj A, eq_comm]
  congr 1
  rw [div_eq_iff (sub_ne_zero.2 K.prodEven_ne_prodOdd)]
  linear_combination h1 - h0

/-- Rotating the corners does not move the centre. -/
theorem center_rotate : K.rotate.center = K.center := by
  refine (K.rotate.eq_center ?_ ?_).symm
  · simp only [rotate, sumEven]
    exact K.center_add_mul.2
  · simp only [rotate, sumOdd, circlePoint_add_two_pi]
    rw [show K.θ₂ + (K.θ₀ + 2 * π) = K.θ₀ + K.θ₂ + 2 * π by ring, circlePoint_add_two_pi,
      add_comm (circlePoint K.θ₂)]
    exact K.center_add_mul.1

/-- The diagonals meet inside the disc. -/
theorem norm_center_lt_one : ‖K.center‖ < 1 := by
  set P := circlePoint (K.θ₀ + K.θ₂)
  set Q := circlePoint (K.θ₁ + K.θ₃)
  set A := K.center
  have hA1 : A + conj A * P = K.sumEven := K.center_add_mul.1
  have hA2 : A + conj A * Q = K.sumOdd := K.center_add_mul.2
  have hPe : P = circlePoint K.θ₀ * circlePoint K.θ₂ := circlePoint_add _ _
  have hQe : Q = circlePoint K.θ₁ * circlePoint K.θ₃ := circlePoint_add _ _
  have e1 : conj A * (P - Q) = K.sumEven - K.sumOdd := by linear_combination hA1 - hA2
  have e2 : A * (P - Q) = K.sumOdd * P - K.sumEven * Q := by
    linear_combination P * hA2 - Q * hA1
  have hid : (P - Q) ^ 2 * (1 - A * conj A) =
      (circlePoint K.θ₀ - circlePoint K.θ₁) * (circlePoint K.θ₁ - circlePoint K.θ₂) *
        (circlePoint K.θ₂ - circlePoint K.θ₃) * (circlePoint K.θ₃ - circlePoint K.θ₀) := by
    rw [show (P - Q) ^ 2 * (1 - A * conj A) =
      (P - Q) ^ 2 - (A * (P - Q)) * (conj A * (P - Q)) by ring, e1, e2, hPe, hQe, sumEven, sumOdd]
    ring
  set E := circlePoint (K.θ₀ + K.θ₁ + K.θ₂ + K.θ₃)
  set σ := Real.sin ((K.θ₀ + K.θ₂ - (K.θ₁ + K.θ₃)) / 2)
  set S := Real.sin ((K.θ₀ - K.θ₁) / 2) * Real.sin ((K.θ₁ - K.θ₂) / 2) *
    Real.sin ((K.θ₂ - K.θ₃) / 2) * Real.sin ((K.θ₃ - K.θ₀) / 2) with hS
  have hl : (P - Q) ^ 2 = -4 * (σ : ℂ) ^ 2 * E := by
    rw [circlePoint_sub, mul_pow, mul_pow, mul_pow, I_sq, sq (circlePoint _), ← circlePoint_add,
      show (K.θ₀ + K.θ₂ + (K.θ₁ + K.θ₃)) / 2 + (K.θ₀ + K.θ₂ + (K.θ₁ + K.θ₃)) / 2 =
        K.θ₀ + K.θ₁ + K.θ₂ + K.θ₃ by ring]
    ring
  have hr : (circlePoint K.θ₀ - circlePoint K.θ₁) * (circlePoint K.θ₁ - circlePoint K.θ₂) *
      (circlePoint K.θ₂ - circlePoint K.θ₃) * (circlePoint K.θ₃ - circlePoint K.θ₀) =
        16 * (S : ℂ) * E := by
    have hE : circlePoint ((K.θ₀ + K.θ₁) / 2) * circlePoint ((K.θ₁ + K.θ₂) / 2) *
        circlePoint ((K.θ₂ + K.θ₃) / 2) * circlePoint ((K.θ₃ + K.θ₀) / 2) = E := by
      simp only [← circlePoint_add, E]
      ring_nf
    simp only [circlePoint_sub, hS, ← hE, ofReal_mul]
    linear_combination (16 * (Real.sin ((K.θ₀ - K.θ₁) / 2) : ℂ) *
      (Real.sin ((K.θ₁ - K.θ₂) / 2) : ℂ) * (Real.sin ((K.θ₂ - K.θ₃) / 2) : ℂ) *
      (Real.sin ((K.θ₃ - K.θ₀) / 2) : ℂ) * (circlePoint ((K.θ₀ + K.θ₁) / 2) *
      circlePoint ((K.θ₁ + K.θ₂) / 2) * circlePoint ((K.θ₂ + K.θ₃) / 2) *
      circlePoint ((K.θ₃ + K.θ₀) / 2)) * (I ^ 2 - 1)) * I_sq
  rw [hl, hr, Complex.mul_conj] at hid
  have hE0 : E ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_circlePoint]; norm_num)
  have h2 : -4 * σ ^ 2 * (1 - normSq A) = 16 * S := by
    have h3 : ((-4 * σ ^ 2 * (1 - normSq A) : ℝ) : ℂ) * E = ((16 * S : ℝ) : ℂ) * E := by
      push_cast
      linear_combination hid
    exact_mod_cast mul_right_cancel₀ hE0 h3
  have hneg : ∀ x : ℝ, 0 < x → x < 2 * π → Real.sin (-x / 2) < 0 := fun x h1 h2 =>
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have s1 := hneg (K.θ₁ - K.θ₀) (by linarith [K.h01]) (by linarith [K.h12, K.h23, K.h30])
  have s2 := hneg (K.θ₂ - K.θ₁) (by linarith [K.h12]) (by linarith [K.h01, K.h23, K.h30])
  have s3 := hneg (K.θ₃ - K.θ₂) (by linarith [K.h23]) (by linarith [K.h01, K.h12, K.h30])
  have s4 : 0 < Real.sin ((K.θ₃ - K.θ₀) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [K.h01, K.h12, K.h23]) (by linarith [K.h30])
  rw [neg_sub] at s1 s2 s3
  have hS0 : S < 0 := by
    have h12 := mul_pos_of_neg_of_neg s1 s2
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h12 s3) s4
  have h4 : normSq A < 1 := by nlinarith [sq_nonneg σ]
  rw [normSq_eq_norm_sq] at h4
  nlinarith [norm_nonneg A]

/-- The other end of the chord through the centre. -/
def opposite (ζ : ℂ) : ℂ := -blaschke K.center ζ

variable {K}

/-- If `ζ + η = a + conj a * (ζ * η)` then `η` is opposite to `ζ`. -/
theorem eq_opposite {ζ η : ℂ} (hζ : ‖ζ‖ ≤ 1)
    (h : ζ + η = K.center + conj K.center * (ζ * η)) : η = K.opposite ζ := by
  rw [opposite, blaschke, ← neg_div, eq_div_iff
    (one_sub_conj_mul_ne_zero K.norm_center_lt_one hζ)]
  linear_combination h

/-- A point and its opposite satisfy the equation of the centre. -/
theorem add_opposite {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    ζ + K.opposite ζ = K.center + conj K.center * (ζ * K.opposite ζ) := by
  have hne := one_sub_conj_mul_ne_zero K.norm_center_lt_one hζ
  have hu : blaschke K.center ζ * (1 - conj K.center * ζ) = ζ - K.center := by
    rw [blaschke, div_mul_cancel₀ _ hne]
  rw [opposite]
  linear_combination -hu

/-- The opposite point is injective on the closed disc. -/
theorem injOn_opposite : InjOn K.opposite (closedBall 0 1) := by
  intro z hz z' hz' h
  have := congrArg (blaschke (-K.center)) (neg_injective h)
  rwa [blaschke_neg_blaschke K.norm_center_lt_one (mem_closedBall_zero_iff.1 hz),
    blaschke_neg_blaschke K.norm_center_lt_one (mem_closedBall_zero_iff.1 hz')] at this

variable (K)

/-- The opposite points of the first side lie on the third. -/
theorem mapsTo_opposite_arc : MapsTo K.opposite (arc K.θ₀ K.θ₁) (arc K.θ₂ K.θ₃) := by
  rintro _ ⟨t, ht, rfl⟩
  have hmem : ∀ r : ℝ, circlePoint r ∈ closedBall (0 : ℂ) 1 := fun r => by
    simp [norm_circlePoint]
  have h0 : K.opposite (circlePoint K.θ₀) = circlePoint K.θ₂ := by
    refine (eq_opposite (norm_circlePoint _).le ?_).symm
    rw [← circlePoint_add]
    exact K.center_add_mul.1.symm
  have h1 : K.opposite (circlePoint K.θ₁) = circlePoint K.θ₃ := by
    refine (eq_opposite (norm_circlePoint _).le ?_).symm
    rw [← circlePoint_add]
    exact K.center_add_mul.2.symm
  have h2 : K.opposite (circlePoint K.θ₂) = circlePoint K.θ₀ := by
    refine (eq_opposite (norm_circlePoint _).le ?_).symm
    rw [← circlePoint_add, add_comm K.θ₂, add_comm (circlePoint K.θ₂)]
    exact K.center_add_mul.1.symm
  refine mapsTo_arc (f := fun r => K.opposite (circlePoint r)) (m := K.θ₀ + π) ?_ ?_ ?_ K.h01.le h0 h1 ?_
    (by linarith [K.h01, K.h12]) K.h23.le (by linarith [K.h30]) ht
  · exact ((continuousOn_blaschke K.norm_center_lt_one).neg.comp_continuous
      continuous_circlePoint hmem).continuousOn
  · intro r _
    rw [opposite, norm_neg, norm_blaschke_of_norm_eq_one K.norm_center_lt_one (norm_circlePoint r)]
  · intro r hr r' hr' h
    have h' := injOn_opposite (hmem r) (hmem r') h
    rcases lt_trichotomy r r' with h3 | h3 | h3
    · exact absurd h' (circlePoint_ne h3
        (by linarith [hr.1, hr'.2, K.h12, K.h23, K.h30]))
    · exact h3
    · exact absurd h'.symm (circlePoint_ne h3
        (by linarith [hr'.1, hr.2, K.h12, K.h23, K.h30]))
  · intro r hr h
    rw [show K.θ₀ + π + π = K.θ₀ + 2 * π by ring, circlePoint_add_two_pi, ← h2] at h
    exact circlePoint_ne (by linarith [hr.2, K.h12])
      (by linarith [hr.1, K.h23, K.h30]) (injOn_opposite (hmem r) (hmem K.θ₂) h)

/-- An arc moved by a full turn is the same arc. -/
theorem arc_add_two_pi (a b : ℝ) : arc (a + 2 * π) (b + 2 * π) = arc a b := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t - 2 * π, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by
      conv_rhs => rw [show t = t - 2 * π + 2 * π by ring, circlePoint_add_two_pi]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t + 2 * π, ⟨by linarith [ht.1], by linarith [ht.2]⟩, circlePoint_add_two_pi t⟩

/-- Rotating does not change the opposite points. -/
theorem opposite_rotate : K.rotate.opposite = K.opposite :=
  funext fun ζ => by rw [opposite, opposite, center_rotate]

/-- Each side and its opposite side. -/
theorem opposite_cases {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    (ζ ∈ arc K.θ₀ K.θ₁ ∧ K.opposite ζ ∈ arc K.θ₂ K.θ₃) ∨
      (ζ ∈ arc K.θ₂ K.θ₃ ∧ K.opposite ζ ∈ arc K.θ₀ K.θ₁) ∨
      (ζ ∈ arc K.θ₁ K.θ₂ ∧ K.opposite ζ ∈ arc K.θ₃ (K.θ₀ + 2 * π)) ∨
      (ζ ∈ arc K.θ₃ (K.θ₀ + 2 * π) ∧ K.opposite ζ ∈ arc K.θ₁ K.θ₂) := by
  obtain ⟨t, htm, hz⟩ := exists_circlePoint_eq K.θ₀ hζ
  rw [← hz]
  rcases le_total t K.θ₁ with h1 | h1
  · exact Or.inl ⟨⟨t, ⟨htm.1, h1⟩, rfl⟩, K.mapsTo_opposite_arc ⟨t, ⟨htm.1, h1⟩, rfl⟩⟩
  rcases le_total t K.θ₂ with h2 | h2
  · refine Or.inr (Or.inr (Or.inl ⟨⟨t, ⟨h1, h2⟩, rfl⟩, ?_⟩))
    have := K.rotate.mapsTo_opposite_arc ⟨t, ⟨h1, h2⟩, rfl⟩
    rwa [opposite_rotate] at this
  rcases le_total t K.θ₃ with h3 | h3
  · refine Or.inr (Or.inl ⟨⟨t, ⟨h2, h3⟩, rfl⟩, ?_⟩)
    have := K.rotate.rotate.mapsTo_opposite_arc ⟨t, ⟨h2, h3⟩, rfl⟩
    simp only [rotate, arc_add_two_pi] at this
    rwa [← K.opposite_rotate, ← K.rotate.opposite_rotate]
  · refine Or.inr (Or.inr (Or.inr ⟨⟨t, ⟨h3, htm.2.le⟩, rfl⟩, ?_⟩))
    have := K.rotate.rotate.rotate.mapsTo_opposite_arc ⟨t, ⟨h3, htm.2.le⟩, rfl⟩
    simp only [rotate, arc_add_two_pi] at this
    rwa [← K.opposite_rotate, ← K.rotate.opposite_rotate, ← K.rotate.rotate.opposite_rotate]

/-- For `w` in the closed disc the two points with sum `a + conj a * w` and product `w` lie in
the closed disc, on the circle if `w` does, and inside if `w` does. -/
theorem exists_add_mul_eq {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∃ ζ η : ℂ, ‖ζ‖ ≤ 1 ∧ ‖η‖ ≤ 1 ∧ ζ + η = K.center + conj K.center * w ∧ ζ * η = w ∧
      (‖w‖ = 1 → ‖ζ‖ = 1 ∧ ‖η‖ = 1) ∧ (‖w‖ < 1 → ‖ζ‖ < 1 ∧ ‖η‖ < 1) := by
  set b := K.center + conj K.center * w
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 2 - 4 * w) (n := 2) two_pos
  set ζ := (b + r) / 2
  set η := (b - r) / 2
  have hs : ζ + η = b := by ring
  have hp : ζ * η = w := by linear_combination (-(1 : ℂ) / 4) * hr
  have key : ∀ x y : ℂ, x + y = b → x * y = w →
      ‖x‖ ≤ 1 ∧ (‖w‖ = 1 → ‖x‖ = 1) ∧ (‖w‖ < 1 → ‖x‖ < 1) := by
    intro x y h1 h2
    have he : w * (1 - conj K.center * x) = x * (K.center - x) := by
      linear_combination x * (h1 : x + y = K.center + conj K.center * w) - h2
    have hn := congrArg (fun c => ‖c‖) he
    simp only [norm_mul] at hn
    have hid := normSq_one_sub_sub_normSq_sub K.center x
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq, normSq_eq_norm_sq, normSq_eq_norm_sq,
      norm_sub_rev x] at hid
    have hA : 0 < 1 - ‖K.center‖ ^ 2 := by
      nlinarith [norm_nonneg K.center, K.norm_center_lt_one]
    have big : ¬ 1 < ‖x‖ := by
      intro hx
      have h5 : ‖1 - conj K.center * x‖ < ‖K.center - x‖ :=
        lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by
          nlinarith [mul_pos hA (by nlinarith : (0 : ℝ) < ‖x‖ ^ 2 - 1)])
      nlinarith [norm_nonneg (1 - conj K.center * x), norm_nonneg w]
    have small : ‖x‖ < 1 → ‖w‖ < 1 := by
      intro hx
      have h5 : ‖K.center - x‖ < ‖1 - conj K.center * x‖ :=
        lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by
          nlinarith [mul_pos hA (by nlinarith [norm_nonneg x] : (0 : ℝ) < 1 - ‖x‖ ^ 2)])
      by_contra h7
      push Not at h7
      nlinarith [norm_nonneg (K.center - x), norm_nonneg x]
    have onto : ‖x‖ = 1 → ‖w‖ = 1 := by
      intro hx
      have h5 : ‖K.center - x‖ = ‖1 - conj K.center * x‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [hx] at hid; nlinarith)
      have h6 : 0 < ‖1 - conj K.center * x‖ :=
        norm_pos_iff.2 (one_sub_conj_mul_ne_zero K.norm_center_lt_one hx.le)
      rw [hx, one_mul, h5] at hn
      nlinarith
    have hle : ‖x‖ ≤ 1 := not_lt.1 big
    exact ⟨hle, fun h => hle.lt_or_eq.resolve_left fun hx => (small hx).ne h,
      fun h => hle.lt_of_ne fun hx => h.ne (onto hx)⟩
  obtain ⟨a1, a2, a3⟩ := key ζ η hs hp
  obtain ⟨b1, b2, b3⟩ := key η ζ (by rw [add_comm, hs]) (by rw [mul_comm, hp])
  exact ⟨ζ, η, a1, b1, hs, hp, fun h => ⟨a2 h, b2 h⟩, fun h => ⟨a3 h, b3 h⟩⟩

/-- Over the arc of products of the first pair of sides, the two points lie on these sides. -/
theorem exists_mem_arcs {w : ℂ} (hw : w ∈ arc (K.θ₀ + K.θ₂) (K.θ₁ + K.θ₃)) :
    ∃ ζ ∈ arc K.θ₀ K.θ₁, ∃ η ∈ arc K.θ₂ K.θ₃,
      K.center + conj K.center * w = ζ + η ∧ w = ζ * η := by
  obtain ⟨ζ, η, hζ, -, hs, hp, hunit, -⟩ := K.exists_add_mul_eq (norm_of_mem_arc hw).le
  obtain ⟨hζ1, -⟩ := hunit (norm_of_mem_arc hw)
  have hη' : η = K.opposite ζ := eq_opposite hζ (by rw [hp, hs])
  -- the two products of sides meet only at the products of corners
  have hend : w ∈ arc (K.θ₁ + K.θ₃) (K.θ₂ + (K.θ₀ + 2 * π)) →
      ∃ ζ ∈ arc K.θ₀ K.θ₁, ∃ η ∈ arc K.θ₂ K.θ₃,
        K.center + conj K.center * w = ζ + η ∧ w = ζ * η := by
    rintro ⟨ψ, hψ, hψw⟩
    obtain ⟨φ, hφ, hφw⟩ := hw
    by_cases h : φ < ψ ∧ ψ < φ + 2 * π
    · exact absurd (hφw.trans hψw.symm) (circlePoint_ne h.1 h.2)
    rw [not_and_or, not_lt, not_lt] at h
    rcases h with h | h
    · have : φ = K.θ₁ + K.θ₃ := le_antisymm hφ.2 (hψ.1.trans h)
      refine ⟨_, ⟨K.θ₁, right_mem_Icc.2 K.h01.le, rfl⟩, _, ⟨K.θ₃, right_mem_Icc.2 K.h23.le, rfl⟩,
        ?_, ?_⟩
      · rw [← hφw, this]
        exact K.center_add_mul.2
      · rw [← hφw, this, circlePoint_add]
    · have : φ = K.θ₀ + K.θ₂ := le_antisymm (by linarith [hψ.2]) hφ.1
      refine ⟨_, ⟨K.θ₀, left_mem_Icc.2 K.h01.le, rfl⟩, _, ⟨K.θ₂, left_mem_Icc.2 K.h23.le, rfl⟩,
        ?_, ?_⟩
      · rw [← hφw, this]
        exact K.center_add_mul.1
      · rw [← hφw, this, circlePoint_add]
  rcases K.opposite_cases hζ1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← hη'] at h2
  · exact ⟨ζ, h1, η, h2, hs.symm, hp.symm⟩
  · exact ⟨η, h2, ζ, h1, by rw [add_comm η, hs], by rw [mul_comm η, hp]⟩
  · obtain ⟨u, hu, rfl⟩ := h1
    obtain ⟨v, hv, hv'⟩ := h2
    exact hend ⟨u + v, ⟨add_le_add hu.1 hv.1, add_le_add hu.2 hv.2⟩,
      by rw [circlePoint_add, hv', hp]⟩
  · obtain ⟨u, hu, hu'⟩ := h1
    obtain ⟨v, hv, hv'⟩ := h2
    exact hend ⟨v + u, ⟨add_le_add hv.1 hu.1, add_le_add hv.2 hu.2⟩,
      by rw [circlePoint_add, hv', hu', mul_comm η, hp]⟩

/-- There is a disc of the square. -/
theorem exists_isPairMap : ∃ s p, K.IsPairMap s p := by
  obtain ⟨p, hp⟩ := exists_isDiscMap K.prod_lt.1 K.prod_lt.2
  refine ⟨fun z => K.center + conj K.center * p z, p,
    continuousOn_const.add (continuousOn_const.mul hp.continuousOn),
    (differentiableOn_const _).add (hp.differentiableOn.const_mul _),
    hp.continuousOn, hp.differentiableOn, fun z hz hre => K.exists_mem_arcs (hp.right z hz hre),
    fun z hz hre => ?_, ?_, hp.apply_neg_I, ?_, hp.apply_I⟩
  · have h := hp.left z hz hre
    have := K.rotate.exists_mem_arcs (w := p z) (by
      rwa [show K.rotate.θ₁ + K.rotate.θ₃ = K.θ₀ + K.θ₂ + 2 * π by simp only [rotate]; ring])
    rw [center_rotate] at this
    exact this
  · rw [hp.apply_neg_I]
    exact K.center_add_mul.1
  · rw [hp.apply_I]
    exact K.center_add_mul.2

variable {K}

/-- A disc of the square has sum `a + conj a * p`. -/
theorem IsPairMap.sum_eq {s p : ℂ → ℂ} (h : K.IsPairMap s p) :
    ∀ z ∈ closedBall (0 : ℂ) 1, s z = K.center + conj K.center * p z := by
  obtain ⟨a, c, ha, hc, he⟩ := h.isDiscMap.exists_eq_blaschke K.prod_lt.1 K.prod_lt.2
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; norm_num)
  set r : ℂ → ℂ := fun w => blaschke (-a) (w / c)
  have hna : ‖-a‖ < 1 := by rwa [norm_neg]
  have hr : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖r w‖ ≤ 1 := fun w hw =>
    norm_blaschke_le_one hna (by rwa [norm_div, hc, div_one])
  have hrlt : ∀ w : ℂ, ‖w‖ < 1 → ‖r w‖ < 1 := fun w hw =>
    norm_blaschke_lt_one hna (by rwa [norm_div, hc, div_one])
  have hr1 : ∀ w : ℂ, ‖w‖ = 1 → ‖r w‖ = 1 := fun w hw =>
    norm_blaschke_of_norm_eq_one hna (by rw [norm_div, hc, div_one, hw])
  have hpr : ∀ w : ℂ, ‖w‖ ≤ 1 → p (r w) = w := fun w hw => by
    have h1 := blaschke_neg_blaschke hna (z := w / c) (by rwa [norm_div, hc, div_one])
    rw [neg_neg] at h1
    rw [he _ (mem_closedBall_zero_iff.2 (hr w hw)), h1, mul_div_cancel₀ _ hc0]
  have hrc : ContinuousOn r (closedBall 0 1) :=
    (continuousOn_blaschke hna).comp (continuousOn_id.div_const c) fun w hw => by
      simpa [hc] using hw
  have hrd : DifferentiableOn ℂ r (ball 0 1) :=
    (differentiableOn_blaschke hna).comp (differentiableOn_id.div_const c) fun w hw => by
      simpa [hc] using hw
  have haff := exists_eq_affine
    (h.continuousOn_sum.comp hrc fun w hw =>
      mem_closedBall_zero_iff.2 (hr w (mem_closedBall_zero_iff.1 hw)))
    (h.differentiableOn_sum.comp hrd fun w hw =>
      mem_ball_zero_iff.2 (hrlt w (mem_ball_zero_iff.1 hw)))
    fun w hw => by
      obtain ⟨ζ, η, hζ, hη, hs, hp⟩ : ∃ ζ η : ℂ, ‖ζ‖ = 1 ∧ ‖η‖ = 1 ∧ s (r w) = ζ + η ∧
          p (r w) = ζ * η := by
        rcases le_total 0 (r w).re with hre | hre
        · obtain ⟨ζ, hζ, η, hη, h'⟩ := h.right (r w) (hr1 w hw) hre
          exact ⟨ζ, η, norm_of_mem_arc hζ, norm_of_mem_arc hη, h'⟩
        · obtain ⟨ζ, hζ, η, hη, h'⟩ := h.left (r w) (hr1 w hw) hre
          exact ⟨ζ, η, norm_of_mem_arc hζ, norm_of_mem_arc hη, h'⟩
      have e1 : ζ * conj ζ = 1 := by rw [Complex.mul_conj, normSq_eq_norm_sq, hζ]; simp
      have e2 : η * conj η = 1 := by rw [Complex.mul_conj, normSq_eq_norm_sq, hη]; simp
      have e3 : w = ζ * η := (hpr w hw.le).symm.trans hp
      rw [Function.comp_apply, hs, e3, map_add]
      linear_combination (-η) * e1 - ζ * e2
  have main : ∀ z ∈ closedBall (0 : ℂ) 1, s z = s (r 0) + conj (s (r 0)) * p z := by
    intro z hz
    have hz' := mem_closedBall_zero_iff.1 hz
    have hpz : ‖p z‖ ≤ 1 := h.isDiscMap.norm_le K.prod_lt.1 K.prod_lt.2 hz'
    have := haff (p z) (mem_closedBall_zero_iff.2 hpz)
    have hrp : r (p z) = z := by
      simp only [r, he z hz, mul_div_cancel_left₀ _ hc0]
      exact blaschke_neg_blaschke ha hz'
    simp only [Function.comp_apply, hrp] at this
    exact this
  have hA : s (r 0) = K.center := by
    refine K.eq_center ?_ ?_
    · rw [← h.prod_neg_I, ← main (-I) (by simp), h.sum_neg_I]
    · rw [← h.prod_I, ← main I (by simp), h.sum_I]
  rwa [hA] at main

/-- The disc of a square is unique up to translation. -/
theorem IsPairMap.exists_translate {s p s' p' : ℂ → ℂ} (h : K.IsPairMap s p)
    (h' : K.IsPairMap s' p') :
    ∃ c : ℝ, |c| < 1 ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
      s' z = s (diskTranslationFun c z) ∧ p' z = p (diskTranslationFun c z) := by
  obtain ⟨c, hc, hp⟩ := h.isDiscMap.exists_translate h'.isDiscMap K.prod_lt.1 K.prod_lt.2
  refine ⟨c, hc, fun z hz => ⟨?_, hp z hz⟩⟩
  rw [h'.sum_eq z hz, hp z hz, h.sum_eq _ (mem_closedBall_zero_iff.2
    (norm_diskTranslationFun_le hc (mem_closedBall_zero_iff.1 hz)))]

end Corners

end NICE

end FloerAnalysis
