/-
The simple knot of a lens space in torus coordinates, with an explicit tube.
-/
import Canon.Lemmas.Tangle.StrandLinking
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.Coprime.Basic

/-!
# The simple knot in torus coordinates

The complement of the two core circles of a lens space `L(p, q)` is the quotient of the triples
`(v, A, B)`, `-1 < v < 1`, by the translations `(0, 2π m/p + 2π b, 2π q m/p + 2π c)`, where `v` is
`|z| ^ 2 - |w| ^ 2` and `A`, `B` are the two arguments.  For `0 < i < p` and `a ≡ q i` modulo `p`
with `0 < a < p` the simple knot is the curve of height `sin θ / 2` along which first `B` rises by
`2π a/p` and then `A` by `2π i/p`.  On each side it is a graph over the moving angle.  The tube
around it is linear in the disc coordinate and is carried to itself by the exchange of the two
sides.

## Main definitions

* `FarFloer.LensBerge.Datum`: the numbers `p`, `q`, `i`, `a`.
* `FarFloer.LensBerge.turn`: the rise of an angle by one unit in the first half of each period.
* `FarFloer.LensBerge.Datum.height`, `FarFloer.LensBerge.Datum.angleA`,
  `FarFloer.LensBerge.Datum.angleB`: the three coordinates of the tube.
* `FarFloer.LensBerge.Datum.swap`: the datum seen from the other side.

## Main results

* `FarFloer.LensBerge.Datum.jacobian_pos`: the tube is regular and positive along the knot.
* `FarFloer.LensBerge.Datum.swap_angleA`, `FarFloer.LensBerge.Datum.swap_angleB`: the invariance
  under the exchange of the sides.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace FarFloer.LensBerge

/-! ### The rise of an angle -/

/-- The rise from `0` to `1` over `[2π n, 2π n + π]`, repeated in every period and added up. -/
def turn (θ : ℝ) : ℝ :=
  (⌊θ / (2 * π)⌋ : ℝ) + smoothTransition ((θ - 2 * π * ⌊θ / (2 * π)⌋) / π)

/-- From half a period before the `n`-th one to its end the rise is a shifted smooth transition. -/
theorem turn_eq {θ : ℝ} (n : ℤ) (h0 : -π ≤ θ - 2 * π * n) (h1 : θ - 2 * π * n ≤ 2 * π) :
    turn θ = n + smoothTransition ((θ - 2 * π * n) / π) := by
  have hπ := Real.pi_pos
  rcases h1.eq_or_lt with h1 | h1
  · have hf : ⌊θ / (2 * π)⌋ = n + 1 := by
      rw [Int.floor_eq_iff]
      have e : θ / (2 * π) = n + 1 := by
        field_simp
        linarith
      constructor <;> push_cast <;> linarith
    rw [turn, hf, h1]
    push_cast
    rw [show θ - 2 * π * (n + 1) = 0 by linarith, zero_div, smoothTransition.zero,
      smoothTransition.one_of_one_le (by rw [le_div_iff₀ hπ]; linarith)]
    ring
  rcases le_or_gt 0 (θ - 2 * π * n) with h | h
  · have hf : ⌊θ / (2 * π)⌋ = n := by
      rw [Int.floor_eq_iff, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
      constructor <;> linarith
    rw [turn, hf]
  · have hf : ⌊θ / (2 * π)⌋ = n - 1 := by
      rw [Int.floor_eq_iff, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
      push_cast
      constructor <;> linarith
    rw [turn, hf]
    push_cast
    rw [smoothTransition.one_of_one_le (by rw [le_div_iff₀ hπ]; linarith),
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h.le hπ.le)]
    ring

/-- Near every angle the rise is a shifted smooth transition. -/
theorem exists_turn_eventuallyEq (θ : ℝ) : ∃ n : ℤ,
    turn =ᶠ[nhds θ] fun t => (n : ℝ) + smoothTransition ((t - 2 * π * n) / π) := by
  have hπ := Real.pi_pos
  refine ⟨⌊(θ + π / 2) / (2 * π)⌋, ?_⟩
  have h0 := Int.floor_le ((θ + π / 2) / (2 * π))
  have h1 := Int.lt_floor_add_one ((θ + π / 2) / (2 * π))
  rw [le_div_iff₀ (by positivity)] at h0
  rw [div_lt_iff₀ (by positivity)] at h1
  filter_upwards [Ioo_mem_nhds
    (show 2 * π * ⌊(θ + π / 2) / (2 * π)⌋ - π < θ by linarith)
    (show θ < 2 * π * ⌊(θ + π / 2) / (2 * π)⌋ + 2 * π by linarith)] with t ht
  exact turn_eq _ (by linarith [ht.1]) (by linarith [ht.2])

/-- The rise is smooth. -/
theorem contDiff_turn : ContDiff ℝ ∞ turn := by
  refine contDiff_iff_contDiffAt.2 fun θ => ?_
  obtain ⟨n, hn⟩ := exists_turn_eventuallyEq θ
  exact (contDiffAt_const.add (smoothTransition.contDiff.contDiffAt.comp θ
    ((contDiffAt_id.sub contDiffAt_const).div_const π))).congr_of_eventuallyEq hn

/-- A period adds one to the rise. -/
theorem turn_add_two_pi (θ : ℝ) : turn (θ + 2 * π) = turn θ + 1 := by
  have hf : ⌊(θ + 2 * π) / (2 * π)⌋ = ⌊θ / (2 * π)⌋ + 1 := by
    rw [show (θ + 2 * π) / (2 * π) = θ / (2 * π) + (1 : ℤ) by
      field_simp; push_cast; ring, Int.floor_add_intCast]
  rw [turn, turn, hf]
  push_cast
  ring_nf

/-- On the first period the rise is the smooth transition of `θ / π`. -/
theorem turn_eq_smoothTransition {θ : ℝ} (h0 : -π ≤ θ) (h1 : θ ≤ 2 * π) :
    turn θ = smoothTransition (θ / π) := by
  simpa using turn_eq (θ := θ) 0 (by simpa using h0) (by simpa using h1)

/-- Half a period before the first one there is no rise. -/
theorem turn_eq_zero {θ : ℝ} (h0 : -π ≤ θ) (h1 : θ ≤ 0) : turn θ = 0 := by
  rw [turn_eq_smoothTransition h0 (by linarith [Real.pi_pos]),
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h1 Real.pi_pos.le)]

/-- After half a period the rise is over. -/
theorem turn_eq_one {θ : ℝ} (h0 : π ≤ θ) (h1 : θ ≤ 2 * π) : turn θ = 1 := by
  rw [turn_eq_smoothTransition (by linarith [Real.pi_pos]) h1,
    smoothTransition.one_of_one_le (by rwa [le_div_iff₀ Real.pi_pos, one_mul])]

/-- At the start of a period there is no rise. -/
theorem turn_zero : turn 0 = 0 := turn_eq_zero (by linarith [Real.pi_pos]) le_rfl

/-- The rise is monotone. -/
theorem deriv_turn_nonneg (θ : ℝ) : 0 ≤ deriv turn θ := by
  obtain ⟨n, hn⟩ := exists_turn_eventuallyEq θ
  rw [hn.deriv_eq]
  have hmono : Monotone fun t : ℝ => (n : ℝ) + smoothTransition ((t - 2 * π * n) / π) :=
    fun s t hst => by
      have := smoothTransition.monotone (show (s - 2 * π * n) / π ≤ (t - 2 * π * n) / π from
        div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le)
      simp only
      linarith
  exact hmono.deriv_nonneg

/-- Within the first half period the rise has positive speed. -/
theorem deriv_turn_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π) : 0 < deriv turn θ := by
  have hπ := Real.pi_pos
  have he : turn =ᶠ[nhds θ] fun t => smoothTransition (t / π) := by
    filter_upwards [Ioo_mem_nhds h0 h1] with t ht
    exact turn_eq_smoothTransition (by linarith [ht.1]) (by linarith [ht.2])
  rw [he.deriv_eq]
  obtain ⟨d, hd, hd'⟩ := TangleB.Curve.exists_pos_hasDerivAt_smoothTransition
    (div_pos h0 hπ) ((div_lt_one hπ).2 h1)
  have h2 : HasDerivAt (fun t => smoothTransition (t / π)) (d * (1 / π)) θ :=
    HasDerivAt.comp (h := fun t : ℝ => t / π) θ hd' ((hasDerivAt_id θ).div_const π)
  rw [h2.deriv]
  positivity

/-- Outside the first half period the rise stands still. -/
theorem deriv_turn_eq_zero {θ : ℝ} (h0 : π < θ) (h1 : θ < 2 * π) : deriv turn θ = 0 := by
  have he : turn =ᶠ[nhds θ] fun _ => (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhds h0 h1] with t ht
    exact turn_eq_one ht.1.le ht.2.le
  rw [he.deriv_eq]
  simp

/-- The rise is strictly increasing on the first half period. -/
theorem strictMonoOn_turn : StrictMonoOn turn (Icc 0 π) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_turn.continuous.continuousOn
    fun t ht => ?_
  rw [interior_Icc] at ht
  exact deriv_turn_pos ht.1 ht.2

/-! ### The datum and the coordinates -/

/-- The numbers that fix a simple knot of `L(p, q)`: the rises `2π i/p` of `A` and `2π a/p` of
`B`, with `a ≡ q i` modulo `p`. -/
structure Datum where
  /-- The order of the group of the lens space. -/
  p : ℕ
  /-- The second exponent of the action. -/
  q : ℤ
  /-- The rise of `A` in units `2π/p`. -/
  i : ℤ
  /-- The rise of `B` in units `2π/p`. -/
  a : ℤ
  /-- The number of whole turns by which `a` differs from `q i`. -/
  e : ℤ
  i_pos : 0 < i
  i_lt : i < p
  a_pos : 0 < a
  a_lt : a < p
  a_eq : a = q * i + p * e
  isCoprime : IsCoprime (p : ℤ) q

/-- The first component of the normal direction in the torus at the angle `θ`. -/
def normalA (θ : ℝ) : ℝ := (sin θ - 1) / 2

/-- The second component of the normal direction in the torus at the angle `θ`. -/
def normalB (θ : ℝ) : ℝ := (sin θ + 1) / 2

/-- The normal direction does not vanish. -/
theorem normal_sq_pos (θ : ℝ) : 0 < normalA θ ^ 2 + normalB θ ^ 2 := by
  unfold normalA normalB
  nlinarith [sq_nonneg (sin θ)]

namespace Datum

variable (d : Datum)

/-- The order is positive. -/
theorem p_pos : 0 < d.p := by
  have := d.i_pos.trans d.i_lt
  exact_mod_cast this

/-- The rise of `A`. -/
def riseA : ℝ := 2 * π * d.i / d.p

/-- The rise of `B`. -/
def riseB : ℝ := 2 * π * d.a / d.p

/-- The rise of `B` lies strictly between `0` and a full turn. -/
theorem riseB_mem : d.riseB ∈ Ioo 0 (2 * π) := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.p_pos
  have ha : (0 : ℝ) < d.a := by exact_mod_cast d.a_pos
  have ha' : (d.a : ℝ) < d.p := by exact_mod_cast d.a_lt
  constructor
  · unfold riseB
    positivity
  · rw [riseB, div_lt_iff₀ hp]
    exact mul_lt_mul_of_pos_left ha' (by positivity)

/-- The rise of `A` lies strictly between `0` and a full turn. -/
theorem riseA_mem : d.riseA ∈ Ioo 0 (2 * π) := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.p_pos
  have hi : (0 : ℝ) < d.i := by exact_mod_cast d.i_pos
  have hi' : (d.i : ℝ) < d.p := by exact_mod_cast d.i_lt
  constructor
  · unfold riseA
    positivity
  · rw [riseA, div_lt_iff₀ hp]
    exact mul_lt_mul_of_pos_left hi' (by positivity)

/-- The height `v` of the tube at the angle `θ` and the disc coordinate `w`. -/
def height (θ : ℝ) (w : ℂ) : ℝ := sin θ * (1 / 2 + w.re)

/-- The angle `A` of the tube. -/
def angleA (θ : ℝ) (w : ℂ) : ℝ :=
  d.riseA * turn (θ - π) - cos θ * w.re * normalA θ + w.im * normalB θ

/-- The angle `B` of the tube. -/
def angleB (θ : ℝ) (w : ℂ) : ℝ :=
  d.riseB * turn θ - cos θ * w.re * normalB θ - w.im * normalA θ

/-- The height is smooth. -/
theorem contDiff_height : ContDiff ℝ ∞ fun z : ℝ × ℂ => height z.1 z.2 :=
  (contDiff_sin.comp contDiff_fst).mul
    (contDiff_const.add (Complex.reCLM.contDiff.comp contDiff_snd))

/-- The two angles are smooth. -/
theorem contDiff_angle : ContDiff ℝ ∞ (fun z : ℝ × ℂ => d.angleA z.1 z.2) ∧
    ContDiff ℝ ∞ fun z : ℝ × ℂ => d.angleB z.1 z.2 := by
  have hs : ContDiff ℝ ∞ fun z : ℝ × ℂ => sin z.1 := contDiff_sin.comp contDiff_fst
  have hc : ContDiff ℝ ∞ fun z : ℝ × ℂ => cos z.1 := contDiff_cos.comp contDiff_fst
  have hre : ContDiff ℝ ∞ fun z : ℝ × ℂ => z.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun z : ℝ × ℂ => z.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hA : ContDiff ℝ ∞ fun z : ℝ × ℂ => normalA z.1 :=
    (hs.sub contDiff_const).div_const _
  have hB : ContDiff ℝ ∞ fun z : ℝ × ℂ => normalB z.1 :=
    (hs.add contDiff_const).div_const _
  exact ⟨((contDiff_const.mul (contDiff_turn.comp (contDiff_fst.sub contDiff_const))).sub
    ((hc.mul hre).mul hA)).add (him.mul hB),
    ((contDiff_const.mul (contDiff_turn.comp contDiff_fst)).sub
      ((hc.mul hre).mul hB)).sub (him.mul hA)⟩

/-- After a period the height is the same. -/
theorem height_add_two_pi (θ : ℝ) (w : ℂ) : height (θ + 2 * π) w = height θ w := by
  simp [height]

/-- After a period `A` has risen by `riseA` and `B` by `riseB`. -/
theorem angle_add_two_pi (θ : ℝ) (w : ℂ) :
    d.angleA (θ + 2 * π) w = d.angleA θ w + d.riseA ∧
      d.angleB (θ + 2 * π) w = d.angleB θ w + d.riseB := by
  constructor
  · simp only [angleA, normalA, normalB, sin_add_two_pi, cos_add_two_pi,
      show θ + 2 * π - π = θ - π + 2 * π by ring, turn_add_two_pi]
    ring
  · simp only [angleB, normalA, normalB, sin_add_two_pi, cos_add_two_pi, turn_add_two_pi]
    ring

/-- On the upper half of the knot `A` is zero. -/
theorem angleA_core {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) : d.angleA θ 0 = 0 := by
  simp [angleA, turn_eq_zero (show -π ≤ θ - π by linarith) (by linarith)]

/-- On the upper half of the knot `B` is the rise times `turn`. -/
theorem angleB_core (θ : ℝ) : d.angleB θ 0 = d.riseB * turn θ := by
  simp [angleB]

/-! ### The other side -/

/-- The datum seen from the other side, for an inverse `q'` of `q` modulo `p` with
`q q' = 1 + p c`. -/
def swap (q' c : ℤ) (h : d.q * q' = 1 + d.p * c) : Datum where
  p := d.p
  q := q'
  i := d.a
  a := d.i
  e := -(c * d.i + q' * d.e)
  i_pos := d.a_pos
  i_lt := d.a_lt
  a_pos := d.i_pos
  a_lt := d.i_lt
  a_eq := by
    rw [d.a_eq]
    linear_combination (-d.i) * h
  isCoprime := ⟨-c, d.q, by linear_combination h⟩

variable {q' c : ℤ} (h : d.q * q' = 1 + d.p * c)

/-- Seen from the other side, half a period later the height changes its sign. -/
theorem height_add_pi (θ : ℝ) (w : ℂ) : height θ w = -height (θ + π) w := by
  simp [height]

/-- The angle `A` of the other side is `B`, shifted by its rise. -/
theorem swap_angleA (θ : ℝ) (w : ℂ) :
    (d.swap q' c h).angleA θ w = d.angleB (θ + π) w - d.riseB := by
  simp only [angleA, angleB, riseA, riseB, swap, normalA, normalB, sin_add_pi, cos_add_pi]
  rw [show turn (θ + π) = turn (θ - π) + 1 by rw [← turn_add_two_pi]; ring_nf]
  ring

/-- The angle `B` of the other side is `A`. -/
theorem swap_angleB (θ : ℝ) (w : ℂ) : (d.swap q' c h).angleB θ w = d.angleA (θ + π) w := by
  simp only [angleA, angleB, riseA, riseB, swap, normalA, normalB, sin_add_pi, cos_add_pi,
    add_sub_cancel_right]
  ring

/-! ### Regularity -/

/-- Along the knot the velocity is turned towards the normal direction with the sign of the
height. -/
theorem velocity_mul_normal_nonneg (θ : ℝ) :
    0 ≤ sin θ * (d.riseA * deriv turn (θ - π) * normalA θ +
      d.riseB * deriv turn θ * normalB θ) ∧
    (cos θ = 0 → 0 < sin θ * (d.riseA * deriv turn (θ - π) * normalA θ +
      d.riseB * deriv turn θ * normalB θ)) := by
  have hper : ∀ s, deriv turn (s + 2 * π) = deriv turn s := fun s => by
    rw [← deriv_comp_add_const, show (fun t => turn (t + 2 * π)) = fun t => turn t + 1 from
      funext turn_add_two_pi, deriv_add_const]
  have hs := sin_sq_add_cos_sq θ
  have hA : normalA θ ≤ 0 := by unfold normalA; linarith [sin_le_one θ]
  have hB : 0 ≤ normalB θ := by unfold normalB; linarith [neg_one_le_sin θ]
  have hrA := d.riseA_mem.1
  have hrB := d.riseB_mem.1
  obtain ⟨n, φ, hφ0, hφ1, rfl⟩ : ∃ (n : ℤ) (φ : ℝ), 0 ≤ φ ∧ φ < 2 * π ∧ θ = φ + n * (2 * π) := by
    refine ⟨⌊θ / (2 * π)⌋, θ - ⌊θ / (2 * π)⌋ * (2 * π), ?_, ?_, by ring⟩
    · have := Int.floor_le (θ / (2 * π))
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    · have := Int.lt_floor_add_one (θ / (2 * π))
      rw [div_lt_iff₀ (by positivity)] at this
      linarith
  have hP : Function.Periodic (deriv turn) (2 * π) := hper
  have e1 : deriv turn (φ + n * (2 * π)) = deriv turn φ := hP.int_mul n φ
  have e2 : deriv turn (φ + n * (2 * π) - π) = deriv turn (φ - π) := by
    rw [show φ + n * (2 * π) - π = φ - π + n * (2 * π) by ring]
    exact hP.int_mul n (φ - π)
  rw [sin_add_int_mul_two_pi, cos_add_int_mul_two_pi, e1, e2]
  have hN : normalA (φ + n * (2 * π)) = normalA φ ∧ normalB (φ + n * (2 * π)) = normalB φ := by
    simp [normalA, normalB]
  rw [hN.1] at hA ⊢
  rw [hN.2] at hB ⊢
  rcases lt_trichotomy φ π with h | h | h
  · have hz : 0 < φ → deriv turn (φ - π) = 0 := fun h' => by
      rw [← hper]
      exact deriv_turn_eq_zero (by linarith) (by linarith)
    rcases hφ0.eq_or_lt with h' | h'
    · rw [← h']
      simp
    have hs0 := sin_pos_of_pos_of_lt_pi h' h
    rw [hz h', mul_zero, zero_mul, zero_add]
    refine ⟨by have := deriv_turn_nonneg φ; positivity, fun hc => ?_⟩
    have hB' : 0 < normalB φ := by unfold normalB; linarith
    have := deriv_turn_pos h' h
    positivity
  · rw [h]
    simp
  · have hs0 : sin φ < 0 := by
      rw [show φ = φ - π + π by ring, sin_add_pi]
      linarith [sin_pos_of_pos_of_lt_pi (show 0 < φ - π by linarith) (by linarith)]
    rw [deriv_turn_eq_zero h hφ1, mul_zero, zero_mul, add_zero]
    refine ⟨mul_nonneg_of_nonpos_of_nonpos hs0.le (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hrA.le (deriv_turn_nonneg _)) hA), fun hc => ?_⟩
    have hA' : normalA φ < 0 := by unfold normalA; linarith
    exact mul_pos_of_neg_of_neg hs0 (mul_neg_of_pos_of_neg
      (mul_pos hrA (deriv_turn_pos (by linarith) (by linarith))) hA')

/-- The Jacobian of the tube along the knot is positive. -/
theorem jacobian_pos (θ : ℝ) :
    0 < cos θ / 2 * (cos θ * (normalA θ ^ 2 + normalB θ ^ 2)) +
      sin θ * (d.riseA * deriv turn (θ - π) * normalA θ +
        d.riseB * deriv turn θ * normalB θ) := by
  obtain ⟨h0, h1⟩ := d.velocity_mul_normal_nonneg θ
  have hN := normal_sq_pos θ
  rcases eq_or_ne (cos θ) 0 with hc | hc
  · rw [hc]
    simpa using h1 hc
  · have : 0 < cos θ / 2 * (cos θ * (normalA θ ^ 2 + normalB θ ^ 2)) := by
      have : 0 < cos θ ^ 2 := by positivity
      nlinarith
    linarith

/-- The derivatives of the three coordinates along the knot. -/
theorem hasDerivAt_core (θ : ℝ) :
    HasDerivAt (fun t => height t 0) (cos θ / 2) θ ∧
      HasDerivAt (fun t => d.angleA t 0) (d.riseA * deriv turn (θ - π)) θ ∧
      HasDerivAt (fun t => d.angleB t 0) (d.riseB * deriv turn θ) θ := by
  have hd : ∀ s, HasDerivAt turn (deriv turn s) s := fun s =>
    (contDiff_turn.differentiable (by simp) s).hasDerivAt
  refine ⟨?_, ?_, ?_⟩
  · simpa [height, div_eq_mul_inv] using (hasDerivAt_sin θ).mul_const (2⁻¹ : ℝ)
  · have h := ((hd (θ - π)).comp θ ((hasDerivAt_id θ).sub_const π)).const_mul d.riseA
    simpa [angleA, Function.comp_def] using h
  · simpa [angleB] using (hd θ).const_mul d.riseB

end Datum

end FarFloer.LensBerge

end
