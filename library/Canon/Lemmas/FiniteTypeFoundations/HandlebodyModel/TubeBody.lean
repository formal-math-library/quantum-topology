/-
A box with half tubes as a disc with holes times an interval.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# A box with half tubes as a thick disc with holes

The coordinates `x`, `z`, `y` of three-space are changed one at a time, by piecewise linear
functions whose breaks and slopes depend on the other two.  In this way a box with half tubes of
round cross section on its top becomes the product of a disc with holes and an interval.  The
function `d` of `x` is the distance from the centres of the holes, whose radius depends on `y`.

* The tubes are cut off at the height `1 / 20` (`carried_cutBody`).
* The top of the box falls off on both sides of them (`carried_slopedBody`), so that the body ends
  at a positive height over each point of the plane of `x` and `z`, which becomes `1`
  (`carried_thickBody`).
* On the lines in the direction of `z` the gaps under the tubes become round holes about the centres
  (`carried_holedBody`).
* The region of the plane becomes a disc (`carried_cutDisc`, `carried_holedDisc`).
-/

open Set

noncomputable section

namespace FiniteTypeFoundations.HandlebodyModel

/-- Three-space with its coordinates in the order `x`, `z`, `y`. -/
abbrev Triple : Type := (ℝ × ℝ) × ℝ

/-- Some homeomorphism of three-space carries `A` onto `B`. -/
def Carried (A B : Set Triple) : Prop := ∃ Θ : Triple ≃ₜ Triple, ∀ q, q ∈ A ↔ Θ q ∈ B

theorem Carried.trans {A B C : Set Triple} (h : Carried A B) (h' : Carried B C) : Carried A C := by
  obtain ⟨Θ, hΘ⟩ := h
  obtain ⟨Φ, hΦ⟩ := h'
  exact ⟨Θ.trans Φ, fun q => (hΘ q).trans (hΦ _)⟩

/-- The piecewise linear function with a break at `s`, the value `t` there and the slopes `α`
and `β`. -/
def kink (s t α β x : ℝ) : ℝ := t + α * min (x - s) 0 + β * max (x - s) 0

theorem kink_of_le {s t α β x : ℝ} (h : x ≤ s) : kink s t α β x = t + α * (x - s) := by
  rw [kink, min_eq_left (sub_nonpos.2 h), max_eq_right (sub_nonpos.2 h), mul_zero, add_zero]

theorem kink_of_ge {s t α β x : ℝ} (h : s ≤ x) : kink s t α β x = t + β * (x - s) := by
  rw [kink, min_eq_right (sub_nonneg.2 h), max_eq_left (sub_nonneg.2 h), mul_zero, add_zero]

theorem kink_kink {s t α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    kink t s α⁻¹ β⁻¹ (kink s t α β x) = x := by
  rcases le_total x s with h | h
  · have h1 : α * (x - s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα.le (by linarith)
    rw [kink_of_le h, kink_of_le (by linarith), add_sub_cancel_left, inv_mul_cancel_left₀ hα.ne']
    ring
  · have h1 : 0 ≤ β * (x - s) := mul_nonneg hβ.le (by linarith)
    rw [kink_of_ge h, kink_of_ge (by linarith), add_sub_cancel_left, inv_mul_cancel_left₀ hβ.ne']
    ring

/-- Breaking the last coordinate, with parameters that depend on the others. -/
theorem exists_kink {s t α β : ℝ × ℝ → ℝ} (hs : Continuous s) (ht : Continuous t)
    (hα : Continuous α) (hβ : Continuous β) (hα0 : ∀ p, 0 < α p) (hβ0 : ∀ p, 0 < β p) :
    ∃ Θ : Triple ≃ₜ Triple, ∀ p x, Θ (p, x) = (p, kink (s p) (t p) (α p) (β p) x) := by
  have hc : ∀ {s t α β : ℝ × ℝ → ℝ}, Continuous s → Continuous t → Continuous α → Continuous β →
      Continuous fun q : Triple => (q.1, kink (s q.1) (t q.1) (α q.1) (β q.1) q.2) := by
    intro s t α β hs ht hα hβ
    unfold kink
    fun_prop
  refine ⟨⟨⟨fun q => (q.1, kink (s q.1) (t q.1) (α q.1) (β q.1) q.2),
    fun q => (q.1, kink (t q.1) (s q.1) (α q.1)⁻¹ (β q.1)⁻¹ q.2),
    fun q => Prod.ext rfl (kink_kink (hα0 _) (hβ0 _) _), fun q => Prod.ext rfl ?_⟩, hc hs ht hα hβ,
    hc ht hs (hα.inv₀ fun p => (hα0 p).ne') (hβ.inv₀ fun p => (hβ0 p).ne')⟩, fun _ _ => rfl⟩
  have h := kink_kink (s := t q.1) (t := s q.1) (inv_pos.2 (hα0 q.1)) (inv_pos.2 (hβ0 q.1)) q.2
  rwa [inv_inv, inv_inv] at h

/-- The exchange of the second and third coordinates. -/
def swapZ : Triple ≃ₜ Triple where
  toFun q := ((q.1.1, q.2), q.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The exchange of the first and third coordinates. -/
def swapX : Triple ≃ₜ Triple where
  toFun q := ((q.2, q.1.2), q.1.1)
  invFun q := ((q.2, q.1.2), q.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Scaling the height of a disc so that it ends at `1 / 20`. -/
theorem tube_iff {T y : ℝ} {M : ℝ} (hM : M = max (√(max 0 (1 / 144 - T))) (1 / 20)) :
    T + y ^ 2 ≤ 1 / 144 ↔ |1 / 20 / M * y| ≤ 1 / 20 ∧ T + (1 / 20 / M * y) ^ 2 ≤ 1 / 144 := by
  rcases le_total (√(max 0 (1 / 144 - T))) (1 / 20) with h | h
  · rw [hM, max_eq_right h, div_self (by norm_num), one_mul]
    refine ⟨fun h1 => ⟨abs_le_of_sq_le_sq ?_ (by norm_num), h1⟩, fun h1 => h1.2⟩
    have h2 := (Real.sqrt_le_left (by norm_num)).1 h
    linarith [le_max_right 0 (1 / 144 - T)]
  · rw [max_eq_left h] at hM
    have hM0 : 0 < M := by rw [hM]; linarith
    have h3 : 0 < 1 / 144 - T := by
      by_contra hc
      rw [max_eq_left (not_lt.1 hc), Real.sqrt_zero] at h
      norm_num at h
    have h2 : M ^ 2 = 1 / 144 - T := by rw [hM, Real.sq_sqrt (le_max_left _ _), max_eq_right h3.le]
    have h4 : (1 / 20 : ℝ) ≤ M := hM ▸ h
    have h5 : |1 / 20 / M * y| ≤ 1 / 20 ↔ |y| ≤ M := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / 20 / M), div_mul_eq_mul_div,
        div_le_iff₀ hM0]
      constructor <;> intro h <;> nlinarith
    rw [h5]
    constructor
    · intro h6
      have h7 : |y| ≤ M := abs_le_of_sq_le_sq (by linarith) hM0.le
      refine ⟨h7, ?_⟩
      have h8 := h5.2 h7
      have h9 : (1 / 20 / M * y) ^ 2 ≤ (1 / 20) ^ 2 := sq_le_sq' (abs_le.1 h8).1 (abs_le.1 h8).2
      nlinarith
    · rintro ⟨h6, -⟩
      have : y ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.1 h6).1 (abs_le.1 h6).2
      linarith

variable {d : ℝ → ℝ}

/-- The height at which the scaled tube over `(x, z)` ends. -/
def tubeHeight (d : ℝ → ℝ) (x z : ℝ) : ℝ :=
  max (√(max 0 (1 / 144 - (√(d x ^ 2 + z ^ 2) - 1 / 4) ^ 2))) (1 / 20)

theorem tubeHeight_mem (x z : ℝ) : tubeHeight d x z ∈ Icc (1 / 20 : ℝ) (1 / 12) := by
  refine ⟨le_max_right _ _, max_le ?_ (by norm_num)⟩
  rw [Real.sqrt_le_left (by norm_num)]
  exact max_le (by norm_num) (by linarith [sq_nonneg (√(d x ^ 2 + z ^ 2) - 1 / 4)])

/-- The box with solid half tubes. -/
def roundBody (d : ℝ → ℝ) (I : Set ℝ) : Set Triple :=
  {q | q.1.1 ∈ I ∧ (q.1.2 ∈ Icc (-2) 0 ∧ |q.2| ≤ 1 ∨
    0 < q.1.2 ∧ (√(d q.1.1 ^ 2 + q.1.2 ^ 2) - 1 / 4) ^ 2 + q.2 ^ 2 ≤ 1 / 144)}

/-- The tubes end at the height `1 / 20`. -/
def cutBody (d : ℝ → ℝ) (I : Set ℝ) : Set Triple :=
  {q | q.1.1 ∈ I ∧ (q.1.2 ∈ Icc (-2) 0 ∧ |q.2| ≤ 1 / 20 / tubeHeight d q.1.1 0 ∨
    0 < q.1.2 ∧ |q.2| ≤ 1 / 20 ∧ (√(d q.1.1 ^ 2 + q.1.2 ^ 2) - 1 / 4) ^ 2 + q.2 ^ 2 ≤ 1 / 144)}

theorem carried_cutBody (hd : Continuous d) (I : Set ℝ) :
    Carried (roundBody d I) (cutBody d I) := by
  have h0 : ∀ p : ℝ × ℝ, 0 < tubeHeight d p.1 (max p.2 0) := fun p => by
    linarith [(tubeHeight_mem (d := d) p.1 (max p.2 0)).1]
  have hc : Continuous fun p : ℝ × ℝ => 1 / 20 / tubeHeight d p.1 (max p.2 0) := by
    refine continuous_const.div ?_ fun p => (h0 p).ne'
    unfold tubeHeight
    fun_prop
  obtain ⟨Θ, hΘ⟩ := exists_kink continuous_const continuous_const hc hc
    (fun p => div_pos (by norm_num) (h0 p)) (fun p => div_pos (by norm_num) (h0 p))
    (s := fun _ => 0) (t := fun _ => 0)
  refine ⟨Θ, fun ⟨⟨x, z⟩, y⟩ => ?_⟩
  have h1 : Θ ((x, z), y) = ((x, z), 1 / 20 / tubeHeight d x (max z 0) * y) := by
    rw [hΘ]
    rcases le_total y 0 with h | h
    · rw [kink_of_le h, zero_add, sub_zero]
    · rw [kink_of_ge h, zero_add, sub_zero]
  rw [h1]
  refine and_congr_right fun _ => ?_
  show _ ∧ _ ∨ _ ∧ _ ↔ _ ∧ _ ∨ _ ∧ _
  rcases le_or_gt z 0 with hz | hz
  · have h2 := h0 (x, 0)
    simp only [max_self] at h2
    rw [max_eq_right hz, or_iff_left fun h => absurd h.1 (not_lt.2 hz),
      or_iff_left fun h => absurd h.1 (not_lt.2 hz), abs_mul,
      abs_of_pos (div_pos (by norm_num) h2), mul_le_iff_le_one_right (div_pos (by norm_num) h2)]
  · rw [max_eq_left hz.le, or_iff_right fun h => absurd h.1.2 (not_le.2 hz),
      or_iff_right fun h => absurd h.1.2 (not_le.2 hz)]
    exact and_congr_right fun _ => tube_iff rfl

/-- Breaking the second coordinate. -/
theorem exists_kinkZ {s t α β : ℝ × ℝ → ℝ} (hs : Continuous s) (ht : Continuous t)
    (hα : Continuous α) (hβ : Continuous β) (hα0 : ∀ p, 0 < α p) (hβ0 : ∀ p, 0 < β p) :
    ∃ Θ : Triple ≃ₜ Triple, ∀ x z y, Θ ((x, z), y) =
      ((x, kink (s (x, y)) (t (x, y)) (α (x, y)) (β (x, y)) z), y) := by
  obtain ⟨Θ, hΘ⟩ := exists_kink hs ht hα hβ hα0 hβ0
  refine ⟨(swapZ.trans Θ).trans swapZ, fun x z y => ?_⟩
  show swapZ (Θ ((x, y), z)) = _
  rw [hΘ]
  rfl

/-- Breaking the first coordinate. -/
theorem exists_kinkX {s t α β : ℝ × ℝ → ℝ} (hs : Continuous s) (ht : Continuous t)
    (hα : Continuous α) (hβ : Continuous β) (hα0 : ∀ p, 0 < α p) (hβ0 : ∀ p, 0 < β p) :
    ∃ Θ : Triple ≃ₜ Triple, ∀ x z y, Θ ((x, z), y) =
      ((kink (s (y, z)) (t (y, z)) (α (y, z)) (β (y, z)) x, z), y) := by
  obtain ⟨Θ, hΘ⟩ := exists_kink hs ht hα hβ hα0 hβ0
  refine ⟨(swapX.trans Θ).trans swapX, fun x z y => ?_⟩
  show swapX (Θ ((y, z), x)) = _
  rw [hΘ]
  rfl

/-- The top of the box falls off on both sides of the tubes. -/
def slopedBody (d : ℝ → ℝ) (I : Set ℝ) : Set Triple :=
  {q | q.1.1 ∈ I ∧ (q.1.2 ∈ Icc (-2) 0 ∧ |q.2| ≤ 1 / 20 / tubeHeight d q.1.1 0 ∧
      |q.2| ≤ 1 / 20 - q.1.2 ∨
    0 < q.1.2 ∧ |q.2| ≤ 1 / 20 ∧ (√(d q.1.1 ^ 2 + q.1.2 ^ 2) - 1 / 4) ^ 2 + q.2 ^ 2 ≤ 1 / 144)}

theorem width_mem (x : ℝ) : 1 / 20 / tubeHeight d x 0 ∈ Icc (1 / 20 : ℝ) 1 := by
  have h := tubeHeight_mem (d := d) x 0
  have h0 : 0 < tubeHeight d x 0 := by linarith [h.1]
  exact ⟨(le_div_iff₀ h0).2 (by linarith [h.2]), (div_le_one h0).2 h.1⟩

theorem carried_slopedBody (I : Set ℝ) : Carried (cutBody d I) (slopedBody d I) := by
  have h0 : ∀ p : ℝ × ℝ, 0 < 1 - min 1 (max (|p.2| - 1 / 20) 0) / 2 := fun p => by
    linarith [min_le_left 1 (max (|p.2| - 1 / 20) 0)]
  have hc : Continuous fun p : ℝ × ℝ => 1 - min 1 (max (|p.2| - 1 / 20) 0) / 2 := by fun_prop
  obtain ⟨Θ, hΘ⟩ := exists_kinkZ continuous_const continuous_const hc hc h0 h0
    (s := fun _ => -2) (t := fun _ => -2)
  refine ⟨Θ, fun ⟨⟨x, z⟩, y⟩ => ?_⟩
  have h1 : Θ ((x, z), y) =
      ((x, -2 + (1 - min 1 (max (|y| - 1 / 20) 0) / 2) * (z - -2)), y) := by
    rw [hΘ]
    rcases le_total z (-2) with h | h
    · rw [kink_of_le h]
    · rw [kink_of_ge h]
  rw [h1]
  refine and_congr_right fun _ => ?_
  show _ ∧ |y| ≤ _ ∨ _ ↔ _ ∧ |y| ≤ _ ∧ |y| ≤ _ ∨ _
  have hw := width_mem (d := d) x
  rcases le_or_gt |y| (1 / 20) with hy | hy
  · have h2 : -2 + (1 - min 1 (max (|y| - 1 / 20) 0) / 2) * (z - -2) = z := by
      rw [max_eq_right (by linarith), min_eq_right zero_le_one]
      ring
    dsimp only
    rw [h2]
    refine or_congr_left (and_congr_right fun hz => ?_)
    exact ⟨fun h => ⟨h, by linarith [hz.2]⟩, fun h => h.1⟩
  · rw [or_iff_left fun h => absurd h.2.1 (not_le.2 hy),
      or_iff_left fun h => absurd h.2.1 (not_le.2 hy)]
    dsimp only
    constructor
    · rintro ⟨hz, hyw⟩
      have h3 : |y| - 1 / 20 ≤ 1 := by linarith [hw.2]
      rw [max_eq_left (by linarith), min_eq_right h3]
      refine ⟨⟨?_, ?_⟩, hyw, ?_⟩ <;> nlinarith [hz.1, hz.2]
    · rintro ⟨hz, hyw, hyz⟩
      have h3 : |y| - 1 / 20 ≤ 1 := by linarith [hw.2]
      rw [max_eq_left (by linarith), min_eq_right h3] at hz hyz
      refine ⟨⟨?_, ?_⟩, hyw⟩
      · by_contra hlt
        nlinarith [hz.1]
      · by_contra hlt
        nlinarith [hz.1]

/-- A planar region times an interval, but for the tubes, whose radii depend on the height. -/
def thickBody (d : ℝ → ℝ) (I : Set ℝ) : Set Triple :=
  {q | q.1.1 ∈ I ∧ |q.2| ≤ 1 ∧ (q.1.2 ∈ Icc (-2) 0 ∨
    0 < q.1.2 ∧ (√(d q.1.1 ^ 2 + q.1.2 ^ 2) - 1 / 4) ^ 2 + (q.2 / 20) ^ 2 ≤ 1 / 144)}

theorem carried_thickBody (hd : Continuous d) (I : Set ℝ) :
    Carried (slopedBody d I) (thickBody d I) := by
  have h0 : ∀ p : ℝ × ℝ, 0 < min (1 / 20 / tubeHeight d p.1 0) (1 / 20 + max (-p.2) 0) := fun p =>
    lt_min (by linarith [(width_mem (d := d) p.1).1]) (by linarith [le_max_right (-p.2) 0])
  have hc : Continuous fun p : ℝ × ℝ =>
      (min (1 / 20 / tubeHeight d p.1 0) (1 / 20 + max (-p.2) 0))⁻¹ := by
    refine Continuous.inv₀ (Continuous.min (continuous_const.div ?_ fun p => ?_) (by fun_prop))
      fun p => (h0 p).ne'
    · unfold tubeHeight
      fun_prop
    · linarith [(tubeHeight_mem (d := d) p.1 0).1]
  obtain ⟨Θ, hΘ⟩ := exists_kink continuous_const continuous_const hc hc
    (fun p => inv_pos.2 (h0 p)) (fun p => inv_pos.2 (h0 p)) (s := fun _ => 0) (t := fun _ => 0)
  refine ⟨Θ, fun ⟨⟨x, z⟩, y⟩ => ?_⟩
  have h1 : Θ ((x, z), y) =
      ((x, z), (min (1 / 20 / tubeHeight d x 0) (1 / 20 + max (-z) 0))⁻¹ * y) := by
    rw [hΘ]
    rcases le_total y 0 with h | h
    · rw [kink_of_le h, zero_add, sub_zero]
    · rw [kink_of_ge h, zero_add, sub_zero]
  rw [h1]
  refine and_congr_right fun _ => ?_
  have hN := h0 (x, z)
  dsimp only at hN ⊢
  have h2 : |(min (1 / 20 / tubeHeight d x 0) (1 / 20 + max (-z) 0))⁻¹ * y| ≤ 1 ↔
      |y| ≤ min (1 / 20 / tubeHeight d x 0) (1 / 20 + max (-z) 0) := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hN), inv_mul_le_one₀ hN]
  rw [h2]
  rcases le_or_gt z 0 with hz | hz
  · rw [or_iff_left fun h => absurd h.1 (not_lt.2 hz),
      or_iff_left fun h => absurd h.1 (not_lt.2 hz), max_eq_left (by linarith), le_min_iff,
      ← sub_eq_add_neg, and_comm]
  · have h3 : min (1 / 20 / tubeHeight d x 0) (1 / 20 + max (-z) 0) = 1 / 20 := by
      rw [max_eq_right (by linarith), add_zero, min_eq_right (width_mem x).1]
    rw [or_iff_right fun h => absurd h.1.2 (not_le.2 hz),
      or_iff_right fun h => absurd h.2 (not_le.2 hz), h3, and_left_comm]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [show (1 / 20 : ℝ)⁻¹ * y / 20 = y by ring]

/-- Half the breadth of the tubes at the height `s`. -/
def breadth (s : ℝ) : ℝ := √(1 / 144 - min (s ^ 2) 1 / 400)

theorem breadth_mem (s : ℝ) : breadth s ∈ Icc (1 / 15 : ℝ) (1 / 12) := by
  constructor
  · rw [breadth, Real.le_sqrt' (by norm_num)]
    linarith [min_le_right (s ^ 2) 1]
  · rw [breadth, Real.sqrt_le_left (by norm_num)]
    linarith [le_min (sq_nonneg s) zero_le_one]

theorem breadth_sq {s : ℝ} (hs : |s| ≤ 1) : breadth s ^ 2 = 1 / 144 - (s / 20) ^ 2 := by
  have h : s ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one s).2 hs
  rw [breadth, min_eq_left h, Real.sq_sqrt (by linarith)]
  ring

/-- The vertical lines are stretched so that the region between `-2` and `τ`, without the gap from
`0` to `σ`, becomes the region between `-o` and `o` without the gap from `-σ` to `σ`. -/
theorem arrange_iff {n σ τ o : ℝ} (hn : -2 < n) (hn0 : n ≤ 0) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (hστ : n + σ < τ) (hσo : σ < o) (h : 0 < σ → n = 0) (z : ℝ) :
    (-2 ≤ z ∧ z ≤ τ ∧ (0 < z → σ ≤ z)) ↔
      |kink σ σ 1 ((o - σ) / (2 * (τ - n - σ))) (kink n (-σ) ((o - σ) / (n + 2)) 2 z)| ≤ o ∧
        σ ≤ |kink σ σ 1 ((o - σ) / (2 * (τ - n - σ)))
          (kink n (-σ) ((o - σ) / (n + 2)) 2 z)| := by
  have hα : 0 < (o - σ) / (n + 2) := div_pos (by linarith) (by linarith)
  have hβ : 0 < (o - σ) / (2 * (τ - n - σ)) := div_pos (by linarith) (by linarith)
  rcases le_total z n with h1 | h1
  · have h2 : (o - σ) / (n + 2) * (z - n) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hα.le (by linarith)
    rw [kink_of_le h1, kink_of_le (by linarith), one_mul, add_sub_cancel,
      abs_of_nonpos (by linarith)]
    have h3 : (o - σ) / (n + 2) * (n + 2) = o - σ := div_mul_cancel₀ _ (by linarith)
    constructor
    · rintro ⟨h4, -⟩
      constructor <;> nlinarith
    · rintro ⟨h4, -⟩
      refine ⟨?_, by linarith, fun h5 => by linarith⟩
      by_contra h5
      nlinarith
  rw [kink_of_ge h1]
  rcases le_total z (n + σ) with h2 | h2
  · rw [kink_of_le (by linarith), one_mul, add_sub_cancel]
    have h3 : |-σ + 2 * (z - n)| ≤ σ := abs_le.2 ⟨by linarith, by linarith⟩
    rw [and_iff_right (by linarith : -2 ≤ z), and_iff_right (by linarith : z ≤ τ),
      and_iff_right (h3.trans hσo.le)]
    rcases hσ.eq_or_lt with h4 | h4
    · exact iff_of_true (fun h5 => by linarith) (by rw [← h4]; positivity)
    · obtain rfl := h h4
      rw [sub_zero, le_abs]
      constructor
      · intro h5
        rcases h1.eq_or_lt with h6 | h6
        · right; linarith
        · left; linarith [h5 h6]
      · rintro (h5 | h5) h6 <;> linarith
  · have h3 : 0 ≤ (o - σ) / (2 * (τ - n - σ)) * (-σ + 2 * (z - n) - σ) :=
      mul_nonneg hβ.le (by linarith)
    rw [kink_of_ge (by linarith), abs_of_nonneg (by linarith)]
    have h4 : (o - σ) / (2 * (τ - n - σ)) * (2 * (τ - n - σ)) = o - σ :=
      div_mul_cancel₀ _ (by linarith)
    constructor
    · rintro ⟨-, h5, -⟩
      constructor <;> nlinarith
    · rintro ⟨h5, -⟩
      refine ⟨by linarith, ?_, fun h6 => ?_⟩
      · by_contra h6
        nlinarith
      · rcases hσ.eq_or_lt with h7 | h7
        · linarith
        · linarith [h h7]

/-- A planar region with round holes, whose radii depend on the height, times an interval. -/
def holedBody (d : ℝ → ℝ) (I : Set ℝ) (O : ℝ → ℝ) : Set Triple :=
  {q | q.1.1 ∈ I ∧ |q.2| ≤ 1 ∧ |q.1.2| ≤ O q.1.1 ∧
    (1 / 4 - breadth q.2) ^ 2 ≤ d q.1.1 ^ 2 + q.1.2 ^ 2}

theorem carried_holedBody (hd : Continuous d) (hd0 : ∀ x, 0 ≤ d x) (I : Set ℝ) {O : ℝ → ℝ}
    (hO : Continuous O) (hO1 : ∀ x, 1 ≤ O x) : Carried (thickBody d I) (holedBody d I O) := by
  have hb : Continuous breadth := by unfold breadth; fun_prop
  -- the lower end of the gap, its upper end and the top of the arch
  obtain ⟨n, hn⟩ : ∃ n : ℝ × ℝ → ℝ, ∀ p, n p = -min 1 (max (d p.1 - (1 / 4 - breadth p.2)) 0) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ × ℝ → ℝ, ∀ p, σ p = √(max 0 ((1 / 4 - breadth p.2) ^ 2 - d p.1 ^ 2)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ × ℝ → ℝ, ∀ p, τ p = √(max 0 ((1 / 4 + breadth p.2) ^ 2 - d p.1 ^ 2)) :=
    ⟨_, fun _ => rfl⟩
  have hnc : Continuous n := (continuous_congr hn).2 (by fun_prop)
  have hσc : Continuous σ := (continuous_congr hσ).2 (by fun_prop)
  have hτc : Continuous τ := (continuous_congr hτ).2 (by fun_prop)
  have hn2 : ∀ p, -2 < n p := fun p => by
    rw [hn]
    linarith [min_le_left 1 (max (d p.1 - (1 / 4 - breadth p.2)) 0)]
  have hn0 : ∀ p, n p ≤ 0 := fun p => by
    rw [hn]
    exact neg_nonpos.2 (le_min zero_le_one (le_max_right _ _))
  have hσ0 : ∀ p, 0 ≤ σ p := fun p => hσ p ▸ Real.sqrt_nonneg _
  have hτ0 : ∀ p, 0 ≤ τ p := fun p => hτ p ▸ Real.sqrt_nonneg _
  have hσ1 : ∀ p, σ p < 1 := fun p => by
    rw [hσ, Real.sqrt_lt' one_pos]
    refine max_lt (by norm_num) ?_
    nlinarith [(breadth_mem p.2).1, (breadth_mem p.2).2, sq_nonneg (d p.1)]
  have hpos : ∀ p, 0 < σ p → 0 < (1 / 4 - breadth p.2) ^ 2 - d p.1 ^ 2 := fun p h => by
    rw [hσ, Real.sqrt_pos] at h
    exact (lt_max_iff.1 h).resolve_left (lt_irrefl _)
  have hσn : ∀ p, 0 < σ p → n p = 0 := fun p h => by
    have h2 : d p.1 < 1 / 4 - breadth p.2 :=
      lt_of_pow_lt_pow_left₀ 2 (by linarith [(breadth_mem p.2).2]) (by linarith [hpos p h])
    rw [hn, max_eq_right (by linarith), min_eq_right zero_le_one, neg_zero]
  have hστ : ∀ p, n p + σ p < τ p := fun p => by
    have hbp := breadth_mem p.2
    rcases (hσ0 p).eq_or_lt with h | h
    · rw [← h, add_zero]
      rcases lt_or_ge (d p.1) (1 / 4 + breadth p.2) with h1 | h1
      · refine (hn0 p).trans_lt ?_
        rw [hτ]
        refine Real.sqrt_pos.2 (lt_max_of_lt_right ?_)
        nlinarith [hd0 p.1, hbp.1]
      · refine lt_of_lt_of_le ?_ (hτ0 p)
        rw [hn]
        refine neg_neg_of_pos (lt_min one_pos (lt_max_of_lt_left ?_))
        linarith [hbp.1]
    · rw [hσn p h, zero_add, hσ, hτ]
      refine Real.sqrt_lt_sqrt (le_max_left _ _) ?_
      rw [max_eq_right (hpos p h).le]
      refine lt_max_of_lt_right ?_
      nlinarith [hbp.1]
  have hOσ : ∀ p : ℝ × ℝ, 0 < O p.1 - σ p := fun p => by linarith [hO1 p.1, hσ1 p]
  obtain ⟨Θ, hΘ⟩ := exists_kinkZ (s := n) (t := fun p => -σ p)
    (α := fun p => (O p.1 - σ p) / (n p + 2)) (β := fun _ => 2) hnc hσc.neg
    (((hO.comp continuous_fst).sub hσc).div (hnc.add continuous_const) fun p => by
      linarith [hn2 p]) continuous_const (fun p => div_pos (hOσ p) (by linarith [hn2 p]))
    fun _ => two_pos
  obtain ⟨Φ, hΦ⟩ := exists_kinkZ (s := σ) (t := σ) (α := fun _ => 1)
    (β := fun p => (O p.1 - σ p) / (2 * (τ p - n p - σ p))) hσc hσc continuous_const
    (((hO.comp continuous_fst).sub hσc).div (continuous_const.mul ((hτc.sub hnc).sub hσc))
      fun p => by linarith [hστ p]) (fun _ => one_pos)
    fun p => div_pos (hOσ p) (mul_pos two_pos (by linarith [hστ p]))
  refine ⟨Θ.trans Φ, fun ⟨⟨x, z⟩, s⟩ => ?_⟩
  have h1 := (congrArg Φ (hΘ x z s)).trans (hΦ _ _ _)
  rw [Homeomorph.trans_apply, h1]
  refine and_congr_right fun _ => and_congr_right fun hs => ?_
  have key := arrange_iff (hn2 (x, s)) (hn0 (x, s)) (hσ0 (x, s)) (hτ0 (x, s)) (hστ (x, s))
    ((hσ1 (x, s)).trans_le (hO1 x)) (hσn (x, s)) z
  dsimp only at hs ⊢
  generalize kink (σ (x, s)) _ _ _ _ = z' at key ⊢
  have h2 : σ (x, s) ≤ |z'| ↔ (1 / 4 - breadth s) ^ 2 ≤ d x ^ 2 + z' ^ 2 := by
    rw [hσ, Real.sqrt_le_left (abs_nonneg _), sq_abs, max_le_iff, and_iff_right (sq_nonneg _),
      sub_le_iff_le_add']
  rw [← h2, ← key]
  have hr := Real.sq_sqrt (by positivity : 0 ≤ d x ^ 2 + z ^ 2)
  have hr0 := Real.sqrt_nonneg (d x ^ 2 + z ^ 2)
  have hbs := breadth_sq hs
  have hbm := breadth_mem s
  rcases le_or_gt z 0 with hz | hz
  · rw [or_iff_left fun h => absurd h.1 (not_lt.2 hz)]
    exact ⟨fun h => ⟨h.1, hz.trans (hτ0 _), fun h' => absurd h' (not_lt.2 hz)⟩,
      fun h => ⟨h.1, hz⟩⟩
  · rw [or_iff_right fun h => absurd h.2 (not_le.2 hz), and_iff_right hz,
      and_iff_right (by linarith : -2 ≤ z), imp_iff_right hz, hτ, hσ, Real.le_sqrt' hz,
      Real.sqrt_le_left hz.le, max_le_iff, and_iff_right (sq_nonneg z), le_max_iff,
      or_iff_right (not_le.2 (by positivity))]
    dsimp only
    generalize √(d x ^ 2 + z ^ 2) = r at hr hr0 ⊢
    constructor
    · intro h
      have h3 := abs_le.1 (abs_le_of_sq_le_sq (by linarith : (r - 1 / 4) ^ 2 ≤ breadth s ^ 2)
        (by linarith [hbm.1]))
      have h5 := pow_le_pow_left₀ hr0 (by linarith : r ≤ 1 / 4 + breadth s) 2
      have h6 := pow_le_pow_left₀ (by linarith [hbm.2]) (by linarith : 1 / 4 - breadth s ≤ r) 2
      constructor <;> linarith
    · rintro ⟨h3, h4⟩
      have h5 : r ≤ 1 / 4 + breadth s :=
        (abs_le_of_sq_le_sq' (by linarith) (by linarith [hbm.1])).2
      have h6 : 1 / 4 - breadth s ≤ r := (abs_le_of_sq_le_sq' (by linarith) hr0).2
      have h7 : (r - 1 / 4) ^ 2 ≤ breadth s ^ 2 := sq_le_sq' (by linarith) (by linarith)
      linarith

/-- The half length of the horizontal chord of the disc of radius `r` at the height `z`. -/
def chord (r z : ℝ) : ℝ := √(max 0 (r ^ 2 - z ^ 2))

theorem sq_le_iff_le_chord {r x z : ℝ} (h : 0 < chord r z) : x ^ 2 + z ^ 2 ≤ r ^ 2 ↔
    |x| ≤ chord r z := by
  rw [chord, Real.sqrt_pos, lt_max_iff, or_iff_right (lt_irrefl _)] at h
  rw [chord, max_eq_right h.le, Real.le_sqrt (abs_nonneg x) h.le, sq_abs]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

theorem chord_sq_le {r x z : ℝ} (h : x ^ 2 + z ^ 2 ≤ r ^ 2) : |x| ≤ chord r z :=
  Real.abs_le_sqrt (le_max_of_le_right (by linarith))

theorem continuous_chord (r : ℝ) : Continuous (chord r) := by unfold chord; fun_prop

variable {g : ℝ}

/-- A disc with round holes, whose radii depend on the height, times an interval, cut off on the
right. -/
def cutDisc (d : ℝ → ℝ) (g : ℝ) : Set Triple :=
  {q | q.1.1 ≤ g ∧ |q.2| ≤ 1 ∧ q.1.1 ^ 2 + q.1.2 ^ 2 ≤ (g + 1) ^ 2 ∧
    (1 / 4 - breadth q.2) ^ 2 ≤ d q.1.1 ^ 2 + q.1.2 ^ 2}

/-- A disc with round holes, whose radii depend on the height, times an interval. -/
def holedDisc (d : ℝ → ℝ) (g : ℝ) : Set Triple :=
  {q | |q.2| ≤ 1 ∧ q.1.1 ^ 2 + q.1.2 ^ 2 ≤ (g + 1) ^ 2 ∧
    (1 / 4 - breadth q.2) ^ 2 ≤ d q.1.1 ^ 2 + q.1.2 ^ 2}

/-- Far from the centres there are no holes. -/
theorem hole_le {e z s : ℝ} (h : 1 / 4 ≤ e) : (1 / 4 - breadth s) ^ 2 ≤ e ^ 2 + z ^ 2 := by
  have hb := breadth_mem s
  nlinarith [hb.1, hb.2, sq_nonneg z]

theorem carried_cutDisc (hg : 1 ≤ g) (hd : ∀ x ≤ -1 / 2, 1 / 4 ≤ d x) :
    Carried (holedBody d (Icc (-1) g) fun x => √(max 1 ((g + 1) ^ 2 - x ^ 2))) (cutDisc d g) := by
  obtain ⟨Θ, hΘ⟩ := exists_kinkX (s := fun _ => -1 / 2) (t := fun _ => -1 / 2)
    (α := fun p => 2 * max (chord (g + 1) p.2) 1 - 1) (β := fun _ => 1) continuous_const
    continuous_const (by have := continuous_chord (g + 1); fun_prop) continuous_const
    (fun p => by linarith [le_max_right (chord (g + 1) p.2) 1]) fun _ => one_pos
  refine ⟨Θ, fun ⟨⟨x, z⟩, s⟩ => ?_⟩
  rw [hΘ]
  simp only [holedBody, cutDisc, mem_ofPred_eq, mem_Icc]
  have hO : ∀ x, -1 ≤ x → x ≤ g →
      (|z| ≤ √(max 1 ((g + 1) ^ 2 - x ^ 2)) ↔ x ^ 2 + z ^ 2 ≤ (g + 1) ^ 2) := fun x h1 h2 => by
    have h3 : 1 ≤ (g + 1) ^ 2 - x ^ 2 := by nlinarith
    rw [max_eq_right h3, Real.le_sqrt (abs_nonneg z) (by linarith), sq_abs]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  rcases le_total (-1 / 2) x with hx | hx
  · rw [kink_of_ge hx, one_mul, add_sub_cancel]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      exact ⟨h2, h3, (hO x h1 h2).1 h4, h5⟩
    · rintro ⟨h2, h3, h4, h5⟩
      exact ⟨⟨by linarith, h2⟩, h3, (hO x (by linarith) h2).2 h4, h5⟩
  · rw [kink_of_le hx]
    have hα : 1 ≤ 2 * max (chord (g + 1) z) 1 - 1 := by
      linarith [le_max_right (chord (g + 1) z) 1]
    have hx' : -1 / 2 + (2 * max (chord (g + 1) z) 1 - 1) * (x - -1 / 2) ≤ -1 / 2 := by nlinarith
    rw [and_iff_left (hole_le (hd _ hx)), and_iff_left (hole_le (hd _ hx')),
      and_iff_left (by linarith : x ≤ g), and_iff_right (hx'.trans (by linarith)), and_left_comm]
    refine and_congr_right fun _ => ?_
    rcases le_total 1 (chord (g + 1) z) with h | h
    · rw [max_eq_left h] at hx' ⊢
      rw [sq_le_iff_le_chord (by linarith), abs_of_nonpos (hx'.trans (by norm_num))]
      constructor
      · rintro ⟨h1, -⟩
        nlinarith
      · intro h1
        have h2 : -1 ≤ x := by
          by_contra h2
          nlinarith
        refine ⟨h2, (hO x h2 (by linarith)).2 ((sq_le_iff_le_chord (by linarith)).2 ?_)⟩
        exact (abs_le.2 ⟨by linarith, by linarith⟩ : |x| ≤ 1).trans h
    · rw [max_eq_right h, show -1 / 2 + (2 * 1 - 1) * (x - -1 / 2) = x by ring]
      constructor
      · rintro ⟨h1, h2⟩
        exact (hO x h1 (by linarith)).1 h2
      · intro h1
        have h2 : -1 ≤ x := (abs_le.1 ((chord_sq_le h1).trans h)).1
        exact ⟨h2, (hO x h2 (by linarith)).2 h1⟩

theorem carried_holedDisc (hg : 1 ≤ g) (hd : ∀ x, g - 1 / 2 ≤ x → 1 / 4 ≤ d x) :
    Carried (cutDisc d g) (holedDisc d g) := by
  obtain ⟨Θ, hΘ⟩ := exists_kinkX (s := fun _ => g - 1 / 2) (t := fun _ => g - 1 / 2)
    (α := fun _ => 1) (β := fun p => 2 * max (chord (g + 1) p.2) g - (2 * g - 1)) continuous_const
    continuous_const continuous_const (by have := continuous_chord (g + 1); fun_prop)
    (fun _ => one_pos) fun p => by linarith [le_max_right (chord (g + 1) p.2) g]
  refine ⟨Θ, fun ⟨⟨x, z⟩, s⟩ => ?_⟩
  rw [hΘ]
  simp only [cutDisc, holedDisc, mem_ofPred_eq]
  rcases le_total x (g - 1 / 2) with hx | hx
  · rw [kink_of_le hx, one_mul, add_sub_cancel, and_iff_right (by linarith : x ≤ g)]
  · rw [kink_of_ge hx]
    have hβ : 1 ≤ 2 * max (chord (g + 1) z) g - (2 * g - 1) := by
      linarith [le_max_right (chord (g + 1) z) g]
    have hx' : g - 1 / 2 ≤
        g - 1 / 2 + (2 * max (chord (g + 1) z) g - (2 * g - 1)) * (x - (g - 1 / 2)) := by nlinarith
    rw [and_iff_left (hole_le (hd _ hx)), and_iff_left (hole_le (hd _ hx')), and_left_comm]
    refine and_congr_right fun _ => ?_
    rcases le_total g (chord (g + 1) z) with h | h
    · rw [max_eq_left h] at hx' ⊢
      rw [sq_le_iff_le_chord (by linarith), sq_le_iff_le_chord (by linarith),
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      constructor
      · rintro ⟨h1, -⟩
        nlinarith
      · intro h1
        have h2 : x ≤ g := by
          by_contra h2
          nlinarith
        exact ⟨h2, h2.trans h⟩
    · rw [max_eq_right h, show g - 1 / 2 + (2 * g - (2 * g - 1)) * (x - (g - 1 / 2)) = x by ring]
      exact ⟨fun h1 => h1.2, fun h1 => ⟨(le_abs_self x).trans ((chord_sq_le h1).trans h), h1⟩⟩

end FiniteTypeFoundations.HandlebodyModel
