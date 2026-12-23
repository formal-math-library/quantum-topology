/-
The framing of a torus knot by its neighbourhood in the torus.
-/
import Canon.Knot.TorusFraming
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# The neighbourhood of a torus knot in the torus

A thin ribbon in the torus, along a torus knot, frames the knot: the parallel runs along the border
of the ribbon.  Here the ribbon is given by a map of the annulus.  It is as wide as possible, so
that its two boundary curves meet; the torus cut open along the parallel is this annulus, and the
torus knot is its core.

## Main results

* `Checks.TorusRibbon.exists_annulus_of_isTorusParallelPair`: the two curves of
  `Knot.IsTorusParallelPair` are the core and the boundary of an annulus in the torus, embedded up
  to its boundary.
-/

open scoped Manifold
open Real Set

noncomputable section

namespace Checks.TorusRibbon

/-- The torus of revolution about the vertical axis with core radius `2` and tube radius `1`. -/
def torus : Set (EuclideanSpace ℝ (Fin 3)) := {x | (√(x 0 ^ 2 + x 1 ^ 2) - 2) ^ 2 + x 2 ^ 2 = 1}

/-- The point with the angle `θ` around the axis and the tube angle `φ`. -/
def point (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(2 + sin φ) * cos θ, (2 + sin φ) * sin θ, cos φ]

/-- The distance of a point from the axis. -/
theorem sqrt_point (θ φ : ℝ) : √(point θ φ 0 ^ 2 + point θ φ 1 ^ 2) = 2 + sin φ := by
  have h : point θ φ 0 ^ 2 + point θ φ 1 ^ 2 = (2 + sin φ) ^ 2 := by
    simp only [point, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (2 + sin φ) ^ 2 * sin_sq_add_cos_sq θ
  rw [h, sqrt_sq (by linarith [neg_one_le_sin φ])]

/-- The points with given angles lie on the torus. -/
theorem point_mem (θ φ : ℝ) : point θ φ ∈ torus := by
  show (√(point θ φ 0 ^ 2 + point θ φ 1 ^ 2) - 2) ^ 2 + point θ φ 2 ^ 2 = 1
  rw [sqrt_point]
  show (2 + sin φ - 2) ^ 2 + cos φ ^ 2 = 1
  linear_combination sin_sq_add_cos_sq φ

/-- Two numbers whose squares add up to one are cosine and sine of an angle. -/
theorem exists_angle {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : ∃ θ, cos θ = a ∧ sin θ = b := by
  have hz : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, h, sqrt_one]
  refine ⟨Complex.arg ⟨a, b⟩, ?_, ?_⟩
  · simpa [hz] using Complex.norm_mul_cos_arg ⟨a, b⟩
  · simpa [hz] using Complex.norm_mul_sin_arg ⟨a, b⟩

/-- Every point of the torus has two angles. -/
theorem exists_point {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ torus) : ∃ θ φ, x = point θ φ := by
  set r := √(x 0 ^ 2 + x 1 ^ 2) with hr
  have hx' : x 2 ^ 2 + (r - 2) ^ 2 = 1 := by
    have : (r - 2) ^ 2 + x 2 ^ 2 = 1 := hx
    linarith
  obtain ⟨φ, hφ, hφ'⟩ := exists_angle hx'
  have hr0 : 0 < r := by linarith [neg_one_le_sin φ]
  have hr2 : x 0 ^ 2 + x 1 ^ 2 = r ^ 2 := (sq_sqrt (by positivity)).symm
  obtain ⟨θ, hθ, hθ'⟩ := exists_angle (a := x 0 / r) (b := x 1 / r) (by
    rw [div_pow, div_pow, ← add_div, hr2, div_self (by positivity)])
  refine ⟨θ, φ, ?_⟩
  ext i
  fin_cases i
  · show x 0 = (2 + sin φ) * cos θ
    rw [hφ', hθ]
    field_simp
    ring
  · show x 1 = (2 + sin φ) * sin θ
    rw [hφ', hθ']
    field_simp
    ring
  · exact hφ.symm

/-- The angles are determined up to full turns. -/
theorem point_eq_point {θ θ' φ φ' : ℝ} (h : point θ φ = point θ' φ') :
    (∃ a : ℤ, θ - θ' = 2 * π * a) ∧ ∃ b : ℤ, φ - φ' = 2 * π * b := by
  have hs : 2 + sin φ = 2 + sin φ' := by rw [← sqrt_point θ φ, h, sqrt_point]
  have h0 : (2 + sin φ) * cos θ = (2 + sin φ') * cos θ' := congrArg (fun x => x 0) h
  have h1 : (2 + sin φ) * sin θ = (2 + sin φ') * sin θ' := congrArg (fun x => x 1) h
  have h2 : cos φ = cos φ' := congrArg (fun x => x 2) h
  have hpos : 2 + sin φ' ≠ 0 := by linarith [neg_one_le_sin φ']
  rw [hs] at h0 h1
  exact ⟨Angle.angle_eq_iff_two_pi_dvd_sub.mp
      (Angle.cos_sin_inj (mul_left_cancel₀ hpos h0) (mul_left_cancel₀ hpos h1)),
    Angle.angle_eq_iff_two_pi_dvd_sub.mp (Angle.cos_sin_inj h2 (by linarith))⟩

/-- Full turns do not change the point. -/
theorem point_add (θ φ : ℝ) (a b : ℤ) : point (θ + a * (2 * π)) (φ + b * (2 * π)) = point θ φ := by
  rw [point, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi,
    cos_add_int_mul_two_pi, point]

/-- The curve of type `(m, n)` on the torus, pushed along the torus by the part `s` of half a
step. -/
def ribbon (m : ℕ) (n : ℤ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  point (m * p.1) (n * p.1 + p.2 * π / m)

/-- The annulus, closed on one side, covers every point of the torus once. -/
theorem bijOn_ribbon {m : ℕ} {n : ℤ} (hm : 0 < m) (hmn : Int.gcd m n = 1) :
    BijOn (ribbon m n) (Ico 0 (2 * π) ×ˢ Ioc (-1) 1) torus := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  refine ⟨fun _ _ => point_mem _ _, ?_, fun x hx => ?_⟩
  · rintro ⟨t, s⟩ ⟨ht, hs⟩ ⟨t', s'⟩ ⟨ht', hs'⟩ h
    obtain ⟨⟨a, ha⟩, b, hb⟩ := point_eq_point h
    have hs2 : s - s' = 2 * ((b * m - n * a : ℤ) : ℝ) := by
      have h1 : m * (n * t + s * π / m - (n * t' + s' * π / m)) =
          n * (m * t - m * t') + (s - s') * π := by
        field_simp
        ring
      simp only at ha hb
      rw [hb, ha] at h1
      refine mul_right_cancel₀ pi_ne_zero ?_
      push_cast
      linarith
    have h0 : b * m - n * a = 0 := by
      have h1 : ((b * m - n * a : ℤ) : ℝ) < 1 := by linarith [hs.2, hs'.1]
      have h2 : (-1 : ℝ) < ((b * m - n * a : ℤ) : ℝ) := by linarith [hs.1, hs'.2]
      have h1' : b * m - n * a < 1 := by exact_mod_cast h1
      have h2' : -1 < b * m - n * a := by exact_mod_cast h2
      omega
    obtain ⟨c, rfl⟩ : (m : ℤ) ∣ a :=
      (Int.isCoprime_iff_gcd_eq_one.mpr hmn).dvd_of_dvd_mul_left ⟨b, by linarith⟩
    have hc : t - t' = 2 * π * c := by
      refine mul_left_cancel₀ hm' ?_
      simp only at ha
      push_cast at ha
      linarith
    have hc0 : c = 0 := by
      have h1 : (c : ℝ) < 1 := by
        by_contra hge
        nlinarith [pi_pos, ht.2, ht'.1]
      have h2 : (-1 : ℝ) < c := by
        by_contra hge
        nlinarith [pi_pos, ht.1, ht'.2]
      have h1' : c < 1 := by exact_mod_cast h1
      have h2' : -1 < c := by exact_mod_cast h2
      omega
    rw [h0] at hs2
    rw [hc0] at hc
    exact Prod.ext (by simpa [sub_eq_zero] using hc) (by simpa [sub_eq_zero] using hs2)
  · obtain ⟨θ, φ, rfl⟩ := exists_point hx
    obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hmn
    set w : ℝ := (m * φ - n * θ) / π with hw
    set l : ℤ := ⌈(w - 1) / 2⌉ with hl
    set j : ℤ := toIcoDiv two_pi_pos 0 ((θ + 2 * π * (v * l)) / m) with hj
    have hl1 : (w - 1) / 2 ≤ l := Int.le_ceil _
    have hl2 : (l : ℝ) < (w - 1) / 2 + 1 := Int.ceil_lt_add_one _
    refine ⟨(toIcoMod two_pi_pos 0 ((θ + 2 * π * (v * l)) / m), w - 2 * l),
      ⟨by simpa using toIcoMod_mem_Ico two_pi_pos 0 _, by constructor <;> linarith⟩, ?_⟩
    rw [ribbon, ← point_add θ φ (v * l - j * m) (-(l * u) - j * n)]
    have ht : toIcoMod two_pi_pos 0 ((θ + 2 * π * (v * l)) / m) =
        (θ + 2 * π * (v * l)) / m - j * (2 * π) := by
      rw [toIcoMod, zsmul_eq_mul]
    have huv' : (u : ℝ) * m + v * n = 1 := by exact_mod_cast huv
    congr 1
    · rw [ht]
      push_cast
      field_simp
      ring
    · have hw' : w * π = m * φ - n * θ := div_mul_cancel₀ _ pi_ne_zero
      have hmul : (m : ℝ) * (n * ((θ + 2 * π * (v * l)) / m - j * (2 * π)) + (w - 2 * l) * π / m) =
          n * (θ + 2 * π * (v * l)) - m * n * j * (2 * π) + (w - 2 * l) * π := by
        field_simp
      rw [ht]
      push_cast
      refine mul_left_cancel₀ hm' ?_
      rw [hmul]
      linear_combination hw' + 2 * π * l * huv'

/-- A torus knot is framed by its neighbourhood in the torus: there is an annulus `F` in the torus,
with the coordinate `t` around it and `s` across it from `-1` to `1`, whose core `s = 0` is the
knot and whose boundary is the parallel.  Its two sides `s = 1` and `s = -1` are the same curve, and
apart from this every point of the torus is met once. -/
theorem exists_annulus_of_isTorusParallelPair {m : ℕ} {n : ℤ}
    {P : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2} (hP : Knot.IsTorusParallelPair m n P) :
    ∃ F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), Continuous F ∧
      (∀ t s, F (t + 2 * π, s) = F (t, s)) ∧ BijOn F (Ico 0 (2 * π) ×ˢ Ioc (-1) 1) torus ∧
      (∀ t, F (t, 0) = P 0 t) ∧ (∀ t, F (t, 1) = P 1 t) ∧ ∀ t, F (t, -1) ∈ range (P 1) := by
  have hP' (i : Fin 2) (t : ℝ) : P i t = point (m * t) (n * t + (i : ℕ) * π / m) := hP i t
  have hm : 0 < m := by
    by_contra hm
    obtain rfl : m = 0 := by omega
    have h : P 0 0 = P 1 0 := by simp [hP']
    exact absurd (P.injective' 0 1 0 0 h).1 (by decide)
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hmn : Int.gcd m n = 1 := by
    obtain ⟨a, ha⟩ := Int.gcd_dvd_left (m : ℤ) n
    obtain ⟨b, hb⟩ := Int.gcd_dvd_right (m : ℤ) n
    set d := Int.gcd m n
    have hd : (d : ℝ) ≠ 0 := by
      have : d ≠ 0 := Nat.pos_iff_ne_zero.mp (Int.gcd_pos_of_ne_zero_left n (by omega))
      exact_mod_cast this
    have ha' : (m : ℝ) = d * a := by exact_mod_cast ha
    have hb' : (n : ℝ) = d * b := by exact_mod_cast hb
    have h : P 0 (2 * π / d) = P 0 0 := by
      rw [hP', hP']
      refine Eq.trans ?_ (point_add _ _ a b)
      congr 1
      · rw [ha']
        field_simp
        ring
      · rw [hb']
        field_simp
        ring
    obtain ⟨-, k, hk⟩ := P.injective' 0 0 _ _ h
    have hk' : (1 : ℝ) = k * d := by
      rw [sub_zero, div_eq_iff hd] at hk
      exact mul_left_cancel₀ two_pi_pos.ne' (by linarith)
    have hk'' : (1 : ℤ) = k * d := by exact_mod_cast hk'
    exact Nat.dvd_one.mp (by exact_mod_cast Dvd.intro_left k hk''.symm)
  refine ⟨ribbon m n, ?_, fun t s => ?_, bijOn_ribbon hm hmn, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · unfold ribbon point
    fun_prop
  · rw [ribbon, ribbon, ← point_add (m * t) _ m n]
    congr 1
    · push_cast
      ring
    · push_cast
      ring
  · simp [hP', ribbon]
  · simp [hP', ribbon]
  · obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hmn
    have huv' : (u : ℝ) * m + v * n = 1 := by exact_mod_cast huv
    refine ⟨t - 2 * π * v / m, ?_⟩
    rw [hP', ribbon, ← point_add (m * t) _ (-v) u]
    congr 1
    · push_cast
      field_simp
      ring
    · push_cast
      rw [Fin.val_one, Nat.cast_one]
      field_simp
      linear_combination (-2 * π) * huv'

end Checks.TorusRibbon
