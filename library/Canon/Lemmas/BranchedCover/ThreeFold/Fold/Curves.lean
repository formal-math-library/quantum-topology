/-
Families of disjoint embedded closed curves in the coordinates of a descending diagram.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.Descending
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Curves over levels

A family of closed curves of period `1` in `ℂ × ℝ` is a link when the curves are regular, simple
and disjoint.  Curves at the heights `3 k + cos (2 π t)` meet only where one of them passes twice
through the same point at opposite parameters.

## Main definitions

* `BranchedCover.IsLinkCurves`, `BranchedCover.IsLinkFamily`.
* `BranchedCover.levelCurve`: the curve with a given shadow at the level `a`.

## Main results

* `BranchedCover.IsLinkCurves.sum_elim`
* `BranchedCover.isLinkCurves_levelCurve`
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace BranchedCover

/-- Smooth regular closed curves of period `1`, simple and disjoint. -/
structure IsLinkCurves {ι : Type*} (c : ι → ℝ → ℂ × ℝ) : Prop where
  contDiff : ∀ i, ContDiff ℝ ∞ (c i)
  periodic : ∀ i, Periodic (c i) 1
  deriv_ne_zero : ∀ i t, deriv (c i) t ≠ 0
  eq_imp : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, t = s + k

/-- A smooth family of links over the unit interval. -/
def IsLinkFamily {ι : Type*} (H : ι → ℝ → ℝ → ℂ × ℝ) : Prop :=
  (∀ i, ContDiff ℝ ∞ (uncurry (H i))) ∧ ∀ u ∈ Icc (0 : ℝ) 1, IsLinkCurves fun i => H i u

/-- Two disjoint links form one link. -/
theorem IsLinkCurves.sum_elim {ι κ : Type*} {c : ι → ℝ → ℂ × ℝ} {d : κ → ℝ → ℂ × ℝ}
    (hc : IsLinkCurves c) (hd : IsLinkCurves d) (h : ∀ i j s t, c i s ≠ d j t) :
    IsLinkCurves (Sum.elim c d) where
  contDiff := by rintro (i | j) <;> [exact hc.contDiff i; exact hd.contDiff j]
  periodic := by rintro (i | j) <;> [exact hc.periodic i; exact hd.periodic j]
  deriv_ne_zero := by rintro (i | j) <;> [exact hc.deriv_ne_zero i; exact hd.deriv_ne_zero j]
  eq_imp := by
    rintro (i | i) (j | j) s t he
    · obtain ⟨rfl, hk⟩ := hc.eq_imp i j s t he; exact ⟨rfl, hk⟩
    · exact absurd he (h i j s t)
    · exact absurd he.symm (h j i t s)
    · obtain ⟨rfl, hk⟩ := hd.eq_imp i j s t he; exact ⟨rfl, hk⟩

/-- Two parameters with one cosine differ, up to sign, by a period. -/
theorem eq_add_int_or_eq_neg_add_int_of_cos_eq {s t : ℝ}
    (h : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * t)) :
    (∃ k : ℤ, t = s + k) ∨ ∃ k : ℤ, t = -s + k := by
  obtain ⟨k, h | h⟩ := Real.cos_eq_cos_iff.1 h
  · exact .inl ⟨k, mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination h)⟩
  · exact .inr ⟨k, mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination h)⟩

/-- The derivative of `a + cos (2 π t)`. -/
theorem hasDerivAt_level (a t : ℝ) :
    HasDerivAt (fun t => a + Real.cos (2 * Real.pi * t))
      (-(2 * Real.pi * Real.sin (2 * Real.pi * t))) t := by
  have h := (((hasDerivAt_id t).const_mul (2 * Real.pi)).cos).const_add a
  refine h.congr_deriv ?_
  simp only [id_eq]
  ring

/-- The sine vanishes only at the multiples of the half period. -/
theorem exists_int_of_sin_eq_zero {t : ℝ} (h : Real.sin (2 * Real.pi * t) = 0) :
    ∃ k : ℤ, 2 * t = k := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h
  exact ⟨k, mul_left_cancel₀ Real.pi_pos.ne' (by linear_combination -hk)⟩

/-- The derivative of a periodic function is periodic. -/
theorem periodic_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {T : ℝ}
    (h : Periodic f T) : Periodic (deriv f) T := fun t => by
  rw [← deriv_comp_add_const f T t]
  exact congrArg (fun g => deriv g t) (funext h)

/-- The curve with shadow `z` at the level `a`: the height is `a + cos (2 π t)`. -/
def levelCurve (a : ℝ) (z : ℝ → ℂ) (t : ℝ) : ℂ × ℝ :=
  (z t, a + Real.cos (2 * Real.pi * t))

/-- A curve at a level over a smooth shadow is smooth. -/
theorem contDiff_levelCurve (a : ℝ) {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (levelCurve a z) :=
  hz.prodMk (contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))

/-- A curve at a level over a periodic shadow is periodic. -/
theorem periodic_levelCurve (a : ℝ) {z : ℝ → ℂ} (hz : Periodic z 1) :
    Periodic (levelCurve a z) 1 := fun t => by
  simp only [levelCurve, hz t, mul_add, mul_one, Real.cos_add_two_pi]

/-- **Curves at well separated levels form a link** when none passes twice through one point at
opposite parameters and all are regular at the top and at the bottom. -/
theorem isLinkCurves_levelCurve {n : ℕ} {z : Fin n → ℝ → ℂ} (hz : ∀ k, ContDiff ℝ ∞ (z k))
    (hper : ∀ k, Periodic (z k) 1) (hne : ∀ k, ∀ t ∈ Ioo (0 : ℝ) (1 / 2), z k t ≠ z k (-t))
    (h0 : ∀ k, deriv (z k) 0 ≠ 0) (h1 : ∀ k, deriv (z k) (1 / 2) ≠ 0) :
    IsLinkCurves fun k : Fin n => levelCurve (3 * (k : ℝ)) (z k) where
  contDiff k := contDiff_levelCurve _ (hz k)
  periodic k := periodic_levelCurve _ (hper k)
  deriv_ne_zero k t h := by
    have hd : HasDerivAt (levelCurve (3 * (k : ℝ)) (z k))
        (deriv (z k) t, -(2 * Real.pi * Real.sin (2 * Real.pi * t))) t :=
      ((hz k).differentiable (by simp) t).hasDerivAt.prodMk (hasDerivAt_level _ t)
    rw [hd.deriv, Prod.ext_iff] at h
    obtain ⟨m, hm⟩ := exists_int_of_sin_eq_zero (t := t)
      ((mul_eq_zero.1 (neg_eq_zero.1 h.2)).resolve_left (by positivity))
    rcases Int.even_or_odd' m with ⟨j, rfl | rfl⟩ <;> push_cast at hm
    · refine h0 k ?_
      rw [show t = 0 + (j : ℤ) * (1 : ℝ) by linarith, (periodic_deriv (hper k)).int_mul j] at h
      exact h.1
    · refine h1 k ?_
      rw [show t = 1 / 2 + (j : ℤ) * (1 : ℝ) by linarith,
        (periodic_deriv (hper k)).int_mul j] at h
      exact h.1
  eq_imp i j s t h := by
    simp only [levelCurve, Prod.ext_iff] at h
    have hij : i = j := by
      by_contra hne'
      have hd : (1 : ℝ) ≤ |(i : ℝ) - j| := by
        have : (i : ℤ) ≠ (j : ℤ) := by exact_mod_cast Fin.val_ne_of_ne hne'
        exact_mod_cast Int.one_le_abs (sub_ne_zero.2 this)
      have h2 := h.2
      rcases le_abs.1 hd with hd | hd <;>
        linarith [Real.abs_cos_le_one (2 * Real.pi * s), Real.neg_one_le_cos (2 * Real.pi * s),
          Real.cos_le_one (2 * Real.pi * s), Real.neg_one_le_cos (2 * Real.pi * t),
          Real.cos_le_one (2 * Real.pi * t)]
    subst hij
    refine ⟨rfl, ?_⟩
    rcases eq_add_int_or_eq_neg_add_int_of_cos_eq (add_left_cancel h.2) with hk | ⟨k, rfl⟩
    · exact hk
    -- the representative of `s` in a period
    set r := Int.fract s with hr
    have hsr : s = r + (⌊s⌋ : ℤ) * (1 : ℝ) := by rw [hr, mul_one, Int.fract_add_floor]
    have hz1 : z i r = z i (-r) := by
      have a := (hper i).int_mul ⌊s⌋ r
      rw [← hsr] at a
      have b := (hper i).int_mul (-⌊s⌋ + k) (-r)
      rw [show -r + ((-⌊s⌋ + k : ℤ) : ℝ) * 1 = -s + k by push_cast; linarith] at b
      rw [← a, ← b, h.1]
    rcases eq_or_lt_of_le (Int.fract_nonneg s) with h' | h'
    · exact ⟨-2 * ⌊s⌋ + k, by push_cast; linarith [hsr, hr]⟩
    rcases lt_trichotomy r (1 / 2) with h'' | h'' | h''
    · exact absurd hz1 (hne i r ⟨h', h''⟩)
    · exact ⟨-2 * ⌊s⌋ - 1 + k, by push_cast; linarith [hsr]⟩
    · refine absurd ?_ (hne i (1 - r) ⟨by linarith [Int.fract_lt_one s], by linarith⟩)
      rw [show 1 - r = -r + 1 by ring, hper i, show -(-r + 1) = r + (-1 : ℤ) * (1 : ℝ) by
        push_cast; ring, (hper i).int_mul, hz1]

/-- A segment from a number that is not a nonnegative real to a negative real avoids zero. -/
theorem segment_ne_zero_of_real {d : ℂ} {r u : ℝ} (hd : d.im ≠ 0 ∨ d.re < 0) (hr : r < 0)
    (hu : u ∈ Icc (0 : ℝ) 1) : (1 - u) • d + u • (r : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp at hre him
  rcases him with h1 | h1
  · rw [h1] at hre
    simp at hre
    rcases hre with h2 | h2 <;> linarith
  · rcases hd with hd | hd
    · exact hd h1
    · rcases eq_or_lt_of_le hu.1 with rfl | h3
      · simp at hre; linarith
      · nlinarith [hu.2]

/-- A segment between two numbers of negative real part avoids zero. -/
theorem segment_ne_zero_of_re_neg {d d' : ℂ} {u : ℝ} (hd : d.re < 0) (hd' : d'.re < 0)
    (hu : u ∈ Icc (0 : ℝ) 1) : (1 - u) • d + u • d' ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre
  rcases eq_or_lt_of_le hu.1 with rfl | h3
  · simp at hre; linarith
  · nlinarith [hu.2]

/-- A segment between two numbers of positive real part avoids zero. -/
theorem segment_ne_zero_of_re_pos {d d' : ℂ} {u : ℝ} (hd : 0 < d.re) (hd' : 0 < d'.re)
    (hu : u ∈ Icc (0 : ℝ) 1) : (1 - u) • d + u • d' ≠ 0 := fun h =>
  segment_ne_zero_of_re_neg (d := -d) (d' := -d') (by simpa using hd) (by simpa using hd') hu
    (by rw [smul_neg, smul_neg, ← neg_add, h, neg_zero])

/-- A segment from a nonreal number to a nonzero real avoids zero. -/
theorem segment_ne_zero_of_im {d : ℂ} {r u : ℝ} (hd : d.im ≠ 0) (hr : r ≠ 0) :
    (1 - u) • d + u • (r : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp at hre him
  rcases him with h1 | h1
  · rw [h1] at hre
    simp at hre
    rcases hre with h2 | h2
    · linarith
    · exact hr h2
  · exact hd h1

end BranchedCover
