/-
The number of turns of a periodic path in the punctured plane.
-/
import Canon.Lemmas.EulerStructure.TorusWinding

/-!
# Turns of periodic paths in the punctured plane

A path `f : ℝ → ℂ` of period `1` without zeros makes `n` turns when it has a continuous
logarithm which grows by `2 π i n` over a period.

## Main results

* `SmoothEulerStructure.HasTurns.unique`: the number of turns is unique.
* `SmoothEulerStructure.exists_hasTurns`: a continuous path of period one without zeros has one.
* `SmoothEulerStructure.hasTurns_exp_mul_sub_one`: a circle makes one turn or none about the
  point `1`, according to its radius.
* `SmoothEulerStructure.eq_of_hasTurns_lines`: for a function on the plane of period `i` without
  zeros the number of turns along a vertical line is the same for all lines.
-/

open Complex Set

noncomputable section

namespace SmoothEulerStructure

/-- The path `f` makes `n` turns about the origin in a period: it has a continuous logarithm
which grows by `2 π i n` when the parameter grows by `1`. -/
def HasTurns (f : ℝ → ℂ) (n : ℤ) : Prop :=
  ∃ ℓ : ℝ → ℂ, Continuous ℓ ∧ (∀ t, exp (ℓ t) = f t) ∧
    ∀ t, ℓ (t + 1) = ℓ t + n * (2 * Real.pi * I)

/-- Two continuous logarithms of the same function on a preconnected space which agree at one
point are equal. -/
theorem eq_of_exp_eq {W : Type*} [TopologicalSpace W] [PreconnectedSpace W] {ℓ ℓ' : W → ℂ}
    (hℓ : Continuous ℓ) (hℓ' : Continuous ℓ') (h : ∀ x, exp (ℓ x) = exp (ℓ' x)) (x₀ : W)
    (h₀ : ℓ x₀ = ℓ' x₀) : ℓ = ℓ' :=
  Complex.isCoveringMap_exp.eq_of_comp_eq hℓ hℓ' (funext fun x => Subtype.ext (h x)) x₀ h₀

namespace HasTurns

variable {f g : ℝ → ℂ} {m n : ℤ}

/-- A path which makes turns has no zeros. -/
theorem ne_zero (h : HasTurns f n) (t : ℝ) : f t ≠ 0 := by
  obtain ⟨ℓ, -, hℓ, -⟩ := h
  rw [← hℓ]
  exact exp_ne_zero _

/-- The number of turns of a path is unique. -/
theorem unique (h : HasTurns f m) (h' : HasTurns f n) : m = n := by
  obtain ⟨ℓ, hℓc, hℓ, hℓp⟩ := h
  obtain ⟨ℓ', hℓc', hℓ', hℓp'⟩ := h'
  have e : ℓ = fun t => ℓ' t + (ℓ 0 - ℓ' 0) := by
    refine eq_of_exp_eq hℓc (hℓc'.add continuous_const) (fun t => ?_) 0 (by ring)
    rw [exp_add, exp_sub, hℓ, hℓ', hℓ, hℓ']
    have h0 : f 0 ≠ 0 := by
      rw [← hℓ]
      exact exp_ne_zero _
    rw [div_self h0, mul_one]
  have h1 := hℓp 0
  rw [e] at h1
  simp only [hℓp'] at h1
  have h2 : ((m : ℂ) - n) * (2 * Real.pi * I) = 0 := by linear_combination -h1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact_mod_cast sub_eq_zero.1 h3
  · exact absurd h3 (by simp [Real.pi_ne_zero, I_ne_zero])

/-- The turns of a product are the sum of the turns. -/
theorem mul (hf : HasTurns f m) (hg : HasTurns g n) : HasTurns (fun t => f t * g t) (m + n) := by
  obtain ⟨ℓ, hℓc, hℓ, hℓp⟩ := hf
  obtain ⟨ℓ', hℓc', hℓ', hℓp'⟩ := hg
  refine ⟨fun t => ℓ t + ℓ' t, hℓc.add hℓc', fun t => by rw [exp_add, hℓ, hℓ'], fun t => ?_⟩
  simp only [hℓp, hℓp']
  push_cast
  ring

/-- The inverse path makes the opposite number of turns. -/
theorem inv (hf : HasTurns f n) : HasTurns (fun t => (f t)⁻¹) (-n) := by
  obtain ⟨ℓ, hℓc, hℓ, hℓp⟩ := hf
  refine ⟨fun t => -ℓ t, hℓc.neg, fun t => by rw [exp_neg, hℓ], fun t => ?_⟩
  simp only [hℓp]
  push_cast
  ring

/-- Powers multiply the number of turns. -/
theorem zpow (hf : HasTurns f n) (k : ℤ) : HasTurns (fun t => f t ^ k) (k * n) := by
  obtain ⟨ℓ, hℓc, hℓ, hℓp⟩ := hf
  refine ⟨fun t => k * ℓ t, continuous_const.mul hℓc, fun t => by rw [exp_int_mul, hℓ],
    fun t => ?_⟩
  simp only [hℓp]
  push_cast
  ring

/-- Equal paths make the same turns. -/
theorem congr (hf : HasTurns f n) (h : ∀ t, f t = g t) : HasTurns g n := by
  obtain ⟨ℓ, hℓc, hℓ, hℓp⟩ := hf
  exact ⟨ℓ, hℓc, fun t => (hℓ t).trans (h t), hℓp⟩

/-- A constant path makes no turn. -/
theorem const {c : ℂ} (hc : c ≠ 0) : HasTurns (fun _ => c) 0 :=
  ⟨fun _ => log c, continuous_const, fun _ => exp_log hc, fun _ => by simp⟩

/-- A periodic path in the plane slit along the negative half of the real axis makes no turn. -/
theorem of_slitPlane (hf : Continuous f) (hs : ∀ t, f t ∈ slitPlane)
    (hp : ∀ t, f (t + 1) = f t) : HasTurns f 0 :=
  ⟨fun t => log (f t), hf.clog hs, fun t => exp_log (slitPlane_ne_zero (hs t)),
    fun t => by simp [hp t]⟩

/-- The turns of a finite product are the sum of the turns. -/
theorem prod {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℂ} {N : ι → ℤ}
    (h : ∀ i ∈ s, HasTurns (F i) (N i)) :
    HasTurns (fun t => ∏ i ∈ s, F i t) (∑ i ∈ s, N i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using HasTurns.const (one_ne_zero (α := ℂ))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine ((h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).congr fun t => ?_
    rw [Finset.prod_insert ha]

end HasTurns

/-- A continuous path of period one without zeros has a number of turns. -/
theorem exists_hasTurns {f : ℝ → ℂ} (hf : Continuous f) (h0 : ∀ t, f t ≠ 0)
    (hp : ∀ t, f (t + 1) = f t) : ∃ n, HasTurns f n := by
  obtain ⟨L, hL⟩ := exists_continuous_log (W := ℝ)
    ⟨fun t => ⟨f t, h0 t⟩, hf.subtype_mk _⟩
  have hL' : ∀ t, exp (L t) = f t := hL
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (show exp (L 1 - L 0) = 1 by
    rw [exp_sub, hL', hL']
    have := hp 0
    rw [zero_add] at this
    rw [this, div_self (h0 0)])
  refine ⟨n, L, L.continuous, hL', fun t => ?_⟩
  refine congrFun (eq_of_exp_eq (ℓ := fun t => L (t + 1))
    (ℓ' := fun t => L t + n * (2 * Real.pi * I)) (L.continuous.comp (continuous_add_const 1))
    (L.continuous.add continuous_const) (fun s => ?_) 0 ?_) t
  · rw [exp_add, hL', hL', hp, exp_int_mul_two_pi_mul_I, mul_one]
  · rw [zero_add, ← hn]
    ring

/-- The path `t ↦ exp (2 π (s + i t)) - 1` makes one turn about the origin when `s` is positive
and none when `s` is negative. -/
theorem hasTurns_exp_mul_sub_one {s : ℝ} (hs : s ≠ 0) :
    HasTurns (fun t : ℝ => exp (2 * Real.pi * (s + t * I)) - 1) (if 0 < s then 1 else 0) := by
  have hper : ∀ t : ℝ, exp (2 * Real.pi * (s + (t + 1 : ℝ) * I)) =
      exp (2 * Real.pi * (s + t * I)) := by
    intro t
    rw [show 2 * (Real.pi : ℂ) * (s + (t + 1 : ℝ) * I) =
      2 * Real.pi * (s + t * I) + 2 * Real.pi * I by push_cast; ring, exp_add, exp_two_pi_mul_I,
      mul_one]
  have hnorm : ∀ t : ℝ, ‖exp (2 * Real.pi * (s + t * I))‖ = Real.exp (2 * Real.pi * s) := by
    intro t
    rw [norm_exp]
    simp
  have hc : Continuous fun t : ℝ => exp (2 * Real.pi * (s + t * I)) := by fun_prop
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · rw [if_neg (not_lt.2 hlt.le)]
    have h1 : HasTurns (fun t : ℝ => 1 - exp (2 * Real.pi * (s + t * I))) 0 := by
      refine HasTurns.of_slitPlane (continuous_const.sub hc) (fun t => Or.inl ?_)
        fun t => by rw [hper]
      have h2 := (re_le_norm _).trans_eq (hnorm t)
      have h3 : Real.exp (2 * Real.pi * s) < 1 :=
        Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
      simp only [sub_re, one_re]
      linarith
    have := h1.mul (HasTurns.const (c := -1) (by norm_num))
    rw [add_zero] at this
    exact this.congr fun t => by ring
  · rw [if_pos hgt]
    have h1 : HasTurns (fun t : ℝ => exp (2 * Real.pi * (s + t * I))) 1 :=
      ⟨fun t => 2 * Real.pi * (s + t * I), by fun_prop, fun t => rfl,
        fun t => by push_cast; ring⟩
    have h2 : HasTurns (fun t : ℝ => 1 - (exp (2 * Real.pi * (s + t * I)))⁻¹) 0 := by
      refine HasTurns.of_slitPlane
        (continuous_const.sub (hc.inv₀ fun t => exp_ne_zero _)) (fun t => Or.inl ?_)
        fun t => by rw [hper]
      have h3 : ((exp (2 * Real.pi * (s + t * I)))⁻¹).re ≤ (Real.exp (2 * Real.pi * s))⁻¹ := by
        refine (re_le_norm _).trans_eq ?_
        rw [norm_inv, hnorm]
      have h4 : (Real.exp (2 * Real.pi * s))⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.2 (by positivity))
      simp only [sub_re, one_re]
      linarith
    have h3 := h1.mul h2
    rw [add_zero] at h3
    exact h3.congr fun t => by
      rw [mul_sub, mul_one, mul_inv_cancel₀ (exp_ne_zero _)]

/-- For a continuous function on the plane of period `i` without zeros, the number of turns along
a vertical line is the same for all lines. -/
theorem eq_of_hasTurns_lines {H : ℂ → ℂ} (hH : Continuous H) (h0 : ∀ z, H z ≠ 0)
    (hp : ∀ z, H (z + I) = H z) {a b : ℝ} {m n : ℤ}
    (hm : HasTurns (fun t : ℝ => H (a + t * I)) m) (hn : HasTurns (fun t : ℝ => H (b + t * I)) n) :
    m = n := by
  obtain ⟨L, hL⟩ := exists_continuous_log (W := ℂ) ⟨fun z => ⟨H z, h0 z⟩, hH.subtype_mk _⟩
  have hL' : ∀ z, exp (L z) = H z := hL
  obtain ⟨k, hk⟩ := exp_eq_one_iff.1 (show exp (L (0 + I) - L 0) = 1 by
    rw [exp_sub, hL', hL', hp, div_self (h0 0)])
  have key : (fun z => L (z + I)) = fun z => L z + k * (2 * Real.pi * I) := by
    refine eq_of_exp_eq (L.continuous.comp (continuous_add_const I))
      (L.continuous.add continuous_const) (fun z => ?_) 0 ?_
    · rw [exp_add, hL', hL', hp, exp_int_mul_two_pi_mul_I, mul_one]
    · rw [← hk]
      ring
  have hline : ∀ c : ℝ, HasTurns (fun t : ℝ => H (c + t * I)) k := by
    intro c
    refine ⟨fun t => L (c + t * I), L.continuous.comp (by fun_prop), fun t => hL' _, fun t => ?_⟩
    have h1 := congrFun key ((c : ℂ) + t * I)
    show L ((c : ℂ) + (t + 1 : ℝ) * I) = _
    rw [show (c : ℂ) + (t + 1 : ℝ) * I = (c + t * I) + I by push_cast; ring]
    exact h1
  exact (hm.unique (hline a)).trans (hn.unique (hline b)).symm

end SmoothEulerStructure
