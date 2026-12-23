/-
Sections of the diagonal circle action on ℂ × ℂ.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Sections of the diagonal circle action

A circle orbit in `ℂ × ℂ` is determined by `|a|² - |b|²` and `a * conj b`.  For real `μ` and `ν`
the point of an orbit at which `μ a + ν b` is a positive real has a closed formula, continuous
where this combination does not vanish.  The box at a self-plumbing of a disc is mapped orbit by
orbit, with these points as origins.

## Main definitions

* `DiscEmbedding.StageHandle.orbit`: the two invariants.
* `DiscEmbedding.StageHandle.orbitLift`: the sections.

## Main results

* `DiscEmbedding.StageHandle.orbitLift_orbit`: the section at the orbit of a point.
* `DiscEmbedding.StageHandle.orbit_orbitLift`: it is a section.
-/

open Set ComplexConjugate

namespace DiscEmbedding

namespace StageHandle

noncomputable section

/-- The invariants of a point under the diagonal circle action. -/
def orbit (p : ℂ × ℂ) : ℝ × ℂ := (‖p.1‖ ^ 2 - ‖p.2‖ ^ 2, p.1 * conj p.2)

/-- The square of the first radius on an orbit. -/
def orbitSq (q : ℝ × ℂ) : ℝ := (q.1 + Real.sqrt (q.1 ^ 2 + 4 * ‖q.2‖ ^ 2)) / 2

/-- The square of the norm of `μ a + ν b` on an orbit. -/
def orbitNorm (μ ν : ℝ) (q : ℝ × ℂ) : ℝ :=
  μ ^ 2 * orbitSq q + ν ^ 2 * (orbitSq q - q.1) + 2 * μ * ν * q.2.re

/-- The point of an orbit at which `μ a + ν b` is a positive real. -/
def orbitLift (μ ν : ℝ) (q : ℝ × ℂ) : ℂ × ℂ :=
  ((Real.sqrt (orbitNorm μ ν q))⁻¹ • (((μ * orbitSq q : ℝ) : ℂ) + ν * q.2),
    (Real.sqrt (orbitNorm μ ν q))⁻¹ • (μ * conj q.2 + ((ν * (orbitSq q - q.1) : ℝ) : ℂ)))

/-- The invariants scale by the square of the norm of a common factor. -/
theorem orbit_mul (c : ℂ) (p : ℂ × ℂ) : orbit (c * p.1, c * p.2) = (‖c‖ ^ 2) • orbit p := by
  refine Prod.ext ?_ ?_
  · simp only [orbit, norm_mul, Prod.smul_fst, smul_eq_mul]
    ring
  · simp only [orbit, map_mul, Prod.smul_snd, Complex.real_smul, Complex.ofReal_pow]
    rw [← Complex.mul_conj']
    ring

theorem orbitSq_orbit (p : ℂ × ℂ) : orbitSq (orbit p) = ‖p.1‖ ^ 2 := by
  have h : (‖p.1‖ ^ 2 - ‖p.2‖ ^ 2) ^ 2 + 4 * ‖p.1 * conj p.2‖ ^ 2 =
      (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ^ 2 := by
    rw [norm_mul, Complex.norm_conj]
    ring
  simp only [orbitSq, orbit, h, Real.sqrt_sq (add_nonneg (sq_nonneg ‖p.1‖) (sq_nonneg ‖p.2‖))]
  ring

/-- Every pair of invariants is an orbit. -/
theorem exists_orbit_eq (q : ℝ × ℂ) : ∃ p, orbit p = q := by
  set s := Real.sqrt (q.1 ^ 2 + 4 * ‖q.2‖ ^ 2)
  have hs : |q.1| ≤ s := Real.abs_le_sqrt (by nlinarith [norm_nonneg q.2])
  have hs2 : s ^ 2 = q.1 ^ 2 + 4 * ‖q.2‖ ^ 2 := Real.sq_sqrt (by positivity)
  rcases (show 0 ≤ q.1 + s by linarith [neg_abs_le q.1]).eq_or_lt with h | h
  · refine ⟨(0, (Real.sqrt (-q.1) : ℝ)), ?_⟩
    have hw : q.2 = 0 := norm_eq_zero.1 (by
      have : s = -q.1 := by linarith
      rw [this, neg_sq] at hs2
      nlinarith [norm_nonneg q.2])
    refine Prod.ext ?_ (by simp [orbit, hw])
    simp only [orbit, norm_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (by linarith [abs_le.1 hs])]
    ring
  · set A := Real.sqrt ((q.1 + s) / 2) with hA
    have hA0 : 0 < A := Real.sqrt_pos.2 (by linarith)
    have hA2 : A ^ 2 = (q.1 + s) / 2 := Real.sq_sqrt (by linarith)
    refine ⟨((A : ℂ), conj q.2 / (A : ℂ)), Prod.ext ?_ ?_⟩
    · simp only [orbit, Complex.norm_real, Real.norm_of_nonneg hA0.le, norm_div, Complex.norm_conj,
        div_pow]
      rw [sub_eq_iff_eq_add, eq_comm, ← eq_sub_iff_add_eq', div_eq_iff (pow_ne_zero 2 hA0.ne'),
        hA2]
      linear_combination (-1 / 4 : ℝ) * hs2
    · simp only [orbit, map_div₀, Complex.conj_conj, Complex.conj_ofReal]
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hA0.ne')]

theorem orbitNorm_orbit (μ ν : ℝ) (p : ℂ × ℂ) :
    orbitNorm μ ν (orbit p) = ‖(μ : ℂ) * p.1 + ν * p.2‖ ^ 2 := by
  rw [orbitNorm, orbitSq_orbit]
  simp only [orbit, sub_sub_cancel, Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The section at the orbit of a point. -/
theorem orbitLift_orbit (μ ν : ℝ) (p : ℂ × ℂ) :
    orbitLift μ ν (orbit p) = (‖(μ : ℂ) * p.1 + ν * p.2‖⁻¹ • conj ((μ : ℂ) * p.1 + ν * p.2) * p.1,
      ‖(μ : ℂ) * p.1 + ν * p.2‖⁻¹ • conj ((μ : ℂ) * p.1 + ν * p.2) * p.2) := by
  rw [orbitLift, orbitNorm_orbit, Real.sqrt_sq (norm_nonneg _), orbitSq_orbit]
  simp only [orbit, sub_sub_cancel, map_mul, map_add, Complex.conj_ofReal, Complex.conj_conj,
    smul_mul_assoc]
  refine Prod.ext (congrArg _ ?_) (congrArg _ ?_) <;> push_cast <;>
    simp only [← Complex.mul_conj'] <;> ring_nf

/-- The section is a section. -/
theorem orbit_orbitLift {μ ν : ℝ} {q : ℝ × ℂ} (h : 0 < orbitNorm μ ν q) :
    orbit (orbitLift μ ν q) = q := by
  obtain ⟨p, rfl⟩ := exists_orbit_eq q
  rw [orbitNorm_orbit] at h
  have hL : ‖(μ : ℂ) * p.1 + ν * p.2‖ ≠ 0 := fun e => by rw [e] at h; simp at h
  rw [orbitLift_orbit, orbit_mul, norm_smul, norm_inv, norm_norm, Complex.norm_conj,
    inv_mul_cancel₀ hL, one_pow, one_smul]

/-- The combination is a positive real on the section. -/
theorem combination_orbitLift (μ ν : ℝ) (q : ℝ × ℂ) :
    (μ : ℂ) * (orbitLift μ ν q).1 + ν * (orbitLift μ ν q).2 =
      (Real.sqrt (orbitNorm μ ν q) : ℝ) := by
  obtain ⟨p, rfl⟩ := exists_orbit_eq q
  rw [orbitLift_orbit, orbitNorm_orbit, Real.sqrt_sq (norm_nonneg _)]
  set L := (μ : ℂ) * p.1 + ν * p.2 with hL
  rcases eq_or_ne L 0 with e | e
  · simp [e]
  · simp only [Complex.real_smul, Complex.ofReal_inv]
    have : (‖L‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 e)
    field_simp
    rw [pow_two, ← pow_two, ← Complex.mul_conj']
    rw [hL]
    ring

/-- Two turned points of a section agree only with equal invariants and turns. -/
theorem eq_of_mul_orbitLift_eq {μ ν : ℝ} {q q' : ℝ × ℂ} (hq : 0 < orbitNorm μ ν q)
    (hq' : 0 < orbitNorm μ ν q') {c c' : ℂ} (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1)
    (h : (c * (orbitLift μ ν q).1, c * (orbitLift μ ν q).2) =
      (c' * (orbitLift μ ν q').1, c' * (orbitLift μ ν q').2)) : q = q' ∧ c = c' := by
  have e : q = q' := by
    have := congrArg orbit h
    rwa [orbit_mul, orbit_mul, orbit_orbitLift hq, orbit_orbitLift hq', hc, hc', one_pow,
      one_smul, one_smul] at this
  subst e
  refine ⟨rfl, ?_⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have h3 : c * ((μ : ℂ) * (orbitLift μ ν q).1 + ν * (orbitLift μ ν q).2) =
      c' * ((μ : ℂ) * (orbitLift μ ν q).1 + ν * (orbitLift μ ν q).2) := by
    linear_combination (μ : ℂ) * h1 + (ν : ℂ) * h2
  rw [combination_orbitLift] at h3
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hq).ne') h3

/-- The combination is nonzero unless both radii balance and the phases are opposed. -/
theorem orbitNorm_pos {μ ν : ℝ} {q : ℝ × ℂ}
    (h : μ ^ 2 * orbitSq q ≠ ν ^ 2 * (orbitSq q - q.1) ∨ -|μ * ν| * ‖q.2‖ < μ * ν * q.2.re) :
    0 < orbitNorm μ ν q := by
  obtain ⟨p, rfl⟩ := exists_orbit_eq q
  rw [orbitNorm_orbit, orbitSq_orbit] at *
  refine pow_pos (norm_pos_iff.2 fun e => ?_) 2
  have e' : (μ : ℂ) * p.1 = -((ν : ℂ) * p.2) := eq_neg_of_add_eq_zero_left e
  simp only [orbit, sub_sub_cancel] at h
  have hn : |μ| * ‖p.1‖ = |ν| * ‖p.2‖ := by
    have := congrArg norm e'
    rwa [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real] at this
  rcases h with h | h
  · apply h
    rw [← sq_abs μ, ← sq_abs ν, ← mul_pow, ← mul_pow, hn]
  · have hre : μ * ν * (p.1 * conj p.2).re = -(ν ^ 2 * ‖p.2‖ ^ 2) := by
      have h' := congrArg Complex.re (congrArg (fun z => z * ((ν : ℂ) * conj p.2)) e')
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im] at h' ⊢
      rw [Complex.sq_norm, Complex.normSq_apply]
      linear_combination h'
    rw [hre, norm_mul, Complex.norm_conj, abs_mul,
      show -(|μ| * |ν|) * (‖p.1‖ * ‖p.2‖) = -((|μ| * ‖p.1‖) * (|ν| * ‖p.2‖)) by ring, hn,
      show |ν| * ‖p.2‖ * (|ν| * ‖p.2‖) = ν ^ 2 * ‖p.2‖ ^ 2 by rw [← sq_abs ν]; ring] at h
    exact lt_irrefl _ h

theorem continuous_orbitSq : Continuous orbitSq := by
  unfold orbitSq
  fun_prop

theorem continuous_orbitNorm :
    Continuous fun x : (ℝ × ℝ) × ℝ × ℂ => orbitNorm x.1.1 x.1.2 x.2 := by
  unfold orbitNorm
  have := continuous_orbitSq
  fun_prop

/-- The sections are continuous where the combination does not vanish. -/
theorem continuousOn_orbitLift :
    ContinuousOn (fun x : (ℝ × ℝ) × ℝ × ℂ => orbitLift x.1.1 x.1.2 x.2)
      {x | 0 < orbitNorm x.1.1 x.1.2 x.2} := by
  have hs : Continuous fun x : (ℝ × ℝ) × ℝ × ℂ => orbitSq x.2 :=
    continuous_orbitSq.comp continuous_snd
  have hi : ContinuousOn (fun x : (ℝ × ℝ) × ℝ × ℂ => (Real.sqrt (orbitNorm x.1.1 x.1.2 x.2))⁻¹)
      {x | 0 < orbitNorm x.1.1 x.1.2 x.2} :=
    continuous_orbitNorm.sqrt.continuousOn.inv₀ fun x hx => (Real.sqrt_pos.2 hx).ne'
  exact (hi.smul (Continuous.continuousOn (by fun_prop))).prodMk
    (hi.smul (Continuous.continuousOn (by fun_prop)))

end

end StageHandle

end DiscEmbedding
