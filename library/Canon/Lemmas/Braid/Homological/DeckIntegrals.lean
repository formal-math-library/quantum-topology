import Canon.Lemmas.Braid.Homological.Lift
import Canon.Lemmas.Links2.Winding.Basic

/-!
# The covering transformation of a loop of pairs

A loop of unordered pairs is given by two arcs `α₁` and `α₂`. Its lifts to the covering space of the
Lawrence–Krammer representation end at the translate of their origin by `q ^ a t ^ b`, where `a`
counts how often the two arcs wind around the marked points and `b` is twice the number of times
they wind around each other.

* `Braid.LKCover.exists_deck_eq_integral`: the two exponents as integrals along the arcs.
-/

open Published2.Winding
open scoped unitInterval Real

namespace Braid.LKCover

variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- Two continuous logarithms of a function on the interval change by the same number. -/
theorem sub_eq_sub_of_exp_eq {u l : I → ℂ} (hu : Continuous u) (hl : Continuous l)
    (h : ∀ s, Complex.exp (u s) = Complex.exp (l s)) : u 1 - u 0 = l 1 - l 0 := by
  have := Complex.eq_of_continuous_of_forall_exists_int_mul (hu.sub hl) (fun s => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h s)
    exact ⟨n, by rw [Pi.sub_apply, hn]; ring⟩) 1 0
  simp only [Pi.sub_apply] at this
  linear_combination this

/-- **The covering transformation `q ^ a t ^ b` of a loop** of pairs `{α₁, α₂}`, for continuously
differentiable arcs `α₁` and `α₂`: the lift of the loop that starts at `x` ends at `q ^ a t ^ b x`.
The generators are `q = (1, 0)` and `t = (0, 1)`. -/
theorem exists_deck_eq_integral {α₁ α₂ : ℝ → ℂ} (h₁ : ContDiff ℝ 1 α₁) (h₂ : ContDiff ℝ 1 α₂)
    (Γ : C(I, LKCover P)) (hΓ : ∀ s : I, ∃ (x y : Metric.closedBall (0 : ℂ) 1) (hx : _) (hy : _)
      (hxy : _), (x : ℂ) = α₁ s ∧ (y : ℂ) = α₂ s ∧ proj P (Γ s) = PairConfig.mk P x y hx hy hxy)
    (hloop : proj P (Γ 1) = proj P (Γ 0)) :
    ∃ a b : ℤ, Γ 1 = deck P (Multiplicative.ofAdd (a, b)) (Γ 0) ∧
      (a : ℂ) = 1 / (2 * π * Complex.I) * ∑ p ∈ P, ((∫ s in (0 : ℝ)..1, deriv α₁ s / (α₁ s - p)) +
        ∫ s in (0 : ℝ)..1, deriv α₂ s / (α₂ s - p)) ∧
      (b : ℂ) = 1 / (π * Complex.I) *
        ∫ s in (0 : ℝ)..1, deriv (fun s => α₁ s - α₂ s) s / (α₁ s - α₂ s) := by
  have hm₁ (p : Metric.ball (0 : ℂ) 1) (hp : p ∈ P) (s : ℝ) (hs : s ∈ I) : α₁ s ≠ p := by
    obtain ⟨x, y, hx, hy, hxy, e, -⟩ := hΓ ⟨s, hs⟩
    exact fun h => hx ⟨p, hp, (e.trans h).symm⟩
  have hm₂ (p : Metric.ball (0 : ℂ) 1) (hp : p ∈ P) (s : ℝ) (hs : s ∈ I) : α₂ s ≠ p := by
    obtain ⟨x, y, hx, hy, hxy, -, e, -⟩ := hΓ ⟨s, hs⟩
    exact fun h => hy ⟨p, hp, (e.trans h).symm⟩
  have hm (s : ℝ) (hs : s ∈ I) : α₁ s - α₂ s ≠ 0 := by
    obtain ⟨x, y, hx, hy, hxy, e, e', -⟩ := hΓ ⟨s, hs⟩
    exact fun h => hxy (Subtype.ext (e.trans ((sub_eq_zero.1 h).trans e'.symm)))
  choose! l₁ hl₁ hd₁ using fun p hp => exists_log_integral h₁ (hm₁ p hp)
  choose! l₂ hl₂ hd₂ using fun p hp => exists_log_integral h₂ (hm₂ p hp)
  obtain ⟨l, hl, hd⟩ := exists_log_integral (h₁.sub h₂) hm
  have hu : (Γ 1).1.2.1 - (Γ 0).1.2.1 = ∑ p ∈ P, ((l₁ p 1 - l₁ p 0) + (l₂ p 1 - l₂ p 0)) := by
    refine (sub_eq_sub_of_exp_eq (u := fun s => (Γ s).1.2.1)
      (l := fun s => ∑ p ∈ P, (l₁ p s + l₂ p s)) ((continuous_logProd P).comp Γ.continuous)
      (by fun_prop) fun s => ?_).trans (by simp only [← Finset.sum_sub_distrib]; congr! 1; ring)
    obtain ⟨x, y, hx, hy, hxy, e, e', h⟩ := hΓ s
    refine (Γ s).2.1.trans ((congrArg (PairConfig.punctureProd P) h).trans ?_)
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Complex.exp_add, hl₁ p hp, hl₂ p hp, ← e, ← e']
  have hv : (Γ 1).1.2.2 - (Γ 0).1.2.2 = 2 * (l 1 - l 0) := by
    refine (sub_eq_sub_of_exp_eq (u := fun s => (Γ s).1.2.2) (l := fun s => 2 * l s)
      ((continuous_logSep P).comp Γ.continuous) (by fun_prop) fun s => ?_).trans (by ring)
    obtain ⟨x, y, hx, hy, hxy, e, e', h⟩ := hΓ s
    refine (Γ s).2.2.trans ((congrArg (PairConfig.sepSq P) h).trans ?_)
    have h2 : Complex.exp (2 * l s) = Complex.exp (l s) ^ 2 := by
      rw [← Complex.exp_nat_mul]
      norm_num
    rw [h2, hl, sub_zero, ← e, ← e']
    rfl
  obtain ⟨g, hg⟩ := exists_deck_eq P (Γ 0) (Γ 1) hloop.symm
  obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
  have ha := deck_logProd P (Multiplicative.ofAdd (a, b)) (Γ 0)
  have hb := deck_logSep P (Multiplicative.ofAdd (a, b)) (Γ 0)
  rw [hg] at ha hb
  simp only [toAdd_ofAdd] at ha hb
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  refine ⟨a, b, hg.symm, ?_, ?_⟩
  · rw [← Finset.sum_congr rfl fun p hp => congrArg₂ (· + ·) (hd₁ p hp) (hd₂ p hp), ← hu, ha]
    field_simp
    ring
  · simp only [sub_zero] at hd
    have hd' : ∫ s in (0 : ℝ)..1, deriv (fun s => α₁ s - α₂ s) s / (α₁ s - α₂ s) = l 1 - l 0 :=
      hd.symm
    rw [hd']
    have : 2 * (l 1 - l 0) = b * (2 * π * Complex.I) := by rw [← hv, hb]; ring
    field_simp
    linear_combination -this / 2

end Braid.LKCover
