import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Reparametrisation of tubes

A tube `A : ℝ × ℂ → E`, `2π`-periodic in the first variable, composed with a change of
parameters `(t, x) ↦ (θ t, m t • x)`, where `θ` is strictly increasing with
`θ (t + 2π) = θ t + 2π` and `m` is positive and `2π`-periodic, is again a tube; it is embedded
on the discs on which `m t • x` stays in the discs on which `A` is embedded.
-/

open Set Function

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Tubes that are embedded and disjoint on the discs of radius `ε` stay so after the change of
parameters `(t, x) ↦ (θ t, m t • x)`, on the discs of any radius `δ` with `m t * δ ≤ ε`. -/
theorem reparam_eq_imp {ι : Type*} {A : ι → ℝ × ℂ → E} {ε δ : ℝ}
    (hA : ∀ i j s t x y, ‖x‖ < ε → ‖y‖ < ε → A i (s, x) = A j (t, y) →
      i = j ∧ x = y ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    {θ m : ℝ → ℝ} (hθ : StrictMono θ) (hθper : ∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi)
    (hm : ∀ t, 0 < m t) (hmper : ∀ t, m (t + 2 * Real.pi) = m t) (hδ : ∀ t, m t * δ ≤ ε)
    {i j : ι} {s t : ℝ} {x y : ℂ} (hx : ‖x‖ < δ) (hy : ‖y‖ < δ)
    (h : A i (θ s, (m s : ℂ) * x) = A j (θ t, (m t : ℂ) * y)) :
    i = j ∧ x = y ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hnorm : ∀ (u : ℝ) (z : ℂ), ‖z‖ < δ → ‖(m u : ℂ) * z‖ < ε := by
    intro u z hz
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hm u).le]
    exact (mul_lt_mul_of_pos_left hz (hm u)).trans_le (hδ u)
  obtain ⟨hij, hxy, k, hk⟩ := hA i j (θ s) (θ t) _ _ (hnorm s x hx) (hnorm t y hy) h
  have hφ : Periodic (fun u => θ u - u) (2 * Real.pi) := by
    intro u
    show θ (u + 2 * Real.pi) - (u + 2 * Real.pi) = θ u - u
    rw [hθper]
    ring
  have hmper' : Periodic m (2 * Real.pi) := hmper
  have hθk : θ (t + k * (2 * Real.pi)) = θ t + k * (2 * Real.pi) := by
    have h' : θ (t + k * (2 * Real.pi)) - (t + k * (2 * Real.pi)) = θ t - t := hφ.int_mul k t
    linarith
  have hst : s = t + k * (2 * Real.pi) := hθ.injective (by rw [hθk]; linarith)
  have hms : m s = m t := by
    rw [hst]
    exact hmper'.int_mul k t
  refine ⟨hij, ?_, k, by rw [hst]; ring⟩
  rw [hms] at hxy
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hm t).ne') hxy

/-- The differential of a tube composed with the change of parameters `(t, x) ↦ (θ t, m t • x)`
is injective where that of the tube is, if the derivative of `θ` and the value of `m` do not
vanish. -/
theorem injective_fderiv_reparam {A : ℝ × ℂ → E} {θ m : ℝ → ℝ} {t : ℝ} {x : ℂ}
    (hA : DifferentiableAt ℝ A (θ t, (m t : ℂ) * x))
    (hAinj : Injective (fderiv ℝ A (θ t, (m t : ℂ) * x)))
    {θ' m' : ℝ} (hθ : HasDerivAt θ θ' t) (hθ' : θ' ≠ 0) (hm : HasDerivAt m m' t)
    (hm0 : m t ≠ 0) :
    Injective (fderiv ℝ (fun p : ℝ × ℂ => A (θ p.1, (m p.1 : ℂ) * p.2)) (t, x)) := by
  have h1 := hθ.hasFDerivAt.comp (t, x) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ))
  have h2 := (HasDerivAt.ofReal_comp hm).hasFDerivAt.comp (t, x)
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ))
  have h3 : HasFDerivAt (fun p : ℝ × ℂ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℂ) (t, x) :=
    hasFDerivAt_snd
  have hg := h1.prodMk (h2.mul h3)
  have hcomp : fderiv ℝ (fun p : ℝ × ℂ => A (θ p.1, (m p.1 : ℂ) * p.2)) (t, x) = _ :=
    (hA.hasFDerivAt.comp (t, x) hg).fderiv
  rw [hcomp, ContinuousLinearMap.coe_comp]
  refine hAinj.comp ((injective_iff_map_eq_zero _).mpr ?_)
  rintro ⟨s, w⟩ hv
  have hs : θ' * s = 0 := by simpa [mul_comm] using congrArg Prod.fst hv
  have hs0 : s = 0 := (mul_eq_zero.mp hs).resolve_left hθ'
  have hw : (m t : ℂ) * w = 0 := by simpa [hs0] using congrArg Prod.snd hv
  have hw0 : w = 0 :=
    (mul_eq_zero.mp hw).resolve_left (Complex.ofReal_ne_zero.mpr hm0)
  rw [hs0, hw0]
  rfl

omit [NormedSpace ℝ E] in
/-- Along a smooth family of tubes, `2π`-periodic in the angle, the closed tubes of a given
radius over the times in `[0, 1]` stay within a bounded distance of any given point. -/
theorem exists_forall_norm_sub_le {ι : Type*} [Finite ι] {K : ℝ → ι → ℝ × ℂ → E}
    (hK : ∀ i, Continuous fun p : ℝ × ℝ × ℂ => K p.1 i p.2)
    (hper : ∀ u i t x, K u i (t + 2 * Real.pi, x) = K u i (t, x)) (r : ℝ) (c₀ : E) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t x, ‖x‖ ≤ r → ‖K u i (t, x) - c₀‖ ≤ B := by
  have hcpt : IsCompact (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ
      Metric.closedBall (0 : ℂ) r)) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall 0 r))
  have hbound : ∀ i, ∃ C : ℝ, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ
      Metric.closedBall (0 : ℂ) r), ‖K p.1 i p.2 - c₀‖ ≤ C := fun i =>
    hcpt.exists_bound_of_continuousOn ((hK i).sub continuous_const).continuousOn
  choose C hC using hbound
  cases nonempty_fintype ι
  refine ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _, ?_⟩
  intro u hu i t x hx
  have hp : Periodic (fun t => K u i (t, x)) (2 * Real.pi) := fun t => hper u i t x
  obtain ⟨t', ht', htt'⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos t
  have h1 : ‖K u i (t', x) - c₀‖ ≤ C i :=
    hC i (u, t', x) ⟨hu, ⟨ht'.1, ht'.2.le⟩, by simpa using hx⟩
  have h2 : K u i (t, x) = K u i (t', x) := htt'
  rw [h2]
  exact h1.trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |C i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)))

end Clasper
