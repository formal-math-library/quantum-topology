/-
Sums over the roots of a monic polynomial of a holomorphic function that depends smoothly on a
real parameter.
-/
import Canon.Lemmas.SymmetricProduct.RootSum
import Canon.Lemmas.SymmetricProduct.Transition
import Canon.Lemmas.Analysis.ParametricInterval
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Symmetric functions of the roots, with a parameter

Let `g t z` be smooth in the real parameter `t` and the complex variable `z` together, and
holomorphic in `z` for each `t`.  Then the sum of `g t` over the roots of the monic polynomial
with lower coefficients `e` is smooth in `(t, e)` together, and so are the polynomial coordinates
of the images of the roots under `g t`.  These are the changes of coordinates of the symmetric
products of a family of Riemann surfaces.

## Main results

* `FloerAnalysis.SymFamily.contDiffAt_sum_roots`: the sums over the roots are smooth.
* `FloerAnalysis.SymFamily.contDiffAt_coefficients_ofCoefficients`: so are the coordinates.
-/

open Polynomial Metric SymmetricProductSpace
open scoped ContDiff Topology

namespace FloerAnalysis.SymFamily

variable {d : ℕ}

theorem contDiff_eval_monicPolynomial :
    ContDiff ℝ ∞ fun p : (Fin d → ℂ) × ℂ => (monicPolynomial p.1).eval p.2 := by
  simp only [monicPolynomial, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
  fun_prop

theorem contDiff_eval_derivative_monicPolynomial :
    ContDiff ℝ ∞ fun p : (Fin d → ℂ) × ℂ => (monicPolynomial p.1).derivative.eval p.2 := by
  simp only [monicPolynomial, derivative_add, derivative_sum, derivative_mul, derivative_C,
    derivative_X_pow, zero_mul, zero_add, eval_add, eval_finsetSum, eval_mul, eval_C, eval_pow,
    eval_X]
  fun_prop

/-- The sum of the values of a family of holomorphic functions at the roots is smooth in the
parameter and the coefficients together. -/
theorem contDiffAt_sum_roots {Ω : Set (ℝ × ℂ)} (hΩ : IsOpen Ω) {g : ℝ → ℂ → ℂ}
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) Ω)
    (hhol : ∀ t, DifferentiableOn ℂ (g t) {z | (t, z) ∈ Ω}) {t₀ : ℝ} {e₀ : Fin d → ℂ}
    (h₀ : ∀ z ∈ (monicPolynomial e₀).roots, (t₀, z) ∈ Ω) :
    ContDiffAt ℝ ∞
      (fun p : ℝ × (Fin d → ℂ) => ((monicPolynomial p.2).roots.map (g p.1)).sum) (t₀, e₀) := by
  classical
  set T : Finset ℂ := (monicPolynomial e₀).roots.toFinset with hTdef
  obtain ⟨ρ, hρ, hΩρ, hTρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧
      (∀ a ∈ T, closedBall (t₀, a) ρ ⊆ Ω) ∧
      ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 2 * ρ < dist a b := by
    have h1 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ a ∈ T, closedBall (t₀, a) ρ ⊆ Ω := by
      rw [Filter.eventually_all_finset]
      intro a ha
      obtain ⟨ε, hε, hsub⟩ := nhds_basis_closedBall.mem_iff.1
        (hΩ.mem_nhds (h₀ a (Multiset.mem_toFinset.1 ha)))
      filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds hε)] with ρ hρ
      exact (closedBall_subset_closedBall hρ).trans hsub
    have h2 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 2 * ρ < dist a b := by
      rw [Filter.eventually_all_finset]
      intro a _
      rw [Filter.eventually_all_finset]
      intro b _
      by_cases hab : a = b
      · exact Filter.Eventually.of_forall fun ρ h => absurd hab h
      · have hlt : (0 : ℝ) < dist a b / 2 := half_pos (dist_pos.2 hab)
        filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hlt)] with ρ hρ _
        linarith
    have h3 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := eventually_mem_nhdsWithin
    exact (h3.and (h1.and h2)).exists
  set U : Set (ℝ × (Fin d → ℂ)) := ball t₀ ρ ×ˢ
    {e : Fin d → ℂ | ∀ z ∈ (monicPolynomial e).roots, z ∈ ⋃ a ∈ T, ball a ρ} with hUdef
  have hU : IsOpen U :=
    isOpen_ball.prod (isOpen_setOf_roots_subset (isOpen_biUnion fun _ _ => isOpen_ball))
  have hU₀ : (t₀, e₀) ∈ U :=
    ⟨mem_ball_self hρ, fun z hz =>
      Set.mem_biUnion (Multiset.mem_toFinset.2 hz) (mem_ball_self hρ)⟩
  have hmem : ∀ a ∈ T, ∀ t ∈ ball t₀ ρ, ∀ z ∈ closedBall a ρ, (t, z) ∈ Ω :=
    fun a ha t ht z hz => hΩρ a ha (by
      rw [← closedBall_prod_same]
      exact ⟨ball_subset_closedBall ht, hz⟩)
  have hint : ∀ a ∈ T, ContDiffOn ℝ ∞ (fun p : ℝ × (Fin d → ℂ) => ∮ z in C(a, ρ),
      g p.1 z * ((monicPolynomial p.2).derivative.eval z / (monicPolynomial p.2).eval z)) U := by
    intro a ha
    simp only [circleIntegral, smul_eq_mul]
    refine ParametricInterval.contDiffOn_integral
      (f := fun q : (ℝ × (Fin d → ℂ)) × ℝ => deriv (circleMap a ρ) q.2 *
        (g q.1.1 (circleMap a ρ q.2) * ((monicPolynomial q.1.2).derivative.eval
          (circleMap a ρ q.2) / (monicPolynomial q.1.2).eval (circleMap a ρ q.2)))) hU ?_
    have hc : ContDiff ℝ ∞ fun θ : ℝ => circleMap a ρ θ := (contDiff_circleMap a ρ).of_le le_top
    have hd' : ContDiff ℝ ∞ (deriv (circleMap a ρ)) := by
      rw [funext (deriv_circleMap a ρ)]
      exact ((contDiff_circleMap 0 ρ).of_le le_top).mul contDiff_const
    have hpair : ContDiff ℝ ∞ fun q : (ℝ × (Fin d → ℂ)) × ℝ => (q.1.2, circleMap a ρ q.2) :=
      (contDiff_fst.snd).prodMk (hc.comp contDiff_snd)
    refine (hd'.comp contDiff_snd).contDiffOn.mul (ContDiffOn.mul ?_ ?_)
    · refine hg.comp ((contDiff_fst.fst).prodMk (hc.comp contDiff_snd)).contDiffOn ?_
      exact fun q hq => hmem a ha _ hq.1.1 _
        (sphere_subset_closedBall (circleMap_mem_sphere a hρ.le _))
    · simp only [div_eq_mul_inv]
      refine (contDiff_eval_derivative_monicPolynomial.comp hpair).contDiffOn.mul
        ((contDiff_eval_monicPolynomial.comp hpair).contDiffOn.inv fun q hq h0 => ?_)
      obtain ⟨b, hb, hzb⟩ := Set.mem_iUnion₂.1
        (hq.1.2 _ (mem_roots_monicPolynomial.2 h0))
      by_cases hab : a = b
      · subst hab
        exact (ne_of_lt (mem_ball.1 hzb)) (mem_sphere.1 (circleMap_mem_sphere a hρ.le _))
      · exact notMem_closedBall_of_mem_ball (hTρ a ha b hb hab) hzb
          (sphere_subset_closedBall (circleMap_mem_sphere a hρ.le _))
  have hsum : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin d → ℂ) => (2 * Real.pi * Complex.I)⁻¹ *
      ∑ a ∈ T, ∮ z in C(a, ρ), g p.1 z *
        ((monicPolynomial p.2).derivative.eval z / (monicPolynomial p.2).eval z)) U :=
    contDiffOn_const.mul (ContDiffOn.sum hint)
  refine (hsum.contDiffAt (hU.mem_nhds hU₀)).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hU₀] with p hp
  rw [sum_circleIntegral_logDeriv hρ (fun a ha => (hhol p.1).mono fun z hz =>
      hmem a ha p.1 hp.1 z hz) hTρ fun w hw => by simpa using hp.2 w hw, inv_mul_cancel_left₀]
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

/-- The elementary symmetric functions of the values at the roots are smooth. -/
theorem contDiffAt_esymm_roots {Ω : Set (ℝ × ℂ)} (hΩ : IsOpen Ω) {g : ℝ → ℂ → ℂ}
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) Ω)
    (hhol : ∀ t, DifferentiableOn ℂ (g t) {z | (t, z) ∈ Ω}) {t₀ : ℝ} {e₀ : Fin d → ℂ}
    (h₀ : ∀ z ∈ (monicPolynomial e₀).roots, (t₀, z) ∈ Ω) (k : ℕ) :
    ContDiffAt ℝ ∞
      (fun p : ℝ × (Fin d → ℂ) => ((monicPolynomial p.2).roots.map (g p.1)).esymm k)
      (t₀, e₀) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Multiset.esymm, Multiset.powersetCard_zero_left, Multiset.map_singleton,
        Multiset.prod_zero, Multiset.sum_singleton]
      exact contDiffAt_const
    · have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
      have key : ∀ p : ℝ × (Fin d → ℂ), ((monicPolynomial p.2).roots.map (g p.1)).esymm k =
          (k : ℂ)⁻¹ * ((-1) ^ (k + 1) * ∑ a ∈ Finset.antidiagonal k with a.1 < k,
            (-1) ^ a.1 * ((monicPolynomial p.2).roots.map (g p.1)).esymm a.1 *
              ((monicPolynomial p.2).roots.map fun z => g p.1 z ^ a.2).sum) := fun p => by
        rw [eq_inv_mul_iff_mul_eq₀ hk', Multiset.mul_esymm_eq_sum]
        simp only [Multiset.map_map, Function.comp_def]
      simp only [key]
      refine contDiffAt_const.mul (contDiffAt_const.mul (ContDiffAt.sum fun a ha => ?_))
      exact (contDiffAt_const.mul (ih a.1 (Finset.mem_filter.1 ha).2)).mul
        (contDiffAt_sum_roots hΩ (g := fun t z => g t z ^ a.2) (hg.pow a.2)
          (fun t => (hhol t).pow a.2) h₀)

/-- The polynomial coordinates of the images of the roots are smooth. -/
theorem contDiffAt_coefficients_ofCoefficients {Ω : Set (ℝ × ℂ)} (hΩ : IsOpen Ω)
    {g : ℝ → ℂ → ℂ} (hg : ContDiffOn ℝ ∞ (Function.uncurry g) Ω)
    (hhol : ∀ t, DifferentiableOn ℂ (g t) {z | (t, z) ∈ Ω}) {t₀ : ℝ} {e₀ : Fin d → ℂ}
    (h₀ : ∀ z ∈ (monicPolynomial e₀).roots, (t₀, z) ∈ Ω) :
    ContDiffAt ℝ ∞
      (fun p : ℝ × (Fin d → ℂ) => coefficients (g p.1) (ofCoefficients (fun z => z) p.2))
      (t₀, e₀) := by
  refine contDiffAt_pi.2 fun i => ?_
  have key : ∀ p : ℝ × (Fin d → ℂ),
      coefficients (g p.1) (ofCoefficients (fun z => z) p.2) i =
        (-1) ^ (d - i) * ((monicPolynomial p.2).roots.map (g p.1)).esymm (d - i) := fun p => by
    have hc : Multiset.card ((monicPolynomial p.2).roots.map (g p.1)) = d := by
      rw [Multiset.card_map, card_roots_monicPolynomial]
    have := Multiset.prod_X_sub_C_coeff ((monicPolynomial p.2).roots.map (g p.1)) (k := i)
      (hc.symm ▸ i.2.le)
    rw [Multiset.map_map, hc] at this
    unfold coefficients
    rw [points_ofCoefficients, Multiset.map_map]
    exact this
  simp only [key]
  exact contDiffAt_const.mul (contDiffAt_esymm_roots hΩ hg hhol h₀ _)

end FloerAnalysis.SymFamily
