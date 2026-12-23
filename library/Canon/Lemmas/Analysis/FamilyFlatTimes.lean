/-
Flat critical points of a generic one-parameter family of periodic functions occur at finitely
many times.
-/
import Canon.Lemmas.Tangle.DefectFinite
import Canon.Lemmas.Tangle.HeightEvents

/-!
# Flat critical points of a family of periodic functions

Let `h u s` be a smooth function of a time `u` and a parameter `s` that is periodic in `s`.  A
flat critical point at the time `u` is a parameter `s` at which the first and the second
derivative of `h u` vanish.  Suppose that, at the times of the unit interval, every flat
critical point is cubic (the third derivative does not vanish) and unfolds at nonzero speed (the
derivative with respect to the time of the first derivative does not vanish).  Then only
finitely many times of the unit interval have a flat critical point.

The pair of the first and the second derivative is a smooth map of the plane of times and
parameters.  At a flat critical point of the kind above its derivative is injective, so such a
zero is isolated; by periodicity the zeros can be sought in a compact rectangle, where they are
then finite in number.

## Main results

* `Analysis.periodic_deriv_of_periodic`: the derivative of a periodic function is periodic.
* `Analysis.injective_fderiv_flatPair`: at a cubic flat critical point that unfolds at nonzero
  speed, the derivative of the pair of the first two derivatives is injective.
* `Analysis.finite_flat_times`: the times of the unit interval with a flat critical point are
  finite in number.
-/

open Set Filter Topology
open scoped ContDiff

namespace Analysis

/-- The derivative of a periodic function is periodic. -/
theorem periodic_deriv_of_periodic {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T) :
    Function.Periodic (deriv f) T := by
  intro x
  rw [← deriv_comp_add_const]
  congr 1
  exact funext hf

variable {h : ℝ → ℝ → ℝ}

/-- The pair of the first and the second derivative in the parameter is a smooth map of the
plane of times and parameters. -/
theorem contDiff_flatPair (hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (deriv (h p.1) p.2, deriv (deriv (h p.1)) p.2) :=
  (Reidemeister.Smooth.contDiff_deriv_moving hs).prodMk
    (Reidemeister.Smooth.contDiff_deriv_moving (γ := fun u s => deriv (h u) s)
      (Reidemeister.Smooth.contDiff_deriv_moving hs))

/-- At a flat critical point that is cubic and unfolds at nonzero speed, the derivative of the
pair of the first and the second derivative in the parameter is injective. -/
theorem injective_fderiv_flatPair (hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2)
    {u s : ℝ} (h2 : iteratedDeriv 2 (h u) s = 0) (h3 : iteratedDeriv 3 (h u) s ≠ 0)
    (hv : deriv (fun v => deriv (h v) s) u ≠ 0) :
    Function.Injective
      (fderiv ℝ (fun p : ℝ × ℝ => (deriv (h p.1) p.2, deriv (deriv (h p.1)) p.2))
        (u, s)) := by
  have hs1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (h p.1) p.2 :=
    Reidemeister.Smooth.contDiff_deriv_moving hs
  have hs2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (deriv (h p.1)) p.2 :=
    Reidemeister.Smooth.contDiff_deriv_moving (γ := fun u s => deriv (h u) s) hs1
  have hd1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => deriv (h p.1) p.2) (u, s) :=
    hs1.differentiable (by simp) _
  have hd2 : DifferentiableAt ℝ (fun p : ℝ × ℝ => deriv (deriv (h p.1)) p.2) (u, s) :=
    hs2.differentiable (by simp) _
  rw [hd1.fderiv_prodMk hd2]
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨a, b⟩ hab
  rw [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero,
    Reidemeister.Smooth.fderiv_moving_apply' (γ := fun u s => deriv (h u) s) hs1,
    Reidemeister.Smooth.fderiv_moving_apply' (γ := fun u s => deriv (deriv (h u)) s) hs2]
    at hab
  obtain ⟨e1, e2⟩ := hab
  rw [TangleB.iteratedDeriv_two_eq_deriv_deriv] at h2
  rw [TangleB.iteratedDeriv_three_eq_deriv, TangleB.iteratedDeriv_two_eq_deriv_deriv] at h3
  have ha : a = 0 := by
    have e1' : a * deriv (fun v => deriv (h v) s) u = 0 := by
      simpa [Reidemeister.Smooth.timeDeriv, h2] using e1
    exact (mul_eq_zero.1 e1').resolve_right hv
  have hb : b = 0 := by
    have e2' : b * deriv (deriv (deriv (h u))) s = 0 := by
      simpa [ha] using e2
    exact (mul_eq_zero.1 e2').resolve_right h3
  rw [ha, hb]
  rfl

/-- Flat critical points of a generic family occur at finitely many times.  Let `h u s` be
smooth in the time `u` and the parameter `s` and periodic in `s`.  If at every time of the unit
interval every parameter at which the first and the second derivative of `h u` vanish has a
nonzero third derivative and a nonzero derivative of the first derivative with respect to the
time, then only finitely many times of the unit interval have such a parameter. -/
theorem finite_flat_times (hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2)
    (hper : ∀ u, Function.Periodic (h u) (2 * Real.pi))
    (hflat : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, deriv (h u) s = 0 → iteratedDeriv 2 (h u) s = 0 →
      iteratedDeriv 3 (h u) s ≠ 0 ∧ deriv (fun v => deriv (h v) s) u ≠ 0) :
    {u | u ∈ Icc (0 : ℝ) 1 ∧
      ∃ s, deriv (h u) s = 0 ∧ iteratedDeriv 2 (h u) s = 0}.Finite := by
  set Φ : ℝ × ℝ → ℝ × ℝ :=
    fun p => (deriv (h p.1) p.2, deriv (deriv (h p.1)) p.2) with hΦ
  have hΦs : ContDiff ℝ ∞ Φ := contDiff_flatPair hs
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  have hZ :
      {p : ℝ × ℝ | p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi) ∧ Φ p = 0}.Finite := by
    refine TangleB.finite_of_forall_eventually_notMem hK (fun p hp => hp.1) fun z hz => ?_
    have hev : ∀ᶠ z' in 𝓝[≠] z, Φ z' ≠ 0 := by
      refine TangleB.eventually_ne_zero_of_injective_fderiv (hΦs.differentiable (by simp) z)
        fun h0 => ?_
      obtain ⟨u, s⟩ := z
      have h1 : deriv (h u) s = 0 := congrArg Prod.fst h0
      have h2 : iteratedDeriv 2 (h u) s = 0 := by
        rw [TangleB.iteratedDeriv_two_eq_deriv_deriv]
        exact congrArg Prod.snd h0
      obtain ⟨h3, hv⟩ := hflat u hz.1 s h1 h2
      exact injective_fderiv_flatPair hs h2 h3 hv
    exact hev.mono fun z' hz' hmem => hz' hmem.2
  refine (hZ.image Prod.fst).subset ?_
  rintro u ⟨hu, s, h1, h2⟩
  have hperΦ : Function.Periodic (fun t => Φ (u, t)) (2 * Real.pi) := by
    intro t
    have e1 := periodic_deriv_of_periodic (hper u) t
    have e2 := periodic_deriv_of_periodic (periodic_deriv_of_periodic (hper u)) t
    simp only [hΦ, e1, e2]
  obtain ⟨y, hy, hy'⟩ := hperΦ.exists_mem_Ico₀ Real.two_pi_pos s
  refine ⟨(u, y), ⟨⟨hu, Ico_subset_Icc_self hy⟩, ?_⟩, rfl⟩
  rw [← hy']
  rw [TangleB.iteratedDeriv_two_eq_deriv_deriv] at h2
  simp only [hΦ, h1, h2]
  rfl

end Analysis
