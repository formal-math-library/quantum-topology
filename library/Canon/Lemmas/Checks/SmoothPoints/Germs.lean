/-
The polynomials that vanish on a complex submanifold near a point.
-/
import Canon.Lemmas.FurtherTheory.Grassmannian.ZariskiDensity
import Canon.Lemmas.Grassmannian.NonsingularPair
import Canon.Lemmas.FurtherNotions.WeightFiltration.TorusQuotient.Submanifold
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Polynomials that vanish on a set near a point

The polynomials that vanish on a complex submanifold near one of its points form a prime ideal.  If
the set is algebraic near the point, they are there multiples of polynomials that vanish on the
whole set.

## Main definitions

* `Checks.SmoothPoints.germIdeal Z w`: the polynomials that vanish on `Z` near `w`.

## Main results

* `Checks.SmoothPoints.isPrime_germIdeal`.
* `Checks.SmoothPoints.exists_mul_mem_vanishingIdeal`.
-/

open MvPolynomial Topology Filter FurtherNotions.WeightFiltration

namespace Checks.SmoothPoints

variable {σ : Type*} {Z : Set (σ → ℂ)} {w : σ → ℂ}

/-- The ideal of the polynomials that vanish on a set near a point. -/
def germIdeal (Z : Set (σ → ℂ)) (w : σ → ℂ) : Ideal (MvPolynomial σ ℂ) where
  carrier := {f | ∀ᶠ x in 𝓝[Z] w, eval x f = 0}
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq] at *
    filter_upwards [hf, hg] with x h h'
    rw [map_add, h, h', add_zero]
  zero_mem' := by simp
  smul_mem' c f hf := by
    rw [Set.mem_ofPred_eq] at *
    filter_upwards [hf] with x h
    rw [smul_eq_mul, map_mul, h, mul_zero]

/-- The polynomials that vanish on a set near a point. -/
theorem mem_germIdeal {f : MvPolynomial σ ℂ} : f ∈ germIdeal Z w ↔ ∀ᶠ x in 𝓝[Z] w, eval x f = 0 :=
  Iff.rfl

/-- One neighbourhood serves for all polynomials that vanish near the point. -/
theorem eventually_forall_mem_germIdeal [Finite σ] :
    ∀ᶠ x in 𝓝[Z] w, ∀ f ∈ germIdeal Z w, eval x f = 0 := by
  obtain ⟨s, hs⟩ := (isNoetherianRing_iff_ideal_fg _).1 inferInstance (germIdeal Z w)
  have h : ∀ᶠ x in 𝓝[Z] w, ∀ f ∈ s, eval x f = 0 :=
    (eventually_all_finset s).2 fun f hf => mem_germIdeal.1 (hs ▸ Ideal.subset_span hf)
  filter_upwards [h] with x hx f hf
  exact (Ideal.span_le (I := RingHom.ker (eval x))).2 hx (hs.symm ▸ hf)

/-- **The polynomials that vanish on a submanifold near one of its points form a prime ideal.** -/
theorem isPrime_germIdeal [Fintype σ] (h : IsSubmanifoldAt Z w) (hw : w ∈ Z) :
    (germIdeal Z w).IsPrime := by
  obtain ⟨r, hr, hrZ, hZr⟩ := h.exists_retract hw
  have hrw : r w = w := hZr.self_of_nhds hw
  have hrt : Tendsto r (𝓝 w) (𝓝[Z] w) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa only [ContinuousAt, hrw] using hr.continuousAt, hrZ⟩
  refine ⟨fun htop => ?_, fun {f g} hfg => ?_⟩
  · have h1 : (1 : MvPolynomial σ ℂ) ∈ germIdeal Z w := htop ▸ Submodule.mem_top
    have h2 := (mem_germIdeal.1 h1).self_of_nhdsWithin hw
    rw [map_one] at h2
    exact one_ne_zero h2
  · have hd : ∀ᶠ x in 𝓝 w, DifferentiableAt ℂ r x :=
      (hr.eventually (by simp)).mono fun x hx => hx.differentiableAt one_ne_zero
    obtain ⟨ε, hε, hB⟩ := Metric.eventually_nhds_iff_ball.1 (hd.and (hrt.eventually hfg))
    have hdiff : ∀ f : MvPolynomial σ ℂ, DifferentiableOn ℂ (fun x => eval (r x) f)
        (Metric.ball w ε) := fun f x hx =>
      ((AnalyticOnNhd.eval_mvPolynomial f (r x) (Set.mem_univ _)).differentiableAt.comp x
        (hB x hx).1).differentiableWithinAt
    have hmem : ∀ f : MvPolynomial σ ℂ, (∀ x ∈ Metric.ball w ε, eval (r x) f = 0) →
        f ∈ germIdeal Z w := fun f hf => by
      rw [mem_germIdeal, eventually_nhdsWithin_iff]
      filter_upwards [hZr, Metric.ball_mem_nhds w hε] with x h1 h2 h3
      rw [← h1 h3, hf x h2]
    by_cases hf : ∀ x ∈ Metric.ball w ε, eval (r x) f = 0
    · exact Or.inl (hmem f hf)
    · push Not at hf
      obtain ⟨p, hp, hpf⟩ := hf
      refine Or.inr (hmem g (Module.Grassmannian.eqOn_zero_of_convex Metric.isOpen_ball
        (convex_ball w ε) (hdiff g)
        ((hdiff f).continuousOn.isOpen_inter_preimage Metric.isOpen_ball isOpen_ne)
        Set.inter_subset_left ⟨p, hp, hpf⟩ fun x hx => ?_))
      have h0 := (hB x hx.1).2
      rw [map_mul] at h0
      exact (mul_eq_zero.1 h0).resolve_left hx.2

/-- **A polynomial that vanishes on an algebraic set near a point** has a multiple that vanishes on
the whole set, by a factor that does not vanish at the point. -/
theorem exists_mul_mem_vanishingIdeal [Finite σ]
    (hZ : ∀ᶠ x in 𝓝 w, (∀ p ∈ vanishingIdeal ℂ Z, eval x p = 0) → x ∈ Z) {f : MvPolynomial σ ℂ}
    (hf : f ∈ germIdeal Z w) : ∃ s, eval w s ≠ 0 ∧ s * f ∈ vanishingIdeal ℂ Z := by
  by_contra! h
  have hcl := FurtherTheory.mem_closure_of_forall_eval_eq_zero (I := vanishingIdeal ℂ Z) (J := {f})
    (w := w) fun p hp => by_contra fun h0 => h p h0 fun x hx => by
      rw [aeval_eq_eval, map_mul]
      by_cases hfx : eval x f = 0
      · rw [hfx, mul_zero]
      · rw [hp x (fun q hq => by simpa [aeval_eq_eval] using hq x hx) ⟨f, rfl, hfx⟩, zero_mul]
  obtain ⟨x, ⟨hx, q, rfl, hqx⟩, hxZ, hxf⟩ := ((mem_closure_iff_frequently.1 hcl).and_eventually
    (hZ.and (eventually_nhdsWithin_iff.1 (mem_germIdeal.1 hf)))).exists
  exact hqx (hxf (hxZ hx))

/-- The polynomials that vanish on a set near a point include those that vanish on all of it. -/
theorem vanishingIdeal_le_germIdeal : vanishingIdeal ℂ Z ≤ germIdeal Z w := fun f hf => by
  rw [mem_germIdeal]
  filter_upwards [self_mem_nhdsWithin] with x hx
  simpa [aeval_eq_eval] using hf x hx

end Checks.SmoothPoints
