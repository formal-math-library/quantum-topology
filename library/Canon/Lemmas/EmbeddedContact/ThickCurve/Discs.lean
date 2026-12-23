/-
Integrals of thick curves over moving discs.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Basic
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Moving discs

The integral of a thick curve over a disc is an integer as long as the boundary of the disc is off
the support.  It depends continuously on the disc, so it does not change when the disc moves.

## Main results

* `EmbeddedContact.IsThickCurve.integral_eq_integral`: discs that are joined by a family.
-/

open Complex MeasureTheory Metric Set Topology

namespace EmbeddedContact

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K ε : ℝ} {U Z : Set (ℂ × ℂ)}
  {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ}

/-- **Moving discs**: the integrals over two discs of a connected family agree, if the boundaries
of all its discs are off `Z`. -/
theorem IsThickCurve.integral_eq_integral (h : IsThickCurve J K ε U Z τ) {X : Type*}
    [TopologicalSpace X] [FirstCountableTopology X] {S : Set X} (hS : IsPreconnected S)
    {p : X → ℂ × ℂ} {L : X → ℂ →L[ℝ] ℂ × ℂ} (hp : ContinuousOn p S) (hL : ContinuousOn L S)
    (hU : ∀ x ∈ S, ∀ z, ‖z‖ ≤ 1 → p x + L x z ∈ U)
    (hZ : ∀ x ∈ S, ∀ z, ‖z‖ = 1 → p x + L x z ∉ Z) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    ∫ z in ball 0 1, τ (p x + L x z) ![L x 1, L x I] =
      ∫ z in ball 0 1, τ (p y + L y z) ![L y 1, L y I] := by
  refine hS.constant_of_mapsTo Int.isClosedEmbedding_coe_real.isEmbedding.isDiscrete_range
    (f := fun x => ∫ z in ball 0 1, τ (p x + L x z) ![L x 1, L x I]) (fun a ha => ?_)
    (fun a ha => ?_) hx hy
  · have hLa (z : ℂ) : ContinuousWithinAt (fun x => L x z) S a :=
      (hL a ha).clm_apply continuousWithinAt_const
    have hev : ∀ᶠ x in 𝓝[S] a, ‖L x‖ ≤ ‖L a‖ + 1 :=
      (hL a ha).norm.eventually_le_const (lt_add_one _)
    refine continuousWithinAt_of_dominated
      (bound := fun _ => K / ε ^ 2 * ((‖L a‖ + 1) * (‖L a‖ + 1))) ?_ ?_
      (integrableOn_const measure_ball_lt_top.ne) ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      refine (ContinuousOn.eval_const (h.contDiffOn.continuousOn.comp (by fun_prop)
        fun z hz => hU x hx z ?_) _).aestronglyMeasurable measurableSet_ball
      exact (mem_ball_zero_iff.1 hz).le
    · filter_upwards [self_mem_nhdsWithin, hev] with x hx hxL
      refine (ae_restrict_mem measurableSet_ball).mono fun z hz => ?_
      refine ((τ _).le_opNorm _).trans ?_
      rw [Fin.prod_univ_two]
      have h1 : ‖L x 1‖ ≤ ‖L a‖ + 1 := ((L x).le_opNorm 1).trans (by simpa using hxL)
      have h2 : ‖L x I‖ ≤ ‖L a‖ + 1 := ((L x).le_opNorm I).trans (by simpa using hxL)
      have h3 := h.norm_le _ (hU x hx z (mem_ball_zero_iff.1 hz).le)
      exact mul_le_mul h3 (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) (by positivity)
        ((norm_nonneg _).trans h3)
    · refine (ae_restrict_mem measurableSet_ball).mono fun z hz => ?_
      have hz' := (mem_ball_zero_iff.1 hz).le
      refine ContinuousWithinAt.eval ?_ (continuousWithinAt_pi.2 fun i => ?_)
      · exact ContinuousWithinAt.comp (f := fun x => p x + L x z)
          (h.contDiffOn.continuousOn _ (hU a ha z hz')) ((hp a ha).add (hLa z))
          fun x hx => hU x hx z hz'
      · fin_cases i
        exacts [hLa 1, hLa I]
  · obtain ⟨m, hm⟩ := h.exists_integral_eq (p a) (L a) (hU a ha) (hZ a ha)
    exact ⟨m, hm.symm⟩

end EmbeddedContact
