/-
Families of projections over a convex set are conjugate to constant ones.
-/
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.Equation
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Parallel transport of projections

A smooth family `p` of orthogonal projections on an open convex set is carried along the segments
from a base point by the solution of `u' = (p' p - p p') u`, which is orthogonal and smooth in the
end point.

## Main results

* `LinearTransport.exists_contDiffOn_fundamental`: linear equations over an open set of parameters.
* `LinearTransport.exists_orthogonal_intertwiner`: the family is conjugate to a constant one.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace LinearTransport

section Parameters

variable {E 𝔸 : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {D : Set E} {β : E × ℝ → 𝔸}

/-- A function that is smooth over the open set `D` of parameters is near each of them a smooth
function of all parameters. -/
theorem exists_contDiff_eventuallyEq (hD : IsOpen D) (hβ : ContDiffOn ℝ ∞ β (D ×ˢ univ)) {x : E}
    (hx : x ∈ D) : ∃ β' : E × ℝ → 𝔸, ContDiff ℝ ∞ β' ∧ ∀ᶠ y in 𝓝 x, ∀ r, β' (y, r) = β (y, r) := by
  obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.1 hD x hx
  let χ : ContDiffBump x := ⟨ε / 3, ε / 2, by positivity, by linarith⟩
  refine ⟨fun p => χ p.1 • β p, contDiff_iff_contDiffAt.2 fun p => ?_, ?_⟩
  · by_cases hp : p.1 ∈ D
    · exact ((χ.contDiff.comp contDiff_fst).contDiffAt).smul
        (hβ.contDiffAt ((hD.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩))
    · have h0 : (fun p : E × ℝ => χ p.1 • β p) =ᶠ[𝓝 p] fun _ => 0 := by
        have ho : {p : E × ℝ | ε / 2 < dist p.1 x} ∈ 𝓝 p := by
          refine (isOpen_lt continuous_const (by fun_prop)).mem_nhds ?_
          have : ε ≤ dist p.1 x := not_lt.1 fun h => hp (hεD h)
          show ε / 2 < dist p.1 x
          linarith
        filter_upwards [ho] with q hq
        rw [χ.zero_of_le_dist (le_of_lt hq), zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  · filter_upwards [χ.eventuallyEq_one] with y hy r
    simp [hy]

variable [NormOneClass 𝔸] [CompleteSpace 𝔸]

/-- The solution on the whole line of a linear equation whose coefficients are smooth over an open
set of parameters, smooth in the parameters at each time. -/
theorem exists_contDiffOn_fundamental (hD : IsOpen D) (hβ : ContDiffOn ℝ ∞ β (D ×ˢ univ)) :
    ∃ G : E → ℝ → 𝔸, (∀ r ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ ∞ (fun x => G x r) D) ∧
      ∀ x ∈ D, G x 0 = 1 ∧ ∀ r, HasDerivAt (G x) (β (x, r) * G x r) r := by
  choose! β' hβ' he using fun x (hx : x ∈ D) => exists_contDiff_eventuallyEq hD hβ hx
  choose! G hG hG0 hGd using fun x (hx : x ∈ D) =>
    FurtherTheory.Faithful.exists_contDiff_fundamental (hβ' x hx)
  have hd : ∀ x ∈ D, ∀ r, HasDerivAt (fun r => G x (x, r)) (β (x, r) * G x (x, r)) r :=
    fun x hx r => by
      rw [← (he x hx).self_of_nhds r]
      exact hGd x hx x r
  refine ⟨fun x r => G x (x, r), fun r hr x hx => ContDiffAt.contDiffWithinAt ?_,
    fun x hx => ⟨hG0 x hx x, hd x hx⟩⟩
  refine ((hG x hx).comp (by fun_prop : ContDiff ℝ ∞ fun y : E => (y, r))).contDiffAt
    |>.congr_of_eventuallyEq ?_
  filter_upwards [he x hx, hD.mem_nhds hx] with y hy hyD
  refine eqOn_of_hasDerivWithinAt (γ := fun r => β (y, r)) (u := fun r => G y (y, r))
    (v := fun r => G x (y, r)) ?_ (fun τ _ => (hd y hyD τ).hasDerivWithinAt) (fun τ _ => ?_) ?_ hr
  · exact hβ.continuousOn.comp (by fun_prop) fun r _ => ⟨hyD, mem_univ _⟩
  · rw [← hy τ]
    exact (hGd x hx y τ).hasDerivWithinAt
  · simp only [hG0 y hyD, hG0 x hx]

end Parameters

variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The solution of `u' = (p' p - p p') u` carries the projections `p` along. -/
theorem mul_eq_mul_of_idempotent {p p' u : ℝ → 𝔸} (hp : ∀ r, HasDerivAt p (p' r) r)
    (hp' : Continuous p') (hpp : ∀ r, p r * p r = p r) (hu0 : u 0 = 1)
    (hu : ∀ r, HasDerivAt u ((p' r * p r - p r * p' r) * u r) r) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) : p r * u r = u r * p 0 := by
  have hc : Continuous p := continuous_iff_continuousAt.2 fun r => (hp r).continuousAt
  have h1 : ∀ r, p' r * p r + p r * p' r = p' r := fun r =>
    ((hp r).mul (hp r)).unique ((hp r).congr_of_eventuallyEq (.of_forall fun r => hpp r))
  have h2 : ∀ r, p r * p' r * p r = 0 := fun r => by
    have h := congrArg (fun a => p r * a * p r) (h1 r)
    simp only [mul_add, add_mul] at h
    rw [← mul_assoc, ← mul_assoc, hpp, mul_assoc (p r * p' r), hpp] at h
    exact add_eq_right.1 h
  refine eqOn_of_hasDerivWithinAt (γ := fun r => p' r * p r - p r * p' r)
    (u := fun r => p r * u r) (v := fun r => u r * p 0)
    ((hp'.mul hc).sub (hc.mul hp')).continuousOn (fun r _ => ?_) (fun r _ => ?_)
    (by simp only [hu0, mul_one, one_mul]) hr
  · refine (((hp r).mul (hu r)).congr_deriv ?_).hasDerivWithinAt
    calc p' r * u r + p r * ((p' r * p r - p r * p' r) * u r)
        = (p' r + p r * p' r * p r - p r * p r * p' r) * u r := by noncomm_ring
      _ = (p' r * p r + p r * p' r - p r * p' r) * u r := by rw [h2, hpp, add_zero, h1]
      _ = (p' r * (p r * p r) - p r * p' r * p r) * u r := by
        rw [h2, hpp, add_sub_cancel_right, sub_zero]
      _ = _ := by noncomm_ring
  · exact (((hu r).mul_const (p 0)).congr_deriv (by rw [mul_assoc])).hasDerivWithinAt

variable [StarRing 𝔸] [ContinuousStar 𝔸] [StarModule ℝ 𝔸]

/-- The solution of a linear equation with skew coefficients is orthogonal. -/
theorem star_mul_self_of_skew {γ u : ℝ → 𝔸} (hγ : ∀ r, star (γ r) = -γ r) (hu0 : u 0 = 1)
    (hu : ∀ r, HasDerivAt u (γ r * u r) r) (r : ℝ) : star (u r) * u r = 1 := by
  have hd : ∀ r, HasDerivAt (fun r => star (u r) * u r) 0 r := fun r =>
    ((hu r).star.mul (hu r)).congr_deriv (by rw [star_mul, hγ]; noncomm_ring)
  have h := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) r 0
  simpa [hu0] using h

variable [NormOneClass 𝔸] [CompleteSpace 𝔸] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {D : Set E}

/-- Over a convex open set a smooth family of orthogonal projections is conjugate to a constant one
by a smooth family of orthogonal elements. -/
theorem exists_orthogonal_intertwiner (hD : IsOpen D) (hc : Convex ℝ D) {x₀ : E} (hx₀ : x₀ ∈ D)
    {p : E → 𝔸} (hp : ContDiffOn ℝ ∞ p D) (hpp : ∀ x ∈ D, p x * p x = p x)
    (hps : ∀ x ∈ D, star (p x) = p x) :
    ∃ u : E → 𝔸, ContDiffOn ℝ ∞ u D ∧ u x₀ = 1 ∧
      ∀ x ∈ D, star (u x) * u x = 1 ∧ p x * u x = u x * p x₀ := by
  let c : E × ℝ → E := fun q => x₀ + Real.smoothTransition q.2 • (q.1 - x₀)
  have hcs : ContDiff ℝ ∞ c := contDiff_const.add
    ((Real.smoothTransition.contDiff.comp contDiff_snd).smul (contDiff_fst.sub contDiff_const))
  have hcD : ∀ x ∈ D, ∀ r, c (x, r) ∈ D := fun x hx r => by
    have h := hc hx₀ hx (sub_nonneg.2 (Real.smoothTransition.le_one r))
      (Real.smoothTransition.nonneg r) (by ring)
    convert h using 1
    simp only [c]
    module
  have ho : IsOpen (D ×ˢ (univ : Set ℝ)) := hD.prod isOpen_univ
  let P : E × ℝ → 𝔸 := fun q => p (c q)
  have hP : ContDiffOn ℝ ∞ P (D ×ˢ univ) :=
    hp.comp hcs.contDiffOn fun q hq => hcD q.1 hq.1 q.2
  let P' : E × ℝ → 𝔸 := fun q => fderiv ℝ P q (0, 1)
  have hP' : ContDiffOn ℝ ∞ P' (D ×ˢ univ) :=
    (hP.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const
  have hd : ∀ x ∈ D, ∀ r, HasDerivAt (fun r => P (x, r)) (P' (x, r)) r := fun x hx r =>
    ((hP.contDiffAt (ho.mem_nhds ⟨hx, mem_univ r⟩)).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt r ((hasDerivAt_const r x).prodMk (hasDerivAt_id r))
  obtain ⟨G, hG, hG'⟩ := exists_contDiffOn_fundamental (β := fun q => P' q * P q - P q * P' q) hD
    ((hP'.mul hP).sub (hP.mul hP'))
  have hc0 : ∀ x, c (x, 0) = x₀ := fun x => by simp [c]
  have hc1 : ∀ x, c (x, 1) = x := fun x => by simp [c]
  have hc2 : ∀ r, c (x₀, r) = x₀ := fun r => by simp [c]
  have hcont : ∀ x ∈ D, Continuous fun r => P' (x, r) := fun x hx =>
    continuousOn_univ.1 (hP'.continuousOn.comp (by fun_prop) fun r _ => ⟨hx, mem_univ r⟩)
  have hstar : ∀ x ∈ D, ∀ r, star (P' (x, r)) = P' (x, r) := fun x hx r =>
    (hd x hx r).star.unique ((hd x hx r).congr_of_eventuallyEq
      (.of_forall fun r => hps _ (hcD x hx r)))
  refine ⟨fun x => G x 1, hG 1 ⟨zero_le_one, le_rfl⟩, ?_, fun x hx => ⟨?_, ?_⟩⟩
  · have h0 : ∀ r, P' (x₀, r) = 0 := fun r => (hd x₀ hx₀ r).unique
      ((hasDerivAt_const r (p x₀)).congr_of_eventuallyEq (.of_forall fun r => by simp [P, hc2]))
    have h1 : ∀ r, HasDerivAt (G x₀) 0 r := fun r =>
      ((hG' x₀ hx₀).2 r).congr_deriv (by simp [h0])
    exact (is_const_of_deriv_eq_zero (fun r => (h1 r).differentiableAt) (fun r => (h1 r).deriv) 1
      0).trans (hG' x₀ hx₀).1
  · refine star_mul_self_of_skew (γ := fun r => P' (x, r) * P (x, r) - P (x, r) * P' (x, r))
      (fun r => ?_) (hG' x hx).1 (hG' x hx).2 1
    have h : star (P (x, r)) = P (x, r) := hps _ (hcD x hx r)
    rw [star_sub, star_mul, star_mul, h, hstar x hx, neg_sub]
  · have h := mul_eq_mul_of_idempotent (hd x hx) (hcont x hx) (fun r => hpp _ (hcD x hx r))
      (hG' x hx).1 (hG' x hx).2 ⟨zero_le_one, le_rfl⟩
    simpa only [P, hc0, hc1] using h

end LinearTransport
