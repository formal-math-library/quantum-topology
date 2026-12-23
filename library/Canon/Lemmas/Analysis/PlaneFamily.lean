/-
Families of curves over a plane of parameters: gluing of smooth maps along a line, and the side on
which a field lies along a family of curves in the complex plane.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Smooth families over a plane of parameters

* `Knot.contDiff_ite_fst_lt`: two smooth maps on `ℝ × ℝ` that agree on a vertical strip glue along
  a vertical line inside the strip.
* `Knot.hasDerivAt_slice`, `Knot.continuous_deriv_slice`: the velocity of the curves `t ↦ Γ u t`
  of a jointly continuously differentiable family is jointly continuous.
* `Knot.side_pos_iff`: along a family of immersed curves in the complex plane with a field that is
  nowhere a real multiple of the velocity, the field stays on one side of the curves.

Everything is stated for plain maps, with no reference to links.
-/

open scoped ContDiff

namespace Knot

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two smooth maps of the plane that agree on the vertical strip `a < x < c` glue along the
vertical line `x = b` inside the strip. -/
theorem contDiff_ite_fst_lt {f g : ℝ × ℝ → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {a b c : ℝ} (hab : a < b) (hbc : b < c) (h : ∀ p : ℝ × ℝ, a < p.1 → p.1 < c → f p = g p) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => if p.1 < b then f p else g p := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p.1 < c
  · refine hf.contDiffAt.congr_of_eventuallyEq ?_
    have hopen : IsOpen {q : ℝ × ℝ | q.1 < c} := isOpen_lt continuous_fst continuous_const
    filter_upwards [hopen.mem_nhds hp] with q hq
    by_cases hqb : q.1 < b
    · simp [hqb]
    · simp only [hqb, if_false]
      rw [h q (lt_of_lt_of_le hab (not_lt.1 hqb)) hq]
  · refine hg.contDiffAt.congr_of_eventuallyEq ?_
    have hopen : IsOpen {q : ℝ × ℝ | b < q.1} := isOpen_lt continuous_const continuous_fst
    have hp' : b < p.1 := lt_of_lt_of_le hbc (not_lt.1 hp)
    filter_upwards [hopen.mem_nhds hp'] with q hq
    have hqb : ¬ q.1 < b := not_lt.2 hq.le
    simp [hqb]

/-- The velocity of the curve `t ↦ Γ u t` of a jointly differentiable family is the derivative of
the family in the direction of the second parameter. -/
theorem hasDerivAt_slice {Γ : ℝ → ℝ → F} (hΓ : Differentiable ℝ fun p : ℝ × ℝ => Γ p.1 p.2)
    (u t : ℝ) :
    HasDerivAt (Γ u) (fderiv ℝ (fun p : ℝ × ℝ => Γ p.1 p.2) (u, t) (0, 1)) t := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => Γ p.1 p.2)
      (fderiv ℝ (fun p : ℝ × ℝ => Γ p.1 p.2) (u, t)) (u, t) := (hΓ (u, t)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (u, s)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t u).prodMk (hasDerivAt_id t)
  exact h1.comp_hasDerivAt t h2

/-- The velocities of the curves of a jointly continuously differentiable family depend
continuously on both parameters. -/
theorem continuous_deriv_slice {Γ : ℝ → ℝ → F} (hΓ : ContDiff ℝ 1 fun p : ℝ × ℝ => Γ p.1 p.2) :
    Continuous fun p : ℝ × ℝ => deriv (Γ p.1) p.2 := by
  have h : (fun p : ℝ × ℝ => deriv (Γ p.1) p.2) =
      fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => Γ q.1 q.2) p (0, 1) := by
    funext p
    exact (hasDerivAt_slice (hΓ.differentiable one_ne_zero) p.1 p.2).deriv
  rw [h]
  exact (hΓ.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- The velocities of the curves of a jointly smooth family depend smoothly on both
parameters. -/
theorem contDiff_deriv_slice {Γ : ℝ → ℝ → F} (hΓ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 p.2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (Γ p.1) p.2 := by
  have h : (fun p : ℝ × ℝ => deriv (Γ p.1) p.2) =
      fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => Γ q.1 q.2) p (0, 1) := by
    funext p
    exact (hasDerivAt_slice (hΓ.differentiable (by simp)) p.1 p.2).deriv
  rw [h]
  exact (hΓ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- In the complex plane, a vector `v` whose product with the conjugate of a nonzero vector `T`
is real is a real multiple of `T`. -/
theorem eq_smul_of_conj_mul_im_eq_zero {T v : ℂ} (hT : T ≠ 0)
    (h : ((starRingEnd ℂ) T * v).im = 0) : ∃ c : ℝ, v = c • T := by
  refine ⟨((starRingEnd ℂ) T * v).re / Complex.normSq T, ?_⟩
  have hn : (Complex.normSq T : ℂ) ≠ 0 := by
    exact_mod_cast (Complex.normSq_pos.2 hT).ne'
  have hre : (starRingEnd ℂ) T * v = (((starRingEnd ℂ) T * v).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [h]
  rw [Complex.real_smul, Complex.ofReal_div]
  rw [← hre]
  field_simp
  rw [Complex.normSq_eq_conj_mul_self]
  ring

/-- Along a family of immersed curves `Γ u` in the complex plane, jointly continuously
differentiable in the parameter of the family and the parameter of the curves, let `V u` be a
jointly continuous family of fields that are nowhere a real multiple of the velocity.  Then the
field lies on the same side of the curve at any two parameters: the imaginary part of
`conj (velocity) * field` has a constant sign. -/
theorem side_pos_iff {Γ V : ℝ → ℝ → ℂ} (hΓ : ContDiff ℝ 1 fun p : ℝ × ℝ => Γ p.1 p.2)
    (hV : Continuous fun p : ℝ × ℝ => V p.1 p.2) (hd : ∀ u t, deriv (Γ u) t ≠ 0)
    (hnt : ∀ u t (c : ℝ), V u t ≠ c • deriv (Γ u) t) (u t u' t' : ℝ) :
    0 < ((starRingEnd ℂ) (deriv (Γ u) t) * V u t).im ↔
      0 < ((starRingEnd ℂ) (deriv (Γ u') t') * V u' t').im := by
  set D : ℝ × ℝ → ℝ := fun p => ((starRingEnd ℂ) (deriv (Γ p.1) p.2) * V p.1 p.2).im with hD
  have hDc : Continuous D :=
    Complex.continuous_im.comp
      ((Complex.continuous_conj.comp (continuous_deriv_slice hΓ)).mul hV)
  have hD0 : ∀ p, D p ≠ 0 := by
    intro p h0
    obtain ⟨c, hc⟩ := eq_smul_of_conj_mul_im_eq_zero (hd p.1 p.2) h0
    exact hnt p.1 p.2 c hc
  have key : ∀ p q : ℝ × ℝ, 0 < D p → 0 < D q := by
    intro p q hp
    by_contra hq
    have hq' : D q ≤ 0 := not_lt.1 hq
    have himg := isPreconnected_univ.intermediate_value (Set.mem_univ q) (Set.mem_univ p)
      hDc.continuousOn
    obtain ⟨r, -, hr⟩ := himg ⟨hq', hp.le⟩
    exact hD0 r hr
  exact ⟨key (u, t) (u', t'), key (u', t') (u, t)⟩

end Knot
