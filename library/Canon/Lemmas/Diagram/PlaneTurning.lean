/-
The turning of the components of a plane diagram, along a family of links in general position.
-/
import Canon.Diagram.Projection
import Canon.Lemmas.Analysis.PartialDeriv
import Canon.Lemmas.Analysis.WindingIntegralFamily
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneCurves
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The turning of a plane diagram

The velocity of a component of a plane diagram vanishes nowhere, so it is a closed curve in the
punctured plane, and it winds around the origin a whole number of times: the number of turns
that the tangent of the component makes.  The file measures it by the winding integral of the
velocity, read as a complex number, and shows that it does not change along a smooth family of
links all of which are in general position, that is, along an isotopy of the plane.  The round
circle run counterclockwise turns once and the same circle run clockwise turns once the other
way; so the two are not joined by an isotopy of the plane, although they are the same curve.

## Main definitions and results

* `Diagram.PlaneDiagram.velocity`, `Diagram.PlaneDiagram.turning`: the velocity of a component
  as a complex number, and its winding integral over one period.
* `Diagram.PlaneDiagram.turning_eq_of_family`: the turning is the same at the two ends of a
  smooth family of links in general position.
* `Diagram.PlaneDiagram.turning_of_eq_roundCurve`,
  `Diagram.PlaneDiagram.turning_of_eq_roundCurve_neg`: the values `2πi` and `-2πi` for the round
  circle and for the round circle run backwards.
-/

open scoped Manifold ContDiff Real

open Complex

noncomputable section

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- The velocity of the `i`-th component of a plane diagram at the parameter `θ`, read as a
complex number: its two coordinates are the real and the imaginary part. -/
def velocity (D : PlaneDiagram n) (i : Fin n) (θ : ℝ) : ℂ :=
  ⟨deriv (D i) θ 0, deriv (D i) θ 1⟩

/-- The turning of the `i`-th component of a plane diagram: the integral over one period of the
logarithmic derivative of its velocity.  It is `2πi` times the number of turns that the tangent
of the component makes, counted counterclockwise. -/
def turning (D : PlaneDiagram n) (i : Fin n) : ℂ :=
  ∫ θ in (0 : ℝ)..2 * π, deriv (D.velocity i) θ / D.velocity i θ

/-- The velocity of a component of a plane diagram, as a complex number, does not vanish. -/
theorem velocity_ne_zero (D : PlaneDiagram n) (i : Fin n) (θ : ℝ) : D.velocity i θ ≠ 0 := by
  intro h
  refine D.deriv_ne_zero i θ ?_
  ext k
  fin_cases k
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

/-- The velocity of a component of a plane diagram has the period `2π`. -/
theorem velocity_two_pi (D : PlaneDiagram n) (i : Fin n) :
    D.velocity i (2 * π) = D.velocity i 0 := by
  have h : (fun s => D i (s + 2 * π)) = D i := funext (D.periodic i)
  have hd : deriv (D i) (0 + 2 * π) = deriv (D i) 0 := by
    rw [← deriv_comp_add_const, h]
  rw [zero_add] at hd
  rw [velocity, velocity, hd]

/-- **The turning is an invariant of isotopy of the plane.**  Let `Φ` be a family of links whose
`i`-th component is smooth in the time and the parameter together, and let the link `Φ t` be in
general position at every time `t` from `0` to `1`: it is projected to a plane diagram.  Then
the `i`-th component of the diagram of `Φ 0` and that of the diagram of `Φ 1` turn equally
often.  The two diagrams may have other numbers of components; only the two curves are
compared. -/
theorem turning_eq_of_family {m : ℕ}
    (Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (hΦ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2)
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ D : PlaneDiagram n, D.IsProjectionOf (Φ t))
    {D₀ : PlaneDiagram n} {D₁ : PlaneDiagram m} {j : Fin m}
    (h₀ : ∀ θ, D₀ i θ = vertProj (Φ 0 i θ)) (h₁ : ∀ θ, D₁ j θ = vertProj (Φ 1 i θ)) :
    D₀.turning i = D₁.turning j := by
  -- the projected curves of the family, with the time clamped to the interval from `0` to `1`
  choose D hD using fun u : ℝ => hD (Real.smoothTransition u)
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hg : ∀ u, D u i = fun θ => vertProj (Φ (Real.smoothTransition u) i θ) :=
    fun u => funext fun θ => (hD u).1 i θ
  have hgs : ContDiff ℝ ∞ fun p : ℝ × ℝ => D p.1 i p.2 := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => vertProjL (Φ (Real.smoothTransition p.1) i p.2) :=
      vertProjL.contDiff.comp (hΦ.comp h1)
    have e : (fun p : ℝ × ℝ => D p.1 i p.2) = fun p : ℝ × ℝ =>
        vertProjL (Φ (Real.smoothTransition p.1) i p.2) := by
      funext p
      rw [hg]
      rfl
    rw [e]
    exact h2
  have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (D p.1 i) p.2 :=
    contDiffOn_univ.1 (Analysis.contDiffOn_deriv_snd isOpen_univ (f := fun u θ => D u i θ)
      hgs.contDiffOn)
  have hfs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (D p.1).velocity i p.2 := by
    have e : (fun p : ℝ × ℝ => (D p.1).velocity i p.2) = fun p : ℝ × ℝ =>
        Complex.equivRealProdCLM.symm (deriv (D p.1 i) p.2 0, deriv (D p.1 i) p.2 1) := by
      funext p
      rw [Complex.equivRealProdCLM_symm_apply, velocity, Complex.mk_eq_add_mul_I]
    rw [e]
    exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_euclidean.1 hd 0).prodMk (contDiff_euclidean.1 hd 1))
  have key := WindingIntegral.integral_deriv_div_eq_of_contDiff
    (f := fun u θ => (D u).velocity i θ) (hfs.of_le (by norm_cast))
    (fun u θ => (D u).velocity_ne_zero i θ) (fun u => (D u).velocity_two_pi i) 0 1
  have e₀ : (D 0).velocity i = D₀.velocity i := by
    funext θ
    have h : D 0 i = D₀ i := by
      rw [hg, Real.smoothTransition.zero]
      exact funext fun θ => (h₀ θ).symm
    rw [velocity, velocity, h]
  have e₁ : (D 1).velocity i = D₁.velocity j := by
    funext θ
    have h : D 1 i = D₁ j := by
      rw [hg, Real.smoothTransition.one]
      exact funext fun θ => (h₁ θ).symm
    rw [velocity, velocity, h]
  simp only [e₀, e₁] at key
  exact key

/-- The turning of a component whose velocity is `c e^{ikθ}`, with `c ≠ 0` and a whole number
`k`, is `k` turns. -/
theorem turning_of_velocity_eq {D : PlaneDiagram n} {i : Fin n} {c : ℂ} (hc : c ≠ 0) (k : ℤ)
    (h : ∀ θ, D.velocity i θ = c * exp (k * θ * I)) : D.turning i = k * (2 * π * I) := by
  have hv : D.velocity i = fun θ : ℝ => c * exp (k * θ * I) := funext h
  have hd : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => c * exp (k * θ * I))
      (c * (exp (k * θ * I) * (k * I))) θ := by
    intro θ
    have h1 := ((((hasDerivAt_id θ).ofReal_comp).const_mul (k : ℂ)).mul_const I).cexp.const_mul c
    simpa using h1
  have key : ∀ θ : ℝ, deriv (fun θ : ℝ => c * exp (k * θ * I)) θ / (c * exp (k * θ * I)) =
      k * I := by
    intro θ
    rw [(hd θ).deriv, div_eq_iff (mul_ne_zero hc (exp_ne_zero _))]
    ring
  unfold turning
  rw [hv]
  simp_rw [key]
  rw [intervalIntegral.integral_const]
  simp only [sub_zero, real_smul, ofReal_mul, ofReal_ofNat]
  ring

/-- A component that is the round circle `θ ↦ (cos θ, sin θ)` turns once, counterclockwise. -/
theorem turning_of_eq_roundCurve {D : PlaneDiagram n} {i : Fin n}
    (h : ∀ θ, D i θ = roundCurve θ) : D.turning i = 2 * π * I := by
  have hD : D i = roundCurve := funext h
  have hv := turning_of_velocity_eq (D := D) (i := i) (c := I) I_ne_zero 1 fun θ => by
    rw [velocity, hD, (hasDerivAt_roundCurve θ).deriv, Int.cast_one, one_mul, exp_mul_I]
    apply Complex.ext <;> simp [cos_ofReal_re, sin_ofReal_re, cos_ofReal_im, sin_ofReal_im]
  rw [hv, Int.cast_one, one_mul]

/-- A component that is the round circle run backwards, `θ ↦ (cos (-θ), sin (-θ))`, turns once
the other way, clockwise. -/
theorem turning_of_eq_roundCurve_neg {D : PlaneDiagram n} {i : Fin n}
    (h : ∀ θ, D i θ = roundCurve (-θ)) : D.turning i = -(2 * π * I) := by
  have hD : D i = fun θ => roundCurve (-θ) := funext h
  have hd : ∀ θ, deriv (fun θ => roundCurve (-θ)) θ =
      (!₂[-Real.sin θ, -Real.cos θ] : EuclideanSpace ℝ (Fin 2)) := by
    intro θ
    rw [deriv_comp_neg, (hasDerivAt_roundCurve (-θ)).deriv]
    ext k
    fin_cases k <;> simp
  have hv := turning_of_velocity_eq (D := D) (i := i) (c := -I) (neg_ne_zero.2 I_ne_zero) (-1)
    fun θ => by
      rw [velocity, hD, hd, Int.cast_neg, Int.cast_one, show (-1 : ℂ) * θ * I = (-θ : ℂ) * I by
        ring, exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      apply Complex.ext <;> simp [cos_ofReal_re, sin_ofReal_re, cos_ofReal_im, sin_ofReal_im]
  rw [hv, Int.cast_neg, Int.cast_one, neg_one_mul]

end PlaneDiagram

end Diagram
