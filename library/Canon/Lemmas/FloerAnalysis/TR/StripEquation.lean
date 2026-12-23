/-
The equation of a disc near a reference map, as a map between Banach spaces.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Lemmas.FloerAnalysis.CR.Space
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The equation of a strip in a chart

In a chart along a reference map of the strip a disc becomes a section `ξ` with values in `ℂ^d`,
real on the two edges, and the holomorphic equation becomes
`∂ξ/∂s + a (x, c, ξ) ∂ξ/∂t + b (x, c, ξ) = 0`, where `c` is a parameter of the almost complex
structures.  The coefficients do not depend on `t` beyond a time `R`, and there `b` vanishes at
`ξ = 0`.  This file is the bookkeeping for that expression on maps of class `W^{1,p}`.

## Main definitions

* `FloerAnalysis.TR.jetExpr a b`: the expression, as a function of the point and of the jet.
* `FloerAnalysis.TR.IsSmoothStripCoeff U ρ R a b`, `FloerAnalysis.TR.IsStripCoeff U ρ R a b`: the
  hypotheses on the coefficients, those for smoothness and with ellipticity.
* `FloerAnalysis.TR.stripMap a b`: the map `(c, ξ) ↦ ∂ξ/∂s + a ∂ξ/∂t + b` into `L^p`.
* `FloerAnalysis.TR.stripDomain U ρ`: the parameters in `U` with sections of values in the ball.
* `FloerAnalysis.TR.IsRegularZero a b z`: a zero at which the derivative in the section is onto.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Set Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis.TR

variable {d : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

variable (d P) in
/-- Coefficients of first order: a point of the strip, a parameter and a value give an
endomorphism. -/
abbrev LeadCoeff : Type _ :=
  ℝ × ℝ → P × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)

variable (d P) in
/-- Coefficients of order zero: a point of the strip, a parameter and a value give a vector. -/
abbrev ZeroCoeff : Type _ :=
  ℝ × ℝ → P × (Fin d → ℂ) → (Fin d → ℂ)

/-- One-jets `(u, ∂u/∂s, ∂u/∂t)`. -/
abbrev Jet (d : ℕ) : Type := (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)

/-- The expression `∂u/∂s + a (x, c, u) ∂u/∂t + b (x, c, u)` at a point, as a function of the
parameter and the jet. -/
def jetExpr (a : LeadCoeff d P) (b : ZeroCoeff d P) (x : ℝ × ℝ) (z : P × Jet d) : Fin d → ℂ :=
  z.2.2.1 + a x (z.1, z.2.1) z.2.2.2 + b x (z.1, z.2.1)

/-- The hypotheses on coefficients with parameters in `U`, values in the ball of radius `ρ`,
under which the equation is smooth: smooth up to the edges, nothing depends on `t` beyond `R`,
and there `b` vanishes at the zero section. -/
structure IsSmoothStripCoeff (U : Set P) (ρ R : ℝ) (a : LeadCoeff d P) (b : ZeroCoeff d P) :
    Prop where
  isOpen : IsOpen U
  radius_pos : 0 < ρ
  contDiffOn_lead : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => a q.1 q.2)
    (strip ×ˢ U ×ˢ ball 0 ρ)
  contDiffOn_zero : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => b q.1 q.2)
    (strip ×ˢ U ×ˢ ball 0 ρ)
  static_pos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≥ R, ∀ z ∈ U ×ˢ ball 0 ρ,
    a (s, t) z = a (s, R) z ∧ b (s, t) z = b (s, R) z
  static_neg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R, ∀ z ∈ U ×ˢ ball 0 ρ,
    a (s, t) z = a (s, -R) z ∧ b (s, t) z = b (s, -R) z
  end_zero : ∀ x ∈ strip, R ≤ |x.2| → ∀ c ∈ U, b x (c, 0) = 0

/-- The hypotheses of `IsSmoothStripCoeff` for an elliptic equation with totally real conditions:
in addition `a` squares to `-1` and leaves no real vector real on the edges. -/
structure IsStripCoeff (U : Set P) (ρ R : ℝ) (a : LeadCoeff d P) (b : ZeroCoeff d P) : Prop
    extends IsSmoothStripCoeff U ρ R a b where
  sq_lead : ∀ x ∈ strip, ∀ z ∈ U ×ˢ ball 0 ρ, ∀ w, a x z (a x z w) = -w
  totallyReal : ∀ x ∈ strip, x.1 = 0 ∨ x.1 = 1 → ∀ z ∈ U ×ˢ ball 0 ρ, z.2 ∈ realVectors d →
    ∀ w ∈ realVectors d, a x z w ∈ realVectors d → w = 0

/-- The sections: maps of class `W^{1,p}` on the strip with real values on both edges. -/
abbrev StripSections (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The parameters in `U` together with the sections whose values stay in a closed ball of
radius less than `ρ`. -/
def stripDomain (U : Set P) (ρ : ℝ) : Set (P × StripSections d p) :=
  {z | z.1 ∈ U ∧ ∃ r < ρ, ∀ x, ‖CR.rep z.2 x‖ ≤ r}

open Classical in
/-- The equation as a map into `L^p`; zero where the expression is not in `L^p`. -/
def stripMap (a : LeadCoeff d P) (b : ZeroCoeff d P) (z : P × StripSections d p) :
    Lp (Fin d → ℂ) p (volume.restrict strip) :=
  if h : MemLp (fun x => jetExpr a b x (z.1, CR.jet z.2 x)) p (volume.restrict strip) then
    h.toLp _
  else 0

/-- A point at which the equation holds and its derivative in the section is onto. -/
def IsRegularZero (a : LeadCoeff d P) (b : ZeroCoeff d P) (z : P × StripSections d p) : Prop :=
  stripMap a b z = 0 ∧ Function.Surjective
    ((fderiv ℝ (stripMap a b) z).comp (ContinuousLinearMap.inr ℝ P (StripSections d p)))

/-- A function on the strip times a compact set, continuous there and independent of `t` beyond
`R` on either side, is bounded. -/
theorem exists_bound_of_static {Z F : Type*} [TopologicalSpace Z] [NormedAddCommGroup F]
    {K : Set Z} (hK : IsCompact K) {R : ℝ} {f : ℝ × ℝ → Z → F}
    (hf : ContinuousOn (fun q : (ℝ × ℝ) × Z => f q.1 q.2) (strip ×ˢ K))
    (hp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≥ R, ∀ z ∈ K, f (s, t) z = f (s, R) z)
    (hn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R, ∀ z ∈ K, f (s, t) z = f (s, -R) z) :
    ∃ C, ∀ x ∈ strip, ∀ z ∈ K, ‖f x z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := -|R|) (b := |R|))).prod hK).exists_bound_of_continuousOn
    (hf.mono fun q hq => ⟨⟨hq.1.1, trivial⟩, hq.2⟩)
  refine ⟨C, fun x hx z hz => ?_⟩
  obtain ⟨s, t⟩ := x
  have hs : s ∈ Icc (0 : ℝ) 1 := hx.1
  rcases le_or_gt R t with ht | ht
  · rw [hp s hs t ht z hz]
    exact hC ((s, R), z) ⟨⟨hs, abs_le.1 le_rfl⟩, hz⟩
  rcases le_or_gt t (-R) with ht' | ht'
  · rw [hn s hs t ht' z hz]
    exact hC ((s, -R), z) ⟨⟨hs, abs_le.1 (abs_neg R).le⟩, hz⟩
  · have hR : 0 ≤ R := by linarith
    exact hC ((s, t), z) ⟨⟨hs, by rw [abs_of_nonneg hR]; exact ⟨ht'.le, ht.le⟩⟩, hz⟩

namespace IsStripCoeff

variable {U : Set P} {ρ R : ℝ} {a : LeadCoeff d P} {b : ZeroCoeff d P}
  (h : IsStripCoeff U ρ R a b)

include h

/-- The leading coefficient is continuous up to the edges. -/
theorem continuousOn_lead :
    ContinuousOn (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => a q.1 q.2) (strip ×ˢ U ×ˢ ball 0 ρ) :=
  h.contDiffOn_lead.continuousOn

/-- The coefficient of order zero is continuous up to the edges. -/
theorem continuousOn_zero :
    ContinuousOn (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => b q.1 q.2) (strip ×ˢ U ×ˢ ball 0 ρ) :=
  h.contDiffOn_zero.continuousOn

/-- On compact sets of parameters and values the coefficients are bounded on the whole strip. -/
theorem exists_bound {K : Set (P × (Fin d → ℂ))} (hK : IsCompact K) (hsub : K ⊆ U ×ˢ ball 0 ρ) :
    ∃ C, ∀ x ∈ strip, ∀ z ∈ K, ‖a x z‖ ≤ C ∧ ‖b x z‖ ≤ C := by
  obtain ⟨C₁, h₁⟩ := exists_bound_of_static hK
    (h.continuousOn_lead.mono (Set.prod_mono le_rfl hsub))
    (fun s hs t ht z hz => (h.static_pos s hs t ht z (hsub hz)).1)
    (fun s hs t ht z hz => (h.static_neg s hs t ht z (hsub hz)).1)
  obtain ⟨C₂, h₂⟩ := exists_bound_of_static hK
    (h.continuousOn_zero.mono (Set.prod_mono le_rfl hsub))
    (fun s hs t ht z hz => (h.static_pos s hs t ht z (hsub hz)).2)
    (fun s hs t ht z hz => (h.static_neg s hs t ht z (hsub hz)).2)
  exact ⟨max C₁ C₂, fun x hx z hz =>
    ⟨(h₁ x hx z hz).trans (le_max_left _ _), (h₂ x hx z hz).trans (le_max_right _ _)⟩⟩

end IsStripCoeff

end FloerAnalysis.TR
