/-
Isometries of hyperbolic 3-space are real analytic in the coordinates of the upper half-space.
-/
import Canon.Lemmas.Hyperbolic.IsometryClassification
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Complex.Basic

/-!
# Isometries of hyperbolic 3-space are real analytic

Hyperbolic 3-space is the set of the points `(z, t)` of `ℂ × ℝ` with `t > 0`.

* `ComparisonTheorems.CompleteStructure.exists_analyticAt_isometry`: every isometry of hyperbolic
  3-space is the restriction of a map of `ℂ × ℝ` to itself that is real analytic at the points of
  positive height.

An isometry is the Poincaré extension of a Möbius transformation, possibly composed with the
reflection `(z, t) ↦ (conj z, t)`, and both are given by formulas that are quotients of polynomials
in the real coordinates.
-/

open ComplexConjugate Matrix
open Hyperbolic Hyperbolic.UpperHalfSpace

namespace ComparisonTheorems.CompleteStructure

/-- The Poincaré extension of a Möbius transformation is, in the coordinates `(z, t)`, the
restriction of a map of `ℂ × ℝ` to itself that is real analytic at each point of positive
height. -/
theorem exists_analyticAt_moebius (A : SpecialLinearGroup (Fin 2) ℂ) :
    ∃ F : ℂ × ℝ → ℂ × ℝ, (∀ v : ℂ × ℝ, 0 < v.2 → AnalyticAt ℝ F v) ∧
      ∀ q : UpperHalfSpace, coords (moebius A q) = F (coords q) := by
  refine ⟨fun v =>
    (((A 0 0 * v.1 + A 0 1) * conj (A 1 0 * v.1 + A 1 1) + A 0 0 * conj (A 1 0) * (v.2 : ℂ) ^ 2) /
      ((Complex.normSq (A 1 0 * v.1 + A 1 1) + Complex.normSq (A 1 0) * v.2 ^ 2 : ℝ) : ℂ),
      v.2 / (Complex.normSq (A 1 0 * v.1 + A 1 1) + Complex.normSq (A 1 0) * v.2 ^ 2)),
    fun v hv => ?_, fun q => rfl⟩
  have hN : Complex.normSq (A 1 0 * v.1 + A 1 1) + Complex.normSq (A 1 0) * v.2 ^ 2 ≠ 0 :=
    (HalfSpaceAux.den_pos (HalfSpaceAux.det_entries A) v.1 hv).ne'
  have hconj : ∀ {f : ℂ × ℝ → ℂ}, AnalyticAt ℝ f v → AnalyticAt ℝ (fun x => conj (f x)) v :=
    fun hf => (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp hf
  have hreal : ∀ {f : ℂ × ℝ → ℝ}, AnalyticAt ℝ f v → AnalyticAt ℝ (fun x => (f x : ℂ)) v :=
    fun hf => (Complex.ofRealCLM.analyticAt _).comp hf
  have hnorm : ∀ {f : ℂ × ℝ → ℂ}, AnalyticAt ℝ f v →
      AnalyticAt ℝ (fun x => Complex.normSq (f x)) v := by
    intro f hf
    simp only [Complex.normSq_apply]
    have hre : AnalyticAt ℝ (fun x => (f x).re) v := (Complex.reCLM.analyticAt _).comp hf
    have him : AnalyticAt ℝ (fun x => (f x).im) v := (Complex.imCLM.analyticAt _).comp hf
    exact (hre.mul hre).add (him.mul him)
  have hz : AnalyticAt ℝ (fun x : ℂ × ℝ => x.1) v := analyticAt_fst
  have ht : AnalyticAt ℝ (fun x : ℂ × ℝ => x.2) v := analyticAt_snd
  have haff : ∀ a b : ℂ, AnalyticAt ℝ (fun x : ℂ × ℝ => a * x.1 + b) v := fun a b =>
    (analyticAt_const.mul hz).add analyticAt_const
  have hden : AnalyticAt ℝ (fun x : ℂ × ℝ =>
      Complex.normSq (A 1 0 * x.1 + A 1 1) + Complex.normSq (A 1 0) * x.2 ^ 2) v :=
    (hnorm (haff _ _)).add (analyticAt_const.mul (ht.pow 2))
  refine AnalyticAt.prod ?_ (ht.div hden hN)
  refine AnalyticAt.div ?_ (hreal hden) (Complex.ofReal_ne_zero.2 hN)
  exact ((haff _ _).mul (hconj (haff _ _))).add (analyticAt_const.mul ((hreal ht).pow 2))

/-- Every isometry of hyperbolic 3-space is, in the coordinates `(z, t)`, the restriction of a map
of `ℂ × ℝ` to itself that is real analytic at each point of positive height. -/
theorem exists_analyticAt_isometry (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    ∃ F : ℂ × ℝ → ℂ × ℝ, (∀ v : ℂ × ℝ, 0 < v.2 → AnalyticAt ℝ F v) ∧
      ∀ q : UpperHalfSpace, coords (g q) = F (coords q) := by
  obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection g
  · exact exists_analyticAt_moebius A
  · obtain ⟨F, hF, hA⟩ := exists_analyticAt_moebius A
    refine ⟨fun v => F (conj v.1, v.2), fun v hv => ?_, fun q => hA (reflection q)⟩
    have h : AnalyticAt ℝ (fun v : ℂ × ℝ => ((conj v.1, v.2) : ℂ × ℝ)) v :=
      ((Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp analyticAt_fst).prod analyticAt_snd
    exact AnalyticAt.fun_comp (hF (conj v.1, v.2) hv) h

end ComparisonTheorems.CompleteStructure
