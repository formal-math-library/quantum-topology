/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.WeilPetersson.Lengths
import Canon.Lemmas.Teichmuller.Penner.LambdaLaurent
import Canon.Teichmuller.LambdaLength

/-!
# Curve lengths and horocycle lengths are analytic in lambda lengths

The hyperbolic cosine of half the length of a closed curve is a Laurent polynomial in the lambda
lengths of an ideal triangulation.  The inverse of the hyperbolic cosine is analytic above `1`
only.  But a closed curve either has positive length at every decorated point or length zero at
every one, as a deck transformation is hyperbolic exactly when it fixes no cusp, which does not
depend on the metric.  So the length itself is analytic on the whole orthant.

## Main statements

* `ComparisonTheorems.PennerAnalytic.lengthFunction_pos_or_eq_zero`: the dichotomy.
* `ComparisonTheorems.PennerAnalytic.exists_analyticOnNhd_lengthFunction`: lengths of closed curves.
* `ComparisonTheorems.PennerAnalytic.exists_analyticOnNhd_horocycleLength`: lengths of horocycles.
-/

open UpperHalfPlane Topology Filter FareySet FareySet.IdealTriangulation Teichmuller

noncomputable section

namespace ComparisonTheorems.PennerAnalytic

/-- A Laurent polynomial is analytic on the positive orthant. -/
theorem analyticOnNhd_of_isLaurent {K : Type*} [Fintype K] {f : (K → ℝ) → ℝ} (hf : IsLaurent f) :
    AnalyticOnNhd ℝ f {y | ∀ e, 0 < y e} := by
  obtain ⟨m, P, hP⟩ := hf
  have hopen : IsOpen {y : K → ℝ | ∀ e, 0 < y e} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun e => isOpen_lt continuous_const (continuous_apply e)
  have hne : ∀ y ∈ {y : K → ℝ | ∀ e, 0 < y e}, ∏ e, y e ^ m e ≠ 0 := fun y hy =>
    (Finset.prod_pos fun e _ => pow_pos (hy e) _).ne'
  have hprod : AnalyticOnNhd ℝ (fun y : K → ℝ => ∏ e, y e ^ m e) {y | ∀ e, 0 < y e} :=
    Finset.analyticOnNhd_fun_prod _ fun e _ =>
      ((ContinuousLinearMap.proj e : (K → ℝ) →L[ℝ] ℝ).analyticOnNhd _).pow _
  refine ((AnalyticOnNhd.eval_mvPolynomial P).mono (Set.subset_univ _) |>.div hprod hne).congr
    hopen fun y hy => ?_
  exact ((eq_div_iff (hne y hy)).2 (hP y hy)).symm

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {j : S → Sbar} {g k : ℕ}
  {F K : Type*}

/-- **A closed curve has positive length at every decorated point or at none.** -/
theorem lengthFunction_pos_or_eq_zero (hS : Surface.IsPuncturedSurface j g k)
    (T : Surface.IdealTriangulation S F K) (c : C(Circle, S)) :
    (∀ x : DecoratedSpace j, 0 < FiniteAreaSpace.lengthFunction c x.forget) ∨
      ∀ x : DecoratedSpace j, FiniteAreaSpace.lengthFunction c x.forget = 0 := by
  have : Finite K := T.finite_edges
  have := Fintype.ofFinite K
  have : ConnectedSpace S := hS.isOfType.connectedSpace
  have : T2Space S := hS.isOfType.t2Space
  obtain ⟨G', C', X', _, _, _, _, _, _, p', cusp', U, m, T₁, π', -, hπ, hL, hedge⟩ :=
    exists_isLiftOfSide_hasFaceLifts T
  obtain ⟨B⟩ := Developing.nonempty_baseFace (T := U)
  have := U.isFareyAction
  obtain ⟨ρ, hdet, -, hsgn⟩ := Penner.exists_holonomy B fun a b h => by
    obtain ⟨i, hi⟩ := U.isEdge_iff_exists.1 h
    exact U.isInnerEdge_of_isOfType hS.isOfType i a b hi
  obtain ⟨l, a, hl, ha⟩ := U.isQuotientCoveringMap.exists_deck_of_closedCurve c
  have hlen : ∀ x : DecoratedSpace j, ∃ y : K → ℝ, FiniteAreaSpace.lengthFunction c x.forget =
      2 * Real.arcosh (max 1 (|ρ a y 0 0 + ρ a y 1 1| / 2)) := fun x => by
    let y : K → ℝ := fun e => DecoratedSpace.signedLength x (T₁.edgeSet e) / 2
    obtain ⟨Φ, hx⟩ := exists_isVectorModel_of_lambdaLength hS U hπ hL B
      (lam := fun e => ⟨Real.exp (y e), Real.exp_pos _⟩) (x := x) fun e => rfl
    exact ⟨y, hx.lengthFunction_eq hl ha (Penner.mobVec_holonomy hdet hsgn a y)⟩
  have hiff := FurtherNotions.WeilPetersson.two_lt_abs_trace_iff hdet hsgn hS hπ hL (a := a)
  by_cases h : ∀ d : C', a • d ≠ d
  · refine Or.inl fun x => ?_
    obtain ⟨y, hy⟩ := hlen x
    rw [hy]
    exact mul_pos two_pos (Real.arcosh_pos (lt_max_of_lt_right (by linarith [(hiff y).2 h])))
  · refine Or.inr fun x => ?_
    obtain ⟨y, hy⟩ := hlen x
    have hle : |ρ a y 0 0 + ρ a y 1 1| ≤ 2 := not_lt.1 fun h' => h ((hiff y).1 h')
    rw [hy, max_eq_left (by linarith), Real.arcosh_zero, mul_zero]

variable [Fintype K]

/-- **The length of a closed curve is an analytic function of the lambda lengths.** -/
theorem exists_analyticOnNhd_lengthFunction (hS : Surface.IsPuncturedSurface j g k)
    (T : Surface.IdealTriangulation S F K) (c : C(Circle, S)) :
    ∃ G : (K → ℝ) → ℝ, AnalyticOnNhd ℝ G {y | ∀ e, 0 < y e} ∧ ∀ x : DecoratedSpace j,
      FiniteAreaSpace.lengthFunction c x.forget =
        G fun e => DecoratedSpace.pennerCoordinate x (T.edgeSet e) := by
  rcases lengthFunction_pos_or_eq_zero hS T c with hpos | hzero
  · obtain ⟨t, ht, hx⟩ := DecoratedSpace.exists_isLaurent_two_cosh_lengthFunction hS T c
    obtain ⟨-, -, -, Φ, hΦ⟩ := exists_homeomorph_lambdaLength hS T
    refine ⟨fun y => 2 * Real.arcosh (t y / 2), fun y hy => ?_, fun x => ?_⟩
    · obtain ⟨x, hxy⟩ := Φ.surjective fun e => ⟨y e, hy e⟩
      have hy' : (fun e => Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2)) = y :=
        funext fun e => by rw [← hΦ, hxy]
      have h1 : 1 < t y / 2 := by
        rw [← hy', ← hx x, mul_div_cancel_left₀ _ two_ne_zero]
        exact Real.one_lt_cosh.2 (half_pos (hpos x)).ne'
      exact analyticAt_const.mul ((Real.analyticAt_arcosh h1).comp_of_eq
        ((analyticOnNhd_of_isLaurent ht y hy).div analyticAt_const two_ne_zero) rfl)
    · show _ = 2 * Real.arcosh (t (fun e => Real.exp _) / 2)
      rw [← hx x, mul_div_cancel_left₀ _ two_ne_zero,
        Real.arcosh_cosh (half_pos (hpos x)).le, mul_div_cancel₀ _ two_ne_zero]
  · exact ⟨fun _ => 0, analyticOnNhd_const, hzero⟩

/-- **The length of a horocycle is an analytic function of the lambda lengths.** -/
theorem exists_analyticOnNhd_horocycleLength (hS : Surface.IsPuncturedSurface j g k)
    (T : Surface.IdealTriangulation S F K) (q : Puncture j) :
    ∃ G : (K → ℝ) → ℝ, AnalyticOnNhd ℝ G {y | ∀ e, 0 < y e} ∧ ∀ x : DecoratedSpace j,
      (x.horocycleLength q : ℝ) = G fun e => DecoratedSpace.pennerCoordinate x (T.edgeSet e) := by
  obtain ⟨t, ht, hx⟩ := DecoratedSpace.exists_isLaurent_horocycleLength hS T q
  exact ⟨t, analyticOnNhd_of_isLaurent ht, hx⟩

end ComparisonTheorems.PennerAnalytic
