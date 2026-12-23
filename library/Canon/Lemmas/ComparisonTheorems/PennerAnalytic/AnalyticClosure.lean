/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComparisonTheorems.PennerAnalytic.CurveLengths

/-!
# Real-analytic functions of lengths and of lambda lengths

A function on decorated Teichmüller space is real-analytic when it is locally an analytic function
of finitely many lengths of closed curves and horocycles.  These functions are closed under
analytic maps of finitely many variables, as finitely many finite lists of curves and punctures
form one.  Lambda lengths are such functions, and lengths are analytic in lambda lengths.  So the
real-analytic functions are the analytic functions of the lambda lengths of any one ideal
triangulation.

## Main statements

* `ComparisonTheorems.PennerAnalytic.isRealAnalytic_comp`: closure under analytic maps.
* `ComparisonTheorems.PennerAnalytic.isRealAnalytic_iff_exists_analyticOnNhd`: the analytic functions of
  lambda lengths.
-/

open Topology Filter Teichmuller Teichmuller.DecoratedSpace

namespace ComparisonTheorems.PennerAnalytic

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {j : S → Sbar} {g k : ℕ}
  {F K : Type*} [Fintype K]

omit [TopologicalSpace Sbar] in
/-- **An analytic function of finitely many real-analytic functions is real-analytic.** -/
theorem isRealAnalytic_comp {f : K → DecoratedSpace j → ℝ} (hf : ∀ i, IsRealAnalytic (f i))
    {H : (K → ℝ) → ℝ} (hH : ∀ x, AnalyticAt ℝ H fun i => f i x) :
    IsRealAnalytic fun x => H fun i => f i x := by
  intro x
  choose k m c q G hG hev using fun i => hf i x
  -- the curves and the punctures of all the functions in one list
  let c' : (Σ i, Fin (k i)) → C(Circle, S) := fun a => c a.1 a.2
  let q' : (Σ i, Fin (m i)) → Puncture j := fun b => q b.1 b.2
  let σ := Fintype.equivFin (Σ i, Fin (k i))
  let τ := Fintype.equivFin (Σ i, Fin (m i))
  let L : ∀ i, ((Fin _ → ℝ) × (Fin _ → ℝ)) →L[ℝ] (Fin (k i) → ℝ) × (Fin (m i) → ℝ) := fun i =>
    ((ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (σ ⟨i, a⟩)).comp
        (ContinuousLinearMap.fst ℝ _ _)).prod
      ((ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (τ ⟨i, b⟩)).comp
        (ContinuousLinearMap.snd ℝ _ _))
  have hL : ∀ i (y : DecoratedSpace j),
      L i (fun a => FiniteAreaSpace.lengthFunction (c' (σ.symm a)) y.forget,
        fun b => (y.horocycleLength (q' (τ.symm b)) : ℝ)) =
      (fun a => FiniteAreaSpace.lengthFunction (c i a) y.forget,
        fun b => (y.horocycleLength (q i b) : ℝ)) := fun i y =>
    Prod.ext (funext fun a => congrArg (fun d => FiniteAreaSpace.lengthFunction (c' d) y.forget)
        (σ.symm_apply_apply ⟨i, a⟩))
      (funext fun b => congrArg (fun d => (y.horocycleLength (q' d) : ℝ))
        (τ.symm_apply_apply ⟨i, b⟩))
  refine ⟨_, _, c' ∘ σ.symm, q' ∘ τ.symm, fun z => H fun i => G i (L i z), ?_, ?_⟩
  · refine AnalyticAt.comp_of_eq (g := H) (hH x) (AnalyticAt.pi fun i =>
      (AnalyticAt.comp_of_eq (hG i) ((L i).analyticAt _) (hL i x))) (funext fun i => ?_)
    exact (congrArg (G i) (hL i x)).trans (hev i).self_of_nhds.symm
  · filter_upwards [eventually_all.2 hev] with y hy
    exact congrArg H (funext fun i => (hy i).trans (congrArg (G i) (hL i y).symm))

/-- Lambda lengths are an open embedding in the space of all families of numbers. -/
theorem isOpenEmbedding_pennerCoordinate (hS : Surface.IsPuncturedSurface j g k)
    (T : Surface.IdealTriangulation S F K) :
    IsOpenEmbedding fun (x : DecoratedSpace j) e => pennerCoordinate x (T.edgeSet e) := by
  obtain ⟨-, -, -, Φ, hΦ⟩ := exists_homeomorph_lambdaLength (j := j) hS T
  have e : (fun (x : DecoratedSpace j) e => pennerCoordinate x (T.edgeSet e)) =
      Pi.map (fun _ => Subtype.val) ∘ Φ := funext fun x => funext fun e => (hΦ x e).symm
  rw [e]
  exact (IsOpenEmbedding.piMap fun _ => isOpen_Ioi.isOpenEmbedding_subtypeVal).comp
    Φ.isOpenEmbedding

/-- **The real-analytic functions are the analytic functions of lambda lengths.** -/
theorem isRealAnalytic_iff_exists_analyticOnNhd (hS : Surface.IsPuncturedSurface j g k)
    (T : Surface.IdealTriangulation S F K) (f : DecoratedSpace j → ℝ) :
    IsRealAnalytic f ↔ ∃ G : (K → ℝ) → ℝ, AnalyticOnNhd ℝ G {v | ∀ e, 0 < v e} ∧
      ∀ x, f x = G fun e => pennerCoordinate x (T.edgeSet e) := by
  obtain ⟨-, -, han, Φ, hΦ⟩ := exists_homeomorph_lambdaLength (j := j) hS T
  refine ⟨fun hf => ?_, ?_⟩
  · have hΛ := isOpenEmbedding_pennerCoordinate hS T
    refine ⟨Function.extend (fun x e => pennerCoordinate x (T.edgeSet e)) f 0, fun v hv => ?_,
      fun x => (hΛ.injective.extend_apply f 0 x).symm⟩
    obtain ⟨x, hx⟩ := Φ.surjective fun e => ⟨v e, hv e⟩
    obtain rfl : (fun e => pennerCoordinate x (T.edgeSet e)) = v := funext fun e =>
      (hΦ x e).symm.trans (congrArg (fun w => (w e : ℝ)) hx)
    obtain ⟨k, m, c, q, H, hH, hev⟩ := hf x
    choose A hA hAx using fun i => exists_analyticOnNhd_lengthFunction (j := j) hS T (c i)
    choose B hB hBx using fun i => exists_analyticOnNhd_horocycleLength (j := j) hS T (q i)
    have hH' : AnalyticAt ℝ (fun w => H (fun i => A i w, fun i => B i w))
        fun e => pennerCoordinate x (T.edgeSet e) :=
      AnalyticAt.comp_of_eq (g := H) hH
        ((AnalyticAt.pi fun i => hA i _ hv).prod (AnalyticAt.pi fun i => hB i _ hv))
        (by simp only [hAx, hBx])
    refine hH'.congr ?_
    rw [EventuallyEq, ← hΛ.map_nhds_eq, eventually_map]
    filter_upwards [hev] with y hy
    rw [hΛ.injective.extend_apply, hy]
    simp only [hAx, hBx]
  · rintro ⟨G, hG, hGx⟩
    rw [funext hGx]
    exact isRealAnalytic_comp (f := fun e x => pennerCoordinate x (T.edgeSet e)) han
      fun x => hG _ fun e => Real.exp_pos _

end ComparisonTheorems.PennerAnalytic
