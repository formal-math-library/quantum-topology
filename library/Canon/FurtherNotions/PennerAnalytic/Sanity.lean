/-
Tests for real-analytic functions in Penner's coordinates.
-/
import Canon.Lemmas.ComparisonTheorems.PennerAnalytic.AnalyticClosure
import Canon.Lemmas.ComparisonTheorems.PennerAnalytic.TorusLengths
import Canon.Lemmas.Teichmuller.Penner.PtolemyRelation
import Canon.FurtherNotions.PennerAnalytic
import Canon.Teichmuller.MondelloBracket
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-!
# Tests of real-analytic functions in Penner's coordinates

For every homeomorphism `Λ` onto the orthant with the lambda lengths as components, the analytic
functions `f` are those with `f ∘ Λ⁻¹` analytic.  They do not depend on the triangulation, the
factor `√2` in the lambda lengths makes no difference, analyticity is local, analytic expressions in
analytic functions are analytic, and two analytic functions that agree near a point are equal.  The
lambda length of the diagonal after a flip is analytic by the Ptolemy formula.

On the once-punctured torus with the lambda lengths `a`, `b`, `c` the length of the horocycle is
`2 (a² + b² + c²) / (a b c)` and that of the meridian is `2 arcosh ((a² + b² + c²) / (2 b c))`; both
are analytic.  The distance of `a` from a positive number is not, nor is a smooth step along the
signed length.
-/

namespace ComparisonTheorems.PennerAnalytic

open Topology Filter Teichmuller DecoratedSpace Published2.Penner
open Surface.IdealTriangulation (puncturedTorus)

section Properties

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
  {F E F' E' : Type*} [Fintype E] [Fintype E']

/-- **The source's form.**  If `Λ` is a homeomorphism onto the orthant with the lambda lengths of
`T` as components, then `f` is analytic exactly when `f ∘ Λ⁻¹` is: `G` is any function with these
values on the orthant. -/
theorem isRealAnalyticIn_iff_comp_symm {T : Surface.IdealTriangulation S F E}
    (Λ : DecoratedSpace ι ≃ₜ (E → {r : ℝ // 0 < r}))
    (hΛ : ∀ x e, (Λ x e : ℝ) = pennerCoordinate x (T.edgeSet e)) (f : DecoratedSpace ι → ℝ)
    (G : (E → ℝ) → ℝ) (hG : ∀ v : E → {r : ℝ // 0 < r}, G (fun e => v e) = f (Λ.symm v)) :
    IsRealAnalyticIn T f ↔ AnalyticOnNhd ℝ G {v | ∀ e, 0 < v e} := by
  constructor
  · rintro ⟨H, hH, hf⟩
    refine hH.congr isOpen_orthant fun v hv => ?_
    have h := hG fun e => ⟨v e, hv e⟩
    rw [hf] at h
    simpa [← hΛ] using h.symm
  · refine fun h => ⟨G, h, fun x => ?_⟩
    simpa [← hΛ] using (hG (Λ x)).symm

/-- Which functions are analytic does not depend on the triangulation. -/
theorem isRealAnalyticIn_iff_of_triangulation (hS : Surface.IsPuncturedSurface ι g n)
    (T : Surface.IdealTriangulation S F E) (T' : Surface.IdealTriangulation S F' E')
    (f : DecoratedSpace ι → ℝ) : IsRealAnalyticIn T f ↔ IsRealAnalyticIn T' f :=
  (isRealAnalytic_iff_exists_analyticOnNhd hS T f).symm.trans
    (isRealAnalytic_iff_exists_analyticOnNhd hS T' f)

/-- Analyticity is local: near each point an analytic function of the lambda lengths is enough. -/
theorem isRealAnalyticIn_iff_forall_analyticAt (hS : Surface.IsPuncturedSurface ι g n)
    (T : Surface.IdealTriangulation S F E) (f : DecoratedSpace ι → ℝ) :
    IsRealAnalyticIn T f ↔ ∀ x, ∃ G : (E → ℝ) → ℝ,
      AnalyticAt ℝ G (fun e => pennerCoordinate x (T.edgeSet e)) ∧
        ∀ᶠ y in 𝓝 x, f y = G fun e => pennerCoordinate y (T.edgeSet e) := by
  constructor
  · rintro ⟨G, hG, hf⟩ x
    exact ⟨G, hG _ fun e => Real.exp_pos _, Eventually.of_forall hf⟩
  · intro h
    have hΛ := isOpenEmbedding_pennerCoordinate (j := ι) hS T
    refine ⟨Function.extend (fun x e => pennerCoordinate x (T.edgeSet e)) f 0, fun v hv => ?_,
      fun x => (hΛ.injective.extend_apply f 0 x).symm⟩
    obtain ⟨x, rfl⟩ := exists_pennerCoordinate_eq hS T hv
    obtain ⟨G, hG, hf⟩ := h x
    refine hG.congr ?_
    rw [← hΛ.map_nhds_eq]
    exact hf.mono fun y hy => hy.symm.trans (hΛ.injective.extend_apply f 0 y).symm

/-- The lambda lengths with the factor `√2` give the same functions. -/
theorem isRealAnalyticIn_iff_lambdaLength (T : Surface.IdealTriangulation S F E)
    (f : DecoratedSpace ι → ℝ) :
    IsRealAnalyticIn T f ↔ ∃ G : (E → ℝ) → ℝ, AnalyticOnNhd ℝ G {v | ∀ e, 0 < v e} ∧
      ∀ x, f x = G fun e => lambdaLength x (T.edgeSet e) := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hc : ∀ (r : ℝ) {G : (E → ℝ) → ℝ}, 0 < r → AnalyticOnNhd ℝ G {v | ∀ e, 0 < v e} →
      AnalyticOnNhd ℝ (fun v => G (r • v)) {v | ∀ e, 0 < v e} := fun r G hr hG v hv =>
    AnalyticAt.comp_of_eq (hG (r • v) fun e => mul_pos hr (hv e))
      (analyticAt_id.const_smul (c := r)) rfl
  constructor
  · rintro ⟨G, hG, hf⟩
    refine ⟨fun v => G ((√2)⁻¹ • v), hc _ (inv_pos.2 h2) hG, fun x => (hf x).trans ?_⟩
    refine congrArg G (funext fun e => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, lambdaLength, pennerCoordinate]
    rw [inv_mul_cancel_left₀ h2.ne']
  · rintro ⟨G, hG, hf⟩
    exact ⟨fun v => G (√2 • v), hc _ h2 hG, hf⟩

/-- An analytic function of finitely many analytic functions is analytic. -/
theorem isRealAnalyticIn_comp (hS : Surface.IsPuncturedSurface ι g n)
    (T : Surface.IdealTriangulation S F E) {f : E' → DecoratedSpace ι → ℝ}
    (hf : ∀ i, IsRealAnalyticIn T (f i)) {H : (E' → ℝ) → ℝ}
    (hH : ∀ x, AnalyticAt ℝ H fun i => f i x) : IsRealAnalyticIn T fun x => H fun i => f i x := by
  choose G hG hGf using hf
  refine ⟨fun v => H fun i => G i v, fun v hv => ?_, fun x => by simp only [hGf]⟩
  obtain ⟨x, rfl⟩ := exists_pennerCoordinate_eq hS T hv
  exact AnalyticAt.comp_of_eq (hH x) (AnalyticAt.pi fun i => hG i _ hv)
    (funext fun i => (hGf i x).symm)

/-- **The identity theorem.**  Two analytic functions that agree near one point are equal. -/
theorem IsRealAnalyticIn.eq_of_eventuallyEq (hS : Surface.IsPuncturedSurface ι g n)
    {T : Surface.IdealTriangulation S F E} {f f' : DecoratedSpace ι → ℝ}
    (hf : IsRealAnalyticIn T f) (hf' : IsRealAnalyticIn T f') {x : DecoratedSpace ι}
    (h : f =ᶠ[𝓝 x] f') : f = f' := by
  obtain ⟨G, hG, eG⟩ := hf
  obtain ⟨G', hG', eG'⟩ := hf'
  have hconv : Convex ℝ {v : E → ℝ | ∀ e, 0 < v e} := by
    simp only [Set.ofPred_forall]
    exact convex_iInter fun e => convex_halfSpace_gt (LinearMap.isLinear (LinearMap.proj e)) 0
  have hx : ∀ (y : DecoratedSpace ι) e, 0 < pennerCoordinate y (T.edgeSet e) := fun _ _ =>
    Real.exp_pos _
  have key := hG.eqOn_of_preconnected_of_eventuallyEq hG' hconv.isPreconnected (hx x) (by
    rw [← (isOpenEmbedding_pennerCoordinate (j := ι) hS T).map_nhds_eq]
    exact h.mono fun y hy => (eG y).symm.trans (hy.trans (eG' y)))
  exact funext fun y => (eG y).trans ((key (hx y)).trans (eG' y).symm)

/-- These are the real-analytic functions of the lengths of curves and horocycles. -/
theorem isRealAnalyticIn_iff_isRealAnalytic (hS : Surface.IsPuncturedSurface ι g n)
    (T : Surface.IdealTriangulation S F E) (f : DecoratedSpace ι → ℝ) :
    IsRealAnalyticIn T f ↔ IsRealAnalytic f :=
  (isRealAnalytic_iff_exists_analyticOnNhd hS T f).symm

/-- Analytic functions are smooth. -/
theorem IsRealAnalyticIn.isSmooth (hS : Surface.IsPuncturedSurface ι g n)
    {T : Surface.IdealTriangulation S F E} {f : DecoratedSpace ι → ℝ} (hf : IsRealAnalyticIn T f) :
    IsSmooth fun x => (f x : ℂ) := by
  intro F' E' _ T'
  obtain ⟨G, hG, eG⟩ := (isRealAnalyticIn_iff_of_triangulation hS T T' f).1 hf
  exact ⟨fun v => (G v : ℂ), Complex.ofRealCLM.contDiff.comp_contDiffOn fun v hv =>
    (hG v hv).contDiffAt.contDiffWithinAt, fun x => congrArg _ (eG x)⟩

/-- **The Ptolemy formula.**  The lambda length of the diagonal after a flip, `(a c + b d) / e`, is
analytic. -/
theorem isRealAnalyticIn_flip [DecidableEq F] (hS : Surface.IsPuncturedSurface ι g n)
    (T T' : Surface.IdealTriangulation S F E) {f₁ f₂ : F} {k₁ k₂ : Fin 3} (hne : f₁ ≠ f₂)
    (hflip : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) :
    IsRealAnalyticIn T fun x : DecoratedSpace ι =>
      pennerCoordinate x (T'.edgeSet (T.side f₁ k₁)) := by
  refine ⟨fun v => (v (T.side f₁ (k₁ + 1)) * v (T.side f₂ (k₂ + 1)) +
    v (T.side f₁ (k₁ + 2)) * v (T.side f₂ (k₂ + 2))) / v (T.side f₁ k₁), fun v hv => ?_,
    fun x => (eq_div_iff (Real.exp_pos _).ne').2 ?_⟩
  · have h := fun e => analyticAt_coordinate e v
    exact (((h _).mul (h _)).add ((h _).mul (h _))).div (h _) (hv _).ne'
  · have h2 : √2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
    refine mul_left_cancel₀ h2 (mul_left_cancel₀ h2 ?_)
    simp only [pennerCoordinate]
    linear_combination (ptolemy_of_isDiagonalExchange hS T T' hne hflip x).1

/-- Without decorated metrics every function is analytic. -/
theorem isRealAnalyticIn_of_isEmpty [IsEmpty (DecoratedSpace ι)]
    (T : Surface.IdealTriangulation S F E) (f : DecoratedSpace ι → ℝ) : IsRealAnalyticIn T f :=
  ⟨fun _ => 0, analyticOnNhd_const, fun x => isEmptyElim x⟩

end Properties

section Torus

/-- The length of the horocycle, `2 (a² + b² + c²) / (a b c)`, is analytic. -/
theorem isRealAnalyticIn_horocycleLength_torus (q : Puncture torusInclusion) :
    IsRealAnalyticIn puncturedTorus fun x : DecoratedSpace torusInclusion =>
      (x.horocycleLength q : ℝ) := by
  refine ⟨fun v => 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) / (v 0 * v 1 * v 2), fun v hv => ?_,
    horocycleLength_torus q⟩
  have h := fun e => analyticAt_coordinate e v
  exact (analyticAt_const.mul ((((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2))).div
    (((h 0).mul (h 1)).mul (h 2)) (mul_pos (mul_pos (hv 0) (hv 1)) (hv 2)).ne'

/-- The length of the meridian, `2 arcosh ((a² + b² + c²) / (2 b c))`, is analytic. -/
theorem isRealAnalyticIn_lengthFunction_meridian :
    IsRealAnalyticIn puncturedTorus fun x : DecoratedSpace torusInclusion =>
      FiniteAreaSpace.lengthFunction meridian x.forget := by
  refine ⟨FurtherTheory.torusLength, fun v hv => ?_, fun x =>
    FurtherTheory.lengthFunction_meridian isPuncturedSurface_torusInclusion (fun _ => rfl) x⟩
  have h := fun e => analyticAt_coordinate e v
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  have hlt : 1 < (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) / (2 * (v 1 * v 2)) := by
    rw [one_lt_div (by positivity)]
    nlinarith [sq_nonneg (v 1 - v 2), pow_pos h0 2]
  exact analyticAt_const.mul (AnalyticAt.comp_of_eq (g := Real.arcosh) (Real.analyticAt_arcosh hlt)
    (((((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2)).div (analyticAt_const.mul
      ((h 1).mul (h 2))) (mul_pos two_pos (mul_pos h1 h2)).ne') rfl)

/-- The signed length of an arc, twice the logarithm of a coordinate, is analytic. -/
theorem isRealAnalyticIn_signedLength_torus (e : Fin 3) :
    IsRealAnalyticIn puncturedTorus fun x : DecoratedSpace torusInclusion =>
      signedLength x (puncturedTorus.edgeSet e) :=
  ⟨fun v => 2 * Real.log (v e), fun v hv =>
    analyticAt_const.mul (AnalyticAt.comp_of_eq (g := Real.log) (analyticAt_log (hv e))
      (analyticAt_coordinate e v) rfl), fun x => by
      simp only [pennerCoordinate, Real.log_exp]
      ring⟩

/-- The distance of a lambda length from a positive number is not analytic. -/
theorem not_isRealAnalyticIn_abs_sub {a : ℝ} (ha : 0 < a) :
    ¬ IsRealAnalyticIn puncturedTorus fun x : DecoratedSpace torusInclusion =>
      |pennerCoordinate x (puncturedTorus.edgeSet 0) - a| := by
  intro h
  have hS := isPuncturedSurface_torusInclusion
  obtain ⟨x, hx⟩ := exists_pennerCoordinate_torus_eq (y := fun _ => a + 1) fun _ => by positivity
  obtain ⟨y, hy⟩ := exists_pennerCoordinate_torus_eq (y := fun _ => a / 2) fun _ => by positivity
  have hcont := (continuous_apply (0 : Fin 3)).comp
    (isOpenEmbedding_pennerCoordinate hS puncturedTorus).continuous
  have hsub : IsRealAnalyticIn puncturedTorus fun x : DecoratedSpace torusInclusion =>
      pennerCoordinate x (puncturedTorus.edgeSet 0) - a :=
    ⟨fun v => v 0 - a, fun v _ => (analyticAt_coordinate 0 v).sub analyticAt_const, fun _ => rfl⟩
  have hev : ∀ᶠ z in 𝓝 x, a < pennerCoordinate z (puncturedTorus.edgeSet 0) :=
    hcont.continuousAt.eventually_const_lt ((lt_add_one a).trans_eq (hx 0).symm)
  have e := congrFun (h.eq_of_eventuallyEq hS hsub
    (hev.mono fun z hz => abs_of_pos (sub_pos.2 hz))) y
  simp only [hy] at e
  rw [abs_of_neg (by linarith)] at e
  linarith

/-- A smooth step along a signed length is not analytic. -/
theorem not_isRealAnalyticIn_smoothTransition :
    ¬ IsRealAnalyticIn puncturedTorus fun x : DecoratedSpace torusInclusion =>
      Real.smoothTransition (signedLength x (puncturedTorus.edgeSet 0)) := by
  intro h
  have hS := isPuncturedSurface_torusInclusion
  obtain ⟨x, hx⟩ := exists_pennerCoordinate_torus_eq (y := fun _ => Real.exp (-1)) fun _ =>
    Real.exp_pos _
  obtain ⟨y, hy⟩ := exists_pennerCoordinate_torus_eq (y := fun _ => Real.exp 1) fun _ =>
    Real.exp_pos _
  have hlog : ∀ z : DecoratedSpace torusInclusion, signedLength z (puncturedTorus.edgeSet 0) =
      2 * Real.log (pennerCoordinate z (puncturedTorus.edgeSet 0)) := fun z => by
    rw [pennerCoordinate, Real.log_exp]
    ring
  have hcont := (continuous_apply (0 : Fin 3)).comp
    (isOpenEmbedding_pennerCoordinate hS puncturedTorus).continuous
  have hzero : IsRealAnalyticIn puncturedTorus fun _ : DecoratedSpace torusInclusion => (0 : ℝ) :=
    ⟨fun _ => 0, analyticOnNhd_const, fun _ => rfl⟩
  have hev : ∀ᶠ z in 𝓝 x, pennerCoordinate z (puncturedTorus.edgeSet 0) < 1 :=
    hcont.continuousAt.eventually_lt_const
      ((hx 0).trans_lt (Real.exp_lt_one_iff.2 (by norm_num)))
  have e := congrFun (h.eq_of_eventuallyEq hS hzero (hev.mono fun z hz =>
    Real.smoothTransition.zero_of_nonpos (by
      have h1 := Real.log_nonpos (x := pennerCoordinate z _) (Real.exp_pos _).le hz.le
      rw [hlog]
      linarith))) y
  simp only [hlog, hy, Real.log_exp] at e
  rw [Real.smoothTransition.one_of_one_le (by norm_num)] at e
  exact one_ne_zero e

end Torus

end ComparisonTheorems.PennerAnalytic
