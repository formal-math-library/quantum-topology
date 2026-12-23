/-
Borders of the two pieces as blocks of borders of the glued triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.PatchSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceTarget

/-!
# Blocks of borders at an outer end of the triangle

A border of the triangle whose right-hand sides are small late in the end and whose evaluations
are not there is a block of the patching at that end, and so is a border of the strip read at that
end, up to an error that tends to zero as the neck grows.

## Main results

* `FarFloer.Signs.isBorderBlock_triangle`: the triangle.
* `FarFloer.Signs.exists_isBorderBlock_side`: the strip.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip stripTargets stripShift stripForms)
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleForms triangleTargets)
open scoped ENNReal

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {σ : ℤˣ} {U T : ℝ}

/-- The ratio of scales is one at no translation. -/
theorem scaleRatio_zero (C : Finset ℝ) (x : ℝ × ℝ) : Punctured.scaleRatio C C 0 x = 1 := by
  simp [Punctured.scaleRatio, moveTime, (scale_spec C x).2.2]

/-- Near the time `2 σ U` one is past the window. -/
theorem lt_mul_of_abs_sub_le (hT : 0 < T) {t : ℝ} (ht : |t - sideShift σ U| ≤ T / 4) :
    2 * U - T / 2 < ((σ : ℤ) : ℝ) * t := by
  have h : |((σ : ℤ) : ℝ) * t - 2 * U| ≤ T / 4 := by
    rwa [← mul_sideShift σ U, ← mul_sub, abs_mul, abs_coe_units, one_mul]
  linarith [(abs_le.1 h).1]

/-- A right-hand side that is small late in the end is hardly seen by the strip. -/
theorem norm_triangle_vector_le (hU : T ≤ U) (hT : 4 ≤ T) {R δ : ℝ} (hR : R ≤ 2 * U - 3 * T / 2)
    {e u : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))}
    (hu : ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), R ≤ ((σ : ℤ) : ℝ) * x.2 → u x = e x)
    (hδ : ‖u‖ ≤ δ) :
    ‖e - (latePatching d p σ hU hT).cutE e‖ ≤ 40 * δ ∧
      ‖(latePatching d p σ hU hT).resE e - e‖ ≤ 40 * δ ∧
      ‖(latePatching d p σ hU hT).resE' e‖ ≤ 40 * δ := by
  have key : ∀ {χ : ℝ → ℝ} (h : IsShiftCut ({0} : Finset ℝ) {0} χ 0),
      (∀ t, ((σ : ℤ) : ℝ) * t < 2 * U - 3 * T / 2 → χ t = 1) → ‖shiftValue h e - e‖ ≤ 40 * δ := by
    intro χ h h1
    refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := 2) (g := u) ?_).trans
      (by nlinarith [norm_nonneg u])
    filter_upwards [Lp.coeFn_sub (shiftValue h e) e, coeFn_shiftValue_smul h e, hu] with x e₁ e₂ e₃
    rw [e₁, Pi.sub_apply, e₂, scaleRatio_zero, one_smul, show moveTime 0 x = x by simp [moveTime]]
    rcases lt_or_ge (((σ : ℤ) : ℝ) * x.2) (2 * U - 3 * T / 2) with hx | hx
    · rw [h1 _ hx, one_smul, sub_self, norm_zero]
      positivity
    · rw [e₃ (hR.trans hx), show χ x.2 • e x - e x = (χ x.2 - 1) • e x by
        rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (norm_nonneg _)
      rw [abs_one]
      linarith [h.isCutoff.abs_le_one x.2]
  refine ⟨?_, key (isShiftCut_sidePart_triangle hU hT) fun t ht => (side_of_lt hT ht).2.2.1, ?_⟩
  · rw [norm_sub_rev]
    exact key (isShiftCut_sideCut_triangle hU hT) fun t ht => (side_of_lt hT ht).1
  · refine (norm_shiftValue_le_of_eq (isShiftCut_sidePart_strip (σ := σ) hU hT) (f := e) (u := u)
      (hu.mono fun y hy h0 => hy (hR.trans ?_))).trans ?_
    · exact (side_support hT).2.2.2 (by simpa using h0)
    · simp only [Finset.card_singleton, Finset.card_empty, Nat.cast_one, Nat.cast_zero, mul_one,
        mul_zero, add_zero]
      have h10 : √(1 + 9 : ℝ) ≤ 40 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      exact mul_le_mul h10 hδ (norm_nonneg _) (by norm_num)

/-- **A border of the triangle that is small late in the end is a block.** -/
theorem isBorderBlock_triangle (hp : 2 < p) (hp' : p ≠ ⊤) (hU : T ≤ U) (hT : 4 ≤ T) {m n : ℕ}
    {ψ : Fin m → ℝ × ℝ → Fin d → ℂ} (hψ : ∀ j, ψ j ∈ triangleTargetSubmodule d)
    {x : Fin n → ℝ × ℝ} (hx : ∀ i, x i ∈ triangleStrip)
    (hxT : ∀ i, ((σ : ℤ) : ℝ) * (x i).2 < 2 * U - 3 * T / 2) {l : Fin n → (Fin d → ℂ) →L[ℝ] ℝ}
    {Q : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ} (hQ : ∀ i u, Q u i = l i (u (x i)))
    {R δ : ℝ} (hR : R ≤ 2 * U - 3 * T / 2)
    (hu : ∀ j, ∃ u : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)), ‖u‖ ≤ δ ∧
      ∀ᵐ y ∂puncturedMeasure ({0} : Finset ℝ), R ≤ ((σ : ℤ) : ℝ) * y.2 →
        u y = (triangleRealisation hp hp').tgt ⟨ψ j, hψ j⟩ y) :
    (latePatching d p σ hU hT).IsBorderBlock (triangleRealisation hp hp')
      (triangleRealisation hp hp')
      ψ (fun i => (l i).comp (triangleEval hp hp' (x i))) ψ Q
      (fun i => (l i).comp (triangleEval hp hp' (x i))) (40 * δ) where
  mem := hψ
  mem_whole := hψ
  mem_forms i := ⟨x i, l i, hx i, funext fun u => hQ i u⟩
  forms_eq i u := by
    rw [hQ, ContinuousLinearMap.comp_apply, triangleEval_apply]
    exact congrArg (l i) (congrFun (rep_triangleSectionEmb hp hp' u) (x i)).symm
  block := by
    have hmem : ∀ i, x i ∈ puncturedStrip ({0} : Finset ℝ) := fun i => by
      rw [puncturedStrip_zero]; exact hx i
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun i η => ?_, fun i η => ?_, fun i η => ?_⟩
    · obtain ⟨u, hu', hue⟩ := hu j
      exact (norm_triangle_vector_le hU hT hR hue hu').1
    · obtain ⟨u, hu', hue⟩ := hu j
      exact (norm_triangle_vector_le hU hT hR hue hu').2.1
    · obtain ⟨u, hu', hue⟩ := hu j
      exact (norm_triangle_vector_le hU hT hR hue hu').2.2
    · show l i (rep (shiftSections (isShiftCut_sideCut_triangle (σ := σ) hU hT) η) (x i)) =
        l i (rep η (x i))
      rw [rep_shiftSections _ η (hmem i), (side_of_lt hT (hxT i)).1, one_smul]
      simp [moveTime]
    · show l i (rep (shiftSections (isShiftCut_sideCut_strip (σ := σ) hU hT) η) (x i)) = 0
      rw [rep_shiftSections _ η (hmem i), (side_of_lt hT (hxT i)).2.1, zero_smul, map_zero]
    · show l i (rep η (x i)) =
        l i (rep (shiftSections (isShiftCut_sidePart_triangle (σ := σ) hU hT) η) (x i))
      rw [rep_shiftSections _ η (hmem i), (side_of_lt hT (hxT i)).2.2.1, one_smul]
      simp [moveTime]

/-- A right-hand side of the strip near its inserted class is near it when restricted to the
strip, and is hardly seen by the triangle. -/
theorem norm_strip_vector_le (hU : T ≤ U) (hT : 4 ≤ T)
    {e u : Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ))}
    {f : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))} {a b : ℝ}
    (hue : ∀ᵐ y ∂puncturedMeasure (∅ : Finset ℝ), T / 4 < |y.2| → u y = e y) (hu : ‖u‖ ≤ b)
    (hf : ‖f - shiftValue (isShiftCut_sideCut_strip (σ := σ) hU hT) e‖ ≤ a) :
    ‖(latePatching d p σ hU hT).resE' f - e‖ ≤ 50 * a + 50 * b ∧
      ‖(latePatching d p σ hU hT).resE f‖ ≤ 50 * a + 50 * b := by
  set τ := sideShift σ U
  have hin := isShiftCut_sideCut_strip (σ := σ) hU hT
  have hout := isShiftCut_sidePart_strip (σ := σ) hU hT
  have hself := isShiftCut_sidePart_triangle (σ := σ) hU hT
  have h10 : √10 * (1 + 9 * (1 : ℝ)) ≤ 50 := by
    nlinarith [Real.sqrt_le_iff.2 (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ≤ 5 ∧ (10 : ℝ) ≤ 5 ^ 2)]
  have n₁ : ∀ v, ‖shiftValue (V := Fin d → ℂ) (p := p) hout v‖ ≤ 50 * ‖v‖ := fun v => by
    refine (ContinuousLinearMap.le_of_opNorm_le _ (norm_shiftTargets_le hout) v).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    norm_num
    nlinarith [h10, Real.sqrt_nonneg 10]
  have n₂ : ∀ v, ‖shiftValue (V := Fin d → ℂ) (p := p) hself v‖ ≤ 50 * ‖v‖ := fun v => by
    refine (ContinuousLinearMap.le_of_opNorm_le _ (norm_shiftTargets_le hself) v).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    norm_num
    nlinarith [h10]
  have n₃ : ∀ v, ‖shiftValue (V := Fin d → ℂ) (p := p) hin v‖ ≤ 50 * ‖v‖ := fun v => by
    refine (ContinuousLinearMap.le_of_opNorm_le _ (norm_shiftTargets_le hin) v).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    norm_num
  have h1 : ‖shiftValue hout (shiftValue hin e) - e‖ ≤ 2 * ‖u‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (shiftValue hout (shiftValue hin e)) e,
      coeFn_shiftValue_smul hout (shiftValue hin e),
      ae_moveTime (coeFn_shiftValue_smul hin e) ∅ (-τ), hue] with y e₁ e₂ e₃ e₄
    rw [e₁, Pi.sub_apply, e₂, e₃, show moveTime τ (moveTime (-τ) y) = y by simp [moveTime]]
    have hprod : sideCut σ U T true (y.2 + τ) * sidePart σ U T true (y.2 + τ) =
        sidePart σ U T true (y.2 + τ) := congrFun (sideCut_mul_sidePart σ U T true) (y.2 + τ)
    have hr' := scaleRatio_mul_scaleRatio ({0} : Finset ℝ) ∅ (-τ) y
    rw [neg_neg] at hr'
    have hall : sidePart σ U T true (y.2 + τ) * Punctured.scaleRatio ({0} : Finset ℝ) ∅ (-τ) y *
        sideCut σ U T true (y.2 + τ) * Punctured.scaleRatio ∅ {0} τ (moveTime (-τ) y) =
          sidePart σ U T true (y.2 + τ) := by
      linear_combination
        (sidePart σ U T true (y.2 + τ) * sideCut σ U T true (y.2 + τ)) * hr' + hprod
    rw [show (moveTime (-τ) y).2 = y.2 + τ by simp [moveTime], smul_smul, smul_smul, smul_smul,
      hall]
    by_cases hy : |y.2| ≤ T / 4
    · rw [(side_of_gt hT (lt_mul_of_abs_sub_le (σ := σ) (U := U) (by linarith)
        (show |y.2 + τ - sideShift σ U| ≤ T / 4 by
          simp only [τ, add_sub_cancel_right]; linarith))).2.2.2, one_smul, sub_self, norm_zero]
      positivity
    · rw [e₄ (not_le.1 hy), show sidePart σ U T true (y.2 + τ) • e y - e y =
        (sidePart σ U T true (y.2 + τ) - 1) • e y by rw [sub_smul, one_smul], norm_smul,
        Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (norm_nonneg _)
      rw [abs_one]
      linarith [show |sidePart σ U T true (y.2 + τ)| ≤ 1 from
        (isCutoff_side (isCutoff_partCut T true) σ (2 * (U - T))).abs_le_one _]
  have h2 : ‖shiftValue hself (shiftValue hin e)‖ ≤ 50 * ‖u‖ := by
    refine (Lp.norm_le_norm_of_ae_le (g := shiftValue hin u) ?_).trans (n₃ u)
    filter_upwards [coeFn_shiftValue_smul hself (shiftValue hin e), coeFn_shiftValue_smul hin e,
      coeFn_shiftValue_smul hin u, ae_moveTime hue {0} τ] with q e₁ e₂ e₃ e₄
    rw [e₁, show moveTime 0 q = q by simp [moveTime], e₂, e₃, scaleRatio_zero, one_smul]
    by_cases hy : |(moveTime τ q).2| ≤ T / 4
    · rw [(side_of_gt hT (lt_mul_of_abs_sub_le (σ := σ) (U := U) (by linarith)
        (show |q.2 - sideShift σ U| ≤ T / 4 by simp [moveTime, τ] at hy ⊢; linarith))).2.2.1,
        zero_smul, norm_zero]
      positivity
    · rw [e₄ (not_le.1 hy), norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _)
        ((isCutoff_side (isCutoff_partCut T false) σ (2 * (U - T))).abs_le_one q.2)
  have hb : ‖u‖ ≤ b := hu
  constructor
  · show ‖shiftValue hout f - e‖ ≤ _
    rw [show shiftValue hout f - e = shiftValue hout (f - shiftValue hin e) +
      (shiftValue hout (shiftValue hin e) - e) by rw [map_sub]; abel]
    exact (norm_add_le _ _).trans (add_le_add ((n₁ _).trans
      (mul_le_mul_of_nonneg_left hf (by norm_num))) (h1.trans (by linarith [norm_nonneg u])))
  · show ‖shiftValue hself f‖ ≤ _
    rw [show shiftValue hself f = shiftValue hself (f - shiftValue hin e) +
      shiftValue hself (shiftValue hin e) by rw [map_sub]; abel]
    exact (norm_add_le _ _).trans (add_le_add ((n₂ _).trans
      (mul_le_mul_of_nonneg_left hf (by norm_num))) (h2.trans (by linarith)))

/-- **A border of the strip read at the end is almost a block.** -/
theorem exists_isBorderBlock_side (hp : 2 < p) (hp' : p ≠ ⊤) {m n : ℕ}
    {ψ : Fin m → ℝ × ℝ → Fin d → ℂ} (hψ : ∀ j, ψ j ∈ stripTargets d) {x : Fin n → ℝ × ℝ}
    (hx : ∀ i, x i ∈ strip) {l : Fin n → (Fin d → ℂ) →L[ℝ] ℝ}
    {Q : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ} (hQ : ∀ i u, Q u i = l i (u (x i))) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (ℓ : Fin n → PuncturedSections d isSpaced_empty p →L[ℝ] ℝ) (L : ℝ),
      (∀ i η, ℓ i η = Q (rep η) i) ∧
      ∀ σ : ℤˣ, ∀ U T : ℝ, L ≤ T → ∀ (hU : T ≤ U) (hT : 4 ≤ T),
        ∃ ℓG : Fin n → PuncturedSections d isSpaced_zero p →L[ℝ] ℝ,
          (∀ i η, ℓG i η = Q (stripShift (-sideShift σ U) (rep η)) i) ∧
          (latePatching d p σ hU hT).swap.IsBorderBlock (spacedStripRealisation hp hp')
            (triangleRealisation hp hp') ψ ℓ (fun j => movedTarget σ U (ψ j))
            (fun u => Q (stripShift (-sideShift σ U) u)) ℓG δ := by
  set ℓ : Fin n → PuncturedSections d isSpaced_empty p →L[ℝ] ℝ := fun i =>
    (evalForm hp hp' ⟨x i, hx i⟩ (l i)).comp (stripEquiv (d := d) (p := p)).toContinuousLinearMap
  have hrep : ∀ i η, ℓ i η = l i (rep η (x i)) := fun i η =>
    congrArg (l i) (rep_eq_rep_stripEquiv η (hx i)).symm
  set c : ℝ := 50
  have hc : 1 ≤ c := by norm_num [c]
  have hc' : ∀ δ : ℝ, 0 ≤ δ → c * (δ / (2 * c)) + c * (δ / (4 * c)) ≤ δ := fun δ h => by
    field_simp
    nlinarith
  have hd : ∀ j, ∃ L : ℝ, ∀ σ : ℤˣ, ∀ U T : ℝ, L ≤ T → ∀ (hU : T ≤ U) (hT : 4 ≤ T),
      ‖(triangleRealisation hp hp').tgt ⟨movedTarget σ U (ψ j), movedTarget_mem (hψ j) σ U⟩ -
        shiftValue (isShiftCut_sideCut_strip (σ := σ) hU hT)
          ((spacedStripRealisation hp hp').tgt ⟨ψ j, hψ j⟩)‖ ≤ δ / (2 * c) := fun j =>
    exists_norm_movedTarget_sub_le hp hp' ⟨ψ j, hψ j⟩ (by positivity)
  have htl : ∀ j, ∃ r : ℝ, 0 ≤ r ∧ ∀ r' ≥ r,
      ∃ u : Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ)), ‖u‖ ≤ δ / (4 * c) ∧
        ∀ᵐ y ∂puncturedMeasure (∅ : Finset ℝ), r' < |y.2| →
          u y = (spacedStripRealisation hp hp').tgt ⟨ψ j, hψ j⟩ y := fun j =>
    exists_norm_stripTail_le hp' _ (by positivity)
  choose L hL using hd
  choose r hr0 hr using htl
  refine ⟨ℓ, ∑ j, (|L j| + 4 * r j) + ∑ i, 4 * |(x i).2|,
    fun i η => by rw [hQ, hrep], fun σ U T hTL hU hT => ?_⟩
  have s₀ : 0 ≤ ∑ j, (|L j| + 4 * r j) := Finset.sum_nonneg fun j _ => by
    linarith [abs_nonneg (L j), hr0 j]
  have s₁ : 0 ≤ ∑ i, 4 * |(x i).2| := Finset.sum_nonneg fun i _ => by positivity
  have hLT : ∀ j, L j ≤ T ∧ r j ≤ T / 4 := fun j => by
    have h := Finset.single_le_sum (f := fun j => |L j| + 4 * r j)
      (fun j _ => by linarith [abs_nonneg (L j), hr0 j]) (Finset.mem_univ j)
    constructor <;> linarith [le_abs_self (L j), abs_nonneg (L j), hr0 j]
  set τ := sideShift σ U
  set z : Fin n → ℝ × ℝ := fun i => ((x i).1, (x i).2 + τ)
  have hxT : ∀ i, 4 * |(x i).2| ≤ T := fun i => by
    have := Finset.single_le_sum (f := fun i => 4 * |(x i).2|) (fun i _ => by positivity)
      (Finset.mem_univ i)
    linarith
  have hwin : ∀ i, 2 * U - T / 2 < ((σ : ℤ) : ℝ) * (z i).2 := fun i => by
    have h : |((σ : ℤ) : ℝ) * (x i).2| ≤ T / 4 := by
      rw [abs_mul, abs_coe_units, one_mul]; linarith [hxT i]
    simp only [z, τ, mul_add, mul_sideShift]
    linarith [(abs_le.1 h).1]
  have hz : ∀ i, z i ∈ triangleStrip := fun i => ⟨⟨(hx i).1, mem_univ _⟩, fun h => by
    have := hwin i
    rw [mem_singleton_iff.1 h] at this
    simp at this
    linarith⟩
  have hzp : ∀ i, z i ∈ puncturedStrip ({0} : Finset ℝ) := fun i => by
    rw [puncturedStrip_zero]; exact hz i
  have hzx : ∀ i, moveTime τ (z i) = x i := fun i => by simp [moveTime, z]
  refine ⟨fun i => (l i).comp (triangleEval hp hp' (z i)), fun i η => ?_,
    ⟨hψ, fun j => movedTarget_mem (hψ j) σ U, fun i => ⟨z i, l i, hz i, funext fun u => ?_⟩,
      fun i u => ?_, ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun i η => ?_, fun i η => ?_,
        fun i η => ?_⟩⟩⟩
  · rw [hQ, ContinuousLinearMap.comp_apply, triangleEval_apply]
    simp [stripShift, z, τ]
  · show Q _ i = _
    rw [hQ]
    simp [stripShift, z, τ]
  · show Q _ i = _
    rw [hQ, ContinuousLinearMap.comp_apply, triangleEval_apply]
    refine congrArg (l i) (Eq.trans ?_ (congrFun (rep_triangleSectionEmb hp hp' u) (z i)).symm)
    simp [stripShift, z, τ]
  · exact (hL j σ U T (hLT j).1 hU hT).trans (div_le_self hδ.le (by linarith))
  · obtain ⟨u, hu, hue⟩ := hr j (T / 4) (hLT j).2
    exact (norm_strip_vector_le hU hT hue hu (hL j σ U T (hLT j).1 hU hT)).1.trans (hc' δ hδ.le)
  · obtain ⟨u, hu, hue⟩ := hr j (T / 4) (hLT j).2
    exact (norm_strip_vector_le hU hT hue hu (hL j σ U T (hLT j).1 hU hT)).2.trans (hc' δ hδ.le)
  · show l i (rep (shiftSections (isShiftCut_sideCut_strip (σ := σ) hU hT) η) (z i)) = ℓ i η
    rw [rep_shiftSections _ η (hzp i), (side_of_gt hT (hwin i)).2.1, one_smul, hzx, hrep]
  · show l i (rep (shiftSections (isShiftCut_sideCut_triangle (σ := σ) hU hT) η) (z i)) = 0
    rw [rep_shiftSections _ η (hzp i), (side_of_gt hT (hwin i)).1, zero_smul, map_zero]
  · show l i (rep η (z i)) =
      ℓ i (shiftSections (isShiftCut_sidePart_strip (σ := σ) hU hT) η)
    have hxp : x i ∈ puncturedStrip (∅ : Finset ℝ) := ⟨hx i, by simp⟩
    rw [hrep, rep_shiftSections _ η hxp,
      show sidePart σ U T true ((x i).2 + τ) = 1 from (side_of_gt hT (hwin i)).2.2.2, one_smul,
      show moveTime (-τ) (x i) = z i by simp [moveTime, z]]

end FarFloer.Signs
