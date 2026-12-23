/-
Operators on the cylinder with nondegenerate limits at both ends are Fredholm.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.CylinderRellich
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.Localisation

/-!
# Fredholm operators on the cylinder

The operator `∂ₛ + i ∂ₜ + S` on functions on the cylinder that tend to zero at both ends is Fredholm
if the potential `S` has nondegenerate symmetric limits there.

## Main definitions

* `FarFloer.Taubes.cylinderMul`: products with slowly varying functions of `s`.

## Main results

* `FarFloer.Taubes.isFredholm_cylinderSpace_operator`
-/

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FarFloer.Taubes

/-- The product with a smooth bounded function of `s` with bounded derivative. -/
def cylinderMul {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {C : ℝ} (hC : ∀ s, |φ s| ≤ C ∧ |deriv φ s| ≤ C) :
    TestSpace.Transfer cylinderSpace cylinderSpace where
  map := id
  m := .mk (fun q => φ q.1 • .id ℝ ℂ) ⟨C, fun q => by
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
    exact (hC q.1).1⟩
  n := .mk (fun q => φ q.1 • .id ℝ ℂ) ⟨C, fun q => by
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
    exact (hC q.1).1⟩
  q := .mk (fun q => deriv φ q.1 • .id ℝ ℂ) ⟨C, fun q => by
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
    exact (hC q.1).2⟩
  mem {f} hf := ⟨GaugeAnalysis.isPeriodicField_axis_mul hφ hf.1, hf.2.imp fun R hR s t h =>
    (congrArg (φ s • ·) (hR s t h)).trans (smul_zero _)⟩
  mem' {f} hf := ⟨GaugeAnalysis.isPeriodicField_axis_mul hφ hf.1, hf.2.imp fun R hR s t h =>
    (congrArg (φ s • ·) (hR s t h)).trans (smul_zero _)⟩
  dbar_eq {f} hf q := (GaugeAnalysis.dbarField_axis_mul hφ hf.1 q.1 q.2).trans (add_comm _ _)

/-- The defect of a product. -/
private theorem norm_defect_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {C : ℝ}
    (hC : ∀ s, |φ s| ≤ C ∧ |deriv φ s| ≤ C) (A B : cylinderSpace.potentials) (q : ℝ × ℝ) :
    ‖(cylinderMul hφ hC).defect A B q‖ ≤ |φ q.1| * ‖B.1 q - A.1 q‖ + |deriv φ q.1| := by
  have h1 : (cylinderMul hφ hC).defect A B q =
      φ q.1 • (B.1 q - A.1 q) + deriv φ q.1 • ContinuousLinearMap.id ℝ ℂ := by
    change (B.1 q).comp (φ q.1 • .id ℝ ℂ) + deriv φ q.1 • .id ℝ ℂ -
      (φ q.1 • ContinuousLinearMap.id ℝ ℂ).comp (A.1 q) = _
    ext1 z
    simp [smul_sub]
    ring
  rw [h1]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs]

/-- The cut-offs and their derivatives are bounded. -/
private theorem exists_slow_le : ∃ C : ℝ, ∀ s,
    (|slowCos 1 s| ≤ C ∧ |deriv (slowCos 1) s| ≤ C) ∧
      |slowSin 1 s| ≤ C ∧ |deriv (slowSin 1) s| ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_abs_deriv_slow_le
  have h1 := fun s => h 1 one_pos s
  simp only [div_one] at h1
  exact ⟨max C 1, fun s => ⟨⟨(abs_slowCos_le 1 s).trans (le_max_right _ _),
    (h1 s).1.trans (le_max_left _ _)⟩, (abs_slowSin_le 1 s).trans (le_max_right _ _),
    (h1 s).2.trans (le_max_left _ _)⟩⟩

variable {S : ℝ → ℝ → ℂ →L[ℝ] ℂ} {A B : ℝ → ℂ →L[ℝ] ℂ}

/-- **Nondegenerate limits** at both ends make the operator Fredholm. -/
theorem isFredholm_cylinderSpace_operator (hS : IsCylinderPotential S) (hA : ContDiff ℝ ∞ A)
    (hAp : Function.Periodic A 1) (hAs : ∀ t v w, ⟪A t v, w⟫ = ⟪v, A t w⟫)
    (hAn : IsNondegeneratePotential A) (hB : ContDiff ℝ ∞ B) (hBp : Function.Periodic B 1)
    (hBs : ∀ t v w, ⟪B t v, w⟫ = ⟪v, B t w⟫) (hBn : IsNondegeneratePotential B)
    (hSA : ∀ ε > 0, ∃ R, ∀ s ≤ R, ∀ t, ‖S s t - A t‖ ≤ ε)
    (hSB : ∀ ε > 0, ∃ R, ∀ s ≥ R, ∀ t, ‖S s t - B t‖ ≤ ε) :
    (cylinderSpace.operator hS.toPotential).IsFredholm := by
  obtain ⟨C, hC⟩ := exists_slow_le
  let T : Bool → TestSpace.Transfer cylinderSpace cylinderSpace := fun b =>
    cond b (cylinderMul (contDiff_slowCos 1) fun s => (hC s).1)
      (cylinderMul (contDiff_slowSin 1) fun s => (hC s).2)
  let P : Bool → cylinderSpace.potentials := fun b =>
    cond b (IsCylinderPotential.of_periodic hA hAp).toPotential
      (IsCylinderPotential.of_periodic hB hBp).toPotential
  have hsum : ∀ f : ℝ × ℝ → ℂ, ∀ x, ∑ b, (T b).m x ((T b).m ((T b).map x)
      (f ((T b).map ((T b).map x)))) = f x := fun f x => by
    rw [Fintype.sum_bool]
    change slowCos 1 x.1 • slowCos 1 x.1 • f x + slowSin 1 x.1 • slowSin 1 x.1 • f x = f x
    rw [smul_smul, smul_smul, ← add_smul, ← sq, ← sq, slowCos_sq_add_slowSin_sq, one_smul]
  have key : ∀ b, ∀ ε > 0, ∀ᶠ q in cylinderEnds, |cond b (slowCos 1) (slowSin 1) q.1| *
      ‖(P b).1 q - S q.1 q.2‖ + |deriv (cond b (slowCos 1) (slowSin 1)) q.1| ≤ ε := by
    intro b ε hε
    obtain ⟨R, hR⟩ := hSA ε hε
    obtain ⟨R', hR'⟩ := hSB ε hε
    refine eventually_cylinderEnds.2 ⟨max (max |R| |R'|) 1, fun q hq => ?_⟩
    have h1 := (le_max_right _ _).trans hq
    have h2 := (le_max_left |R| |R'|).trans ((le_max_left _ _).trans hq)
    have h3 := (le_max_right |R| |R'|).trans ((le_max_left _ _).trans hq)
    rcases le_total 0 q.1 with h0 | h0
    · rw [abs_of_nonneg h0] at h1 h2 h3
      have h4 := deriv_slow_eq_zero one_pos (.inr (by linarith) : 3 * q.1 < 1 ∨ 2 * 1 < 3 * q.1)
      cases b
      · change |slowSin 1 q.1| * ‖B q.2 - S q.1 q.2‖ + |deriv (slowSin 1) q.1| ≤ ε
        rw [slowSin_of_ge one_pos (by linarith), h4.2, abs_one, one_mul, abs_zero, add_zero,
          norm_sub_rev]
        exact hR' _ ((le_abs_self R').trans h3) _
      · change |slowCos 1 q.1| * ‖A q.2 - S q.1 q.2‖ + |deriv (slowCos 1) q.1| ≤ ε
        rw [slowCos_of_ge one_pos (by linarith), h4.1, abs_zero, zero_mul, add_zero]
        exact hε.le
    · rw [abs_of_nonpos h0] at h1 h2 h3
      have h4 := deriv_slow_eq_zero one_pos (.inl (by linarith) : 3 * q.1 < 1 ∨ 2 * 1 < 3 * q.1)
      cases b
      · change |slowSin 1 q.1| * ‖B q.2 - S q.1 q.2‖ + |deriv (slowSin 1) q.1| ≤ ε
        rw [slowSin_of_le one_pos (by linarith), h4.2, abs_zero, zero_mul, add_zero]
        exact hε.le
      · change |slowCos 1 q.1| * ‖A q.2 - S q.1 q.2‖ + |deriv (slowCos 1) q.1| ≤ ε
        rw [slowCos_of_le one_pos (by linarith), h4.1, abs_one, one_mul, abs_zero, add_zero,
          norm_sub_rev]
        exact hR _ (by linarith [neg_abs_le R]) _
  refine TestSpace.isFredholm_of_pieces (𝒴 := fun _ : Bool => cylinderSpace) isRellich_cylinderSpace
    (fun _ => isRellich_cylinderSpace) T T (fun f _ => hsum f) (fun f _ => hsum f) (B := P) ?_ ?_ ?_
  · have h1 : ∀ {L : cylinderSpace.fields →L[ℝ] cylinderSpace.values}, L.IsInvertible →
        L.IsFredholm := fun ⟨e, he⟩ => he ▸ FloerAnalysis.isFredholm_equiv e
    exact Bool.rec (h1 (isInvertible_cylinderSpace_operator hB hBp hBs hBn))
      (h1 (isInvertible_cylinderSpace_operator hA hAp hAs hAn))
  · intro b ε hε
    filter_upwards [key b ε hε] with q hq y hy
    cases b
    · obtain rfl : y = q := hy
      exact (norm_defect_le (contDiff_slowSin 1) (fun s => (hC s).2) _ _ y).trans hq
    · obtain rfl : y = q := hy
      exact (norm_defect_le (contDiff_slowCos 1) (fun s => (hC s).1) _ _ y).trans hq
  · intro b ε hε
    filter_upwards [key b ε hε] with q hq y hy
    rw [norm_sub_rev] at hq
    cases b
    · obtain rfl : y = q := hy
      exact (norm_defect_le (contDiff_slowSin 1) (fun s => (hC s).2) _ _ y).trans hq
    · obtain rfl : y = q := hy
      exact (norm_defect_le (contDiff_slowCos 1) (fun s => (hC s).1) _ _ y).trans hq

end FarFloer.Taubes
