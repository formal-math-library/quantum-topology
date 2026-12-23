/-
A bordered piece glued to a solvable one: one bound for long necks.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PlacedModel
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Bordered pieces glued

A moving equation bordered only by functions of paths, with one bounded solution for all data and
values, has a solution operator without further unknowns.  An equation near two such pieces put at
given times is then, for a long neck, bounded below by both moved functions with one constant, and
solvable for all values.  The pairing with a path of vectors on a bounded window is such a
function, and borders an onto equation with one line of solutions on which it does not vanish.

## Main results

* `FarTopology.InstantonClosed.exists_windowPairing`: the function.
* `FarTopology.InstantonClosed.exists_borderedOperator`: the bordered piece.
* `FarTopology.InstantonClosed.exists_bound_gluedBorder`: the glued bound.
* `FarTopology.InstantonClosed.exists_solve_of_near_functional`: a nearby function.
-/

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {S H Y Y' : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y']
  [NormedSpace ℝ Y'] {i : S →ₗ[ℝ] H}

/-- The pairing with a path of vectors on a bounded window, as a function of paths. -/
theorem exists_windowPairing {χ : ℝ → ℝ} (hχ : Continuous χ) {R : ℝ}
    (hχs : ∀ s, R < |s| → χ s = 0) {w : ℝ → H} (hw : Continuous w) :
    ∃ Q : (ℝ →ᵇ H) →L[ℝ] ℝ, (∀ v, Q v = ∫ s, χ s * ⟪v s, w s⟫) ∧
      ∀ u v : ℝ →ᵇ H, (∀ s, |s| ≤ R → u s = v s) → Q u = Q v := by
  have hsupp : ∀ {g : ℝ → ℝ}, Continuous g → Integrable fun s => χ s * g s := fun hg =>
    (hχ.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.intro
      (isCompact_Icc (a := -R) (b := R)) fun s hs => mul_eq_zero_of_left
        (hχs s (not_le.1 fun h => hs (abs_le.1 h))) _)
  have hint : ∀ v : ℝ →ᵇ H, Integrable fun s => χ s * ⟪v s, w s⟫ := fun v =>
    hsupp (v.continuous.inner hw)
  let L : (ℝ →ᵇ H) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∫ s, χ s * ⟪v s, w s⟫
      map_add' := fun u v => by
        simpa [inner_add_left, mul_add] using integral_add (hint u) (hint v)
      map_smul' := fun c v => by
        simp [real_inner_smul_left, mul_left_comm _ c, integral_const_mul] }
  have hb : ∀ v, ‖L v‖ ≤ (∫ s, |χ s| * ‖w s‖) * ‖v‖ := fun v => by
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le ?_ (.of_forall fun s => ?_)
    · exact ((hsupp hw.norm).abs.mul_const ‖v‖).congr (.of_forall fun s => by
        simp [abs_mul])
    · rw [Real.norm_eq_abs, abs_mul, mul_assoc, mul_comm ‖w s‖]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (v.norm_coe_le_norm s) (norm_nonneg _))) (abs_nonneg _)
  refine ⟨L.mkContinuous _ hb, fun v => rfl,
    fun u v h => integral_congr_ae (.of_forall fun s => ?_)⟩
  rcases le_or_gt |s| R with hs | hs
  · show χ s * ⟪u s, w s⟫ = χ s * ⟪v s, w s⟫
    rw [h s hs]
  · simp [hχs s hs]

/-- **A nearby function.**  A bound below by a function and solvability for its values persist,
with twice the bound, for a function whose difference from it is small against the bound. -/
theorem exists_solve_of_near_functional {A : ℝ → S →ₗ[ℝ] H} {B : ℝ → H →L[ℝ] H} {c δ : ℝ}
    {Q q : (ℝ →ᵇ H) →L[ℝ] ℝ} (hc : 0 ≤ c)
    (hlow : ∀ f v : ℝ →ᵇ H, IsWeakPath i A B f v → ‖v‖ ≤ c * (‖f‖ + |Q v|))
    (hex : ∀ (f : ℝ →ᵇ H) (y : ℝ), ∃ v : ℝ →ᵇ H, IsWeakPath i A B f v ∧ Q v = y)
    (hq : ∀ v, |q v - Q v| ≤ δ * ‖v‖) (hδ : 2 * (c * δ) ≤ 1) :
    (∀ f v : ℝ →ᵇ H, IsWeakPath i A B f v → ‖v‖ ≤ 2 * c * (‖f‖ + |q v|)) ∧
      ∀ (f : ℝ →ᵇ H) (y : ℝ), ∃ v : ℝ →ᵇ H, IsWeakPath i A B f v ∧ q v = y := by
  have hlow' : ∀ f v : ℝ →ᵇ H, IsWeakPath i A B f v → ‖v‖ ≤ 2 * c * (‖f‖ + |q v|) :=
    fun f v hv => by
      have h1 : |Q v| ≤ |q v| + δ * ‖v‖ := by
        linarith [abs_sub_abs_le_abs_sub (Q v) (q v), abs_sub_comm (q v) (Q v), hq v]
      nlinarith [hlow f v hv, mul_le_mul_of_nonneg_left h1 hc,
        mul_le_mul_of_nonneg_right hδ (norm_nonneg v)]
  refine ⟨hlow', fun f y => ?_⟩
  obtain ⟨k, hk, hk1⟩ := hex 0 1
  obtain ⟨v₀, hv₀, -⟩ := hex f 0
  have hkq : q k ≠ 0 := fun h0 => by
    have h := hlow' 0 k hk
    rw [h0, norm_zero, abs_zero, add_zero, mul_zero] at h
    rw [norm_le_zero_iff.1 h, map_zero] at hk1
    exact zero_ne_one hk1
  refine ⟨v₀ + ((y - q v₀) / q k) • k, ?_, by simp [hkq]⟩
  convert hv₀.add (hk.smul ((y - q v₀) / q k)) using 1 <;> funext t <;> simp

variable [CompleteSpace H]

/-- **The bordered piece.**  An onto equation whose bounded solutions are the multiples of `k`,
bordered by a function which does not vanish on `k`, has a solution operator. -/
theorem exists_borderedOperator {A : ℝ → S →ₗ[ℝ] H} {B : ℝ →ᵇ (H →L[ℝ] H)}
    (hA : ∀ φ, Continuous fun t => A t φ)
    (honto : ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsWeakPath i A B f v) {k : ℝ →ᵇ H}
    (hk : IsWeakPath i A B 0 k)
    (hker : ∀ v : ℝ →ᵇ H, IsWeakPath i A B 0 v → ∃ c : ℝ, v = c • k)
    (Q : (ℝ →ᵇ H) →L[ℝ] ℝ) (hQk : Q k ≠ 0) :
    ∃ R, IsSolutionOperator i A B (0 : (Fin 0 → ℝ) →L[ℝ] (ℝ →ᵇ H)) Q 0 R := by
  refine exists_isSolutionOperator hA fun ⟨f, y⟩ => ?_
  obtain ⟨v₀, hv₀⟩ := honto f
  have hsol : IsWeakPath i A B f (v₀ + ((y - Q v₀) / Q k) • k : ℝ →ᵇ H) := by
    convert hv₀.add (hk.smul ((y - Q v₀) / Q k)) using 1 <;> funext t <;> simp
  refine ⟨(v₀ + ((y - Q v₀) / Q k) • k, 0), ⟨by simpa using hsol, ?_⟩, fun ⟨v, p⟩ ⟨hv, hy⟩ => ?_⟩
  · simp [hQk]
  · simp only [zero_apply, sub_zero, add_zero] at hv hy
    have h0 : IsWeakPath i A B 0 (v - (v₀ + ((y - Q v₀) / Q k) • k) : ℝ →ᵇ H) := by
      convert hv.sub hsol using 1 <;> funext t <;> simp
    obtain ⟨c, hc⟩ := hker _ h0
    have hc' := congrArg Q hc
    simp only [map_sub, map_add, map_smul, smul_eq_mul, hy, div_mul_cancel₀ _ hQk,
      add_sub_cancel, sub_self] at hc'
    rw [Prod.mk.injEq]
    refine ⟨sub_eq_zero.1 ?_, Subsingleton.elim _ _⟩
    rw [hc, (mul_eq_zero.1 hc'.symm).resolve_right hQk, zero_smul]

/-- An equation uniquely solvable for bounded data, bordered by no function. -/
theorem exists_regularOperator {A : ℝ → S →ₗ[ℝ] H} {B : ℝ →ᵇ (H →L[ℝ] H)}
    (hA : ∀ φ, Continuous fun t => A t φ)
    (h : ∀ f : ℝ →ᵇ H, ∃! v : ℝ →ᵇ H, IsWeakPath i A B f v) :
    ∃ R, IsSolutionOperator i A B (0 : (Fin 0 → ℝ) →L[ℝ] (ℝ →ᵇ H))
      (0 : (ℝ →ᵇ H) →L[ℝ] (Fin 0 → ℝ)) 0 R := by
  refine exists_isSolutionOperator hA fun ⟨f, y⟩ => ?_
  obtain ⟨v, hv, hu⟩ := h f
  refine ⟨(v, 0), ⟨by simpa using hv, Subsingleton.elim _ _⟩, fun ⟨v', p⟩ ⟨hv', _⟩ => ?_⟩
  rw [Prod.mk.injEq]
  exact ⟨hu v' (by simpa using hv'), Subsingleton.elim _ _⟩

variable [CompleteSpace Y] [CompleteSpace Y'] {A₀ A₁ : ℝ → S →ₗ[ℝ] H} {B₀ B₁ : ℝ →ᵇ (H →L[ℝ] H)}
  {Q : (ℝ →ᵇ H) →L[ℝ] Y} {Q' : (ℝ →ᵇ H) →L[ℝ] Y'}
  {R₀ : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H) × (Fin 0 → ℝ)}
  {R₁ : (ℝ →ᵇ H) × Y' →L[ℝ] (ℝ →ᵇ H) × (Fin 0 → ℝ)}

/-- **The glued bound.**  For a long neck an equation near the pieces is bounded below by the
moved functions with one constant, and is solvable for all their values. -/
theorem exists_bound_gluedBorder (h₀ : IsSolutionOperator i A₀ B₀ 0 Q 0 R₀)
    (h₁ : IsSolutionOperator i A₁ B₁ 0 Q' 0 R₁) :
    ∃ c L ε : ℝ, 0 ≤ c ∧ 0 < L ∧ 0 < ε ∧ ∀ (A : ℝ → S →ₗ[ℝ] H) (B : ℝ →ᵇ (H →L[ℝ] H)) (a₀ a₁ : ℝ),
      (∀ φ, Continuous fun t => A t φ) →
      (∀ t, t ≤ (a₀ + a₁) / 2 + L → A t = A₀ (t - a₀)) →
      (∀ t, (a₀ + a₁) / 2 - L ≤ t → A t = A₁ (t - a₁)) →
      (∀ t, t ≤ (a₀ + a₁) / 2 + L → ‖B t - B₀ (t - a₀)‖ ≤ ε) →
      (∀ t, (a₀ + a₁) / 2 - L ≤ t → ‖B t - B₁ (t - a₁)‖ ≤ ε) →
      (∀ v w : ℝ →ᵇ H, (∀ t, t ≤ (a₁ - a₀) / 2 - L → v t = w t) → Q v = Q w) →
      (∀ v w : ℝ →ᵇ H, (∀ t, L - (a₁ - a₀) / 2 ≤ t → v t = w t) → Q' v = Q' w) →
      (∀ f v : ℝ →ᵇ H, IsWeakPath i A B f v →
        ‖v‖ ≤ c * (‖f‖ + (‖Q (shiftPath a₀ v)‖ + ‖Q' (shiftPath a₁ v)‖))) ∧
      ∀ (f : ℝ →ᵇ H) (y : Y) (y' : Y'), ∃ v : ℝ →ᵇ H, IsWeakPath i A B f v ∧
        Q (shiftPath a₀ v) = y ∧ Q' (shiftPath a₁ v) = y' := by
  set c₀ := max ‖R₀‖ ‖R₁‖
  obtain ⟨L, ε, η, hL, hε, hη, hglue⟩ := exists_gluedOperator_at (i := i) (S := S) (H := H)
    (P := Fin 0 → ℝ) (P' := Fin 0 → ℝ) (Y := Y) (Y' := Y')
    ((norm_nonneg R₀).trans (le_max_left _ _) : 0 ≤ c₀)
  refine ⟨2 * (24 * c₀), L, ε, by positivity, hL, hε,
    fun A B a₀ a₁ hA hAl hAr hl hr hQ hQ' => ?_⟩
  obtain ⟨R, hR, hn⟩ := hglue A A₀ A₁ B B₀ B₁ 0 0 Q Q' 0 0 R₀ R₁ a₀ a₁ h₀ h₁ (le_max_left _ _)
    (le_max_right _ _) hA hAl hAr hl hr (fun p t _ => by simp [Subsingleton.elim p 0]; positivity)
    (fun p t _ => by simp [Subsingleton.elim p 0]; positivity) hQ hQ'
  refine ⟨fun f v hv => ?_, fun f y y' => ?_⟩
  · have h := hR.norm_add_norm_le hn (f := f) (v := v) (p := 0) (by simpa using hv)
    simp only [norm_zero, add_zero, map_zero, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.comp_apply, Prod.norm_mk] at h
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))) (by positivity))
  · obtain ⟨h1, h2⟩ := hR.apply (f, (y, y'))
    simp only [Subsingleton.elim (R (f, y, y')).2 0, map_zero, sub_zero, add_zero,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, Prod.mk.injEq] at h1 h2
    exact ⟨_, h1, h2⟩

end FarTopology.InstantonClosed

end
