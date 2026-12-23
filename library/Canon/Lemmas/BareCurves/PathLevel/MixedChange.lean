/-
Almost complex structures that are moved by mixed coefficients.
-/
import Canon.Lemmas.BareCurves.Exact.MixedStructure
import Canon.Lemmas.BareCurves.MeanDistance
import Canon.Lemmas.FurtherProofs.SkeinCount.ConstantPerturbation

/-!
# Structures with mixed coefficients

The coefficients of a combination of templates are mixed with others, which do not depend on the
point of the domain.

## Main results

* `BareCurves.conjugateStructure_mixed_eq`: the structure does not change if all coefficients give
  the same one.
* `BareCurves.exists_isWithin_mixed`: the structures change little in the mean.
* `BareCurves.isWithin_sum_smul`: combinations of small endomorphisms are small.
-/

open Manifold MeasureTheory Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {L : Set X}

/-- A conjugate is the solution of a linear equation. -/
theorem conjugateStructure_eq_iff {A B C : E →L[ℝ] E} (hB : IsUnit (1 + B)) :
    conjugateStructure A B = C ↔ B * A - C * B = C - A := by
  obtain ⟨u, hu⟩ := hB
  rw [conjugateStructure, ← hu, Ring.inverse_unit, Units.mul_inv_eq_iff_eq_mul, hu, add_mul,
    one_mul, mul_add, mul_one, ← sub_eq_zero, ← sub_eq_zero (a := B * A - C * B)]
  exact iff_of_eq (congrArg (· = 0) (by abel))

/-- The linear equation for the coefficients of a combination that moves `A` to `B`. -/
def moveEquation (A B : E →L[ℝ] E) {N : ℕ} (R : Fin N → E →L[ℝ] E) :
    (Fin N → ℝ) →ₗ[ℝ] (E →L[ℝ] E) :=
  (LinearMap.mulRight ℝ A - LinearMap.mulLeft ℝ B) ∘ₗ Fintype.linearCombination ℝ R

theorem conjugateStructure_sum_eq_iff {A B : E →L[ℝ] E} {N : ℕ} {R : Fin N → E →L[ℝ] E}
    {c : Fin N → ℝ} (hc : IsUnit (1 + ∑ j, c j • R j)) :
    conjugateStructure A (∑ j, c j • R j) = B ↔ moveEquation A B R c = B - A :=
  conjugateStructure_eq_iff hc

theorem conjugateStructure_mixed_eq {A B : E →L[ℝ] E} {N a : ℕ} {R : Fin N → E →L[ℝ] E}
    {ζ : Fin a → ℝ} {D : Fin N → ℝ} {b : Fin a → Fin N → ℝ} {s : ℝ}
    (hD : IsUnit (1 + ∑ j, D j • R j))
    (hm : IsUnit (1 + ∑ j, ((1 - s) * D j + s * ∑ l, ζ l * b l j) • R j))
    (h : conjugateStructure A (∑ j, D j • R j) = B)
    (hb : ∀ j, R j ≠ 0 → ∑ l, ζ l = 1 ∧ ∀ l, ζ l ≠ 0 → moveEquation A B R (b l) = B - A) :
    conjugateStructure A (∑ j, ((1 - s) * D j + s * ∑ l, ζ l * b l j) • R j) = B := by
  by_cases h0 : ∃ j, R j ≠ 0
  · obtain ⟨j, hj⟩ := h0
    obtain ⟨h1, h2⟩ := hb j hj
    rw [conjugateStructure_sum_eq_iff hD] at h
    rw [conjugateStructure_sum_eq_iff hm]
    have h3 : (fun j => (1 - s) * D j + s * ∑ l, ζ l * b l j) =
        (1 - s) • D + s • ∑ l, ζ l • b l := by
      ext j
      simp
    have h4 : ∑ l, ζ l • moveEquation A B R (b l) = B - A := by
      rw [← one_smul ℝ (B - A), ← h1, Finset.sum_smul]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases h5 : ζ l = 0
      · rw [h5, zero_smul, zero_smul]
      · rw [h2 l h5]
    rw [h3, map_add, map_smul, map_smul, map_sum, h]
    simp only [map_smul, h4]
    module
  · push Not at h0
    simpa [h0] using h

variable [FiniteDimensional ℝ E] {σ : SymplecticForm 𝓘(ℝ, E) X} {J J₀ : EndoField E X}

omit [FiniteDimensional ℝ E] in
/-- **Combinations of small endomorphisms** with weights of sum one at most are small. -/
theorem isWithin_sum_smul (hσ : σ.IsTamed J) {x : X} {ι : Type*} [Fintype ι] {χ : ι → ℝ}
    (hχ : ∀ l, 0 ≤ χ l) (hχ' : ∑ l, χ l ≤ 1) {A : ι → E →L[ℝ] E} {b : ℝ} (hb : 0 ≤ b)
    (hA : ∀ l, IsWithin σ J b x (A l) 0) : IsWithin σ J b x (∑ l, χ l • A l) 0 := by
  refine (isWithin_zero_iff_structureNorm hσ hb).2 fun v => ?_
  have h1 : (∑ l, χ l • A l : E →L[ℝ] E) v = ∑ l, χ l • A l v := by simp
  have h2 (l) : structureNorm hσ x (χ l • A l v) ≤ χ l * (b * structureNorm hσ x v) := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (hχ l)]
    exact mul_le_mul_of_nonneg_left ((isWithin_zero_iff_structureNorm hσ hb).1 (hA l) v) (hχ l)
  have h3 := Finset.le_sum_of_subadditive (structureNorm hσ x) (map_zero _).le (map_add_le_add _)
    Finset.univ fun l => χ l • A l v
  refine (congrArg (structureNorm hσ x) h1).le.trans (h3.trans ((Finset.sum_le_sum fun l _ =>
    h2 l).trans ?_))
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (mul_nonneg hb (apply_nonneg _ _)) hχ'

/-- Small endomorphisms do not reach `-1`. -/
theorem isUnit_one_add_of_isWithin (hσ : σ.IsTamed J) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) {x : X}
    {B : E →L[ℝ] E} (hB : IsWithin σ J δ x B 0) : IsUnit (1 + B) :=
  isUnit_one_add_of_le (fun _ => eq_zero_of_structureNorm_eq_zero hσ) hδ'
    ((isWithin_zero_iff_structureNorm hσ hδ).1 hB)

/-- Conjugates by maps that are near each other. -/
theorem isWithin_conjugateStructure_conjugateStructure (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) {x : X} {A C C' : E →L[ℝ] E} (hA : A * A = -1) {δ g : ℝ} (hδ : 0 ≤ δ)
    (hδ' : δ ≤ 1 / 2000) (hAJ : IsWithin σ J δ x A (J x)) (hC : IsWithin σ J δ x C 0)
    (hC' : IsWithin σ J δ x C' 0) (hg : IsWithin σ J g x C' C) :
    IsWithin σ J (20 * δ) x (conjugateStructure (E := E) A C) (J x) ∧
      IsWithin σ J (10 * g) x (conjugateStructure (E := E) A C')
        (conjugateStructure (E := E) A C) := by
  have h0 {ε : ℝ} (hε : 0 ≤ ε) {D : E →L[ℝ] E} :
      IsWithin σ J ε x D 0 ↔ ∀ v, structureNorm hσ x (D v) ≤ ε * structureNorm hσ x v := by
    exact (isWithin_iff_structureNorm hσ hε).trans (forall_congr' fun v =>
      iff_of_eq (congrArg (structureNorm hσ x · ≤ _) (sub_zero (D v))))
  have hs : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 := isWithin_mixedStructure hJ hσ hA hA hδ (by linarith) hAJ hAJ hC
    (isWithin_self hσ δ x 0) hs
  have h2 (B Y : E →L[ℝ] E) : mixedStructure A C B Y 1 = conjugateStructure A (C + Y) := by
    rw [mixedStructure, sub_self, zero_smul, add_zero]
  have h3 : IsWithin σ J (20 * δ) x (conjugateStructure (E := E) A C) (J x) := by
    have h4 : mixedStructure A C A 0 1 = conjugateStructure A C := by rw [h2, add_zero]
    exact h4 ▸ h1.2.1
  have hC1 : IsUnit (1 + C) := isUnit_one_add_of_le
    (fun v => eq_zero_of_structureNorm_eq_zero hσ) (by linarith) ((h0 hδ).1 hC)
  have hY : IsWithin σ J (20 * δ) x (C' - C) 0 := (h0 (by positivity)).2 fun v => by
    have h4 := (h0 hδ).1 hC v
    have h5 := (h0 hδ).1 hC' v
    have h6 := map_sub_le_add (structureNorm hσ x) (C' v) (C v)
    have h7 := mul_nonneg hδ (apply_nonneg (structureNorm hσ x) v)
    exact h6.trans (by linarith)
  have h4 := isWithin_mixedStructure hJ hσ hA (conjugateStructure_mul_self hC1 hA) (by positivity)
    (by linarith) (isWithin_mono hσ hδ (by linarith) hAJ) h3 (isWithin_mono hσ hδ (by linarith) hC)
    hY hs
  have h5 := h4.2.2.2.2.2 g
  rw [h4.2.2.2.2.1 rfl, smul_zero, h2, add_sub_cancel] at h5
  exact ⟨h3, h5 fun v => (congrArg (fun b : E => σ.toFun x ![b, J x b])
    (sub_zero ((C' - C) v))).trans_le (hg v)⟩

/-- Structures with mixed coefficients are near the old ones in the mean. -/
theorem exists_isWithin_mixed (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    (hJ₀ : IsAlmostComplexStructure J₀) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2000)
    (h₀ : ∀ x, IsWithin σ J δ x (J₀ x) (J x)) {N a : ℕ} {R : Fin N → EndoField E X} {C : ℝ}
    (hC : 0 ≤ C) (hR : ∀ (c : Fin N → ℝ) x, IsWithin σ J (C * ‖c‖) x (∑ j, c j • R j x) 0)
    {ζ : Fin a → X → ℝ} (hζ : ∀ l, Continuous (ζ l)) (hζ0 : ∀ l x, 0 ≤ ζ l x)
    (hζ1 : ∀ x, ∑ l, ζ l x ≤ 1) {e : Fin a → Fin N → ℝ} (he : ∀ l j, e l j = 0 ∨ e l j = 1)
    (hRe : ∀ j x, R j x ≠ 0 → ∑ l, ζ l x = 1 ∧ ∀ l, ζ l x ≠ 0 → e l j = 1) {u : BareMap L}
    {D : u.carrier → Fin N → ℝ} (hD : Continuous D)
    (hDδ : ∀ p x, IsWithin σ J δ x (∑ j, D p j • R j x) 0) {b : Fin a → Fin N → ℝ} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1)
    (hbδ : ∀ p x, IsWithin σ J δ x
      (∑ j, ((1 - s) * D p j + s * ∑ l, ζ l x * b l j) • R j x) 0)
    {μ : Measure u.carrier} [IsFiniteMeasure μ] :
    ∃ g : u.carrier → ℝ, Continuous g ∧ ∫ p, g p ^ 2 ∂μ ≤ (10 * C) ^ 2 * (a * N) *
        ∑ l, ∑ j, e l j * ∫ p, ζ l (u.toFun p) * (D p j - b l j) ^ 2 ∂μ ∧
      ∀ p, IsWithin σ J (g p) (u.toFun p) (conjugateStructure (E := E) (structureAt J₀ (u.toFun p))
          (∑ j, ((1 - s) * D p j + s * ∑ l, ζ l (u.toFun p) * b l j) •
            structureAt (R j) (u.toFun p)))
        (conjugateStructure (E := E) (structureAt J₀ (u.toFun p))
          (∑ j, D p j • structureAt (R j) (u.toFun p))) := by
  have hx1 (l) (x) : ζ l x ≤ 1 :=
    (Finset.single_le_sum (fun l _ => hζ0 l x) (Finset.mem_univ l)).trans (hζ1 x)
  have he0 (l j) : 0 ≤ e l j := by obtain h | h := he l j <;> simp [h]
  have hu := u.continuous_toFun
  have hint {f : u.carrier → ℝ} (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set S : u.carrier → ℝ := fun p => ∑ l, ∑ j, e l j * (ζ l (u.toFun p) * |D p j - b l j|) with hS
  have hSc : Continuous S := by fun_prop
  have hS2 (p) : S p ^ 2 ≤ a * N * ∑ l, ∑ j, e l j * (ζ l (u.toFun p) * (D p j - b l j) ^ 2) := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun l => ∑ j, e l j * (ζ l (u.toFun p) * |D p j - b l j|))
    have h2 (l) := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun j => e l j * (ζ l (u.toFun p) * |D p j - b l j|))
    rw [Finset.card_univ, Fintype.card_fin] at h1
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    refine h1.trans ?_
    rw [mul_assoc, Finset.mul_sum _ _ (N : ℝ)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => (h2 l).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)))
        (Nat.cast_nonneg _)
    rw [mul_pow, mul_pow, sq_abs]
    have h3 : e l j ^ 2 = e l j := by obtain h | h := he l j <;> simp [h]
    rw [h3]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_of_le_one (hζ0 _ _) (hx1 _ _) two_ne_zero) (sq_nonneg _)) (he0 l j)
  refine ⟨fun p => 10 * (C * S p), by fun_prop, ?_, fun p => ?_⟩
  · calc ∫ p, (10 * (C * S p)) ^ 2 ∂μ
      ≤ ∫ p, (10 * C) ^ 2 * (a * N) *
          ∑ l, ∑ j, e l j * (ζ l (u.toFun p) * (D p j - b l j) ^ 2) ∂μ := by
          refine integral_mono (hint (by fun_prop)) (hint (by fun_prop)) fun p => ?_
          have := mul_le_mul_of_nonneg_left (hS2 p) (sq_nonneg (10 * C))
          beta_reduce
          linarith
      _ = _ := by
          rw [integral_const_mul, integral_finsetSum _ fun l _ => hint (by fun_prop)]
          congr 1
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [integral_finsetSum _ fun j _ => hint (by fun_prop)]
          exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  · set x := u.toFun p
    set d : Fin N → ℝ := fun j => s * ∑ l, e l j * (ζ l x * (b l j - D p j)) with hd
    have hdS : ‖d‖ ≤ S p := by
      have h0 (l j) : 0 ≤ e l j * (ζ l x * |D p j - b l j|) :=
        mul_nonneg (he0 l j) (mul_nonneg (hζ0 l x) (abs_nonneg _))
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ =>
        h0 l j)).2 fun j => ?_
      rw [Real.norm_eq_abs, hd, abs_mul, abs_of_nonneg hs.1]
      refine (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_))
      rw [abs_mul, abs_mul, abs_of_nonneg (he0 l j), abs_of_nonneg (hζ0 l x), abs_sub_comm]
      exact Finset.single_le_sum (f := fun j => e l j * (ζ l x * |D p j - b l j|))
        (fun j _ => h0 l j) (Finset.mem_univ j)
    have h1 (j) : ((1 - s) * D p j + s * ∑ l, ζ l x * b l j) • R j x - D p j • R j x =
        d j • R j x := by
      by_cases h : R j x = 0
      · rw [h, smul_zero, smul_zero, smul_zero, sub_zero]
      obtain ⟨h3, h4⟩ := hRe j x h
      have h5 : ∑ l, e l j * (ζ l x * (b l j - D p j)) = ∑ l, ζ l x * b l j - D p j := by
        have h6 : D p j = ∑ l, ζ l x * D p j := by rw [← Finset.sum_mul, h3, one_mul]
        conv_rhs => rw [h6, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases h7 : ζ l x = 0
        · simp [h7]
        · rw [h4 l h7]
          ring
      rw [← sub_smul, hd]
      beta_reduce
      rw [h5]
      congr 1
      ring
    have h2 : IsWithin σ J (C * S p) x (∑ j, ((1 - s) * D p j + s * ∑ l, ζ l x * b l j) • R j x)
        (∑ j, D p j • R j x) := by
      have h3 : ∑ j, ((1 - s) * D p j + s * ∑ l, ζ l x * b l j) • R j x - ∑ j, D p j • R j x =
          ∑ j, d j • R j x := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => h1 j
      refine isWithin_mono hσ (by positivity) (mul_le_mul_of_nonneg_left hdS hC) fun v => ?_
      have h4 := hR d x v
      rwa [sub_zero, ← h3] at h4
    exact (isWithin_conjugateStructure_conjugateStructure hJ hσ (hJ₀.comp_self x) hδ hδ' (h₀ x)
      (hDδ p x) (hbδ p x) h2).2

end BareCurves
