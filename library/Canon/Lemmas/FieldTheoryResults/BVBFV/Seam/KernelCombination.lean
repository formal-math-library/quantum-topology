/-
Linear combinations of kernels of the dependence on seam fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamKernelUnique
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationLimit

/-!
# Combinations of seam kernels

A real combination of two kernels of one dependence type is a kernel of the combination of the
dependences, and the products with it are the combinations of the products.

## Main results

* `FieldTheoryResults.BVBFV.exists_kernel_combination`
* `FieldTheoryResults.BVBFV.exists_isSeamKernelB_combination`
* `FieldTheoryResults.BVBFV.exists_isSeamKernelA_combination`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV MeasureTheory

variable {n k : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {deg : Fin k → ℕ}

/-- A combination of two block homogeneous kernels, with the products computed by linearity. -/
theorem exists_kernel_combination {κ κ' : SeamKernel G k} (hκ : IsBlockHomogeneous G κ deg)
    (hκ' : IsBlockHomogeneous G κ' deg) (r r' : ℝ) :
    ∃ κs : SeamKernel G k, IsBlockHomogeneous G κs deg ∧
      (∀ fs, kernelIntegrand G fs κs = fun x y w =>
        (r : ℂ) * kernelIntegrand G fs κ x y w + (r' : ℂ) * kernelIntegrand G fs κ' x y w) ∧
      ∀ μ x y w, kernelProduct G κs μ x y w =
          (r : ℂ) * kernelProduct G κ μ x y w + (r' : ℂ) * kernelProduct G κ' μ x y w ∧
        kernelProduct G μ κs x y w =
          (r : ℂ) * kernelProduct G μ κ x y w + (r' : ℂ) * kernelProduct G μ κ' x y w := by
  obtain ⟨a, b, hab, hw⟩ := hκ.exists_parts
  obtain ⟨a', b', hab', hw'⟩ := hκ'.exists_parts
  refine ⟨⟨∑ j, deg j, fun y => r • a y + r' • a' y, fun y => r • b y + r' • b' y⟩,
    fun y c w => ⟨?_, ?_⟩, fun fs => funext fun x => funext fun y => funext fun w => ?_,
    fun μ x y w => ⟨?_, ?_⟩⟩
  · simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, (hab y c w).1, (hab' y c w).1]
    ring
  · simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, (hab y c w).2, (hab' y c w).2]
    ring
  all_goals simp only [kernelProduct, kernelIntegrand, List.cons_append, List.nil_append]
  · rw [(hw y (fs y) [] _ _).1, (hw y (fs y) [] _ _).2, (hw' y (fs y) [] _ _).1,
      (hw' y (fs y) [] _ _).2, wedgeValue_add, wedgeValue_add, wedgeValue_smul, wedgeValue_smul,
      wedgeValue_smul, wedgeValue_smul]
    push_cast
    ring
  · have h := fun post N v => hw y [] post N v
    have h' := fun post N v => hw' y [] post N v
    simp only [List.nil_append] at h h'
    rw [(h _ _ _).1, (h _ _ _).1, (h _ _ _).2, (h _ _ _).2, (h' _ _ _).1, (h' _ _ _).1,
      (h' _ _ _).2, (h' _ _ _).2]
    have hl := fun post N v (u u' : PowerVector n k [⋀^Fin (∑ j, deg j)]→L[ℝ] ℝ) =>
      wedgeValue_add (N := N) [] post (r • u) (r' • u') v
    have hs := fun post N v (c : ℝ) (u : PowerVector n k [⋀^Fin (∑ j, deg j)]→L[ℝ] ℝ) =>
      wedgeValue_smul (N := N) [] post c u v
    simp only [List.nil_append] at hl hs
    simp only [hl, hs]
    push_cast
    ring
  · have h := fun (p : HomForm (PowerVector n k)) N v => hw y [p] [] N v
    have h' := fun (p : HomForm (PowerVector n k)) N v => hw' y [p] [] N v
    simp only [List.cons_append, List.nil_append] at h h'
    rw [(h _ _ _).1, (h _ _ _).1, (h _ _ _).2, (h _ _ _).2, (h' _ _ _).1, (h' _ _ _).1,
      (h' _ _ _).2, (h' _ _ _).2]
    have hl := fun (p : HomForm (PowerVector n k)) N v
      (u u' : PowerVector n k [⋀^Fin (∑ j, deg j)]→L[ℝ] ℝ) =>
      wedgeValue_add (N := N) [p] [] (r • u) (r' • u') v
    have hs := fun (p : HomForm (PowerVector n k)) N v (c : ℝ)
      (u : PowerVector n k [⋀^Fin (∑ j, deg j)]→L[ℝ] ℝ) =>
      wedgeValue_smul (N := N) [p] [] c u v
    simp only [List.cons_append, List.nil_append] at hl hs
    simp only [hl, hs]
    push_cast
    ring

/-- Real combinations of integrable forms on configurations of seam points. -/
theorem configurationIntegral_combination
    {F F' : (Fin 0 → P.M) → (Fin k → G.S) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ} (r r' : ℂ)
    (hF : IsConfigurationIntegrable P.orientation G.seamOrientation F)
    (hF' : IsConfigurationIntegrable P.orientation G.seamOrientation F') :
    IsConfigurationIntegrable P.orientation G.seamOrientation
        (fun x y w => r * F x y w + r' * F' x y w) ∧
      configurationIntegral P.orientation G.seamOrientation
          (fun x y w => r * F x y w + r' * F' x y w) =
        r * configurationIntegral P.orientation G.seamOrientation F +
          r' * configurationIntegral P.orientation G.seamOrientation F' := by
  have h := Supplements.isConfigurationIntegrable_const_mul r hF
  have h' := Supplements.isConfigurationIntegrable_const_mul r' hF'
  exact ⟨(Supplements.isConfigurationIntegrable_add_iff h').2 h, by
    rw [configurationIntegral_add h h', Supplements.configurationIntegral_const_mul,
      Supplements.configurationIntegral_const_mul]⟩

variable {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁}
  {c₂ : ResidualBases gf₂} {ι : Type} {i : Fin k → ι} {q : Fin k → Fin (n + 1)} {K : ℕ} {e : ℤ}
  {κ κ' : SeamKernel G k}

/-- A combination of kernels of `𝔹`-dependences is a kernel of the combined dependence. -/
theorem exists_isSeamKernelB_combination
    {f f' fs : List (c₁.gaugeData.variables ι).Point → StateRing}
    {a a' as : List (c₁.gaugeData.variables ι).Point} {r r' : ℝ}
    (hκ : IsSeamKernelB G f a i q K e κ) (hκ' : IsSeamKernelB G f' a' i q K e κ')
    (hf : ∀ β : ∀ j, formsOn P₁ (Set.range G.seam₁) (q j : ℕ),
      let l := List.ofFn fun j => seamVariableB G (i j) (β j)
      (PowerSeries.coeff K (fs (l ++ as))).coeff e =
        (r : ℂ) * (PowerSeries.coeff K (f (l ++ a))).coeff e +
          (r' : ℂ) * (PowerSeries.coeff K (f' (l ++ a'))).coeff e) :
    ∃ κs, IsSeamKernelB G fs as i q K e κs ∧ ∀ μ x y w, kernelProduct G κs μ x y w =
      (r : ℂ) * kernelProduct G κ μ x y w + (r' : ℂ) * kernelProduct G κ' μ x y w := by
  obtain ⟨κs, hs, hint, hprod⟩ := exists_kernel_combination hκ.1 hκ'.1 r r'
  refine ⟨κs, ⟨hs, fun β => ?_⟩, fun μ x y w => (hprod μ x y w).1⟩
  rw [hint]
  obtain ⟨h₁, h₂⟩ := configurationIntegral_combination (G := G) (r : ℂ) (r' : ℂ)
    (hκ.2 β).1 (hκ'.2 β).1
  exact ⟨h₁, by rw [h₂, hf, (hκ.2 β).2, (hκ'.2 β).2]⟩

/-- A combination of kernels of `𝔸`-dependences is a kernel of the combined dependence. -/
theorem exists_isSeamKernelA_combination
    {f f' fs : List (c₂.gaugeData.variables ι).Point → StateRing}
    {a a' as : List (c₂.gaugeData.variables ι).Point} {r r' : ℝ}
    (hκ : IsSeamKernelA G f a i q K e κ) (hκ' : IsSeamKernelA G f' a' i q K e κ')
    (hf : ∀ α : ∀ j, formsOn P₂ (Set.range G.seam₂) (n - (q j : ℕ)),
      let l := List.ofFn fun j => seamVariableA G (i j) (α j)
      (PowerSeries.coeff K (fs (l ++ as))).coeff e =
        (r : ℂ) * (PowerSeries.coeff K (f (l ++ a))).coeff e +
          (r' : ℂ) * (PowerSeries.coeff K (f' (l ++ a'))).coeff e) :
    ∃ κs, IsSeamKernelA G fs as i q K e κs ∧ ∀ μ x y w, kernelProduct G μ κs x y w =
      (r : ℂ) * kernelProduct G μ κ x y w + (r' : ℂ) * kernelProduct G μ κ' x y w := by
  obtain ⟨κs, hs, hint, hprod⟩ := exists_kernel_combination hκ.1 hκ'.1 r r'
  refine ⟨κs, ⟨hs, fun α => ?_⟩, fun μ x y w => (hprod μ x y w).2⟩
  rw [hint]
  obtain ⟨h₁, h₂⟩ := configurationIntegral_combination (G := G) (r : ℂ) (r' : ℂ)
    (hκ.2 α).1 (hκ'.2 α).1
  exact ⟨h₁, by rw [h₂, hf, (hκ.2 α).2, (hκ'.2 α).2]⟩

end FieldTheoryResults.BVBFV
