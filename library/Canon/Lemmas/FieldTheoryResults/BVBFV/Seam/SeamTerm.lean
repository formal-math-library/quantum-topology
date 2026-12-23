/-
The coefficients of the contraction along a seam.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.Seam.KernelCombination

/-!
# The terms of a contraction along a seam

The integral of the signed sum of products of kernels is a function of the two dependences on seam
fields, linear in each.

## Main definitions

* `FieldTheoryResults.BVBFV.seamTerm`: this integral.
* `FieldTheoryResults.BVBFV.SeamContractible`: kernels exist, are finitely many and their sums integrable.

## Main results

* `FieldTheoryResults.BVBFV.seamTerm_combination_left`, `FieldTheoryResults.BVBFV.seamTerm_combination_right`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n k : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {ι : Type}

variable (G) in
open Classical in
/-- The integral of the signed sum of products of some kernels of the two dependences on seam
fields, zero if there are none. -/
def seamTerm (f₁ : List (c₁.gaugeData.variables ι).Point → StateRing)
    (f₂ : List (c₂.gaugeData.variables ι).Point → StateRing)
    (a : List (c₁.gaugeData.variables ι).Point) (c : List (c₂.gaugeData.variables ι).Point)
    (i : Fin k → ι) (K₁ K₂ : ℕ) (e₁ e₂ : ℤ) : ℂ :=
  if h : (∀ q, ∃ κ, IsSeamKernelB G f₁ a i q K₁ e₁ κ) ∧ ∀ q, ∃ μ, IsSeamKernelA G f₂ c i q K₂ e₂ μ
  then configurationIntegral P.orientation G.seamOrientation
    (signedKernelSum G ((c₁.gaugeData.variables ι).listDegree a) (fun q => (h.1 q).choose)
      fun q => (h.2 q).choose)
  else 0

variable (G) in
/-- The two functionals can be contracted along the seam: to each order in the vertices the first
vanishes on many seam fields, kernels give both dependences, only finitely many powers of `ħ`
occur, and the signed sums of products of kernels are integrable. -/
structure SeamContractible (f₁ : List (c₁.gaugeData.variables ι).Point → StateRing)
    (f₂ : List (c₂.gaugeData.variables ι).Point → StateRing) : Prop where
  /-- Many seam fields give zero. -/
  vanish : ∀ a (K : ℕ), ∃ m, ∀ k, m < k → ∀ K' ≤ K, ∀ (i : Fin k → ι) (q : Fin k → Fin (n + 1))
    (β : ∀ r, formsOn P₁ (Set.range G.seam₁) (q r : ℕ)),
    PowerSeries.coeff K' (f₁ (List.ofFn (fun r => seamVariableB G (i r) (β r)) ++ a)) = 0
  /-- The first dependence has kernels. -/
  kernelB : ∀ a {k : ℕ} (i : Fin k → ι) q K e, ∃ κ, IsSeamKernelB G f₁ a i q K e κ
  /-- The second dependence has kernels. -/
  kernelA : ∀ c {k : ℕ} (i : Fin k → ι) q K e, ∃ μ, IsSeamKernelA G f₂ c i q K e μ
  /-- Finitely many powers in the first. -/
  finiteB : ∀ a {k : ℕ} (i : Fin k → ι) K, ∃ S : Finset ℤ, ∀ e ∉ S, ∀ (q : Fin k → Fin (n + 1))
    (β : ∀ r, formsOn P₁ (Set.range G.seam₁) (q r : ℕ)),
    (PowerSeries.coeff K (f₁ (List.ofFn (fun r => seamVariableB G (i r) (β r)) ++ a))).coeff e = 0
  /-- Finitely many powers in the second. -/
  finiteA : ∀ c {k : ℕ} (i : Fin k → ι) K, ∃ S : Finset ℤ, ∀ e ∉ S, ∀ (q : Fin k → Fin (n + 1))
    (α : ∀ r, formsOn P₂ (Set.range G.seam₂) (n - (q r : ℕ))),
    (PowerSeries.coeff K (f₂ (List.ofFn (fun r => seamVariableA G (i r) (α r)) ++ c))).coeff e = 0
  /-- The signed sums are integrable. -/
  integrable : ∀ a c {k : ℕ} (i : Fin k → ι) K₁ K₂ e₁ e₂
    (κ μ : (Fin k → Fin (n + 1)) → SeamKernel G k),
    (∀ q, IsSeamKernelB G f₁ a i q K₁ e₁ (κ q)) → (∀ q, IsSeamKernelA G f₂ c i q K₂ e₂ (μ q)) →
      IsConfigurationIntegrable P.orientation G.seamOrientation
        (signedKernelSum G ((c₁.gaugeData.variables ι).listDegree a) κ μ)

variable {f₁ : List (c₁.gaugeData.variables ι).Point → StateRing}
  {f₂ : List (c₂.gaugeData.variables ι).Point → StateRing}
  {a a' as : List (c₁.gaugeData.variables ι).Point}
  {c c' cs : List (c₂.gaugeData.variables ι).Point}
  {i : Fin k → ι} {K₁ K₂ : ℕ} {e₁ e₂ : ℤ}

/-- Any kernels compute the term. -/
theorem seamTerm_eq {κ μ : (Fin k → Fin (n + 1)) → SeamKernel G k}
    (hκ : ∀ q, IsSeamKernelB G f₁ a i q K₁ e₁ (κ q))
    (hμ : ∀ q, IsSeamKernelA G f₂ c i q K₂ e₂ (μ q)) :
    seamTerm G f₁ f₂ a c i K₁ K₂ e₁ e₂ = configurationIntegral P.orientation G.seamOrientation
      (signedKernelSum G ((c₁.gaugeData.variables ι).listDegree a) κ μ) := by
  have h : (∀ q, ∃ κ, IsSeamKernelB G f₁ a i q K₁ e₁ κ) ∧
      ∀ q, ∃ μ, IsSeamKernelA G f₂ c i q K₂ e₂ μ := ⟨fun q => ⟨_, hκ q⟩, fun q => ⟨_, hμ q⟩⟩
  rw [seamTerm, dif_pos h]
  exact configurationIntegral_signedKernelSum_eq _ (fun q => (h.1 q).choose_spec) hκ
    (fun q => (h.2 q).choose_spec) hμ

/-- **The term is linear in the first dependence.** -/
theorem seamTerm_combination_left (h : SeamContractible G f₁ f₂) {r r' : ℝ}
    (hd : (c₁.gaugeData.variables ι).listDegree a = (c₁.gaugeData.variables ι).listDegree as)
    (hd' : (c₁.gaugeData.variables ι).listDegree a' = (c₁.gaugeData.variables ι).listDegree as)
    (hf : ∀ (q : Fin k → Fin (n + 1)) (β : ∀ j, formsOn P₁ (Set.range G.seam₁) (q j : ℕ)),
      let l := List.ofFn fun j => seamVariableB G (i j) (β j)
      (PowerSeries.coeff K₁ (f₁ (l ++ as))).coeff e₁ =
        (r : ℂ) * (PowerSeries.coeff K₁ (f₁ (l ++ a))).coeff e₁ +
          (r' : ℂ) * (PowerSeries.coeff K₁ (f₁ (l ++ a'))).coeff e₁) :
    seamTerm G f₁ f₂ as c i K₁ K₂ e₁ e₂ = (r : ℂ) * seamTerm G f₁ f₂ a c i K₁ K₂ e₁ e₂ +
      (r' : ℂ) * seamTerm G f₁ f₂ a' c i K₁ K₂ e₁ e₂ := by
  choose κ hκ using fun q => h.kernelB a i q K₁ e₁
  choose κ' hκ' using fun q => h.kernelB a' i q K₁ e₁
  choose μ hμ using fun q => h.kernelA c i q K₂ e₂
  choose κs hκs hprod using fun q => exists_isSeamKernelB_combination (hκ q) (hκ' q) (hf q)
  rw [seamTerm_eq hκs hμ, seamTerm_eq hκ hμ, seamTerm_eq hκ' hμ, hd, hd']
  refine Eq.trans (congrArg _ ?_) (configurationIntegral_combination _ _
    (hd ▸ h.integrable a c i K₁ K₂ e₁ e₂ κ μ hκ hμ)
    (hd' ▸ h.integrable a' c i K₁ K₂ e₁ e₂ κ' μ hκ' hμ)).2
  funext x y w
  simp only [signedKernelSum, hprod, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => by ring

/-- **The term is linear in the second dependence.** -/
theorem seamTerm_combination_right (h : SeamContractible G f₁ f₂) {r r' : ℝ}
    (hf : ∀ (q : Fin k → Fin (n + 1)) (α : ∀ j, formsOn P₂ (Set.range G.seam₂) (n - (q j : ℕ))),
      let l := List.ofFn fun j => seamVariableA G (i j) (α j)
      (PowerSeries.coeff K₂ (f₂ (l ++ cs))).coeff e₂ =
        (r : ℂ) * (PowerSeries.coeff K₂ (f₂ (l ++ c))).coeff e₂ +
          (r' : ℂ) * (PowerSeries.coeff K₂ (f₂ (l ++ c'))).coeff e₂) :
    seamTerm G f₁ f₂ a cs i K₁ K₂ e₁ e₂ = (r : ℂ) * seamTerm G f₁ f₂ a c i K₁ K₂ e₁ e₂ +
      (r' : ℂ) * seamTerm G f₁ f₂ a c' i K₁ K₂ e₁ e₂ := by
  choose κ hκ using fun q => h.kernelB a i q K₁ e₁
  choose μ hμ using fun q => h.kernelA c i q K₂ e₂
  choose μ' hμ' using fun q => h.kernelA c' i q K₂ e₂
  choose μs hμs hprod using fun q => exists_isSeamKernelA_combination (hμ q) (hμ' q) (hf q)
  rw [seamTerm_eq hκ hμs, seamTerm_eq hκ hμ, seamTerm_eq hκ hμ']
  refine Eq.trans (congrArg _ ?_) (configurationIntegral_combination _ _
    (h.integrable a c i K₁ K₂ e₁ e₂ κ μ hκ hμ) (h.integrable a c' i K₁ K₂ e₁ e₂ κ μ' hκ hμ')).2
  funext x y w
  simp only [signedKernelSum, hprod, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => by ring

/-- A vanishing first dependence gives no term. -/
theorem seamTerm_eq_zero_left (h : SeamContractible G f₁ f₂)
    (hf : ∀ (q : Fin k → Fin (n + 1)) (β : ∀ j, formsOn P₁ (Set.range G.seam₁) (q j : ℕ)), (PowerSeries.coeff K₁
      (f₁ (List.ofFn (fun j => seamVariableB G (i j) (β j)) ++ a))).coeff e₁ = 0) :
    seamTerm G f₁ f₂ a c i K₁ K₂ e₁ e₂ = 0 := by
  simpa using seamTerm_combination_left (r := 0) (r' := 0) (a := a) (a' := a) (c := c)
    (K₂ := K₂) (e₂ := e₂) h rfl rfl fun q β => by simpa using hf q β

/-- A vanishing second dependence gives no term. -/
theorem seamTerm_eq_zero_right (h : SeamContractible G f₁ f₂)
    (hf : ∀ (q : Fin k → Fin (n + 1)) (α : ∀ j, formsOn P₂ (Set.range G.seam₂) (n - (q j : ℕ))), (PowerSeries.coeff K₂
      (f₂ (List.ofFn (fun j => seamVariableA G (i j) (α j)) ++ c))).coeff e₂ = 0) :
    seamTerm G f₁ f₂ a c i K₁ K₂ e₁ e₂ = 0 := by
  simpa using seamTerm_combination_right (r := 0) (r' := 0) (a := a) (c := c) (c' := c)
    (K₁ := K₁) (e₁ := e₁) h fun q α => by simpa using hf q α

end FieldTheoryResults.BVBFV
