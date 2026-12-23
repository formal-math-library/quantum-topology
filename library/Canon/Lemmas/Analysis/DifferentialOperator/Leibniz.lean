/-
Partial derivatives of a map obtained by applying an operator valued map to a vector valued one.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Pi.Interval
import Mathlib.Order.Interval.Finset.Nat
import Canon.Lemmas.Analysis.DifferentialOperator.PartialDeriv

/-!
# The expansion of `∂ᵅ (B f)`

For smooth `B : (ι → ℝ) → F →L[𝕜] G` the map `f ↦ ∂ᵅ (B f)` is a sum of the terms
`c γ ∂ᵞ f` over `γ ≤ α`, with smooth coefficients `c γ` and with `c α = B`.

## Main results

* `DifferentialOperator.fderiv_clm_apply_real`: the product rule for linear maps.
* `DifferentialOperator.exists_multiPartial_clm_apply`: the expansion.
-/

open Set EllipticTorus
open scoped ContDiff

noncomputable section

namespace DifferentialOperator

variable {ι : Type*} [Fintype ι] {U : Set (ι → ℝ)}
variable {𝕜 : Type*} [RCLike 𝕜] {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedSpace 𝕜 G] [IsScalarTower ℝ 𝕜 G]

/-- A directional derivative of a map smooth on an open set is smooth there. -/
theorem contDiffOn_fderiv_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f U) (v : E) : ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x v) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

/-- Applying a family of linear maps to a smooth map is smooth over the reals. -/
theorem contDiffOn_clm_apply_real {B : (ι → ℝ) → F →L[𝕜] G} {f : (ι → ℝ) → F}
    (hB : ContDiffOn ℝ ∞ B U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun x => B x (f x)) U :=
  ((ContinuousLinearMap.restrictScalarsL 𝕜 F G ℝ ℝ).contDiff.comp_contDiffOn hB).clm_apply hf

/-- The product rule for a family of linear maps applied to a map, over the reals. -/
theorem fderiv_clm_apply_real {B : (ι → ℝ) → F →L[𝕜] G} {f : (ι → ℝ) → F} {x : ι → ℝ}
    (hB : DifferentiableAt ℝ B x) (hf : DifferentiableAt ℝ f x) (v : ι → ℝ) :
    fderiv ℝ (fun y => B y (f y)) x v = fderiv ℝ B x v (f x) + B x (fderiv ℝ f x v) := by
  have h : HasFDerivAt (fun y => B y (f y)) _ x :=
    ((ContinuousLinearMap.restrictScalarsL 𝕜 F G ℝ ℝ).hasFDerivAt.comp x
      hB.hasFDerivAt).clm_apply hf.hasFDerivAt
  rw [h.fderiv]
  simp [add_comm]

/-- A map smooth on an open set is differentiable at its points. -/
theorem differentiableAt_of_contDiffOn {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (hU : IsOpen U) {g : (ι → ℝ) → H} (hg : ContDiffOn ℝ ∞ g U) {x : ι → ℝ} (hx : x ∈ U) :
    DifferentiableAt ℝ g x :=
  (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

variable [DecidableEq ι]

/-- The derivative `∂ᵅ (B f)` is a combination of the `∂ᵞ f`, `γ ≤ α`, with smooth coefficients,
the one of `∂ᵅ f` being `B`. -/
theorem exists_multiPartial_clm_apply (hU : IsOpen U) (α : ι → ℕ) {B : (ι → ℝ) → F →L[𝕜] G}
    (hB : ContDiffOn ℝ ∞ B U) :
    ∃ c : (ι → ℕ) → (ι → ℝ) → F →L[𝕜] G, (∀ γ, ContDiffOn ℝ ∞ (c γ) U) ∧ c α = B ∧
      ∀ f : (ι → ℝ) → F, ContDiffOn ℝ ∞ f U →
        EqOn (multiPartial α fun x => B x (f x))
          (fun x => ∑ γ ∈ Finset.Iic α, c γ x (multiPartial γ f x)) U := by
  classical
  induction α using multiIndex_induction with
  | zero =>
    refine ⟨fun _ => B, fun _ => hB, rfl, fun f _ x _ => ?_⟩
    rw [multiPartial_zero]
    dsimp only
    rw [show Finset.Iic (0 : ι → ℕ) = {0} from Finset.ext fun γ => by
      simp only [Finset.mem_Iic, Finset.mem_singleton]
      exact ⟨fun h => funext fun j => Nat.le_zero.1 (h j), fun h => h.le⟩,
      Finset.sum_singleton, multiPartial_zero]
  | add_single α i ih =>
    obtain ⟨c, hc, hcα, hsum⟩ := ih
    set e : ι → ℕ := Pi.single i 1
    refine ⟨fun γ x => (if γ ≤ α then fderiv ℝ (c γ) x (coordVector i) else 0) +
      if e ≤ γ then c (γ - e) x else 0, fun γ => ?_, ?_, fun f hf x hx => ?_⟩
    · refine ContDiffOn.add ?_ ?_ <;> split_ifs
      exacts [contDiffOn_fderiv_apply hU (hc γ) _, contDiffOn_const, hc _, contDiffOn_const]
    · funext x
      have h1 : ¬α + e ≤ α := fun h => by simpa [e] using h i
      have h2 : α + e - e = α := funext fun j => Nat.add_sub_cancel ..
      simp [h1, ← hcα, h2]
    · have hite : ∀ (p : Prop) [Decidable p] (T : F →L[𝕜] G) (y : F),
          (if p then T else 0) y = if p then T y else 0 := fun p _ T y => by
        split_ifs <;> simp
      rw [multiPartial_single_add hU α i (contDiffOn_clm_apply_real hB hf) hx]
      dsimp only
      rw [(Filter.eventuallyEq_of_mem (hU.mem_nhds hx) (hsum f hf)).fderiv_eq,
        fderiv_fun_sum fun γ _ =>
          differentiableAt_of_contDiffOn hU
            (contDiffOn_clm_apply_real (hc γ) (contDiffOn_multiPartial hU hf γ)) hx,
        sum_apply]
      simp only [fderiv_clm_apply_real (differentiableAt_of_contDiffOn hU (hc _) hx)
        (differentiableAt_of_contDiffOn hU (contDiffOn_multiPartial hU hf _) hx), add_apply,
        Finset.sum_add_distrib, hite, ← Finset.sum_filter]
      congr 1
      · refine Finset.sum_congr (Finset.ext fun γ => ?_) fun _ _ => rfl
        simp only [Finset.mem_filter, Finset.mem_Iic]
        exact ⟨fun h => ⟨h.trans le_self_add, h⟩, fun h => h.2⟩
      · refine Finset.sum_nbij' (· + e) (· - e) (fun γ hγ => ?_) (fun γ hγ => ?_)
          (fun γ _ => funext fun j => Nat.add_sub_cancel ..) (fun γ hγ => ?_) fun γ _ => ?_
        · simp only [Finset.mem_Iic] at hγ
          simp only [Finset.mem_filter, Finset.mem_Iic]
          exact ⟨fun j => Nat.add_le_add_right (hγ j) _, fun j => Nat.le_add_left _ _⟩
        · simp only [Finset.mem_filter, Finset.mem_Iic] at hγ ⊢
          exact fun j => Nat.sub_le_iff_le_add.2 (hγ.1 j)
        · simp only [Finset.mem_filter] at hγ
          exact funext fun j => Nat.sub_add_cancel (hγ.2 j)
        · rw [show γ + e - e = γ from funext fun j => Nat.add_sub_cancel ..,
            multiPartial_single_add hU γ i hf hx]

end DifferentialOperator
