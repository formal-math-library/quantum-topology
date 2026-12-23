/-
Symmetry of first order systems with respect to a density.
-/
import Canon.Lemmas.Analysis.DiracSystem.Garding

/-!
# Symmetric first order systems

A system `L u = ∑ i, a i (∂ᵢ u) + b u` with skew symbol is symmetric for the inner product with
density `ρ` as soon as the skew part of `ρ b` is half the divergence of `ρ a`, in the form
`ρ (b - bᵀ) = ∑ i, ∂ᵢ (ρ a i)`.  No differentiability of `b` is needed.

## Main results

* `DiracSystem.integral_density_inner_symm`: symmetry against functions with compact support.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace DiracSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*} [Fintype ι]

/-- A system with skew symbol whose zero order term balances the divergence of the symbol is
symmetric for the density `ρ` against functions with compact support in the open set. -/
theorem integral_density_inner_symm {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (v : ι → E) {ρ : E → ℝ} {a : ι → E → F →L[ℝ] F} {b : E → F →L[ℝ] F}
    (hρ : ContDiffOn ℝ 1 ρ U) (ha : ∀ i, ContDiffOn ℝ 1 (a i) U) (hb : ContinuousOn b U)
    (hskew : ∀ i, ∀ x ∈ U, ∀ p q, ⟪a i x p, q⟫ = -⟪p, a i x q⟫)
    (hdiv : ∀ x ∈ U, ∀ p q, ρ x * (⟪b x p, q⟫ - ⟪p, b x q⟫) =
      ∑ i, ⟪fderiv ℝ (fun y => ρ y • a i y) x (v i) p, q⟫)
    {u w : E → F} (hu : ContDiffOn ℝ 1 u U) (hw : ContDiffOn ℝ 1 w U)
    (hw0 : ∀ x ∉ K, w x = 0) :
    ∫ x, ρ x * ⟪(∑ i, a i x (fderiv ℝ u x (v i))) + b x (u x), w x⟫ ∂μ =
      ∫ x, ρ x * ⟪u x, (∑ i, a i x (fderiv ℝ w x (v i))) + b x (w x)⟫ ∂μ := by
  have hev : ∀ x ∉ K, w =ᶠ[𝓝 x] fun _ => 0 := fun x hx =>
    (eventually_mem_set.2 (hK.isClosed.isOpen_compl.mem_nhds hx)).mono fun y hy => hw0 y hy
  have hdw : ∀ x ∉ K, fderiv ℝ w x = 0 := fun x hx => by
    rw [(hev x hx).fderiv_eq, fderiv_const_apply]
  -- continuity and integrability of functions that vanish outside `K`
  have hint : ∀ h : E → ℝ, ContinuousOn h U → (∀ x ∉ K, h x = 0) → Integrable h μ := by
    intro h hc h0
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro hK h0)
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ U
    · exact hc.continuousAt (hU.mem_nhds hx)
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      exact (eventually_mem_set.2 (hK.isClosed.isOpen_compl.mem_nhds fun hxK => hx (hKU hxK))).mono
        fun y hy => (h0 y hy).symm
  let h : ι → E → ℝ := fun i x => ρ x * ⟪a i x (u x), w x⟫
  have hh0 : ∀ i, ∀ x ∉ K, h i x = 0 := fun i x hx => by simp [h, hw0 x hx]
  have hh : ∀ i, ContDiff ℝ 1 (h i) := fun i => contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ U
    · exact ((hρ.mul (((ha i).clm_apply hu).inner ℝ hw)).contDiffAt (hU.mem_nhds hx))
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((eventually_mem_set.2 (hK.isClosed.isOpen_compl.mem_nhds fun hxK => hx (hKU hxK))).mono
          fun y hy => hh0 i y hy)
  have hpt : ∀ x, ρ x * ⟪(∑ i, a i x (fderiv ℝ u x (v i))) + b x (u x), w x⟫ -
      ρ x * ⟪u x, (∑ i, a i x (fderiv ℝ w x (v i))) + b x (w x)⟫ =
        ∑ i, fderiv ℝ (h i) x (v i) := by
    intro x
    by_cases hx : x ∈ K
    · have hxU := hU.mem_nhds (hKU hx)
      have key : ∀ i, fderiv ℝ (h i) x (v i) =
          ρ x * ⟪a i x (fderiv ℝ u x (v i)), w x⟫ - ρ x * ⟪u x, a i x (fderiv ℝ w x (v i))⟫ +
            ⟪fderiv ℝ (fun y => ρ y • a i y) x (v i) (u x), w x⟫ := fun i => by
        have dρ := (hρ.contDiffAt hxU).differentiableAt one_ne_zero
        have da := ((ha i).contDiffAt hxU).differentiableAt one_ne_zero
        have du := (hu.contDiffAt hxU).differentiableAt one_ne_zero
        have dw := (hw.contDiffAt hxU).differentiableAt one_ne_zero
        have e : h i = fun y => ⟪(ρ y • a i y) (u y), w y⟫ := funext fun y => by
          rw [smul_apply, real_inner_smul_left]
        have d1 : HasFDerivAt (fun y => ρ y • a i y) (fderiv ℝ (fun y => ρ y • a i y) x) x :=
          (dρ.smul da).hasFDerivAt
        have d2 := (d1.clm_apply du.hasFDerivAt).inner ℝ dw.hasFDerivAt
        rw [e, d2.fderiv]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          fderivInnerCLM_apply, add_apply, smul_apply, ContinuousLinearMap.flip_apply,
          real_inner_smul_left, inner_add_left]
        rw [hskew i x (hKU hx) (u x) (fderiv ℝ w x (v i))]
        ring
      simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← hdiv x (hKU hx) (u x) (w x), inner_add_left, inner_add_right, sum_inner, inner_sum,
        mul_add, Finset.mul_sum, mul_sub]
      ring
    · have hz : ∀ i, fderiv ℝ (h i) x = 0 := fun i => by
        have h' : h i =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
          (eventually_mem_set.2 (hK.isClosed.isOpen_compl.mem_nhds hx)).mono
            fun y hy => hh0 i y hy
        rw [h'.fderiv_eq, fderiv_const_apply]
      simp [hw0 x hx, hdw x hx, hz]
  have hd : ∀ (g : E → F), ContDiffOn ℝ 1 g U → ∀ i, ContinuousOn
      (fun x => fderiv ℝ g x (v i)) U := fun g hg i =>
    ((hg.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)
  have hL : ∀ (g : E → F), ContDiffOn ℝ 1 g U →
      ContinuousOn (fun x => (∑ i, a i x (fderiv ℝ g x (v i))) + b x (g x)) U := fun g hg =>
    (continuousOn_finsetSum _ fun i _ => (ha i).continuousOn.clm_apply (hd g hg i)).add
      (hb.clm_apply hg.continuousOn)
  have i1 : Integrable
      (fun x => ρ x * ⟪(∑ i, a i x (fderiv ℝ u x (v i))) + b x (u x), w x⟫) μ :=
    hint _ (hρ.continuousOn.mul ((hL u hu).inner hw.continuousOn)) fun x hx => by
      simp [hw0 x hx]
  have i2 : Integrable
      (fun x => ρ x * ⟪u x, (∑ i, a i x (fderiv ℝ w x (v i))) + b x (w x)⟫) μ :=
    hint _ (hρ.continuousOn.mul (hu.continuousOn.inner (hL w hw))) fun x hx => by
      simp [hw0 x hx, hdw x hx]
  rw [← sub_eq_zero, ← integral_sub i1 i2]
  simp only [hpt]
  rw [integral_finsetSum _ fun i _ => ?_]
  · exact Finset.sum_eq_zero fun i _ =>
      integral_fderiv_apply_eq_zero (hh i) (HasCompactSupport.intro hK (hh0 i)) (v i)
  · exact (((hh i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport
        ((HasCompactSupport.intro hK (hh0 i)).fderiv_apply ℝ (v i))

end DiracSystem
