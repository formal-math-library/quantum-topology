/-
The formal adjoint of a first order system between two inner product spaces.
-/
import Canon.Lemmas.Analysis.DiracSystem.FormalAdjoint.Basic
import Canon.Lemmas.Analysis.DiracSystem.Garding
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The formal adjoint of a first order system

For a system `L u = ∑ i, a i ∂ᵢ u + b u` from `F₁`-valued to `F₂`-valued functions on an open set
with density `ρ`, the formal adjoint is `w ↦ ∑ i, -(a i)† ∂ᵢ w + (b - ρ⁻¹ ∑ i, ∂ᵢ (ρ a i))† w`.
When the two spaces have the same dimension and the symbol is conformal, so is that of the
adjoint.

## Main results

* `DiracSystem.formalAdjointZero`: the term of order zero of the formal adjoint.
* `DiracSystem.integral_inner_formalAdjoint`: integration by parts.
* `DiracSystem.inner_adjoint_add_inner_adjoint`: the adjoint of a conformal symbol is conformal.
-/

open MeasureTheory Set Filter Topology Module
open scoped RealInnerProductSpace ContDiff
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)

noncomputable section

namespace DiracSystem

variable {F₁ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [CompleteSpace F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [CompleteSpace F₂]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]

/-- The term of order zero of the formal adjoint of a system for the density `ρ`. -/
def formalAdjointZero (v : ι → E) (ρ : E → ℝ) (a : ι → E → F₁ →L[ℝ] F₂)
    (b : E → F₁ →L[ℝ] F₂) (y : E) : F₂ →L[ℝ] F₁ :=
  adjoint (b y - (ρ y)⁻¹ • ∑ i, fderiv ℝ (fun z => ρ z • a i z) y (v i))

/-- The term of order zero of the formal adjoint of a smooth system is smooth. -/
theorem contDiffOn_formalAdjointZero {U : Set E} (hU : IsOpen U) (v : ι → E) {ρ : E → ℝ}
    {a : ι → E → F₁ →L[ℝ] F₂} {b : E → F₁ →L[ℝ] F₂} (hρ : ContDiffOn ℝ ∞ ρ U)
    (hρ0 : ∀ y ∈ U, ρ y ≠ 0) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (formalAdjointZero v ρ a b) U :=
  contDiff_adjoint.comp_contDiffOn (hb.sub ((hρ.inv hρ0).smul (ContDiffOn.sum fun i _ =>
    (((hρ.smul (ha i)).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const))))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- A system and its formal adjoint are adjoint for the density, when one of the two functions
vanishes outside a compact subset of the open set. -/
theorem integral_inner_formalAdjoint {U K : Set E} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (v : ι → E) {ρ : E → ℝ} {a : ι → E → F₁ →L[ℝ] F₂} {b : E → F₁ →L[ℝ] F₂}
    (hρ : ContDiffOn ℝ 1 ρ U) (hρ0 : ∀ y ∈ U, ρ y ≠ 0) (ha : ∀ i, ContDiffOn ℝ 1 (a i) U)
    (hb : ContinuousOn b U) {u : E → F₁} {w : E → F₂} (hu : ContDiffOn ℝ 1 u U)
    (hw : ContDiffOn ℝ 1 w U) (h0 : (∀ x ∉ K, u x = 0) ∨ ∀ x ∉ K, w x = 0) :
    ∫ x, ρ x * ⟪(∑ i, a i x (fderiv ℝ u x (v i))) + b x (u x), w x⟫ ∂μ =
      ∫ x, ρ x * ⟪u x, (∑ i, (-adjoint (a i x)) (fderiv ℝ w x (v i))) +
        formalAdjointZero v ρ a b x (w x)⟫ ∂μ := by
  -- outside `K` one of the two functions vanishes with its derivative
  have hout : ∀ x ∉ K, (u x = 0 ∧ fderiv ℝ u x = 0) ∨ (w x = 0 ∧ fderiv ℝ w x = 0) := by
    intro x hx
    have hev : ∀ᶠ y in 𝓝 x, y ∉ K := hK.isClosed.isOpen_compl.mem_nhds hx
    rcases h0 with h | h
    · exact .inl ⟨h x hx, (Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : F₁)) (hev.mono h)).trans
        (fderiv_const_apply _)⟩
    · exact .inr ⟨h x hx, (Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : F₂)) (hev.mono h)).trans
        (fderiv_const_apply _)⟩
  have hint : ∀ h : E → ℝ, ContinuousOn h U → (∀ x ∉ K, h x = 0) → Integrable h μ := by
    intro h hc h0'
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro hK h0')
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ U
    · exact hc.continuousAt (hU.mem_nhds hx)
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      exact (eventually_mem_set.2 (hK.isClosed.isOpen_compl.mem_nhds fun hxK => hx (hKU hxK))).mono
        fun y hy => (h0' y hy).symm
  set h : ι → E → ℝ := fun i x => ⟪(ρ x • a i x) (u x), w x⟫ with hh_def
  have hh0 : ∀ i, ∀ x ∉ K, h i x = 0 := fun i x hx => by
    rcases hout x hx with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp [hh_def, h1]
  have hh : ∀ i, ContDiff ℝ 1 (h i) := fun i => contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ U
    · exact (((hρ.smul (ha i)).clm_apply hu).inner ℝ hw).contDiffAt (hU.mem_nhds hx)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((eventually_mem_set.2 (hK.isClosed.isOpen_compl.mem_nhds fun hxK => hx (hKU hxK))).mono
          fun y hy => hh0 i y hy)
  have hpt : ∀ x, ρ x * ⟪(∑ i, a i x (fderiv ℝ u x (v i))) + b x (u x), w x⟫ -
      ρ x * ⟪u x, (∑ i, (-adjoint (a i x)) (fderiv ℝ w x (v i))) +
        formalAdjointZero v ρ a b x (w x)⟫ = ∑ i, fderiv ℝ (h i) x (v i) := by
    intro x
    by_cases hx : x ∈ K
    · have hxU := hU.mem_nhds (hKU hx)
      have key : ∀ i, fderiv ℝ (h i) x (v i) =
          ρ x * ⟪a i x (fderiv ℝ u x (v i)), w x⟫ + ρ x * ⟪a i x (u x), fderiv ℝ w x (v i)⟫ +
            ⟪fderiv ℝ (fun y => ρ y • a i y) x (v i) (u x), w x⟫ := fun i => by
        have dρ := (hρ.contDiffAt hxU).differentiableAt one_ne_zero
        have da := ((ha i).contDiffAt hxU).differentiableAt one_ne_zero
        have du := (hu.contDiffAt hxU).differentiableAt one_ne_zero
        have dw := (hw.contDiffAt hxU).differentiableAt one_ne_zero
        have d1 : HasFDerivAt (fun y => ρ y • a i y) (fderiv ℝ (fun y => ρ y • a i y) x) x :=
          (dρ.smul da).hasFDerivAt
        have d2 := (d1.clm_apply du.hasFDerivAt).inner ℝ dw.hasFDerivAt
        rw [hh_def, d2.fderiv]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          fderivInnerCLM_apply, add_apply, smul_apply, ContinuousLinearMap.flip_apply,
          real_inner_smul_left, inner_add_left]
        ring
      have hρx := hρ0 x (hKU hx)
      have hz : ρ x * ⟪u x, formalAdjointZero v ρ a b x (w x)⟫ = ρ x * ⟪b x (u x), w x⟫ -
          ∑ i, ⟪fderiv ℝ (fun y => ρ y • a i y) x (v i) (u x), w x⟫ := by
        rw [formalAdjointZero, adjoint_inner_right, sub_apply, inner_sub_left, mul_sub]
        simp only [smul_apply, sum_apply, real_inner_smul_left, sum_inner]
        rw [← mul_assoc, mul_inv_cancel₀ hρx, one_mul]
      simp only [key, inner_add_left, inner_add_right, mul_add, sum_inner, inner_sum, hz,
        neg_apply, inner_neg_right, adjoint_inner_right, Finset.sum_add_distrib,
        Finset.mul_sum, mul_neg, Finset.sum_neg_distrib]
      ring
    · have hz : ∀ i, fderiv ℝ (h i) x = 0 := fun i => by
        have h' : h i =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
          (eventually_mem_set.2 (hK.isClosed.isOpen_compl.mem_nhds hx)).mono
            fun y hy => hh0 i y hy
        rw [h'.fderiv_eq, fderiv_const_apply]
      rcases hout x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hz]
  have hdu : ∀ i, ContinuousOn (fun x => fderiv ℝ u x (v i)) U := fun i =>
    (hu.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hdw : ∀ i, ContinuousOn (fun x => fderiv ℝ w x (v i)) U := fun i =>
    (hw.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hzc : ContinuousOn (formalAdjointZero v ρ a b) U :=
    (contDiff_adjoint (n := 0)).continuous.comp_continuousOn
      (hb.sub ((hρ.continuousOn.inv₀ hρ0).smul (continuousOn_finsetSum _ fun i _ =>
        (((hρ.smul (ha i)).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const))))
  have i1 : Integrable (fun x => ρ x * ⟪(∑ i, a i x (fderiv ℝ u x (v i))) + b x (u x), w x⟫) μ :=
    hint _ (hρ.continuousOn.mul (((continuousOn_finsetSum _ fun i _ =>
      (ha i).continuousOn.clm_apply (hdu i)).add (hb.clm_apply hu.continuousOn)).inner
        hw.continuousOn)) fun x hx => by
      rcases hout x hx with ⟨h1, h2⟩ | ⟨h1, -⟩ <;> simp [*]
  have i2 : Integrable (fun x => ρ x * ⟪u x, (∑ i, (-adjoint (a i x)) (fderiv ℝ w x (v i))) +
      formalAdjointZero v ρ a b x (w x)⟫) μ :=
    hint _ (hρ.continuousOn.mul (hu.continuousOn.inner ((continuousOn_finsetSum _ fun i _ =>
      ((contDiff_adjoint (n := 0)).continuous.comp_continuousOn (ha i).continuousOn).neg.clm_apply
        (hdw i)).add (hzc.clm_apply hw.continuousOn)))) fun x hx => by
      rcases hout x hx with ⟨h1, -⟩ | ⟨h1, h2⟩ <;> simp [*]
  have hzero : ∫ x, ∑ i, fderiv ℝ (h i) x (v i) ∂μ = 0 := by
    rw [integral_finsetSum _ fun i _ => ?_]
    · exact Finset.sum_eq_zero fun i _ =>
        integral_fderiv_apply_eq_zero (hh i) (HasCompactSupport.intro hK (hh0 i)) (v i)
    · exact (((hh i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
        |>.integrable_of_hasCompactSupport
          ((HasCompactSupport.intro hK (hh0 i)).fderiv_apply ℝ (v i))
  rw [← sub_eq_zero, ← integral_sub i1 i2, integral_congr_ae (ae_of_all _ hpt), hzero]

omit [Fintype ι] in
/-- Between spaces of the same dimension the adjoints of the operators of a conformal symbol
form a conformal symbol. -/
theorem inner_adjoint_add_inner_adjoint [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂]
    (hd : finrank ℝ F₁ = finrank ℝ F₂) {A : ι → F₁ →L[ℝ] F₂} {g : ι → ι → ℝ}
    (hA : ∀ i j p q, ⟪A i p, A j q⟫ + ⟪A j p, A i q⟫ = 2 * g i j * ⟪p, q⟫) (i j : ι) (w w' : F₂) :
    ⟪adjoint (A i) w, adjoint (A j) w'⟫ + ⟪adjoint (A j) w, adjoint (A i) w'⟫ =
      2 * g i j * ⟪w, w'⟫ := by
  have key : ∀ (S : F₁ →L[ℝ] F₂) (c : ℝ), (∀ p q, ⟪S p, S q⟫ = c * ⟪p, q⟫) →
      ∀ w w', ⟪adjoint S w, adjoint S w'⟫ = c * ⟪w, w'⟫ := by
    intro S c hS w w'
    have hSS : ∀ p, adjoint S (S p) = c • p := fun p => ext_inner_right ℝ fun q => by
      rw [adjoint_inner_left, hS, real_inner_smul_left]
    rcases eq_or_ne c 0 with rfl | hc
    · have hS0 : S = 0 := ContinuousLinearMap.ext fun p => by
        simpa using (inner_self_eq_zero (𝕜 := ℝ)).1 ((hS p p).trans (zero_mul _))
      simp [hS0]
    have hinj : Function.Injective (S : F₁ →ₗ[ℝ] F₂) := fun p q h => by
      have h' := congrArg (adjoint S) h
      simp only [ContinuousLinearMap.coe_coe, hSS] at h'
      exact smul_right_injective F₁ hc h'
    obtain ⟨p, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hinj w
    obtain ⟨q, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hinj w'
    simp only [ContinuousLinearMap.coe_coe, hSS, hS, real_inner_smul_left, real_inner_smul_right]
  have hd' : ∀ i p q, ⟪A i p, A i q⟫ = g i i * ⟪p, q⟫ := fun i p q => by
    linarith [hA i i p q]
  have h := key (A i + A j) (g i i + g j j + 2 * g i j) (fun p q => by
    simp only [add_apply, inner_add_left, inner_add_right]
    linear_combination hd' i p q + hd' j p q + hA i j p q) w w'
  simp only [map_add, add_apply, inner_add_left, inner_add_right] at h
  linear_combination h - key _ _ (hd' i) w w' - key _ _ (hd' j) w w'

end DiracSystem
