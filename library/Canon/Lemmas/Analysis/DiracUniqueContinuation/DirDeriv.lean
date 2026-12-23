/-
Directional derivatives of maps on an open set, and the vanishing of the integral of a derivative.
-/
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Directional derivatives along a family of vectors

For a family `e : ι → E` of vectors, `dirDeriv e f i x` is the derivative of `f` at `x` along
`e i`.  The calculus rules are stated for maps of class `C¹` on an open set, and a map of class
`C¹` on an open set which vanishes outside a compact subset has all derivatives of integral zero.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace ContDiff Topology

noncomputable section

namespace DiracUniqueContinuation

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivative of `f` at `x` along the `i`-th vector of the family `e`. -/
def dirDeriv (e : ι → E) (f : E → F) (i : ι) (x : E) : F :=
  fderiv ℝ f x (e i)

variable (e : ι → E) {Ω : Set E}

section Rules

variable {f : E → F} {x : E}

/-- The derivative along a vector is that of any derivative. -/
theorem dirDeriv_eq {f' : E →L[ℝ] F} (h : HasFDerivAt f f' x) (i : ι) :
    dirDeriv e f i x = f' (e i) := by
  rw [dirDeriv, h.fderiv]

/-- Derivative of a sum along a vector. -/
theorem dirDeriv_add {g : E → F} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : ι) : dirDeriv e (fun y => f y + g y) i x = dirDeriv e f i x + dirDeriv e g i x :=
  dirDeriv_eq e (hf.hasFDerivAt.add hg.hasFDerivAt) i

/-- Derivative of a difference along a vector. -/
theorem dirDeriv_sub {g : E → F} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : ι) : dirDeriv e (fun y => f y - g y) i x = dirDeriv e f i x - dirDeriv e g i x :=
  dirDeriv_eq e (hf.hasFDerivAt.sub hg.hasFDerivAt) i

/-- Derivative of a product with a real function along a vector. -/
theorem dirDeriv_smul {c : E → ℝ} (hc : DifferentiableAt ℝ c x) (hf : DifferentiableAt ℝ f x)
    (i : ι) :
    dirDeriv e (fun y => c y • f y) i x = c x • dirDeriv e f i x + dirDeriv e c i x • f x :=
  (dirDeriv_eq e (hc.hasFDerivAt.smul hf.hasFDerivAt) i).trans rfl

/-- Derivative of an operator applied to a map along a vector. -/
theorem dirDeriv_clm_apply {A : E → F →L[ℝ] G} (hA : DifferentiableAt ℝ A x)
    (hf : DifferentiableAt ℝ f x) (i : ι) :
    dirDeriv e (fun y => A y (f y)) i x = A x (dirDeriv e f i x) + dirDeriv e A i x (f x) :=
  (dirDeriv_eq e (hA.hasFDerivAt.clm_apply hf.hasFDerivAt) i).trans rfl

/-- Derivative of an inner product along a vector. -/
theorem dirDeriv_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f g : E → V} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : ι) :
    dirDeriv e (fun y => ⟪f y, g y⟫) i x = ⟪f x, dirDeriv e g i x⟫ + ⟪dirDeriv e f i x, g x⟫ :=
  (dirDeriv_eq e (hf.hasFDerivAt.inner ℝ hg.hasFDerivAt) i).trans rfl

/-- Derivative of a finite sum along a vector. -/
theorem dirDeriv_sum {κ : Type*} (s : Finset κ) {f : κ → E → F}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) (i : ι) :
    dirDeriv e (fun y => ∑ k ∈ s, f k y) i x = ∑ k ∈ s, dirDeriv e (f k) i x := by
  rw [dirDeriv_eq e (HasFDerivAt.fun_sum fun k hk => (hf k hk).hasFDerivAt) i, sum_apply]
  rfl

/-- An identity which holds on an open set can be differentiated there. -/
theorem dirDeriv_congr (hΩ : IsOpen Ω) {g : E → F} (h : EqOn f g Ω) (hx : x ∈ Ω) (i : ι) :
    dirDeriv e f i x = dirDeriv e g i x := by
  rw [dirDeriv, dirDeriv, Filter.EventuallyEq.fderiv_eq (h.eventuallyEq_of_mem (hΩ.mem_nhds hx))]

/-- The derivative along a vector of a map which is constant on an open set vanishes there. -/
theorem dirDeriv_eq_zero_of_eqOn_const (hΩ : IsOpen Ω) {c : F} (h : EqOn f (fun _ => c) Ω)
    (hx : x ∈ Ω) (i : ι) : dirDeriv e f i x = 0 := by
  rw [dirDeriv_congr e hΩ h hx, dirDeriv, fderiv_const_apply, zero_apply]

/-- Second derivatives along the family commute. -/
theorem dirDeriv_comm (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω) (hx : x ∈ Ω) (i j : ι) :
    dirDeriv e (dirDeriv e f i) j x = dirDeriv e (dirDeriv e f j) i x := by
  have hat : ContDiffAt ℝ 2 f x := hf.contDiffAt (hΩ.mem_nhds hx)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hat.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have key : ∀ a b : ι, dirDeriv e (dirDeriv e f a) b x = fderiv ℝ (fderiv ℝ f) x (e b) (e a) := by
    intro a b
    have h : HasFDerivAt (fun y => fderiv ℝ f y (e a))
        ((ContinuousLinearMap.apply ℝ F (e a)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ F (e a)).hasFDerivAt.comp x hd.hasFDerivAt
    exact (dirDeriv_eq e (f := dirDeriv e f a) h b).trans rfl
  rw [key, key]
  exact hat.isSymmSndFDerivAt (by simp) (e j) (e i)

end Rules

variable {f : E → F}

/-- The derivative along a vector loses one degree of differentiability. -/
theorem contDiffOn_dirDeriv (hΩ : IsOpen Ω) {n : ℕ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f Ω) (i : ι) :
    ContDiffOn ℝ (n : ℕ) (dirDeriv e f i) Ω := by
  have h : ContDiffOn ℝ (n : ℕ) (fderiv ℝ f) Ω :=
    hf.fderiv_of_isOpen hΩ (by norm_cast)
  exact h.clm_apply contDiffOn_const

/-- The derivative along a vector of a `C¹` map is continuous. -/
theorem continuousOn_dirDeriv (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω) (i : ι) :
    ContinuousOn (dirDeriv e f i) Ω :=
  (hf.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const

/-- A map of class `C¹` on an open set is differentiable at its points. -/
theorem differentiableAt_of_contDiffOn (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω) {x : E}
    (hx : x ∈ Ω) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero

/-- A map of class `Cⁿ` on an open set which vanishes outside a closed subset is `Cⁿ`. -/
theorem contDiff_of_eq_zero_off (hΩ : IsOpen Ω) {n : WithTop ℕ∞} {K : Set E} (hK : IsClosed K)
    (hKΩ : K ⊆ Ω) (hf : ContDiffOn ℝ n f Ω) (h0 : ∀ x ∉ K, f x = 0) : ContDiff ℝ n f := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ K
  · exact hf.contDiffAt (hΩ.mem_nhds (hKΩ hx))
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy using h0 y hy

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- A map which is continuous on an open set and vanishes outside a closed subset is
continuous. -/
theorem continuous_of_eq_zero_off (hΩ : IsOpen Ω) {K : Set E} (hK : IsClosed K)
    (hKΩ : K ⊆ Ω) (hf : ContinuousOn f Ω) (h0 : ∀ x ∉ K, f x = 0) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ K
  · exact hf.continuousAt (hΩ.mem_nhds (hKΩ hx))
  · refine (continuousAt_const (y := (0 : F))).congr ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy using (h0 y hy).symm

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] in
/-- A map which is continuous on an open set and vanishes outside a compact subset is
integrable. -/
theorem integrable_of_eq_zero_off (hΩ : IsOpen Ω) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hf : ContinuousOn f Ω) (h0 : ∀ x ∉ K, f x = 0) : Integrable f μ :=
  (continuous_of_eq_zero_off hΩ hK.isClosed hKΩ hf h0).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hK h0)

/-- The integral of a derivative of a compactly supported `C¹` function vanishes, and that
derivative is integrable. -/
theorem integral_dirDeriv_eq_zero (hΩ : IsOpen Ω) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {h : E → ℝ} (hh : ContDiffOn ℝ 1 h Ω) (h0 : ∀ x ∉ K, h x = 0) (i : ι) :
    Integrable (dirDeriv e h i) μ ∧ ∫ x, dirDeriv e h i x ∂μ = 0 := by
  have hcd : ContDiff ℝ 1 h := contDiff_of_eq_zero_off hΩ hK.isClosed hKΩ hh h0
  have hc : HasCompactSupport h := HasCompactSupport.intro hK h0
  have hcont : Continuous (dirDeriv e h i) :=
    (hcd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint : Integrable (fun x => fderiv ℝ h x (e i)) μ :=
    hcont.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ (e i))
  refine ⟨hint, ?_⟩
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ)
    (f := fun _ : E => (1 : ℝ)) (g := h) (v := e i) (by simp) (by simpa using hint)
    (by simpa using hcd.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun z _ => (hcd.differentiable one_ne_zero) z)
  simpa [dirDeriv] using this

end DiracUniqueContinuation
