import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# The complex coordinate of the plane as a real-linear equivalence

The plane of pairs `σ = (σ¹, σ²)` of real numbers, written `Fin 2 → ℝ`, is identified with `ℂ`
by the complex coordinate `z = σ¹ + iσ²`.

* `WorldsheetCoordinate.equiv`: the coordinate `z` as a continuous real-linear equivalence, with
  its values and those of its inverse.
* `WorldsheetCoordinate.fderiv_z_single_zero` and the three lemmas after it: the partial
  derivatives of the coordinates `z = σ¹ + iσ²` and `z̄ = σ¹ - iσ²`.
* `WorldsheetCoordinate.differentiableAt_comp_symm_iff`,
  `WorldsheetCoordinate.fderiv_comp_symm_one`, `WorldsheetCoordinate.fderiv_comp_symm_I`: a
  function `f` of `σ` and the function `w ↦ f (re w, im w)` of the complex coordinate are
  differentiable at corresponding points, and the derivatives of the second in the directions
  `1` and `i` are the two partial derivatives of the first.
* `WorldsheetCoordinate.not_continuousAt_ite`, `WorldsheetCoordinate.fderiv_ite`: the function
  with the value `1` at the origin and `0` elsewhere is not continuous, and its Fréchet
  derivative is zero at every point.
-/

namespace WorldsheetCoordinate

/-- The complex coordinate `z = σ¹ + iσ²` of the plane, as a continuous real-linear
equivalence. -/
noncomputable def equiv : (Fin 2 → ℝ) ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).trans Complex.equivRealProdCLM.symm

theorem equiv_apply (σ : Fin 2 → ℝ) :
    equiv σ = ((σ 0 : ℝ) : ℂ) + Complex.I * ((σ 1 : ℝ) : ℂ) := by
  rw [mul_comm]
  exact Complex.equivRealProdCLM_symm_apply (σ 0, σ 1)

theorem equiv_symm_apply (w : ℂ) : equiv.symm w = ![w.re, w.im] := by
  apply equiv.injective
  rw [ContinuousLinearEquiv.apply_symm_apply, equiv_apply, mul_comm]
  exact (Complex.re_add_im w).symm

theorem equiv_single_zero : equiv (Pi.single 0 1) = 1 := by
  simp [equiv_apply]

theorem equiv_single_one : equiv (Pi.single 1 1) = Complex.I := by
  simp [equiv_apply]

theorem equiv_symm_one : equiv.symm 1 = Pi.single 0 1 := by
  rw [← equiv_single_zero, ContinuousLinearEquiv.symm_apply_apply]

theorem equiv_symm_I : equiv.symm Complex.I = Pi.single 1 1 := by
  rw [← equiv_single_one, ContinuousLinearEquiv.symm_apply_apply]

theorem hasFDerivAt_z (σ : Fin 2 → ℝ) :
    HasFDerivAt (fun τ : Fin 2 → ℝ => ((τ 0 : ℝ) : ℂ) + Complex.I * ((τ 1 : ℝ) : ℂ))
      (equiv : (Fin 2 → ℝ) →L[ℝ] ℂ) σ := by
  have h : (fun τ : Fin 2 → ℝ => ((τ 0 : ℝ) : ℂ) + Complex.I * ((τ 1 : ℝ) : ℂ)) = equiv :=
    funext fun τ => (equiv_apply τ).symm
  rw [h]
  exact (equiv : (Fin 2 → ℝ) →L[ℝ] ℂ).hasFDerivAt

/-- The complex conjugate coordinate `z̄ = σ¹ - iσ²`, as a continuous real-linear map. -/
noncomputable def conjEquiv : (Fin 2 → ℝ) ≃L[ℝ] ℂ := equiv.trans Complex.conjCLE

theorem conjEquiv_apply (σ : Fin 2 → ℝ) :
    conjEquiv σ = ((σ 0 : ℝ) : ℂ) - Complex.I * ((σ 1 : ℝ) : ℂ) := by
  simp [conjEquiv, equiv_apply, sub_eq_add_neg]

theorem hasFDerivAt_zbar (σ : Fin 2 → ℝ) :
    HasFDerivAt (fun τ : Fin 2 → ℝ => ((τ 0 : ℝ) : ℂ) - Complex.I * ((τ 1 : ℝ) : ℂ))
      (conjEquiv : (Fin 2 → ℝ) →L[ℝ] ℂ) σ := by
  have h : (fun τ : Fin 2 → ℝ => ((τ 0 : ℝ) : ℂ) - Complex.I * ((τ 1 : ℝ) : ℂ)) = conjEquiv :=
    funext fun τ => (conjEquiv_apply τ).symm
  rw [h]
  exact (conjEquiv : (Fin 2 → ℝ) →L[ℝ] ℂ).hasFDerivAt

theorem fderiv_z_single_zero (σ : Fin 2 → ℝ) :
    fderiv ℝ (fun τ : Fin 2 → ℝ => ((τ 0 : ℝ) : ℂ) + Complex.I * ((τ 1 : ℝ) : ℂ)) σ
      (Pi.single 0 1) = 1 := by
  rw [(hasFDerivAt_z σ).fderiv]
  exact equiv_single_zero

theorem fderiv_z_single_one (σ : Fin 2 → ℝ) :
    fderiv ℝ (fun τ : Fin 2 → ℝ => ((τ 0 : ℝ) : ℂ) + Complex.I * ((τ 1 : ℝ) : ℂ)) σ
      (Pi.single 1 1) = Complex.I := by
  rw [(hasFDerivAt_z σ).fderiv]
  exact equiv_single_one

theorem fderiv_zbar_single_zero (σ : Fin 2 → ℝ) :
    fderiv ℝ (fun τ : Fin 2 → ℝ => ((τ 0 : ℝ) : ℂ) - Complex.I * ((τ 1 : ℝ) : ℂ)) σ
      (Pi.single 0 1) = 1 := by
  rw [(hasFDerivAt_zbar σ).fderiv]
  simp [conjEquiv_apply]

theorem fderiv_zbar_single_one (σ : Fin 2 → ℝ) :
    fderiv ℝ (fun τ : Fin 2 → ℝ => ((τ 0 : ℝ) : ℂ) - Complex.I * ((τ 1 : ℝ) : ℂ)) σ
      (Pi.single 1 1) = -Complex.I := by
  rw [(hasFDerivAt_zbar σ).fderiv]
  simp [conjEquiv_apply]

theorem comp_symm_eq {E : Type*} (f : (Fin 2 → ℝ) → E) :
    (fun w : ℂ => f ![w.re, w.im]) = f ∘ equiv.symm :=
  funext fun w => by rw [Function.comp_apply, equiv_symm_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem differentiableAt_comp_symm_iff (f : (Fin 2 → ℝ) → E) (σ : Fin 2 → ℝ) :
    DifferentiableAt ℝ (fun w : ℂ => f ![w.re, w.im])
      (((σ 0 : ℝ) : ℂ) + Complex.I * ((σ 1 : ℝ) : ℂ)) ↔ DifferentiableAt ℝ f σ := by
  rw [comp_symm_eq, ← equiv_apply, ContinuousLinearEquiv.comp_right_differentiableAt_iff,
    ContinuousLinearEquiv.symm_apply_apply]

theorem fderiv_comp_symm (f : (Fin 2 → ℝ) → E) (σ : Fin 2 → ℝ) (w : ℂ) :
    fderiv ℝ (fun w : ℂ => f ![w.re, w.im])
      (((σ 0 : ℝ) : ℂ) + Complex.I * ((σ 1 : ℝ) : ℂ)) w = fderiv ℝ f σ (equiv.symm w) := by
  rw [comp_symm_eq, ← equiv_apply, ContinuousLinearEquiv.comp_right_fderiv,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem fderiv_comp_symm_one (f : (Fin 2 → ℝ) → E) (σ : Fin 2 → ℝ) :
    fderiv ℝ (fun w : ℂ => f ![w.re, w.im])
      (((σ 0 : ℝ) : ℂ) + Complex.I * ((σ 1 : ℝ) : ℂ)) 1 = fderiv ℝ f σ (Pi.single 0 1) := by
  rw [fderiv_comp_symm, equiv_symm_one]

theorem fderiv_comp_symm_I (f : (Fin 2 → ℝ) → E) (σ : Fin 2 → ℝ) :
    fderiv ℝ (fun w : ℂ => f ![w.re, w.im])
      (((σ 0 : ℝ) : ℂ) + Complex.I * ((σ 1 : ℝ) : ℂ)) Complex.I =
      fderiv ℝ f σ (Pi.single 1 1) := by
  rw [fderiv_comp_symm, equiv_symm_I]

/-- The function with the value `1` at the origin of the plane and `0` elsewhere is not
continuous at the origin. -/
theorem not_continuousAt_ite :
    ¬ContinuousAt (fun τ : Fin 2 → ℝ => if τ = 0 then (1 : ℂ) else 0) 0 := by
  intro hc
  have h2 : Filter.Tendsto (fun t : ℝ => (Pi.single 0 t : Fin 2 → ℝ)) (nhdsWithin 0 {0}ᶜ)
      (nhds 0) := by
    have : Continuous fun t : ℝ => (Pi.single 0 t : Fin 2 → ℝ) :=
      continuous_single (A := fun _ : Fin 2 => ℝ) 0
    have h3 := this.tendsto 0
    rw [Pi.single_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have h4 := hc.tendsto.comp h2
  have h5 : (fun τ : Fin 2 → ℝ => if τ = 0 then (1 : ℂ) else 0) ∘
      (fun t : ℝ => (Pi.single 0 t : Fin 2 → ℝ)) =ᶠ[nhdsWithin 0 {0}ᶜ] fun _ => (0 : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have : (Pi.single 0 t : Fin 2 → ℝ) ≠ 0 := by
      intro e
      exact ht (by simpa using congrFun e 0)
    simp [this]
  have h6 := tendsto_nhds_unique (h4.congr' h5) tendsto_const_nhds
  simp at h6

/-- The Fréchet derivative of the function with the value `1` at the origin of the plane and `0`
elsewhere vanishes at every point: at the origin the function is not differentiable, and
elsewhere it is locally zero. -/
theorem fderiv_ite (σ : Fin 2 → ℝ) :
    fderiv ℝ (fun τ : Fin 2 → ℝ => if τ = 0 then (1 : ℂ) else 0) σ = 0 := by
  by_cases hσ : σ = 0
  · subst hσ
    exact fderiv_zero_of_not_differentiableAt fun h => not_continuousAt_ite h.continuousAt
  · have h : (fun τ : Fin 2 → ℝ => if τ = 0 then (1 : ℂ) else 0) =ᶠ[nhds σ] fun _ => (0 : ℂ) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hσ] with τ hτ
      simp [Set.mem_compl_singleton_iff.mp hτ]
    rw [h.fderiv_eq]
    exact fderiv_const_apply _

end WorldsheetCoordinate
