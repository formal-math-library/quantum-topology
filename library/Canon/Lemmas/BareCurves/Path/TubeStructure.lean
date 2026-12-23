/-
An almost complex structure of the cotangent bundle of three-space near a knot.
-/
import Canon.Lemmas.BareCurves.Path.TubePoint

/-!
# A structure near a knot

Multiplication by `i` in the coordinates `tubePoint` is an almost complex structure of the cotangent
bundle of a thin tube around a knot that is compatible with the symplectic form.

## Main results

* `BareCurves.exists_tubeStructure`: the structure.
-/

open KnotContact Set
open scoped ContDiff

namespace BareCurves

variable {K : SpaceKnot} {N N' : ℝ → Space} {ρ : ℝ}

/-- Multiplication by `i` in the coordinates of a tube, as a structure near the knot. -/
theorem exists_tubeStructure (hN : IsSpaceFrame K N N') (hρ : 0 < ρ) :
    ∃ (P : Phase → Phase →L[ℝ] Phase) (U : Set Phase) (δ : ℝ), 0 < δ ∧
      U = tubePoint K N N' ρ '' {z | z 0 ≠ 0 ∧ |(z 1).re| < δ ∧ |(z 2).re| < δ} ∧ IsOpen U ∧
      (∀ t, (K 0 t, 0) ∈ U) ∧ ContDiffOn ℝ ∞ P U ∧
      (∀ q ∈ U, (∀ v, P q (P q v) = -v) ∧
        (∀ v w, phaseForm ![P q v, P q w] = phaseForm ![v, w]) ∧
        ∀ v, v ≠ 0 → 0 < phaseForm ![v, P q v]) ∧
      ∀ z, z 0 ≠ 0 → |(z 1).re| < δ → |(z 2).re| < δ → ∀ v, P (tubePoint K N N' ρ z)
        (fderiv ℝ (tubePoint K N N' ρ) z v) = fderiv ℝ (tubePoint K N N' ρ) z (Complex.I • v) := by
  obtain ⟨δ, hδ, hQ, hinj, hopen, hform, -, -, hK⟩ := exists_tubePoint hN hρ
  set O : Set (Fin 3 → ℂ) := {z | z 0 ≠ 0 ∧ |(z 1).re| < δ ∧ |(z 2).re| < δ}
  set Q := tubePoint K N N' ρ
  have hO : IsOpen O := by
    simp only [O, ofPred_and]
    exact (isOpen_ne_fun (continuous_apply 0) continuous_const).inter
      ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const))
  have hQz {z : Fin 3 → ℂ} (hz : z ∈ O) : ContDiffAt ℝ ∞ Q z := hQ.contDiffAt (hO.mem_nhds hz)
  have hD {z : Fin 3 → ℂ} (hz : z ∈ O) : ∃ A : (Fin 3 → ℂ) ≃L[ℝ] Phase,
      (A : (Fin 3 → ℂ) →L[ℝ] Phase) = fderiv ℝ Q z := by
    have h1 : Function.Injective (fderiv ℝ Q z) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      by_contra hv0
      have h4 := tubeForm_pos (pow_pos (norm_pos_iff.2 hz.1) 2) hρ hv0
      rw [← hform z hz, hv, phaseForm_apply, liouvillePairing] at h4
      simp at h4
    exact ⟨(LinearMap.linearEquivOfInjective (fderiv ℝ Q z).toLinearMap h1
      (by simp [Module.finrank_pi_fintype, Complex.finrank_real_complex])).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  have hmap : IsOpenMap (O.domRestrict Q) := fun V hV => by
    have h1 := hopen _ (Subtype.coe_image_subset O V) (hO.isOpenMap_subtype_val V hV)
    rwa [image_image] at h1
  let e :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict hinj.toPartialEquiv hQ.continuousOn hmap hO
  have he {z : Fin 3 → ℂ} (hz : z ∈ O) : e.symm (Q z) = z := e.left_inv hz
  have hes : ContDiffOn ℝ ∞ e.symm (Q '' O) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨A, hA⟩ := hD hz
    exact (e.contDiffAt_symm (f₀' := A) (a := Q z) (mem_image_of_mem Q hz) (by
      rw [he hz, hA]
      exact ((hQz hz).differentiableAt (by simp)).hasFDerivAt)
      (by rw [he hz]; exact hQz hz)).contDiffWithinAt
  let I' : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) :=
    (Complex.I • ContinuousLinearMap.id ℂ (Fin 3 → ℂ)).restrictScalars ℝ
  have hP {z : Fin 3 → ℂ} (hz : z ∈ O) (v : Fin 3 → ℂ) :
      ((fderiv ℝ Q (e.symm (Q z))).comp (I'.comp (fderiv ℝ Q (e.symm (Q z))).inverse))
        (fderiv ℝ Q z v) = fderiv ℝ Q z (Complex.I • v) := by
    obtain ⟨A, hA⟩ := hD hz
    rw [he hz, ← hA, ContinuousLinearMap.inverse_equiv]
    simp [I']
  refine ⟨fun q => (fderiv ℝ Q (e.symm q)).comp (I'.comp (fderiv ℝ Q (e.symm q)).inverse), Q '' O,
    δ, hδ, rfl, hopen O subset_rfl hO,
    fun t => ⟨_, ⟨Complex.exp_ne_zero _, by simpa using hδ⟩, hK t⟩, ?_, ?_,
    fun z hz hz' hz'' => hP ⟨hz, hz', hz''⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨A, hA⟩ := hD hz
    have h1 : ContDiffWithinAt ℝ ∞ (fun q => fderiv ℝ Q (e.symm q)) (Q '' O) (Q z) :=
      ContDiffAt.comp_contDiffWithinAt (Q z) (g := fderiv ℝ Q)
        (by rw [he hz]; exact (hQz hz).fderiv_right le_rfl) (hes _ (mem_image_of_mem Q hz))
    exact h1.clm_comp (contDiffWithinAt_const.clm_comp (ContDiffAt.comp_contDiffWithinAt (Q z)
      (g := ContinuousLinearMap.inverse) (by rw [he hz, ← hA]; exact contDiffAt_map_inverse A) h1))
  · rintro _ ⟨z, hz, rfl⟩
    have hv (v : Phase) : ∃ v', fderiv ℝ Q z v' = v := by
      obtain ⟨A, hA⟩ := hD hz
      exact ⟨A.symm v, by rw [← hA]; simp⟩
    refine ⟨fun v => ?_, fun v w => ?_, fun v hv0 => ?_⟩
    · obtain ⟨v, rfl⟩ := hv v
      rw [hP hz, hP hz, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
    · obtain ⟨v, rfl⟩ := hv v
      obtain ⟨w, rfl⟩ := hv w
      rw [hP hz, hP hz, hform z hz, hform z hz]
      simp
    · obtain ⟨v, rfl⟩ := hv v
      rw [hP hz, hform z hz]
      exact tubeForm_pos (pow_pos (norm_pos_iff.2 hz.1) 2) hρ fun h => hv0 (by rw [h, map_zero])

end BareCurves
