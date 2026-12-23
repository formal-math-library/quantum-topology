/-
The complex coordinates of vectors of an oriented plane with a complex structure.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.Determinant

/-!
# Coordinates in a complex plane in space

The kernel of a one-form `A` on three-space with a complex structure `J`, positive for a two-form
`η`, is a complex line.  A vector `w` of it other than zero gives the frame `(w, J w)`, and the
coordinates of a vector `v` in this frame are the complex number `v / w`.

## Main definitions

* `EmbeddedContact.IsComplexPlane A η J R`: the plane, with the kernel `R` of the two-form.
* `EmbeddedContact.planeCoord η J w v`: the coordinates.

## Main results

* `EmbeddedContact.IsComplexPlane.exists_eq_add`: the frame and `R` are a basis.
* `EmbeddedContact.IsComplexPlane.planeCoord_mul`: quotients multiply.
-/

open Complex
open scoped ContDiff

noncomputable section

namespace EmbeddedContact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The kernel of the one-form `A` is a complex line with the structure `J`, positive for the
two-form `η`, whose kernel is spanned by `R`. -/
structure IsComplexPlane (A : E →L[ℝ] ℝ) (η : E [⋀^Fin 2]→L[ℝ] ℝ) (J : E →L[ℝ] E) (R : E) :
    Prop where
  finrank_eq : Module.finrank ℝ E = 3
  apply_reeb : A R = 1
  form_reeb (v : E) : η ![R, v] = 0
  apply_structure (v : E) : A (J v) = 0
  structure_structure (v : E) : A v = 0 → J (J v) = -v
  form_pos (v : E) : A v = 0 → v ≠ 0 → 0 < η ![v, J v]

theorem form_swap (η : E [⋀^Fin 2]→L[ℝ] ℝ) (v w : E) : η ![w, v] = -η ![v, w] := by
  have h := η.toAlternatingMap.map_swap ![v, w] (show (0 : Fin 2) ≠ 1 by decide)
  rwa [show ![v, w] ∘ Equiv.swap (0 : Fin 2) 1 = ![w, v] from funext fun i => by
    fin_cases i <;> rfl] at h

/-- A two-form on two combinations of two vectors. -/
theorem form_smul_add_smul (η : E [⋀^Fin 2]→L[ℝ] ℝ) (a b : E) (p q p' q' : ℝ) :
    η ![p • a + q • b, p' • a + q' • b] = (p * q' - q * p') * η ![a, b] := by
  have h0 (v : E) : η ![v, v] = 0 := by linarith [form_swap η v v]
  have hl (x y : ℝ) (w : E) : η ![x • a + y • b, w] = x * η ![a, w] + y * η ![b, w] := by
    rw [η.vecCons_add, η.vecCons_smul, η.vecCons_smul, smul_eq_mul, smul_eq_mul]
  rw [hl, form_swap η (p' • a + q' • b) a, form_swap η (p' • a + q' • b) b, hl, hl, h0, h0,
    form_swap η a b]
  ring

/-- The coordinates of a vector in the frame `(w, J w)`, as a complex number. -/
def planeCoord (η : E [⋀^Fin 2]→L[ℝ] ℝ) (J : E →L[ℝ] E) (w : E) : E →L[ℝ] ℂ :=
  (-(η ![w, J w])⁻¹ • η.toContinuousLinearMap ![J w, 0] 1).smulRight (1 : ℂ) +
    ((η ![w, J w])⁻¹ • η.toContinuousLinearMap ![w, 0] 1).smulRight I

theorem planeCoord_apply (η : E [⋀^Fin 2]→L[ℝ] ℝ) (J : E →L[ℝ] E) (w v : E) :
    planeCoord η J w v = ⟨η ![v, J w] / η ![w, J w], η ![w, v] / η ![w, J w]⟩ := by
  have h (a : E) : η.toContinuousLinearMap ![a, 0] 1 v = η ![a, v] :=
    congrArg η (funext fun i => by fin_cases i <;> rfl)
  have h1 : planeCoord η J w v = ((-(η ![w, J w])⁻¹ * η ![J w, v] : ℝ) : ℂ) +
      ((η ![w, J w])⁻¹ * η ![w, v] : ℝ) * I := by
    rw [← h, ← h, ← mul_one ((-(η ![w, J w])⁻¹ * _ : ℝ) : ℂ)]
    rfl
  rw [h1, ← mk_eq_add_mul_I, form_swap η v (J w), neg_mul_neg, div_eq_inv_mul, div_eq_inv_mul]

theorem planeCoord_congr {η η' : E [⋀^Fin 2]→L[ℝ] ℝ} {J J' : E →L[ℝ] E} {w w' v v' : E}
    (h1 : η ![v, J w] = η' ![v', J' w']) (h2 : η ![w, J w] = η' ![w', J' w'])
    (h3 : η ![w, v] = η' ![w', v']) : planeCoord η J w v = planeCoord η' J' w' v' := by
  rw [planeCoord_apply, planeCoord_apply, h1, h2, h3]

/-- The value of a two-form is linear in the form and in both vectors. -/
theorem exists_pairing : ∃ B : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ,
    ∀ η v w, B η v w = η ![v, w] := by
  let C : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap
  let D : (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
      (0 : Fin 1)).symm.toContinuousLinearEquiv
  exact ⟨(ContinuousLinearMap.compL ℝ E (E [⋀^Fin 1]→L[ℝ] ℝ) (E →L[ℝ] ℝ) D).comp C,
    fun η v w => congrArg η (funext fun i => by fin_cases i <;> rfl)⟩

/-- The coordinates depend smoothly on all data. -/
theorem contDiffAt_planeCoord {p : (E [⋀^Fin 2]→L[ℝ] ℝ) × (E →L[ℝ] E) × E}
    (h : p.1 ![p.2.2, p.2.1 p.2.2] ≠ 0) : ContDiffAt ℝ ∞
      (fun p : (E [⋀^Fin 2]→L[ℝ] ℝ) × (E →L[ℝ] E) × E => planeCoord p.1 p.2.1 p.2.2) p := by
  obtain ⟨B, hB⟩ := exists_pairing (E := E)
  have h1 (η : E [⋀^Fin 2]→L[ℝ] ℝ) (a : E) : η.toContinuousLinearMap ![a, 0] 1 = B η a :=
    ContinuousLinearMap.ext fun v => (congrArg η (funext fun i => by fin_cases i <;> rfl)).trans
      (hB η a v).symm
  have hd : ContDiffAt ℝ ∞ (fun p : (E [⋀^Fin 2]→L[ℝ] ℝ) × (E →L[ℝ] E) × E =>
      (B p.1 p.2.2 (p.2.1 p.2.2))⁻¹) p := ContDiffAt.inv (by fun_prop) (by rwa [hB])
  simp only [planeCoord, ← hB, h1]
  exact (((ContinuousLinearMap.smulRightL ℝ E ℂ).flip 1).contDiff.contDiffAt.comp p
    (hd.neg.smul (by fun_prop))).add
      (((ContinuousLinearMap.smulRightL ℝ E ℂ).flip I).contDiff.contDiffAt.comp p
        (hd.smul (by fun_prop)))

namespace IsComplexPlane

variable {A : E →L[ℝ] ℝ} {η : E [⋀^Fin 2]→L[ℝ] ℝ} {J : E →L[ℝ] E} {R : E}
  (h : IsComplexPlane A η J R) {w w' v : E}
include h

theorem form_add_smul (r : ℝ) (v w : E) : η ![v + r • R, w] = η ![v, w] := by
  rw [η.vecCons_add, η.vecCons_smul, h.form_reeb, smul_zero, add_zero]

/-- **The frame and `R` are a basis.** -/
theorem exists_eq_add (hw : A w = 0) (hw0 : w ≠ 0) (v : E) :
    ∃ p q : ℝ, v = p • w + q • J w + A v • R := by
  have hη := h.form_pos w hw hw0
  have h2 {p q : ℝ} (h3 : p • w + q • J w = 0) : p = 0 ∧ q = 0 := by
    have h4 (p' q' : ℝ) : (p * q' - q * p') * η ![w, J w] = 0 := by
      rw [← form_smul_add_smul, h3]
      exact η.map_coord_zero (0 : Fin 2) rfl
    exact ⟨by simpa [hη.ne'] using h4 0 1, by simpa [hη.ne'] using h4 1 0⟩
  have hli : LinearIndependent ℝ ![w, J w, R] := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hg
    have h0 : g 2 = 0 := by simpa [hw, h.apply_structure, h.apply_reeb] using congrArg A hg
    rw [h0, zero_smul, add_zero] at hg
    intro i
    fin_cases i
    exacts [(h2 hg).1, (h2 hg).2, h0]
  have h1 := (basisOfLinearIndependentOfCardEqFinrank hli (by simp [h.finrank_eq])).sum_repr v
  simp only [coe_basisOfLinearIndependentOfCardEqFinrank, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h1
  have h3 := congrArg A h1
  simp only [map_add, map_smul, hw, h.apply_structure, h.apply_reeb, smul_eq_mul, mul_zero,
    zero_add, mul_one] at h3
  exact ⟨_, _, by rw [← h3]; exact h1.symm⟩

/-- With the structure the two-form gives a symmetric form. -/
theorem form_structure_comm (hR : J R = 0) (v w : E) : η ![v, J w] = η ![w, J v] := by
  obtain ⟨v', hv', hv⟩ : ∃ v', A v' = 0 ∧ v = v' + A v • R :=
    ⟨v - A v • R, by rw [map_sub, map_smul, h.apply_reeb, smul_eq_mul, mul_one, sub_self], by simp⟩
  by_cases hv0 : v' = 0
  · rw [hv, hv0, map_add, map_smul, hR, smul_zero, map_zero, add_zero, h.form_add_smul]
    exact (η.map_coord_zero (0 : Fin 2) rfl).trans (η.map_coord_zero (1 : Fin 2) rfl).symm
  · obtain ⟨p, q, hpq⟩ := h.exists_eq_add hv' hv0 w
    have h1 := form_smul_add_smul η v' (J v') 1 0 (-q) p
    have h2 := form_smul_add_smul η v' (J v') p q 0 1
    simp only [one_smul, zero_smul, add_zero, zero_add, one_mul, zero_mul, sub_zero, mul_one,
      mul_zero] at h1 h2
    rw [hv, hpq, h.form_add_smul, h.form_add_smul, map_add, map_add, map_add, map_smul, map_smul,
      map_smul, map_smul, hR, smul_zero, smul_zero, add_zero, add_zero,
      h.structure_structure v' hv', smul_neg, ← neg_smul, add_comm, h1, h2]

/-- The structure preserves the two-form. -/
theorem form_structure_structure (hR : J R = 0) (v w : E) : η ![J v, J w] = η ![v, w] := by
  have h1 : J (J v) = -(v - A v • R) := by
    have h2 := h.structure_structure (v - A v • R) (by
      rw [map_sub, map_smul, h.apply_reeb, smul_eq_mul, mul_one, sub_self])
    rwa [map_sub, map_smul, hR, smul_zero, sub_zero] at h2
  rw [h.form_structure_comm hR, h1, form_swap, neg_sub, sub_eq_neg_add, h.form_add_smul,
    ← neg_one_smul ℝ v, η.vecCons_smul, neg_one_smul, neg_neg]

/-- With the structure the two-form gives a form that is positive off the kernel. -/
theorem form_structure_pos (hR : J R = 0) {v : E} (hv : v ≠ A v • R) : 0 < η ![v, J v] := by
  have h1 : v = (v - A v • R) + A v • R := by simp
  have h2 := h.form_pos (v - A v • R) (by
    rw [map_sub, map_smul, h.apply_reeb, smul_eq_mul, mul_one, sub_self]) (sub_ne_zero.2 hv)
  rwa [map_sub, map_smul, hR, smul_zero, sub_zero, ← h.form_add_smul (A v), ← h1] at h2

theorem form_structure_nonneg (hR : J R = 0) (v : E) : 0 ≤ η ![v, J v] := by
  by_cases hv : v = A v • R
  · have h1 : η ![v, J v] = η ![0, J v] := by
      rw [← h.form_add_smul (A v) 0, zero_add, ← hv]
    rw [h1]
    exact (η.map_coord_zero (0 : Fin 2) rfl).ge
  · exact (h.form_structure_pos hR hv).le

theorem planeCoord_add (hw : A w = 0) (hw0 : w ≠ 0) (p q r : ℝ) :
    planeCoord η J w (p • w + q • J w + r • R) = ⟨p, q⟩ := by
  have hη := (h.form_pos w hw hw0).ne'
  have h1 := form_smul_add_smul η w (J w) p q 0 1
  have h2 := form_smul_add_smul η w (J w) 1 0 p q
  simp only [zero_smul, one_smul, zero_add, add_zero, mul_one, one_mul, mul_zero, sub_zero,
    zero_mul] at h1 h2
  rw [planeCoord_apply, h.form_add_smul, form_swap η (_ + _) w, h.form_add_smul, ← form_swap, h1,
    h2, mul_div_cancel_right₀ _ hη, mul_div_cancel_right₀ _ hη]

theorem planeCoord_self (hw : A w = 0) (hw0 : w ≠ 0) : planeCoord η J w w = 1 := by
  have h1 := h.planeCoord_add hw hw0 1 0 0
  rwa [one_smul, zero_smul, zero_smul, add_zero, add_zero] at h1

/-- The coordinates determine the vectors of the plane. -/
theorem planeCoord_ne_zero (hw : A w = 0) (hw0 : w ≠ 0) (hv : A v = 0) (hv0 : v ≠ 0) :
    planeCoord η J w v ≠ 0 := by
  obtain ⟨p, q, hpq⟩ := h.exists_eq_add hw hw0 v
  rw [hv] at hpq
  intro h0
  rw [hpq, h.planeCoord_add hw hw0] at h0
  refine hv0 ?_
  rw [hpq, show p = 0 from congrArg re h0, show q = 0 from congrArg im h0]
  simp

/-- **Quotients multiply**: the coordinates in two frames differ by a complex factor. -/
theorem planeCoord_mul (hw : A w = 0) (hw0 : w ≠ 0) (hw' : A w' = 0) (hw0' : w' ≠ 0)
    (hv : A v = 0) : planeCoord η J w v = planeCoord η J w w' * planeCoord η J w' v := by
  obtain ⟨p, q, hpq⟩ := h.exists_eq_add hw hw0 w'
  obtain ⟨p', q', hv'⟩ := h.exists_eq_add hw' hw0' v
  rw [hw', zero_smul, add_zero] at hpq
  rw [hv, zero_smul, add_zero] at hv'
  have h1 : planeCoord η J w w' = ⟨p, q⟩ := by
    simpa [← hpq] using h.planeCoord_add hw hw0 p q 0
  have h2 : planeCoord η J w' v = ⟨p', q'⟩ := by
    simpa [← hv'] using h.planeCoord_add hw' hw0' p' q' 0
  have h3 : v = (p * p' - q * q') • w + (p * q' + q * p') • J w + (0 : ℝ) • R := by
    rw [hv', hpq, map_add, map_smul, map_smul, h.structure_structure w hw]
    module
  rw [h1, h2, h3, h.planeCoord_add hw hw0]
  rfl

/-- In the coordinates the structure is the multiplication by `i`. -/
theorem planeCoord_structure (hw : A w = 0) (hw0 : w ≠ 0) (hv : A v = 0) :
    planeCoord η J w (J v) = I * planeCoord η J w v := by
  obtain ⟨p, q, hpq⟩ := h.exists_eq_add hw hw0 v
  rw [hv] at hpq
  have h1 : J v = (-q) • w + p • J w + (0 : ℝ) • R := by
    rw [hpq, zero_smul, add_zero, map_add, map_smul, map_smul, h.structure_structure w hw]
    module
  rw [h1, h.planeCoord_add hw hw0, hpq, h.planeCoord_add hw hw0]
  apply Complex.ext <;> simp

/-- The determinant of a real linear map to the plane, read in the frame. -/
theorem det_planeCoord_comp (hw : A w = 0) (hw0 : w ≠ 0) (D : ℂ →L[ℝ] E) :
    ((planeCoord η J w).comp D).det = η ![D 1, D I] / η ![w, J w] := by
  obtain ⟨p, q, h1⟩ := h.exists_eq_add hw hw0 (D 1)
  obtain ⟨p', q', h2⟩ := h.exists_eq_add hw hw0 (D I)
  have h3 : planeCoord η J w (D 1) = ⟨p, q⟩ := by rw [h1, h.planeCoord_add hw hw0]
  have h4 : planeCoord η J w (D I) = ⟨p', q'⟩ := by rw [h2, h.planeCoord_add hw hw0]
  have h5 : η ![D 1, D I] = (p * q' - q * p') * η ![w, J w] := by
    rw [h1, h2, h.form_add_smul, form_swap, h.form_add_smul, ← form_swap, form_smul_add_smul]
  rw [h5, mul_div_cancel_right₀ _ (h.form_pos w hw hw0).ne', ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, coe_basisOneI_repr, coe_basisOneI,
    ContinuousLinearMap.coe_coe, Matrix.cons_val_zero, Matrix.cons_val_one,
    ContinuousLinearMap.comp_apply, h3, h4]
  ring

end IsComplexPlane

end EmbeddedContact
