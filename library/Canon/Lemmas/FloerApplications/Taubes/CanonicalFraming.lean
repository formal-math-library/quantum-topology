/-
Canonical framings along one deformation give one orientation.
-/
import Canon.Lemmas.FloerApplications.Taubes.CarriedToComplex
import Canon.Lemmas.FloerApplications.Taubes.CanonicalFraming.Basic

/-!
# Canonical framings along one deformation

At the end of a deformation the cylinder operator commutes with multiplication by `i`, so the
complex framing reached there is arbitrary and the canonical framings along one deformation give
one orientation.

## Main results

* `FarFloer.Taubes.IsEllipticDeformation.transportSign`: every complex framing at the end serves.
* `FarFloer.Taubes.IsEllipticDeformation.relSign_eq_one`: one orientation.
-/

open scoped ContDiff
open Set SingularInstanton

noncomputable section

namespace FarFloer.Taubes

/-- Multiplication by `i` squares to minus one. -/
theorem rotateField_rotateField (f : CylinderField) : rotateField (rotateField f) = -f := by
  funext s t
  simp [rotateField, ← mul_assoc]

/-- Multiplication by `i` keeps the admitted fields. -/
theorem rotateField_mem {f : CylinderField} (hf : f ∈ cylinderSubmodule) :
    rotateField f ∈ cylinderSubmodule := by
  obtain ⟨h1, h2, ⟨δ, hδ, C, hC⟩, h3⟩ := hf
  exact ⟨contDiff_const.mul h1, fun s t => by simp [rotateField, h2 s t],
    ⟨δ, hδ, C, fun s hs t => by simpa [rotateField] using hC s hs t⟩,
    fun η hη => (h3 η hη).imp fun D hD s hs t => by simpa [rotateField] using hD s hs t⟩

/-- Where the potential commutes with `i` so does the operator. -/
theorem cylinderOperator_rotateField {V : ℝ → ℝ → ℂ →L[ℝ] ℂ} (f : CylinderField) {s t : ℝ}
    (hV : ∀ z, V s t (Complex.I * z) = Complex.I * V s t z) :
    cylinderOperator V (rotateField f) s t = Complex.I * cylinderOperator V f s t := by
  simp [rotateField, cylinderOperator, deriv_const_mul_field, hV]
  ring

/-- The complex linear part commutes with `i`. -/
theorem complexPart_commutes (L : ℂ →L[ℝ] ℂ) (z : ℂ) :
    complexPart L (Complex.I * z) = Complex.I * complexPart L z := by
  have h : Complex.I * (Complex.I * z) = -z := by rw [← mul_assoc, Complex.I_mul_I]; ring
  simp only [complexPart, mulI, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, h, map_neg, Complex.real_smul]
  linear_combination (-(((1 / 2 : ℝ) : ℂ)) * L (Complex.I * z)) * Complex.I_mul_I.symm

/-- A switched potential between maps that commute with `i` commutes with `i`. -/
theorem switchedPotential_commutes {S S₀ : ℝ → ℂ →L[ℝ] ℂ}
    (h : ∀ t v, S t (Complex.I * v) = Complex.I * S t v)
    (h₀ : ∀ t v, S₀ t (Complex.I * v) = Complex.I * S₀ t v) (s t : ℝ) (z : ℂ) :
    switchedPotential S S₀ s t (Complex.I * z) = Complex.I * switchedPotential S S₀ s t z := by
  simp only [switchedPotential, add_apply, smul_apply, h, h₀, Complex.real_smul]
  ring

variable {P : ℝ → ℝ → ℂ →L[ℝ] ℂ} {S : ℝ → ℂ →L[ℝ] ℂ} {b b' : Border CylinderField CylinderField}

namespace IsEllipticDeformation

/-- Along a deformation that carries a border the operators are linear on the admitted fields. -/
private theorem isLinearMap
    (h : IsCarriedToComplex (fun r => cylinderOperator (switchedPotential (P r) fun t => complexPart (S t))) rotateField rotateField cylinderFields cylinderFields
      cylinderForms b) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    IsLinearMap ℝ fun u : cylinderSubmodule => cylinderOperator (switchedPotential (P r) fun t => complexPart (S t)) u := by
  obtain ⟨c, -, hl, -⟩ := h
  obtain ⟨⟨E, hE, hlin⟩, -⟩ := hl r hr
  obtain rfl : E = cylinderSubmodule := SetLike.coe_injective hE
  exact hlin

/-- At the end of the deformation the operator commutes with `i`. -/
theorem commutes (hP : IsEllipticDeformation P S) (f : CylinderField) :
    cylinderOperator (switchedPotential (P 1) fun t => complexPart (S t)) (rotateField f) =
      rotateField (cylinderOperator (switchedPotential (P 1) fun t => complexPart (S t)) f) :=
  funext₂ fun s t => cylinderOperator_rotateField f
    (switchedPotential_commutes hP.2.2.2 (fun t z => complexPart_commutes (S t) z) s t)

/-- Every complex framing of the index at the end of the deformation is reached with sign one. -/
theorem transportSign (hP : IsEllipticDeformation P S)
    (h : IsCarriedToComplex (fun r => cylinderOperator (switchedPotential (P r) fun t => complexPart (S t))) rotateField rotateField cylinderFields cylinderFields
      cylinderForms b)
    {c : Border CylinderField CylinderField}
    (hc : c.IsComplexFraming (cylinderOperator (switchedPotential (P 1) fun t => complexPart (S t)))
      rotateField rotateField cylinderFields cylinderFields cylinderForms)
    (hidx : b.n + c.m = c.n + b.m) :
    TransportSign (fun r => cylinderOperator (switchedPotential (P r) fun t => complexPart (S t))) cylinderFields cylinderFields cylinderForms b c 1 :=
  IsCarriedToComplex.transportSign (U0 := cylinderSubmodule) (T0 := cylinderSubmodule)
    (JT := rotateField) (isLinearMap h (right_mem_Icc.2 zero_le_one)) (fun _ => rotateField_mem)
    (fun u _ => commutes hP u) (fun _ => rotateField_mem) rotateField_rotateField h hc hidx

/-- The borders of one index carried along one deformation give one orientation. -/
theorem relSign_eq_one (hP : IsEllipticDeformation P S)
    (h : IsCarriedToComplex (fun r => cylinderOperator (switchedPotential (P r) fun t => complexPart (S t))) rotateField rotateField cylinderFields cylinderFields
      cylinderForms b)
    (h' : IsCarriedToComplex (fun r => cylinderOperator (switchedPotential (P r) fun t => complexPart (S t))) rotateField rotateField cylinderFields cylinderFields
      cylinderForms b')
    (hidx : b.n + b'.m = b'.n + b.m) :
    relSign (cylinderOperator (switchedPotential S fun t => complexPart (S t)))
      cylinderFields cylinderFields cylinderForms b b' = 1 := by
  have hs := IsCarriedToComplex.relSign_eq_one (U0 := cylinderSubmodule) (T0 := cylinderSubmodule)
    (JT := rotateField) (fun r hr => isLinearMap h hr) (fun _ => rotateField_mem)
    (fun u _ => commutes hP u) (fun _ => rotateField_mem) rotateField_rotateField h h' hidx
  simpa [hP.1, coe_cylinderSubmodule] using hs

end IsEllipticDeformation

end FarFloer.Taubes

end
