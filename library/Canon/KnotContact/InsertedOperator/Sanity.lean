/-
Tests of inserted operators and changes of complex frame.
-/
import Canon.KnotContact.InsertedOperator
import Canon.KnotContact.CylindricalStructure.Sanity
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tests of insertion and changes of frame

The coordinate at a scale inverts the point; static ends do not see the scale; the identical frame
changes nothing; velocities are represented by their fields.
-/

noncomputable section

namespace KnotContact.InsertedOperatorSanity

open scoped RealInnerProductSpace ContDiff

variable {J : Phase → Phase →L[ℝ] Phase}

/-- The coordinate about a puncture inverts the point. -/
theorem insertedCoord_insertedPoint (x ε : ℝ) (hε : ε ≠ 0) (ζ : ℂ) :
    insertedCoord x ε (insertedPoint x ε ζ) = ζ := by
  simp [insertedCoord, insertedPoint, hε]

/-- A static end looks the same at every scale. -/
theorem insertedPotential_static (x ε : ℝ) (hε : ε ≠ 0) (A : Vec →L[ℝ] Vec) (z : ℂ) :
    insertedPotential x ε (fun ζ => ((starRingEnd ℂ) ζ)⁻¹ • A) z =
      ((starRingEnd ℂ) (z - x))⁻¹ • A := by
  have he : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [insertedPotential, insertedCoord, smul_apply, ← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  simp
  field_simp

/-- In the identical frame the term of order zero is unchanged. -/
theorem gaugePotential_id (P : ℂ → Vec →L[ℝ] Vec) (z : ℂ) :
    gaugePotential (fun _ => ContinuousLinearMap.id ℂ Vec) P z = P z := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [gaugePotential]

/-- The identical frame is the identity far out, a doubled one is not. -/
theorem isIdFarOut_iff : IsIdFarOut (fun _ => ContinuousLinearMap.id ℂ Vec) ∧
    ¬ IsIdFarOut (fun _ => (2 : ℂ) • ContinuousLinearMap.id ℂ Vec) := by
  refine ⟨⟨0, fun _ _ _ => rfl⟩, fun ⟨R, hR⟩ => ?_⟩
  have := congrArg (fun L : Vec →L[ℂ] Vec => L (fun _ => 1) 0)
    (hR ((max R 0 : ℝ) : ℂ) (by simp [upperHalf])
      ((le_max_left R 0).trans (by simpa using le_abs_self (max R 0))))
  simp at this

/-- A field in the complex frame represents the velocity. -/
theorem complexFrame_frameField (hJ : IsCylindrical J) (u : ℂ → Phase) (S : Set ℂ)
    (V : ℂ → Phase) {z : ℂ} (hz : z ∈ S) (hu : (u z).2 ≠ 0) :
    complexFrame J (u z) (frameField J u S V z) = V z := by
  have hinj := CylindricalStructureSanity.injective_complexFrame hJ hu
  set e := (complexFrame J (u z)).toLinearMap.linearEquivOfInjective hinj
    (by simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]) with he
  have hF : complexFrame J (u z) = (e.toContinuousLinearEquiv : Vec →L[ℝ] Phase) := by
    ext a <;> rfl
  rw [frameField, if_pos hz, hF, ContinuousLinearMap.inverse_equiv]
  simp

/-- The coordinates are positive on the unit vectors, and not with two of these exchanged. -/
theorem isPositiveOn_coordinates :
    IsPositiveOn (fun i (v : Fin 3 → ℝ) => v i) ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1] ∧
      ¬ IsPositiveOn (fun i (v : Fin 3 → ℝ) => v i)
        ![Pi.single 1 1, Pi.single 0 1, Pi.single 2 1] := by
  constructor <;> simp [IsPositiveOn, Matrix.det_fin_three]

end KnotContact.InsertedOperatorSanity

end
