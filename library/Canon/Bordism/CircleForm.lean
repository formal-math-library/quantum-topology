/-
The form and the involution of the space of the circle of a unitary surface theory.
-/
import Canon.Bordism.Circle
import Canon.Bordism.UnitarySurfaceTheory
import Canon.Lemmas.Manifold.OneManifold.Oriented
import Canon.Lemmas.Surface.TorusOrientation

/-!
# The form and the involution of the space of the circle

Let `T` be a unitary topological quantum field theory in two dimensions.  The circle with the
opposite orientation is a circle too, and its identification with the standard circle, the
complex conjugation, turns the form `(·, ·)_Σ` and the map `y ↦ y*` of the theory at the standard
circle into a bilinear form and a map of the space `T.H circle` of the standard circle.

## Main definitions

* `BordismB.circleInv`: the complex conjugation `z ↦ z⁻¹`, a diffeomorphism from the standard
  circle to the circle with the opposite orientation which preserves orientation.
* `BordismB.UnitarySurfaceTheory.circleIdent`: the identification `U(Σ, S¹)` of the space of a
  circle `Σ` with the space of the standard circle.
* `BordismB.UnitarySurfaceTheory.circleForm`: the bilinear form `(x, y) = (x, U_c y)_Σ`.
* `BordismB.UnitarySurfaceTheory.circleStar`: the map `y ↦ U_c⁻¹ (y*)`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

open ClosedOrientedManifold

/-- The inversion `z ↦ z⁻¹` of the unit circle, which is the complex conjugation, as a
diffeomorphism from the circle to the circle with the opposite orientation. -/
def circleInv : circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ circle.reverse.carrier :=
  show Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle from
    { toEquiv := Equiv.inv Circle
      contMDiff_toFun := contMDiff_id.inv
      contMDiff_invFun := contMDiff_id.inv }

/-- The complex conjugation preserves orientation from the circle to the circle with the
opposite orientation. -/
theorem preserves_circleInv :
    circle.orientation.Preserves circle.reverse.orientation circleInv :=
  Surface.reverses_circleOrientation_inv

/-- A connected closed oriented one-manifold is connected with the opposite orientation. -/
instance connectedSpace_reverse (M : ClosedOrientedManifold 1) [h : ConnectedSpace M.carrier] :
    ConnectedSpace M.reverse.carrier :=
  h

/-- A connected closed oriented one-manifold has an orientation-preserving diffeomorphism to the
standard circle. -/
theorem exists_diffeomorph_circle (M : ClosedOrientedManifold 1) [ConnectedSpace M.carrier] :
    ∃ f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ circle.carrier,
      M.orientation.Preserves circle.orientation f := by
  obtain ⟨φ, hφ⟩ : ∃ φ : circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M.carrier,
      circle.orientation.Preserves M.orientation φ :=
    Manifold.exists_diffeomorph_circle_preserves (M := M.carrier)
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) M.orientation
  exact ⟨φ.symm, hφ.of_inverse φ.apply_symm_apply (φ.mdifferentiable (by simp))
    (φ.symm.mdifferentiable (by simp))⟩

namespace UnitarySurfaceTheory

variable (T : UnitarySurfaceTheory)

/-- The identification `U(Σ, S¹)` of the space of a circle `Σ`, a connected closed oriented
one-manifold, with the space of the standard circle `S¹`: the map `U f` of an
orientation-preserving diffeomorphism `f` from `Σ` to `S¹`.  Such an `f` exists, and the map
does not depend on it. -/
def circleIdent (M : ClosedOrientedManifold 1) [ConnectedSpace M.carrier] :
    T.H M ≃ₗᵢ[ℂ] T.H circle :=
  T.U (Classical.choose (exists_diffeomorph_circle M))
    (Classical.choose_spec (exists_diffeomorph_circle M))

/-- The bilinear form on the space `T.H circle` of the standard circle `Σ` that the form
`(·, ·)_Σ` of the theory on `H_Σ × H_Σ̄` becomes when the circle `Σ̄` with the opposite orientation
is identified with `Σ` by the complex conjugation `c`: the form `(x, y) = (x, U_c y)_Σ`, where
`U_c` is the map of `c` from the space of `Σ` to the space of `Σ̄`. -/
def circleForm : T.H circle →ₗ[ℂ] T.H circle →ₗ[ℂ] ℂ :=
  (T.pairing circle).compl₂ (T.U circleInv preserves_circleInv).toLinearEquiv.toLinearMap

/-- The map of the space `T.H circle` of the standard circle `Σ` that the map `y ↦ y*` of the
theory from `H_Σ` to `H_Σ̄` becomes when the circle `Σ̄` with the opposite orientation is
identified with `Σ` by the complex conjugation `c`: the map `y ↦ U_c⁻¹ (y*)`. -/
def circleStar (x : T.H circle) : T.H circle :=
  (T.U circleInv preserves_circleInv).symm (T.star circle x)

end UnitarySurfaceTheory

end BordismB
