/-
The general linear group of a line.
-/
import Canon.Lemmas.ComplementaryLemmas.Shimura.AdelicPoints
import Mathlib.LinearAlgebra.Matrix.Unique

/-!
# The general linear group of a line

For an algebra `A` over `ℚ` the elements of `GL(A ⊗ ℚ)` are the multiplications by units of `A`.

* `ComplementaryLemmas.LineUnits.unitsEquiv`: the isomorphism with the group of units, by the determinant.
* `ComplementaryLemmas.LineUnits.glMap_unitsEquiv_symm`: it is natural in the algebra.
* `ComplementaryLemmas.LineUnits.continuous_unitsEquiv_symm`: its inverse is continuous.
-/

noncomputable section

open TensorProduct Module.Free LinearMap.GeneralLinearGroup
open LinearMap (GeneralLinearGroup)

namespace ComplementaryLemmas.LineUnits

/-- The chosen basis of `ℚ` has one element. -/
instance uniqueIndex : Unique (ChooseBasisIndex ℚ ℚ) :=
  (Fintype.card_eq_one_iff_nonempty_unique.1 (by
    rw [← Module.finrank_eq_card_chooseBasisIndex, Module.finrank_self])).some

variable (A : Type) [CommRing A] [Algebra ℚ A]

/-- The determinant of an element of `GL(A ⊗ ℚ)`. -/
def det : GeneralLinearGroup A (A ⊗[ℚ] ℚ) →* Aˣ := by
  classical
  exact Matrix.GeneralLinearGroup.det.comp (toMatrixGL A).toMonoidHom

/-- The determinant of an element of `GL(A ⊗ ℚ)` is its coordinate. -/
theorem coe_det (g : GeneralLinearGroup A (A ⊗[ℚ] ℚ)) :
    (det A g : A) = coord A g (default, default) := by
  classical
  exact (Matrix.det_unique _).trans (AdelicPoints.toMatrixGL_apply A g _ _)

variable {A}

/-- Elements of `GL(A ⊗ ℚ)` with the same determinant are equal. -/
theorem injective_det : Function.Injective (det A) := fun g g' h => by
  classical
  refine (toMatrixGL A).injective (Units.ext (Matrix.ext fun i j => ?_))
  rw [AdelicPoints.toMatrixGL_apply, AdelicPoints.toMatrixGL_apply, Subsingleton.elim i default,
    Subsingleton.elim j default, ← coe_det, ← coe_det, h]

/-- The determinant of the multiplication by a unit. -/
theorem det_eq {g : GeneralLinearGroup A (A ⊗[ℚ] ℚ)} {c : Aˣ}
    (h : ∀ x, (g : Module.End A (A ⊗[ℚ] ℚ)) x = (c : A) • x) : det A g = c := by
  refine Units.ext ((coe_det A g).trans ?_)
  rw [coord, h, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]

/-- The determinant is compatible with maps of algebras. -/
theorem det_glMap {B : Type} [CommRing B] [Algebra ℚ B] (f : A →ₐ[ℚ] B)
    (g : GeneralLinearGroup A (A ⊗[ℚ] ℚ)) :
    det B (glMap f g) = Units.map (f : A →* B) (det A g) := by
  classical
  have h : toMatrixGL B (glMap f g) =
      Matrix.GeneralLinearGroup.map f.toRingHom (toMatrixGL A g) := by simp [glMap]
  exact (congrArg Matrix.GeneralLinearGroup.det h).trans
    (Matrix.GeneralLinearGroup.map_det f.toRingHom (toMatrixGL A g))

variable (A)

/-- The group `GL(A ⊗ ℚ)` is the group of units of `A`. -/
def unitsEquiv : GeneralLinearGroup A (A ⊗[ℚ] ℚ) ≃* Aˣ :=
  .ofBijective (det A) ⟨injective_det, fun c =>
    ⟨Units.map (algebraMap A (Module.End A (A ⊗[ℚ] ℚ))).toMonoidHom c, det_eq fun _ => rfl⟩⟩

variable {A} in
/-- Maps of algebras act on the general linear group of a line as on the units. -/
theorem glMap_unitsEquiv_symm {B : Type} [CommRing B] [Algebra ℚ B] (f : A →ₐ[ℚ] B) (c : Aˣ) :
    glMap f ((unitsEquiv A).symm c) = (unitsEquiv B).symm (Units.map (f : A →* B) c) :=
  (unitsEquiv B).eq_symm_apply.2 <| (det_glMap f _).trans <|
    congrArg (Units.map (f : A →* B)) ((unitsEquiv A).apply_symm_apply c)

/-- The element of `GL(A ⊗ ℚ)` depends continuously on the unit of `A`. -/
theorem continuous_unitsEquiv_symm [TopologicalSpace A] : Continuous (unitsEquiv A).symm := by
  classical
  have h (c : Aˣ) : (toMatrixGL A ((unitsEquiv A).symm c) :
      Matrix (ChooseBasisIndex ℚ ℚ) (ChooseBasisIndex ℚ ℚ) A) = .of fun _ _ => (c : A) := by
    ext i j
    rw [AdelicPoints.toMatrixGL_apply, Subsingleton.elim i default, Subsingleton.elim j default,
      ← coe_det]
    exact congrArg Units.val ((unitsEquiv A).apply_symm_apply c)
  refine (AdelicPoints.homeomorphGL ℚ A).isInducing.continuous_iff.2
    (Units.continuous_iff.2 ⟨?_, ?_⟩)
  · exact (continuous_matrix fun _ _ => Units.continuous_val).congr fun c => (h c).symm
  · refine (continuous_matrix fun _ _ => Units.continuous_coe_inv).congr fun c => ?_
    refine (h c⁻¹).symm.trans (congrArg Units.val ?_)
    rw [map_inv, map_inv]
    rfl

end ComplementaryLemmas.LineUnits
