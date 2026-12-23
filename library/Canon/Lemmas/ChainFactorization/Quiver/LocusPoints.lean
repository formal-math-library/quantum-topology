/-
The points of the open locus of the framed representations of a quiver.
-/
import Canon.QuantumGroup.QuantumQuiver.FramedLocus
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Points of `M_fr(Q, d)°`

A representation of the doubled quiver at which `1 + X_e D_e` is invertible for every arrow `e` is a
point of `M_fr(Q, d)°`.

## Main results

* `QuantumGroup.QuiverFrobenius.exists_locusPoint`: it is a point.
* `QuantumGroup.QuiverFrobenius.isUnit_det_locus`: the determinants are invertible functions.
-/

noncomputable section

namespace QuantumGroup.QuiverFrobenius

open SourceTargetQuiver

variable {k : Type*} [CommRing k] {Q : SourceTargetQuiver} [Fintype Q.I₁] {d : Q.I₀ → ℕ}
  {B : Type*} [CommRing B] [Algebra k B]

/-- The determinant of `1 + X_e D_e` for a representation `G` of the doubled quiver. -/
def startDeterminant (G : Q.MatrixFamily d B) (e : Q.I₁) : B :=
  let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) B := G (.inl e)
  let D : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) B := G (.inr e)
  (1 + X * D).det

/-- The inverted polynomial has an invertible value exactly at the representations at which every
`1 + X_e D_e` is invertible. -/
theorem isUnit_locusDeterminant_iff (f : MvPolynomial (Q.Entry d) k →ₐ[k] B)
    (G : Q.MatrixFamily d B) (hf : ∀ x i j, f (MvPolynomial.X ⟨x, (i, j)⟩) = G x i j) :
    IsUnit (f (locusDeterminant k Q d)) ↔ ∀ e, IsUnit (startDeterminant G e) := by
  simp only [locusDeterminant, map_prod, IsUnit.prod_univ_iff, map_mul, IsUnit.mul_iff,
    AlgHom.map_det, AlgHom.mapMatrix_apply]
  refine forall_congr' fun e => ?_
  let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) B := G (.inl e)
  let D : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) B := G (.inr e)
  have hX : (Matrix.of fun i j => (MvPolynomial.X (⟨.inl e, (i, j)⟩ : Q.Entry d) :
      MvPolynomial (Q.Entry d) k) : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) _).map f = X :=
    Matrix.ext fun i j => hf (.inl e) i j
  have hD : (Matrix.of fun i j => (MvPolynomial.X (⟨.inr e, (i, j)⟩ : Q.Entry d) :
      MvPolynomial (Q.Entry d) k) : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) _).map f = D :=
    Matrix.ext fun i j => hf (.inr e) i j
  rw [Matrix.map_add _ (map_add f), Matrix.map_add _ (map_add f), Matrix.map_mul, Matrix.map_mul,
    Matrix.map_one _ (map_zero f) (map_one f), Matrix.map_one _ (map_zero f) (map_one f), hX, hD,
    Matrix.det_one_add_mul_comm D X, and_self]
  rfl

/-- A representation of the doubled quiver at which every `1 + X_e D_e` is invertible is a point of
`M_fr(Q, d)°`. -/
theorem exists_locusPoint (G : Q.MatrixFamily d B) (h : ∀ e, IsUnit (startDeterminant G e)) :
    ∃ φ : FramedLocusRing k Q d →ₐ[k] B, ∀ x i j, φ (FramedLocusRing.gen k Q d x i j) = G x i j := by
  let f : MvPolynomial (Q.Entry d) k →ₐ[k] B :=
    MvPolynomial.aeval fun e : Q.Entry d => G e.1 e.2.1 e.2.2
  have hu : IsUnit (f (locusDeterminant k Q d)) :=
    (isUnit_locusDeterminant_iff f G fun x i j => MvPolynomial.aeval_X _ _).2 h
  let ψ : Localization.Away (locusDeterminant k Q d) →ₐ[k] B :=
    IsLocalization.Away.liftAlgHom (locusDeterminant k Q d) (f := f) hu
  exact ⟨ψ, fun x i j => (IsLocalization.Away.lift_eq
    (S := Localization.Away (locusDeterminant k Q d)) _ hu _).trans (MvPolynomial.aeval_X _ _)⟩

variable (k d) in
/-- On `M_fr(Q, d)°` the determinant of `1 + X_e D_e` is an invertible function. -/
theorem isUnit_det_locus (e : Q.I₁) :
    IsUnit (startDeterminant (FramedLocusRing.gen k Q d) e) :=
  (isUnit_locusDeterminant_iff (IsScalarTower.toAlgHom k _
    (Localization.Away (locusDeterminant k Q d))) (FramedLocusRing.gen k Q d)
    fun _ _ _ => rfl).1 (IsLocalization.Away.algebraMap_isUnit _) e

end QuantumGroup.QuiverFrobenius

end
