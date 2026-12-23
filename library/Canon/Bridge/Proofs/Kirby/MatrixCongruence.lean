/-
Congruences of linking matrices realised by Kirby moves.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AlgebraicallySplit
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.Matrix

/-!
# Congruences of linking matrices

Handle slides and reversals of components realise every congruence of the linking matrix of a
framed link by an invertible integer matrix.

## Main results

* `Canon.SpatialFramedLink.realisesMatrix_congruence`
-/

noncomputable section

open Matrix

namespace Canon.SpatialFramedLink

/-- The linking matrices, in a fixed numbering, of the links Kirby equivalent to `B`. -/
def RealisesMatrix {m : Type} (B : SpatialFramedLink) (X : Matrix m m ℤ) : Prop :=
  ∃ (C : SpatialFramedLink) (f : m ≃ Fin C.numComponents),
    B.IsKirbyEquivalent C ∧ C.linkingMatrix.submatrix f f = X

/-- A move that changes the matrix of every link by a congruence carries over to any numbering. -/
theorem RealisesMatrix.congr {m : Type} [Fintype m] [DecidableEq m] {B : SpatialFramedLink}
    {X P : Matrix m m ℤ} (hX : B.RealisesMatrix X)
    (h : ∀ (C : SpatialFramedLink) (f : m ≃ Fin C.numComponents),
      ∃ (C' : SpatialFramedLink) (e : Fin C.numComponents ≃ Fin C'.numComponents),
        C.IsKirbyEquivalent C' ∧ C'.linkingMatrix.submatrix e e =
          (P.submatrix f.symm f.symm)ᵀ * C.linkingMatrix * P.submatrix f.symm f.symm) :
    B.RealisesMatrix (Pᵀ * X * P) := by
  obtain ⟨C, f, hC, rfl⟩ := hX
  obtain ⟨C', e, hC', he⟩ := h C f
  refine ⟨C', f.trans e, .trans _ _ _ hC hC', ?_⟩
  rw [show C'.linkingMatrix.submatrix (f.trans e) (f.trans e) =
    (C'.linkingMatrix.submatrix e e).submatrix f f from rfl, he]
  simp only [← submatrix_mul_equiv _ _ f f f, transpose_submatrix, submatrix_submatrix,
    Equiv.symm_comp_self, submatrix_id_id]

/-- Kirby equivalence realises every congruence of the linking matrix by a matrix of unit
determinant. -/
theorem realisesMatrix_congruence {m : Type} [Fintype m] [DecidableEq m] {B : SpatialFramedLink}
    {X : Matrix m m ℤ} (hX : B.RealisesMatrix X) (P : Matrix m m ℤ) (hP : IsUnit P.det) :
    B.RealisesMatrix (Pᵀ * X * P) := by
  have sign : ∀ i Y, B.RealisesMatrix (m := m) Y →
      B.RealisesMatrix ((negCoordinate i)ᵀ * Y * negCoordinate i) := fun i Y hY =>
    hY.congr fun C f => by
      obtain ⟨C', e, hC', he⟩ := C.exists_isIsotopicUnoriented_negCoordinate (f i)
      refine ⟨C', e, .rel _ _ (.inl hC'), he.trans ?_⟩
      have : (negCoordinate i).submatrix f.symm f.symm = negCoordinate (f i) := by
        rw [negCoordinate, negCoordinate, submatrix_diagonal_equiv]
        congr 1
        ext a
        simp [Function.update_apply, f.symm_apply_eq]
      rw [this]
  have plus : ∀ i j, i ≠ j → ∀ Y, B.RealisesMatrix (m := m) Y →
      B.RealisesMatrix ((transvection i j (1 : ℤ))ᵀ * Y * transvection i j (1 : ℤ)) :=
    fun i j hij Y hY => hY.congr fun C f => by
      obtain ⟨C', e, hC', he⟩ := C.exists_isHandleSlide_transvection (f.injective.ne hij)
      refine ⟨C', e, .rel _ _ (.inr (.inr (.inr hC'))), he.trans ?_⟩
      have : (transvection i j (1 : ℤ)).submatrix f.symm f.symm =
          transvection (f i) (f j) (1 : ℤ) := by
        simp [transvection, submatrix_add, single, submatrix_one_equiv, ← Matrix.ext_iff,
          Equiv.eq_symm_apply]
      rw [this]
  refine congruence_induction (p := B.RealisesMatrix) (fun i j hij σ Y hY => ?_) sign hX P hP
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact plus i j hij Y hY
  · rw [Units.val_neg, Units.val_one, ← negCoordinate_mul_transvection_mul hij]
    simpa [transpose_mul, Matrix.mul_assoc] using sign j _ (plus i j hij _ (sign j Y hY))

end Canon.SpatialFramedLink
