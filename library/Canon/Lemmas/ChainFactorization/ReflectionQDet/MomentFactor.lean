/-
The reflection equations of the two moment map factors of an arrow.
-/
import Canon.Lemmas.ChainFactorization.ReflectionQDet.Units
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeReflection
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionInverse

/-!
# The two factors of an arrow and their quantum determinants

For an edge pair `(X, D)`, the factor `1 + (q - q⁻¹) D X` satisfies the reflection equation at `q`
and `1 + (q - q⁻¹) X D`, with both indices reversed, the one at `q⁻¹`; hence each is invertible
exactly when the corresponding quantum determinant is.
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace QuantumGroup.BraidedCopies

open QuiverFrobenius

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {N M : ℕ}

/-- The factor at the source, with reversed indices, is a reflection matrix at `q⁻¹`. -/
theorem isReflection_rev_sourceFactor {X : Matrix (Fin N) (Fin M) B}
    {D : Matrix (Fin M) (Fin N) B} (h : IsEdgePair q X D) :
    IsReflection q⁻¹ ((1 + ((q : k) - (↑q⁻¹ : k)) • (X * D)).submatrix Fin.rev Fin.rev) := by
  set g := 1 + ((q : k) - (↑q⁻¹ : k)) • (X * D)
  let e : Fin N × Fin N ≃ Fin N × Fin N := Fin.revPerm.prodCongr Fin.revPerm
  have hg := congrArg (fun T : Matrix (Fin N × Fin N) (Fin N × Fin N) B => T.submatrix e e)
    h.momentFactor_reflection
  have r1 : (rMat q⁻¹ N : Matrix _ _ B).submatrix e e = rMat21 q⁻¹ N := rMat_submatrix_rev q⁻¹
  have r2 : (rMat21 q⁻¹ N : Matrix _ _ B).submatrix e e = rMat q⁻¹ N := rMat21_submatrix_rev q⁻¹
  have h1 : (legOne g N).submatrix e e = legOne (g.submatrix Fin.rev Fin.rev) N := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [e, Matrix.one_apply]
  have h2 : (legTwo N g).submatrix e e = legTwo N (g.submatrix Fin.rev Fin.rev) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [e, Matrix.one_apply]
  simp only [← Matrix.submatrix_mul_equiv _ _ _ e _, r1, r2] at hg
  rw [h1, h2] at hg
  exact hg

/-- The factor at the target is a reflection matrix at `q`. -/
theorem isReflection_targetFactor {X : Matrix (Fin N) (Fin M) B}
    {D : Matrix (Fin M) (Fin N) B} (h : IsEdgePair q X D) :
    IsReflection q (1 + ((q : k) - (↑q⁻¹ : k)) • (D * X)) := by
  have hs := isReflection_rev_sourceFactor h.symm
  have e : (1 + (((q⁻¹ : kˣ) : k) - (↑(q⁻¹)⁻¹ : k)) •
      (-D.submatrix Fin.rev Fin.rev * X.submatrix Fin.rev Fin.rev)).submatrix Fin.rev Fin.rev =
      1 + ((q : k) - (↑q⁻¹ : k)) • (D * X) := by
    have hsum : ∀ i j : Fin M, ∑ l, D i (Fin.rev l) * X (Fin.rev l) j = ∑ l, D i l * X l j :=
      fun i j => Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl
    ext i j
    simp only [submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.neg_apply, neg_mul, Fin.rev_rev, Finset.sum_neg_distrib, hsum, inv_inv]
    congr 1
    · simp [Matrix.one_apply]
    · rw [smul_neg, ← neg_smul, neg_sub]
  simp only [inv_inv] at hs e
  rwa [e] at hs

/-- The factor at the source is invertible exactly when its quantum determinant, taken at `q⁻¹`
with both indices reversed, is. -/
theorem isUnit_sourceFactor_iff_qDet {X : Matrix (Fin N) (Fin M) B}
    {D : Matrix (Fin M) (Fin N) B} (h : IsEdgePair q X D) :
    IsUnit (1 + ((q : k) - (↑q⁻¹ : k)) • (X * D)) ↔
      IsUnit (reflectionQDet q⁻¹
        ((1 + ((q : k) - (↑q⁻¹ : k)) • (X * D)).submatrix Fin.rev Fin.rev)) := by
  rw [← isUnit_iff_isUnit_reflectionQDet (isReflection_rev_sourceFactor h)]
  exact (isUnit_map_iff (Matrix.reindexAlgEquiv k B Fin.revPerm) _).symm

/-- The factor at the target is invertible exactly when its quantum determinant is. -/
theorem isUnit_targetFactor_iff_qDet {X : Matrix (Fin N) (Fin M) B}
    {D : Matrix (Fin M) (Fin N) B} (h : IsEdgePair q X D) :
    IsUnit (1 + ((q : k) - (↑q⁻¹ : k)) • (D * X)) ↔
      IsUnit (reflectionQDet q (1 + ((q : k) - (↑q⁻¹ : k)) • (D * X))) :=
  isUnit_iff_isUnit_reflectionQDet (isReflection_targetFactor h)

end QuantumGroup.BraidedCopies

end
