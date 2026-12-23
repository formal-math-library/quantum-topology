import Canon.AlgebraicGeometry.Spectral.FlatRingMap
import Canon.FurtherTheory.StolzTeichner.HomotopyRing.Graded.Sanity
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.Flat

/-!
# Tests for flat maps of ring spectra
-/

namespace ComplementaryLemmas.SpectralScheme

open CategoryTheory DirectSum FurtherNotions FurtherTheory TensorProduct

variable {A B : CommutativeRingSpectrum} {φ : A ⟶ B}

/-- Example: the identity is flat. -/
theorem exists_isFlatMap : ∃ φ : sphereRing ⟶ sphereRing, IsFlatMap φ :=
  ⟨𝟙 _, isFlatMap_id⟩

/-- A flat map creates no new homotopy groups. -/
theorem IsFlatMap.subsingleton (h : IsFlatMap φ) (k : ℤ) (hk : Subsingleton (HomotopyPiece A.obj k)) :
    Subsingleton (HomotopyPiece B.obj k) := by
  obtain ⟨f, -, -, h⟩ := h
  let _ : Algebra (HomotopyPiece A.obj 0) (HomotopyPiece B.obj 0) := f.toAlgebra
  obtain ⟨e, -⟩ := h k
  refine ⟨fun x y => e.symm.injective ?_⟩
  have (z : HomotopyPiece A.obj k ⊗[HomotopyPiece A.obj 0] HomotopyPiece B.obj 0) : z = 0 := by
    induction z with
    | zero => rfl
    | tmul x b => rw [Subsingleton.elim x 0, TensorProduct.zero_tmul]
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [this (e.symm x), this (e.symm y)]

/-- A ring spectrum that is flat over the sphere has no homotopy groups in negative degrees. -/
theorem subsingleton_of_isFlatMap_sphere {φ : sphereRing ⟶ B} (h : IsFlatMap φ) {k : ℤ}
    (hk : k < 0) : Subsingleton (HomotopyPiece B.obj k) :=
  h.subsingleton k (HomotopyPiece.subsingleton_sphere hk)

end ComplementaryLemmas.SpectralScheme
