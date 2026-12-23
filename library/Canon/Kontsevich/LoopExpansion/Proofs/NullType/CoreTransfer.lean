/-
The linking matrix of framed links of the sphere read in space.
-/
import Canon.Bridge.Proofs.Surgery.CorrespondingMatrix
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.SlideFraming

/-!
# Linking matrices of representatives in space

A framed link of the 3-sphere and a framed link of space with an isotopic link and the same
framings have the same linking matrix, so the matrix of the cores is that of their representative.

## Main results

* `SkeinStructure.NullType.linkingMatrix_eq_submatrix_of_representative`: the whole matrix.
* `SkeinStructure.NullType.coreMatrix_eq_submatrix`: the matrix of the cores.
* `SkeinStructure.NullType.det_coreMatrix_eq`: its determinant.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace SkeinStructure.NullType

variable {n m : ℕ} {A : Canon.SpatialFramedLink}

/-- **The linking matrix of a framed link of the sphere is that of a representative in space.** -/
theorem linkingMatrix_eq_submatrix_of_representative
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {a : Fin n ≃ Fin A.numComponents}
    (h : L.toLink.IsotopicB (Knot.IntFramedLink.ofPeriodOne A a).toSphere.toLink)
    (hf : ∀ c, L.framing c = A.framingNumber (a c)) :
    L.toLink.linkingMatrix L.framing = A.linkingMatrix.submatrix a a := by
  rw [← Knot.IntFramedLink.linkingMatrix_eq_submatrix
    (L := Knot.IntFramedLink.ofPeriodOne A a) rfl fun _ => rfl]
  ext i j
  simp only [Knot.Link.linkingMatrix, Matrix.of_apply, Knot.IntFramedLink.ofPeriodOne_framing, hf,
    h.sphereLinkingNumber_eq i j]

variable {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
  {a : Fin m ≃ Fin A.numComponents}
  (h : (L.toLink.sublink ⟨Fin.succ, Fin.succ_injective m⟩).IsotopicB
    (Knot.IntFramedLink.ofPeriodOne A a).toSphere.toLink)
  (hf : ∀ j : Fin m, L.framing j.succ = A.framingNumber (a j))

include h hf in
/-- **The matrix of the cores is that of their representative in space.** -/
theorem coreMatrix_eq_submatrix : coreMatrix L = A.linkingMatrix.submatrix a a := by
  rw [← linkingMatrix_eq_submatrix_of_representative
    (L := ⟨L.toLink.sublink ⟨Fin.succ, Fin.succ_injective m⟩, fun j => L.framing j.succ⟩) h hf]
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [coreMatrix_apply_self, Knot.Link.linkingMatrix]
  · simp [coreMatrix_apply_of_ne _ hij, Knot.Link.linkingMatrix, hij,
      Knot.Link.sphereLinkingNumber_sublink]

include h hf in
/-- The determinant of the cores is that of their representative in space. -/
theorem det_coreMatrix_eq : (coreMatrix L).det = A.linkingMatrix.det := by
  rw [coreMatrix_eq_submatrix h hf, Matrix.det_submatrix_equiv_self]

end SkeinStructure.NullType

end
