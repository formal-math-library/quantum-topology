import Canon.Bordism.Higher.LinearAction
import Canon.Lemmas.Manifold.FrameOrthonormalization
import Mathlib.Topology.Homotopy.Equiv

/-!
# The general linear group retracts onto the orthogonal group

The Gram–Schmidt process, applied to the rows of an invertible matrix, gives an orthogonal
matrix and fixes the orthogonal ones. The segment from a matrix to this orthogonal matrix stays
invertible, so the inclusion of `O(n)` in `GL(n, ℝ)` is a homotopy equivalence.

## Main definitions

* `CobordismGeneral.orthogonalHomotopyEquiv n`: the homotopy equivalence, whose map is the
  inclusion `HigherBord.orthogonalToGLHom n`.

## Main results

* `CobordismGeneral.continuous_generalLinearGroup`: a criterion of continuity.
-/

open Matrix InnerProductSpace HigherBord Module
open scoped unitInterval

noncomputable section

namespace CobordismGeneral

variable {n : ℕ}

/-- A family of invertible matrices is continuous when its matrices are. -/
theorem continuous_generalLinearGroup {Y : Type*} [TopologicalSpace Y] {g : Y → GL (Fin n) ℝ}
    (h : Continuous fun y => (g y : Matrix (Fin n) (Fin n) ℝ)) : Continuous g := by
  refine Units.continuous_iff.2 ⟨h, ?_⟩
  simp only [Matrix.coe_units_inv]
  exact continuous_iff_continuousAt.2 fun y =>
    ContinuousAt.comp (f := fun y => (g y : Matrix (Fin n) (Fin n) ℝ))
      (continuousAt_matrix_inv _ (Ring.inverse_eq_inv' (G₀ := ℝ) ▸ continuousAt_inv₀
        ((Matrix.isUnit_iff_isUnit_det _).1 (g y).isUnit).ne_zero)) h.continuousAt

/-- The rows of a matrix as vectors of Euclidean space. -/
def rowVectors (A : Matrix (Fin n) (Fin n) ℝ) : Fin n → EuclideanSpace ℝ (Fin n) :=
  fun i => WithLp.toLp 2 (A i)

/-- The rows depend continuously on the matrix. -/
theorem continuous_rowVectors : Continuous (rowVectors (n := n)) :=
  continuous_pi fun i => (PiLp.continuous_toLp 2 _).comp (continuous_apply i)

/-- The matrix with the given rows. -/
def matrixOfRows (f : Fin n → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i => WithLp.ofLp (f i)

/-- A matrix depends continuously on its rows. -/
theorem continuous_matrixOfRows : Continuous (matrixOfRows (n := n)) :=
  continuous_pi fun i => (PiLp.continuous_ofLp 2 _).comp (continuous_apply i)

/-- A matrix has orthonormal rows if and only if it is orthogonal. -/
theorem orthonormal_iff_matrixOfRows (f : Fin n → EuclideanSpace ℝ (Fin n)) :
    Orthonormal ℝ f ↔ matrixOfRows f ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [orthonormal_iff_ite, mem_orthogonalGroup_iff, ← Matrix.ext_iff]
  simp only [matrixOfRows, Matrix.mul_apply, transpose_apply, of_apply, Matrix.one_apply,
    PiLp.inner_apply, Real.inner_apply]

/-- The rows of an invertible matrix are linearly independent. -/
theorem linearIndependent_rowVectors (g : GL (Fin n) ℝ) :
    LinearIndependent ℝ (rowVectors (g : Matrix (Fin n) (Fin n) ℝ)) :=
  (linearIndependent_rows_iff_isUnit.2 g.isUnit).map'
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap (LinearEquiv.ker _)

/-- The Gram–Schmidt process on the rows, a continuous map from `GL(n, ℝ)` to `O(n)`. -/
def orthogonalRetraction (n : ℕ) : C(GL (Fin n) ℝ, Matrix.orthogonalGroup (Fin n) ℝ) where
  toFun g := ⟨matrixOfRows (gramSchmidtNormed ℝ (rowVectors g.1)),
    (orthonormal_iff_matrixOfRows _).1
      (gramSchmidtNormed_orthonormal (linearIndependent_rowVectors g))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_matrixOfRows.comp (continuous_pi fun i => ?_)) _
    exact (continuousOn_gramSchmidtNormed_linearIndependent i).comp_continuous
      (continuous_rowVectors.comp Units.continuous_val) linearIndependent_rowVectors

/-- The retraction fixes the orthogonal matrices. -/
theorem orthogonalRetraction_orthogonalToGLHom (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    orthogonalRetraction n (orthogonalToGLHom n g) = g := by
  have h : Orthonormal ℝ (rowVectors (g : Matrix (Fin n) (Fin n) ℝ)) :=
    (orthonormal_iff_matrixOfRows _).2 g.2
  refine Subtype.ext (funext fun i => ?_)
  change WithLp.ofLp (gramSchmidtNormed ℝ (rowVectors g.1) i) = g.1 i
  rw [gramSchmidtNormed_eq_inv_norm_smul, gramSchmidt_of_orthogonal ℝ h.2, h.1 i, inv_one,
    one_smul]
  rfl

/-- The segment from an invertible matrix to its retraction consists of invertible matrices. -/
theorem isUnit_segment_orthogonalRetraction (t : I) (g : GL (Fin n) ℝ) :
    IsUnit ((1 - (t : ℝ)) • (g : Matrix (Fin n) (Fin n) ℝ) +
      (t : ℝ) • (orthogonalRetraction n g : Matrix (Fin n) (Fin n) ℝ)) := by
  have hli := linearIndependent_rowVectors g
  have hsp : Submodule.span ℝ (Set.range (rowVectors (g : Matrix (Fin n) (Fin n) ℝ))) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp)
  obtain ⟨b, -, hb⟩ := exists_basis_lineMap_gramSchmidtNormed (Basis.mk hli hsp.ge) t.2.1 t.2.2
  rw [Basis.coe_mk] at hb
  rw [← linearIndependent_rows_iff_isUnit]
  have key := b.linearIndependent.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
    (LinearEquiv.ker _)
  have e : ⇑(WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap ∘ ⇑b = ((1 - (t : ℝ)) •
      (g : Matrix (Fin n) (Fin n) ℝ) + (t : ℝ) • (orthogonalRetraction n g).1).row := by
    funext i
    rw [Function.comp_apply, hb i]
    rfl
  rw [e] at key
  exact key

/-- The inclusion of `O(n)` in `GL(n, ℝ)` is a homotopy equivalence. -/
def orthogonalHomotopyEquiv (n : ℕ) :
    ContinuousMap.HomotopyEquiv (Matrix.orthogonalGroup (Fin n) ℝ) (GL (Fin n) ℝ) where
  toFun := orthogonalToGLHom n
  invFun := orthogonalRetraction n
  left_inv := by
    rw [show (orthogonalRetraction n).comp (orthogonalToGLHom n : C(_, _)) = ContinuousMap.id _
      from ContinuousMap.ext orthogonalRetraction_orthogonalToGLHom]
  right_inv := by
    let u : I × GL (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ := fun p =>
      (1 - (p.1 : ℝ)) • p.2.1 + (p.1 : ℝ) • (orthogonalRetraction n p.2).1
    have hu : ∀ p, IsUnit (u p).det := fun p =>
      (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_segment_orthogonalRetraction p.1 p.2)
    have hc : Continuous u :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (Units.continuous_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp ((orthogonalRetraction n).continuous.comp continuous_snd)))
    refine ContinuousMap.Homotopic.symm ⟨⟨⟨fun p => nonsingInvUnit (u p) (hu p),
      continuous_generalLinearGroup hc⟩, fun g => Units.ext ?_, fun g => Units.ext ?_⟩⟩
    · change (1 - ((0 : I) : ℝ)) • g.1 + ((0 : I) : ℝ) • (orthogonalRetraction n g).1 = g.1
      simp
    · change (1 - ((1 : I) : ℝ)) • g.1 + ((1 : I) : ℝ) • (orthogonalRetraction n g).1 = _
      simp
      rfl

end CobordismGeneral
