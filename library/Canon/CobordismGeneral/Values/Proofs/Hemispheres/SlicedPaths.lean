import Canon.CobordismGeneral.Slices.Proofs.Point
import Canon.CobordismGeneral.Values.Proofs.Hemispheres.PointPaths
import Canon.Lemmas.Matrix.DetPosConnected

/-!
# Sliced points of one orientation are joined

An invertible matrix gives a sliced value at the point: its last row is the direction and the
other rows, made orthogonal to it, are the tangential parts.  Matrices of positive determinant
being connected, the points with the stable frames of determinant one lie in one component, which
is that of the framed point.

## Main definitions

* `CobordismGeneral.Values.matrixValue`: the sliced value of an invertible matrix.

## Main results

* `CobordismGeneral.Values.π₀_mk_matrixValue_eq`: positive determinants give one component.
* `CobordismGeneral.Values.π₀_mk_slicedPoint_eq_default`: stable frames of positive determinant
  give the component of the standard one.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon Canon.Bordism Matrix
open CobordismLow (objectIndex continuousPoint)
open CobordismLow.Opens (fieldBord value)

noncomputable section

namespace CobordismGeneral.Values

open Slices (LastTimes StableFrames slicedType slicedVectors slicedPoint)

variable {n : ℕ}

/-- The invertible matrices of size `n + 1` (the units of Mathlib's `Matrix.GeneralLinearGroup`),
with the topology of the space of matrices, in which paths are taken. -/
abbrev InvertibleMatrix (n : ℕ) : Type :=
  {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ // M.det ≠ 0}

/-- The last row of an invertible matrix is nonzero. -/
theorem InvertibleMatrix.lastRow_ne_zero (M : InvertibleMatrix n) : M.1 (Fin.last n) ≠ 0 :=
  fun h ↦ M.2 (Matrix.det_eq_zero_of_row_eq_zero _ (congrFun h))

/-- The upper rows of a matrix, made orthogonal to its last row. -/
def upperRow (M : InvertibleMatrix n) (i : Fin n) : Fin (n + 1) → ℝ :=
  M.1 i.castSucc - ((M.1 i.castSucc ⬝ᵥ M.1 (Fin.last n)) /
    (M.1 (Fin.last n) ⬝ᵥ M.1 (Fin.last n))) • M.1 (Fin.last n)

/-- The upper rows are orthogonal to the last. -/
theorem upperRow_dotProduct (M : InvertibleMatrix n) (i : Fin n) :
    upperRow M i ⬝ᵥ M.1 (Fin.last n) = 0 := by
  have h : M.1 (Fin.last n) ⬝ᵥ M.1 (Fin.last n) ≠ 0 :=
    fun h ↦ M.lastRow_ne_zero (dotProduct_self_eq_zero.1 h)
  rw [upperRow, sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ h, sub_self]

/-- The upper rows depend continuously on the matrix. -/
theorem continuous_upperRow : Continuous fun M : InvertibleMatrix n ↦ upperRow M := by
  have hrow : ∀ i, Continuous fun M : InvertibleMatrix n ↦ M.1 i := fun i ↦
    (continuous_apply i).comp continuous_subtype_val
  refine continuous_pi fun i ↦ (hrow i.castSucc).sub ?_
  exact (((hrow i.castSucc).dotProduct (hrow (Fin.last n))).div
    ((hrow (Fin.last n)).dotProduct (hrow (Fin.last n)))
      fun M h ↦ M.lastRow_ne_zero (dotProduct_self_eq_zero.1 h)).smul (hrow (Fin.last n))

/-- The tangential parts of a matrix on the standard vectors. -/
def matrixVectors (M : InvertibleMatrix n) : Fin (n + 1) → Ambient n :=
  fun j ↦ ∑ i : Fin n, upperRow M i j • ((0, Pi.single i 1) : Ambient n)

/-- A combination of the tangential parts. -/
theorem sum_smul_matrixVectors (M : InvertibleMatrix n) (c : Fin (n + 1) → ℝ) :
    ∑ j, c j • matrixVectors M j =
      ∑ i : Fin n, (upperRow M i ⬝ᵥ c) • ((0, Pi.single i 1) : Ambient n) := by
  simp only [matrixVectors, Finset.smul_sum, smul_smul, dotProduct, Finset.sum_smul, mul_comm]
  exact Finset.sum_comm

/-- An orthogonal vector to all the upper rows is a multiple of the last. -/
theorem exists_eq_smul_of_upperRow (M : InvertibleMatrix n) {c : Fin (n + 1) → ℝ}
    (hc : ∀ i, upperRow M i ⬝ᵥ c = 0) : ∃ s : ℝ, c = s • M.1 (Fin.last n) := by
  have hb : M.1 (Fin.last n) ⬝ᵥ M.1 (Fin.last n) ≠ 0 :=
    fun h ↦ M.lastRow_ne_zero (dotProduct_self_eq_zero.1 h)
  let s := (M.1 (Fin.last n) ⬝ᵥ c) / (M.1 (Fin.last n) ⬝ᵥ M.1 (Fin.last n))
  refine ⟨s, sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero M.2 (funext ?_))⟩
  have hlast : M.1 (Fin.last n) ⬝ᵥ (c - s • M.1 (Fin.last n)) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hb, sub_self]
  refine Fin.lastCases hlast fun i ↦ ?_
  change M.1 i.castSucc ⬝ᵥ (c - s • M.1 (Fin.last n)) = 0
  rw [show M.1 i.castSucc = upperRow M i + ((M.1 i.castSucc ⬝ᵥ M.1 (Fin.last n)) /
    (M.1 (Fin.last n) ⬝ᵥ M.1 (Fin.last n))) • M.1 (Fin.last n) from (sub_add_cancel _ _).symm,
    add_dotProduct, smul_dotProduct, hlast, smul_zero, add_zero, dotProduct_sub, dotProduct_smul,
    hc, upperRow_dotProduct, smul_zero, sub_zero]

/-- Upper rows independent of the last have any values on some vector. -/
theorem exists_upperRow_dotProduct (M : InvertibleMatrix n) (k : Fin n) :
    ∃ c, ∀ i, upperRow M i ⬝ᵥ c = if i = k then 1 else 0 := by
  let c := M.1⁻¹ *ᵥ Pi.single k.castSucc 1
  have hc : ∀ i, M.1 i ⬝ᵥ c = (Pi.single k.castSucc 1 : Fin (n + 1) → ℝ) i := fun i ↦ by
    change (M.1 *ᵥ c) i = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 M.2),
      Matrix.one_mulVec]
  refine ⟨c, fun i ↦ ?_⟩
  rw [upperRow, sub_dotProduct, smul_dotProduct, hc, hc,
    Pi.single_eq_of_ne (Fin.castSucc_ne_last k).symm, smul_zero, sub_zero]
  simp [Pi.single_apply, Fin.castSucc_inj]

/-- The value of an invertible matrix is admissible at the point. -/
theorem isAdmissible_matrixVectors (M : InvertibleMatrix n) :
    (slicedType n).IsAdmissible
      (Submodule.span ℝ (range fun i : Fin n ↦ ((0, Pi.single i 1) : Ambient n)))
      (matrixVectors M, (⟨M.1 (Fin.last n), M.lastRow_ne_zero⟩ : LastTimes n)) := by
  have hli : LinearIndependent ℝ fun i : Fin n ↦ ((0, Pi.single i 1) : Ambient n) :=
    LinearIndependent.of_comp (LinearMap.snd ℝ (ℕ → ℝ) (Fin n → ℝ))
      (Pi.linearIndependent_single_one (Fin n) ℝ)
  refine ⟨le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_), ?_, fun c hc ↦ ?_⟩
  · rintro _ ⟨j, rfl⟩
    change ∑ i : Fin n, upperRow M i j • ((0, Pi.single i 1) : Ambient n) ∈ _
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  · rintro _ ⟨k, rfl⟩
    obtain ⟨c, hc⟩ := exists_upperRow_dotProduct M k
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨c, (sum_smul_matrixVectors M c).trans ?_⟩
    simp [hc]
  · refine (sum_smul_matrixVectors M (M.1 (Fin.last n))).trans (Finset.sum_eq_zero fun i _ ↦ ?_)
    rw [upperRow_dotProduct, zero_smul]
  · exact exists_eq_smul_of_upperRow M fun i ↦ Fintype.linearIndependent_iff.1 hli
      (fun i ↦ upperRow M i ⬝ᵥ c) ((sum_smul_matrixVectors M c).symm.trans hc) i

/-- The tangential parts depend continuously on the matrix. -/
theorem continuous_matrixVectors : Continuous fun M : InvertibleMatrix n ↦ matrixVectors M :=
  continuous_pi fun j ↦ continuous_finsetSum _ fun i _ ↦
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_upperRow)).smul
      continuous_const

/-- **The sliced value of an invertible matrix at the point.** -/
def matrixValue : C(InvertibleMatrix n, PointValue (slicedType n)) :=
  ⟨fun M ↦ ⟨(matrixVectors M, ⟨M.1 (Fin.last n), M.lastRow_ne_zero⟩),
      isAdmissible_matrixVectors M⟩,
    (continuous_matrixVectors.prodMk
      (((continuous_apply (Fin.last n)).comp
        (continuous_subtype_val :
          Continuous fun M : InvertibleMatrix n ↦ (M.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)))
        |>.subtype_mk InvertibleMatrix.lastRow_ne_zero)).subtype_mk isAdmissible_matrixVectors⟩

/-- **Matrices of positive determinant give one component.** -/
theorem π₀_mk_matrixValue_eq {M N : InvertibleMatrix n} (hM : 0 < M.1.det) (hN : 0 < N.1.det) :
    SSet.π₀.mk (valuedVertex (matrixValue M)) = SSet.π₀.mk (valuedVertex (matrixValue N)) := by
  have h : JoinedIn (DetPos (Fin (n + 1))) M.1 N.1 :=
    (joinedIn_detPos_one hM).trans (joinedIn_detPos_one hN).symm
  refine π₀_mk_valuedPoint_eq_of_joined ?_
  obtain ⟨P, hP⟩ := h
  exact ⟨{ toFun := fun t ↦ matrixValue ⟨P t, (hP t).ne'⟩
           continuous_toFun := matrixValue.continuous.comp (P.continuous.subtype_mk _)
           source' := by simp
           target' := by simp }⟩

/-- The matrix of a stable frame. -/
def StableFrames.toInvertible (A : StableFrames n) : InvertibleMatrix n :=
  ⟨A.matrix, fun h ↦ by
    have := congrArg Matrix.det A.matrix_mul_transpose
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this⟩

/-- The point with a stable frame is that with the value of its matrix. -/
theorem slicedPoint_eq_valuedVertex (A : StableFrames n) :
    slicedPoint A = valuedVertex (matrixValue (StableFrames.toInvertible A)) := by
  have h : ∀ i : Fin n, A.matrix i.castSucc ⬝ᵥ A.matrix (Fin.last n) = 0 := fun i ↦ by
    change (A.matrix * A.matrixᵀ) i.castSucc (Fin.last n) = 0
    rw [A.matrix_mul_transpose, Matrix.one_apply_ne (Fin.castSucc_ne_last i)]
  refine eq_valuedVertex rfl _ fun p ↦ Prod.ext (funext fun j ↦ ?_) rfl
  change ∑ i : Fin n, A.matrix i.castSucc j • ((0, Pi.single i 1) : Ambient n) =
    ∑ i : Fin n, upperRow (StableFrames.toInvertible A) i j • ((0, Pi.single i 1) : Ambient n)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [upperRow, StableFrames.toInvertible, h]

/-- **Stable frames of positive determinant give the component of the standard one.** -/
theorem π₀_mk_slicedPoint_eq_default {A : StableFrames n} (hA : 0 < A.matrix.det) :
    SSet.π₀.mk (slicedPoint A) = SSet.π₀.mk (slicedPoint (default : StableFrames n)) := by
  rw [slicedPoint_eq_valuedVertex, slicedPoint_eq_valuedVertex]
  refine π₀_mk_matrixValue_eq hA ?_
  change 0 < (default : StableFrames n).matrix.det
  rw [Slices.matrix_default, Matrix.det_one]
  exact one_pos

variable {ε : ℝ}

end CobordismGeneral.Values
