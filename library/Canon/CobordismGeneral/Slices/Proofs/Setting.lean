import Canon.CobordismLow.Structured.Proofs.Frames.Orbits
import Canon.HigherCat.NUple

/-!
# Slices of bordisms without critical points, in any dimension

A framed bordism of dimension `n + 1` on which the last time has no critical point is cut by a
level of that time in a bordism of dimension `n`.  A frame there is read as a nonzero vector `b` of
`ℝⁿ⁺¹`, the differential of the last time in the coordinates of the frame, and the tangential
parts of the frame, which identify the complement of `b` with the tangent space of the slice.
For unit `b` these values are the classes of tangential structures of the principal
`O(n)`-bundle `O(n + 1) → Sⁿ`.

## Main definitions

* `CobordismGeneral.Slices.forgetLast n`: indices in `n + 1` directions read as indices in `n`.
* `CobordismGeneral.Slices.Directions n`, `LastTimes n`: the unit and the nonzero vectors of
  `ℝⁿ⁺¹`.
* `CobordismGeneral.Slices.StableFrames n`: the orthogonal matrices of size `n + 1`, with the
  action of `O(n)` on the first `n` rows, and `StableFrames.direction`: the last row.
* `CobordismGeneral.Slices.slicedType n`: the values on slices.
-/

open CategoryTheory HigherCat Canon.Bordism Matrix

noncomputable section

namespace CobordismGeneral.Slices

variable {n : ℕ}

/-- The index in `n` directions under an index in `n + 1` directions; for `n = 1` it is
`CobordismLow.Slices.forgetLast`. -/
abbrev forgetLast (n : ℕ) : CobordismLow.Local.Index (n + 1) ⥤ CobordismLow.Local.Index n :=
  (𝟭 SegalGamma).prod (initFunctor n).op

/-- The unit vectors of `ℝⁿ⁺¹`. -/
abbrev Directions (n : ℕ) : Type := {b : Fin (n + 1) → ℝ // b ⬝ᵥ b = 1}

/-- The nonzero vectors of `ℝⁿ⁺¹`: the last times of a frame at a regular point.  For `n = 1`
this is the type that `CobordismLow.Slices` calls `Directions`. -/
abbrev LastTimes (n : ℕ) : Type := {b : Fin (n + 1) → ℝ // b ≠ 0}

/-- A unit vector is not zero. -/
def Directions.toLastTimes : C(Directions n, LastTimes n) :=
  ⟨fun b ↦ ⟨b.1, fun h ↦ zero_ne_one (α := ℝ) ((dotProduct_zero _).symm.trans
      ((congrArg (b.1 ⬝ᵥ ·) h.symm).trans b.2))⟩, continuous_subtype_val.subtype_mk _⟩

/-- The orthogonal matrices of size `n + 1`, seen as frames of the stabilised tangent space: the
first `n` rows span the complement of the last. -/
def StableFrames (n : ℕ) : Type := Matrix.orthogonalGroup (Fin (n + 1)) ℝ

instance : TopologicalSpace (StableFrames n) :=
  inferInstanceAs (TopologicalSpace (Matrix.orthogonalGroup (Fin (n + 1)) ℝ))

instance : Inhabited (StableFrames n) :=
  ⟨(1 : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)⟩

/-- A square matrix with a further, last row and column which are zero but for a one on the
diagonal: the block matrix `diag(g, 1)`. -/
def borderOne (g : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (Matrix.fromBlocks g 0 0 1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- The bordered matrix on the old entries. -/
@[simp]
theorem borderOne_castSucc_castSucc (g : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    borderOne g i.castSucc j.castSucc = g i j := by
  simp [borderOne]

/-- The new column vanishes above the diagonal. -/
@[simp]
theorem borderOne_castSucc_last (g : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    borderOne g i.castSucc (Fin.last n) = 0 := by
  simp [borderOne]

/-- The new row vanishes left of the diagonal. -/
@[simp]
theorem borderOne_last_castSucc (g : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    borderOne g (Fin.last n) j.castSucc = 0 := by
  simp [borderOne]

/-- The new diagonal entry is one. -/
@[simp]
theorem borderOne_last_last (g : Matrix (Fin n) (Fin n) ℝ) :
    borderOne g (Fin.last n) (Fin.last n) = 1 := by
  simp [borderOne]

/-- Bordering keeps products. -/
theorem borderOne_mul (g h : Matrix (Fin n) (Fin n) ℝ) :
    borderOne (g * h) = borderOne g * borderOne h := by
  simp [borderOne, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]

/-- Bordering keeps the identity. -/
theorem borderOne_one : borderOne (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  rw [borderOne, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

/-- Bordering commutes with transposition. -/
theorem borderOne_transpose (g : Matrix (Fin n) (Fin n) ℝ) :
    borderOne gᵀ = (borderOne g)ᵀ := by
  simp [borderOne, Matrix.fromBlocks_transpose]

/-- The bordered matrix of an orthogonal matrix is orthogonal. -/
def borderHom : Matrix.orthogonalGroup (Fin n) ℝ →* Matrix.orthogonalGroup (Fin (n + 1)) ℝ where
  toFun g := ⟨borderOne g.1, (Matrix.mem_orthogonalGroup_iff _ _).2 <| by
    rw [← borderOne_transpose, ← borderOne_mul,
      show g.1 * (g.1)ᵀ = 1 from (Matrix.mem_orthogonalGroup_iff _ _).1 g.2, borderOne_one]⟩
  map_one' := Subtype.ext borderOne_one
  map_mul' g h := Subtype.ext (borderOne_mul g.1 h.1)

instance : MulAction (Matrix.orthogonalGroup (Fin n) ℝ) (StableFrames n) :=
  letI : MulAction (Matrix.orthogonalGroup (Fin n) ℝ) (Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :=
    MulAction.compHom _ borderHom
  inferInstanceAs
    (MulAction (Matrix.orthogonalGroup (Fin n) ℝ) (Matrix.orthogonalGroup (Fin (n + 1)) ℝ))

namespace StableFrames

/-- The matrix of a stable frame. -/
def matrix (A : StableFrames n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (show Matrix.orthogonalGroup (Fin (n + 1)) ℝ from A).1

/-- The matrix depends continuously on the frame. -/
theorem continuous_matrix : Continuous (matrix (n := n)) :=
  continuous_subtype_val

/-- A frame is determined by its matrix. -/
@[ext]
theorem ext {A B : StableFrames n} (h : A.matrix = B.matrix) : A = B :=
  Subtype.ext h

/-- The matrix of a translated frame. -/
theorem matrix_smul (g : Matrix.orthogonalGroup (Fin n) ℝ) (A : StableFrames n) :
    (g • A).matrix = borderOne g.1 * A.matrix :=
  rfl

/-- The rows of a frame are orthonormal. -/
theorem matrix_mul_transpose (A : StableFrames n) : A.matrix * A.matrixᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff _ _).1 (show Matrix.orthogonalGroup (Fin (n + 1)) ℝ from A).2

/-- The columns of a frame are orthonormal. -/
theorem transpose_mul_matrix (A : StableFrames n) : A.matrixᵀ * A.matrix = 1 :=
  mul_eq_one_comm.1 A.matrix_mul_transpose

/-- The last row of a frame. -/
def direction : C(StableFrames n, Directions n) :=
  ⟨fun A ↦ ⟨A.matrix (Fin.last n),
      show (A.matrix * A.matrixᵀ) (Fin.last n) (Fin.last n) = 1 by
        rw [A.matrix_mul_transpose, Matrix.one_apply_eq]⟩,
    ((continuous_apply (Fin.last n)).comp continuous_matrix).subtype_mk _⟩

/-- Translates have the same direction. -/
theorem direction_smul (g : Matrix.orthogonalGroup (Fin n) ℝ) (A : StableFrames n) :
    direction (g • A) = direction A := by
  refine Subtype.ext (funext fun j ↦ ?_)
  change (g • A).matrix (Fin.last n) j = A.matrix (Fin.last n) j
  simp [matrix_smul, Matrix.mul_apply, Fin.sum_univ_castSucc]

end StableFrames

instance : ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) (StableFrames n) :=
  ⟨by
    have h : Continuous fun q : Matrix.orthogonalGroup (Fin n) ℝ × StableFrames n ↦
        borderOne q.1.1 * q.2.matrix := by
      refine Continuous.matrix_mul ?_ (StableFrames.continuous_matrix.comp continuous_snd)
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp only [borderOne_castSucc_castSucc, borderOne_castSucc_last, borderOne_last_castSucc,
          borderOne_last_last] <;>
        first
        | exact continuous_const
        | exact ((continuous_subtype_val.comp continuous_fst).matrix_elem _ _)
    exact h.subtype_mk _⟩

/-- The values on slices: the tangential parts `e` of a frame and the nonzero vector `b` of its
last times.  The sum of the `b j • e j` vanishes, and this is the only relation among the `e j`. -/
def slicedType (n : ℕ) : FieldType n where
  Value := (Fin (n + 1) → Ambient n) × LastTimes n
  topology := inferInstanceAs (TopologicalSpace ((Fin (n + 1) → Ambient n) × LastTimes n))
  IsAdmissible W x := Submodule.span ℝ (Set.range x.1) = W ∧ ∑ j, x.2.1 j • x.1 j = 0 ∧
    ∀ c : Fin (n + 1) → ℝ, ∑ j, c j • x.1 j = 0 → ∃ r : ℝ, c = r • x.2.1
  map L x := (L ∘ x.1, x.2)
  map_id _ := rfl
  map_congr {W x L L'} hx h :=
    Prod.ext (funext fun j ↦ h (hx.1 ▸ Submodule.subset_span ⟨j, rfl⟩)) rfl
  isAdmissible_map {W x L} hx hL := by
    obtain ⟨hspan, hsum, hker⟩ := hx
    refine ⟨?_, ?_, fun c hc ↦ hker c (hL ?_ W.zero_mem ?_)⟩
    · rw [← hspan, Submodule.map_span, ← Set.range_comp]
    · simp only [Function.comp_apply, ← map_smul, ← map_sum, hsum, map_zero]
    · exact sum_mem fun j _ ↦ W.smul_mem _ (hspan ▸ Submodule.subset_span ⟨j, rfl⟩)
    · simpa only [Function.comp_apply, ← map_smul, ← map_sum, map_zero] using hc
  continuous_map hL hv := (continuous_pi fun j ↦
    hL.comp (continuous_id.prodMk ((continuous_apply j).comp hv.fst))).prodMk hv.snd

/-- The tangential parts of the frame of a stable frame and `n` vectors: the vectors pulled back
by the first `n` rows. -/
def slicedVectors (A : StableFrames n) (v : Fin n → Ambient n) : Fin (n + 1) → Ambient n :=
  fun j ↦ ∑ i : Fin n, A.matrix i.castSucc j • v i

/-- The tangential parts do not change when frames and vectors are moved together. -/
theorem slicedVectors_smul (g : Matrix.orthogonalGroup (Fin n) ℝ) (A : StableFrames n)
    (v : Fin n → Ambient n) :
    slicedVectors (g • A) (Canon.frameSMul g v) = slicedVectors A v := by
  funext j
  simp only [slicedVectors, StableFrames.matrix_smul, Canon.frameSMul, Matrix.mul_apply,
    Fin.sum_univ_castSucc, borderOne_castSucc_castSucc, borderOne_castSucc_last, zero_mul,
    add_zero, Finset.smul_sum, smul_smul]
  have h : ∀ k l : Fin n, ∑ i : Fin n, g.1 i k * g.1 i l = (1 : Matrix (Fin n) (Fin n) ℝ) k l :=
    fun k l ↦ by rw [← (Matrix.mem_orthogonalGroup_iff' _ _).1 g.2]; rfl
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [← Finset.sum_smul]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_comm (g.1 _ _) (A.matrix _ _), mul_assoc, ← Finset.mul_sum, h, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The value on a slice of the class of a stable frame and `n` vectors. -/
def classToSliced :
    C((structureClassType n (StableFrames n)).Value, (slicedType n).Value) where
  toFun := Quotient.lift
    (fun z ↦ (slicedVectors z.1 z.2, (StableFrames.direction z.1).toLastTimes))
    fun z w ⟨g, h₁, h₂⟩ ↦ by
      rw [← h₁, ← h₂, slicedVectors_smul, StableFrames.direction_smul]
  continuous_toFun := by
    refine (Continuous.prodMk (continuous_pi fun j ↦ ?_)
      ((Directions.toLastTimes.comp StableFrames.direction).continuous.comp
        continuous_fst)).quotient_lift _
    change Continuous fun a : StableFrames n × (Fin n → Ambient n) ↦
      ∑ i : Fin n, a.1.matrix i.castSucc j • a.2 i
    exact continuous_finsetSum _ fun i _ ↦ (((continuous_apply j).comp (continuous_apply _)).comp
      (StableFrames.continuous_matrix.comp continuous_fst)).smul
        ((continuous_apply i).comp continuous_snd)

end CobordismGeneral.Slices
