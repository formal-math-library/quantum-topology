import Canon.CobordismGeneral.Slices.Proofs.SlicedClasses
import Canon.CobordismLow.Structured.Proofs.Frames.Pairing
import Canon.Topology.RotationGroup

/-!
# Classes of signs

The orthogonal group acts on the two signs through the determinant, and a field of classes of
signs is an orientation. The sign of the determinant of a stable frame makes the classes of
frames, hence the values on slices, classes of signs, and it does not change when the last times
and the tangential parts are moved by a rotation of the frame.

## Main definitions

* `FusionFieldTheory.Extension.Signs n`: the two signs, as cosets of `SO(n)` in `O(n)`.
* `FusionFieldTheory.Extension.signMap n`: sliced bordisms as bordisms with classes of signs.

## Main results

* `FusionFieldTheory.Extension.signValue_rotate`: invariance under rotations of the frame.
-/

open CategoryTheory Matrix Canon Canon.Bordism
open CobordismLow (mapPoint isAdmissible_mapPoint)
open CobordismLow.Opens (fieldBord fieldBordMap)
open CobordismGeneral.Slices

noncomputable section

namespace FusionFieldTheory.Extension

/-- The two signs, as the cosets of the rotations in the orthogonal group: the positive sign is
the coset of the unit. -/
abbrev Signs (n : ℕ) : Type := Matrix.orthogonalGroup (Fin n) ℝ ⧸ Matrix.rotationGroup n

variable {n : ℕ}

/-- The determinant of an orthogonal matrix squares to one. -/
theorem det_mul_self_orthogonal (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    g.1.det * g.1.det = 1 := by
  simpa using congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff _ _).1 g.2)

/-- The determinant of a bordered matrix. -/
theorem det_borderOne (g : Matrix (Fin n) (Fin n) ℝ) : (borderOne g).det = g.det := by
  rw [borderOne, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    mul_one]

/-- Matrices with the same determinant have the same sign. -/
theorem mk_eq_mk_of_det_eq {g h : Matrix.orthogonalGroup (Fin n) ℝ} (e : g.1.det = h.1.det) :
    (QuotientGroup.mk g : Signs n) = QuotientGroup.mk h := by
  refine QuotientGroup.eq.2 ?_
  change (g⁻¹ * h).1.det = 1
  change (g.1ᵀ * h.1).det = 1
  rw [Matrix.det_mul, Matrix.det_transpose, e, det_mul_self_orthogonal]

/-- The diagonal matrix with entries `a, 1, …, 1`, for a sign `a`. -/
def signMatrix (a : {x : ℝ // x * x = 1}) : Matrix.orthogonalGroup (Fin (n + 1)) ℝ :=
  ⟨Matrix.diagonal (Fin.cons a.1 fun _ ↦ 1), (Matrix.mem_orthogonalGroup_iff _ _).2 (by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext (Fin.cases ?_ fun i ↦ ?_))
    · simpa using a.2
    · simp)⟩

/-- The determinant of such a diagonal matrix. -/
theorem det_signMatrix (a : {x : ℝ // x * x = 1}) :
    (signMatrix (n := n) a).1.det = a.1 := by
  change (Matrix.diagonal (Fin.cons a.1 fun _ : Fin n ↦ (1 : ℝ))).det = a.1
  simp [Matrix.det_diagonal, Fin.prod_univ_succ]

/-- The signs `1` and `-1` are discrete. -/
theorem discreteTopology_mul_self_eq_one : DiscreteTopology {x : ℝ // x * x = 1} := by
  have : Finite {x : ℝ // x * x = 1} :=
    Set.Finite.to_subtype (((Set.finite_singleton (-1)).insert (1 : ℝ)).subset fun x hx ↦ by
      rcases mul_self_eq_one_iff.1 hx with h | h <;> simp [h])
  infer_instance

/-- The sign of a stable frame: the coset of the matrices with its determinant. -/
def frameSign : C(StableFrames (n + 1), Signs (n + 1)) :=
  ⟨fun A ↦ QuotientGroup.mk (signMatrix ⟨A.matrix.det,
      det_mul_self_orthogonal (show Matrix.orthogonalGroup (Fin (n + 2)) ℝ from A)⟩),
    haveI := discreteTopology_mul_self_eq_one
    (continuous_of_discreteTopology (f := fun a : {x : ℝ // x * x = 1} ↦
      (QuotientGroup.mk (signMatrix a) : Signs (n + 1)))).comp
        (((continuous_id.matrix_det).comp StableFrames.continuous_matrix).subtype_mk _)⟩

/-- The sign of a translated frame. -/
theorem frameSign_smul (g : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (A : StableFrames (n + 1)) :
    frameSign (g • A) = g • frameSign A := by
  refine mk_eq_mk_of_det_eq ?_
  change _ = (g.1 * (signMatrix _).1).det
  rw [det_signMatrix, Matrix.det_mul, det_signMatrix]
  change (g • A).matrix.det = g.1.det * A.matrix.det
  rw [StableFrames.matrix_smul, Matrix.det_mul, det_borderOne]

/-- The sign of the standard frame is positive. -/
theorem frameSign_default :
    frameSign (default : StableFrames (n + 1)) = QuotientGroup.mk 1 := by
  refine mk_eq_mk_of_det_eq ?_
  rw [det_signMatrix]
  exact Matrix.det_one.trans (by simp)

/-- The class of signs of a value on slices. -/
def signValue : C((slicedType (n + 1)).Value, (structureClassType (n + 1) (Signs (n + 1))).Value) :=
  (mapPoint frameSign frameSign_smul).comp classOf

/-- Admissible values on slices have admissible classes of signs. -/
theorem isAdmissible_signValue (W : Submodule ℝ (Ambient (n + 1)))
    (x : (slicedType (n + 1)).Value) (hx : (slicedType (n + 1)).IsAdmissible W x) :
    (structureClassType (n + 1) (Signs (n + 1))).IsAdmissible W (signValue x) :=
  isAdmissible_mapPoint frameSign frameSign_smul W _ (isAdmissible_classOf W x hx)

/-- The sliced bordisms as bordisms with fields of classes of signs. -/
def signMap (n : ℕ) :
    fieldBord (slicedType (n + 1)) ⟶ fieldBord (structureClassType (n + 1) (Signs (n + 1))) :=
  fieldBordMap signValue isAdmissible_signValue

/-- A frame changed by an orthogonal matrix from the right. -/
def turnFrame (g : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (A : StableFrames n) : StableFrames n :=
  (show Matrix.orthogonalGroup (Fin (n + 1)) ℝ from A) * g⁻¹

/-- The matrix of a frame changed from the right. -/
theorem matrix_turnFrame (g : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (A : StableFrames n) :
    (turnFrame g A).matrix = A.matrix * g.1ᵀ :=
  rfl

/-- Changing vectors and frame by the same matrix keeps the pulled back vectors. -/
theorem pullVectors_turnFrame (g : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (A : StableFrames n)
    (e : Fin (n + 1) → Ambient n) :
    pullVectors (turnFrame g A) (Canon.frameSMul g e) = pullVectors A e := by
  funext i
  have h : g.1ᵀ * g.1 = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 g.2
  simp only [pullVectors, Canon.frameSMul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [matrix_turnFrame, show (∑ j, (A.matrix * g.1ᵀ) i.castSucc j * g.1 j l) =
    ((A.matrix * g.1ᵀ) * g.1) i.castSucc l from rfl, Matrix.mul_assoc, h, Matrix.mul_one]

/-- The unit vector of a vector moved by an orthogonal matrix is the moved unit vector. -/
theorem toDirections_mulVec (g : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (b c : LastTimes n)
    (hc : c.1 = g.1 *ᵥ b.1) :
    (LastTimes.toDirections c).1 = g.1 *ᵥ (LastTimes.toDirections b).1 := by
  have h : (g.1 *ᵥ b.1) ⬝ᵥ (g.1 *ᵥ b.1) = b.1 ⬝ᵥ b.1 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      (Matrix.mem_orthogonalGroup_iff' _ _).1 g.2, Matrix.one_mulVec]
  change (Real.sqrt (c.1 ⬝ᵥ c.1))⁻¹ • c.1 = g.1 *ᵥ ((Real.sqrt (b.1 ⬝ᵥ b.1))⁻¹ • b.1)
  rw [Matrix.mulVec_smul, hc, h]

/-- The direction of a frame changed from the right. -/
theorem direction_turnFrame (g : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (A : StableFrames n) :
    (StableFrames.direction (turnFrame g A)).1 = g.1 *ᵥ (StableFrames.direction A).1 := by
  funext j
  change (turnFrame g A).matrix (Fin.last n) j = ∑ i, g.1 j i * A.matrix (Fin.last n) i
  rw [matrix_turnFrame, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- **The class of signs does not see rotations of the frame**: changing the tangential parts
and the last times of a value on slices by a matrix of determinant one keeps it. -/
theorem signValue_rotate (g : Matrix.orthogonalGroup (Fin (n + 2)) ℝ) (hg : g.1.det = 1)
    (x y : (slicedType (n + 1)).Value) (h₁ : y.1 = Canon.frameSMul g x.1)
    (h₂ : y.2.1 = g.1 *ᵥ x.2.1) : signValue y = signValue x := by
  obtain ⟨A, hA⟩ := StableFrames.direction_surjective (LastTimes.toDirections x.2)
  have hB : StableFrames.direction (turnFrame g A) = LastTimes.toDirections y.2 :=
    Subtype.ext (((direction_turnFrame g A).trans (by rw [hA])).trans
      (toDirections_mulVec g x.2 y.2 h₂).symm)
  change mapPoint frameSign frameSign_smul (classFun y) =
    mapPoint frameSign frameSign_smul (classFun x)
  rw [classFun_eq x A hA, classFun_eq y _ hB, h₁, pullVectors_turnFrame]
  refine congrArg (fun s ↦ Quotient.mk _ (s, pullVectors A x.1)) (mk_eq_mk_of_det_eq ?_)
  rw [det_signMatrix, det_signMatrix]
  change (turnFrame g A).matrix.det = A.matrix.det
  rw [matrix_turnFrame, Matrix.det_mul, Matrix.det_transpose, hg, mul_one]

end FusionFieldTheory.Extension
