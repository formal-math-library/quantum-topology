import Canon.AlgebraicGeometry.Group.Reductive.Pinning.GL2
import Canon.Lemmas.ComplementaryLemmas.RootSubgroup.MatrixRep
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Two representations of the general linear group of the plane

## Main definitions and results

* `planeRep`: the standard representation of `GL₂` on `k²`, with the weights `e₁` and `e₂`.
* `matrixConjRep`: the representation of `GL₂` on matrices by conjugation. It is reducible: the
  group fixes the unit matrix, and the matrix unit at the lower left has the weight `e₂ - e₁`.
-/

open CategoryTheory TensorProduct HopfAlgebra AlgebraicGeometry.AffineGroupScheme
open ReductivePinningSanity.GL2
open scoped Kronecker

noncomputable section

namespace ComplementaryLemmas.RootSubgroup

variable (k : Type) [Field k]

/-- The matrix of a point of `GL₂`. -/
def pointMatrix (R : Type) [CommRing R] [Algebra k R] :
    Points k (GL2 k) R →* Matrix (Fin 2) (Fin 2) R where
  toFun g := .of fun i j => g.val.ofConv (x i j)
  map_one' := by
    ext i j
    change algebraMap k R (Bialgebra.counitAlgHom k (GL2 k) (x i j)) = _
    rw [counit_x, Matrix.one_apply]
    split_ifs <;> simp
  map_mul' g h := by
    ext i j
    simp only [Matrix.of_apply, mul_val, Matrix.mul_apply]

/-- The standard representation of `GL₂`. -/
def planeRep : Representation (convPointsFunctor k (GL2 k)) (Fin 2 → k) :=
  matrixRep (fun R _ _ => pointMatrix k R) fun _ _ => rfl

/-- The matrix by which a point of `GL₂` acts on matrices by conjugation. -/
def conjMatrix (R : Type) [CommRing R] [Algebra k R] :
    Points k (GL2 k) R →* Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R where
  toFun g := pointMatrix k R g ⊗ₖ (pointMatrix k R g⁻¹).transpose
  map_one' := by simp
  map_mul' g h := by
    rw [mul_inv_rev, map_mul, map_mul, Matrix.transpose_mul, Matrix.mul_kronecker_mul]

variable {k}

lemma conjMatrix_map {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (g : Points k (GL2 k) R) :
    conjMatrix k S (pointsMap k (GL2 k) φ g) = (conjMatrix k R g).map φ := by
  ext i j
  simp only [conjMatrix, MonoidHom.coe_mk, OneHom.coe_mk, ← map_inv, Matrix.map_apply,
    Matrix.kroneckerMap_apply, Matrix.transpose_apply, map_mul]
  rfl

variable (k) in
/-- The representation of `GL₂` on matrices by conjugation. -/
def matrixConjRep : Representation (convPointsFunctor k (GL2 k)) (Fin 2 × Fin 2 → k) :=
  matrixRep (fun R _ _ => conjMatrix k R) conjMatrix_map

/-- The matrix of a point of the diagonal torus. -/
lemma pointMatrix_torusPoint (R : Type) [CommRing R] [Algebra k R] (t : Multiplicative XG →* R) :
    pointMatrix k R (torusPoint (torusGL2 k : GL2 k →ₐ[k] AddMonoidAlgebra k XG) t) =
      Matrix.diagonal ![t (.ofAdd e₁), t (.ofAdd e₂)] := by
  ext i j
  change (torusPoint (torusGL2 k : GL2 k →ₐ[k] AddMonoidAlgebra k XG) t).val.ofConv (x i j) = _
  rw [torusPoint_val, torusAlgHom_x]
  fin_cases i <;> fin_cases j <;> simp [AddMonoidAlgebra.lift_single]

/-- The matrix of a point of the upper root subgroup. -/
lemma pointMatrix_rootPoint_true (R : Type) [CommRing R] [Algebra k R] (y : R) :
    pointMatrix k R (rootPoint (rootHomGL2 k true) y) = !![1, y; 0, 1] := by
  ext i j
  change (rootPoint (rootHomGL2 k true) y).val.ofConv (x i j) = _
  rw [rootPoint_val, rootHomGL2_true_x]
  fin_cases i <;> fin_cases j <;> simp

/-- The matrix of a point of the lower root subgroup. -/
lemma pointMatrix_rootPoint_false (R : Type) [CommRing R] [Algebra k R] (y : R) :
    pointMatrix k R (rootPoint (rootHomGL2 k false) y) = !![1, 0; y, 1] := by
  ext i j
  change (rootPoint (rootHomGL2 k false) y).val.ofConv (x i j) = _
  rw [rootPoint_val, rootHomGL2_false_x]
  fin_cases i <;> fin_cases j <;> simp

/-- The weights of the standard representation are `e₁` and `e₂`: a vector has the weight `μ` if its
coordinates at the other weights are zero. -/
theorem mem_weightSpace_planeRep_iff {μ : XG} {v : Fin 2 → k} :
    v ∈ (gl2Split (k := k)).weightSpace (planeRep k) μ ↔ ∀ i, v i ≠ 0 → ![e₁, e₂] i = μ :=
  mem_weightSpace_matrixRep_iff _ (fun _ _ => rfl) gl2Split (by
    refine (pointMatrix_torusPoint _ _).trans (congrArg Matrix.diagonal ?_)
    funext i
    fin_cases i <;> rfl)

/-- The group fixes the unit matrix. -/
theorem act_matrixConjRep_one (R : Type) [CommRing R] [Algebra k R] (g : Points k (GL2 k) R) :
    act (matrixConjRep k) R g (1 ⊗ₜ fun i => if i.1 = i.2 then 1 else 0) =
      1 ⊗ₜ fun i => if i.1 = i.2 then 1 else 0 := by
  refine (coords k _ R).injective ((coords_act_matrixRep _ conjMatrix_map R g _).trans ?_)
  have h : pointMatrix k R g * pointMatrix k R g⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  funext i
  have hi := congrFun₂ h i.1 i.2
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at hi
  simp [conjMatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, piScalarRightHom_tmul, hi]

/-- The weights of the representation on matrices are `0` and the roots: the matrix unit at
`(i, j)` has the weight `eᵢ - eⱼ`. -/
theorem mem_weightSpace_matrixConjRep_iff {μ : XG} {v : Fin 2 × Fin 2 → k} :
    v ∈ (gl2Split (k := k)).weightSpace (matrixConjRep k) μ ↔
      ∀ i, v i ≠ 0 → ![e₁, e₂] i.1 - ![e₁, e₂] i.2 = μ := by
  refine mem_weightSpace_matrixRep_iff _ conjMatrix_map gl2Split
    (χ := fun i => ![e₁, e₂] i.1 - ![e₁, e₂] i.2) ?_
  set t := torusPoint ((gl2Split (k := k)).torus : GL2 k →ₐ[k] AddMonoidAlgebra k XG)
    (AddMonoidAlgebra.of k XG)
  have ht : pointMatrix k _ t = .diagonal fun i => AddMonoidAlgebra.single (![e₁, e₂] i) 1 := by
    refine (pointMatrix_torusPoint _ _).trans (congrArg Matrix.diagonal ?_)
    funext i
    fin_cases i <;> rfl
  have hi : pointMatrix k _ t⁻¹ =
      .diagonal fun i => AddMonoidAlgebra.single (-![e₁, e₂] i) 1 := by
    refine left_inv_eq_right_inv (a := pointMatrix k _ t) ?_ ?_
    · rw [← map_mul, inv_mul_cancel, map_one]
    · rw [ht, Matrix.diagonal_mul_diagonal]
      simp only [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]
      exact Matrix.diagonal_one
  change pointMatrix k _ t ⊗ₖ (pointMatrix k _ t⁻¹).transpose = _
  rw [ht, hi, Matrix.diagonal_transpose, Matrix.diagonal_kronecker_diagonal]
  simp only [AddMonoidAlgebra.single_mul_single, one_mul, sub_eq_add_neg]

/-- The weight `e₂ - e₁` occurs in the representation on matrices. -/
theorem weightSpace_matrixConjRep_ne_bot :
    (gl2Split (k := k)).weightSpace (matrixConjRep k) (e₂ - e₁) ≠ ⊥ := by
  refine (Submodule.ne_bot_iff _).mpr ⟨Pi.single (1, 0) 1,
    mem_weightSpace_matrixConjRep_iff.mpr fun i hi => ?_, fun h => ?_⟩
  · obtain rfl : i = (1, 0) := by
      by_contra h
      exact hi (Pi.single_eq_of_ne h _)
    rfl
  · simpa using congrFun h (1, 0)

end ComplementaryLemmas.RootSubgroup
