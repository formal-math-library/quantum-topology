import Canon.AlgebraicGeometry.Group.Reductive.Pinning
import Canon.AlgebraicGeometry.Group.Reductive.Pinning.GL2.Hopf

noncomputable section

open HopfAlgebra TensorProduct

namespace ReductivePinningSanity.GL2

variable {k : Type} [CommRing k]

lemma rootPoint_val {R : Type*} [CommRing R] [Algebra k R] (u : GL2 k →ₐ[k] Polynomial k)
    (y : R) (h : GL2 k) : (rootPoint u y).val.ofConv h = Polynomial.aeval y (u h) := rfl

lemma torusPoint_val {R : Type*} [CommRing R] [Algebra k R] (t : Multiplicative XG →* R)
    (h : GL2 k) : (torusPoint (torusGL2 k : GL2 k →ₐ[k] AddMonoidAlgebra k XG) t).val.ofConv h =
      AddMonoidAlgebra.lift k R XG t (torusAlgHom k h) := rfl

lemma isRootHom_gl2 (b : Bool) :
    IsRootHom (torusGL2 k : GL2 k →ₐ[k] AddMonoidAlgebra k XG) (gl2Datum.root b)
      (rootHomGL2 k b) := by
  refine ⟨fun p => ⟨Polynomial.aeval (if b then x 0 1 else x 1 0) p, ?_⟩, ?_, ?_⟩
  · rw [← Polynomial.aeval_algHom_apply]
    cases b
    · rw [if_neg (by decide), rootHomGL2_false_x]; exact Polynomial.aeval_X_left_apply p
    · rw [if_pos rfl, rootHomGL2_true_x]; exact Polynomial.aeval_X_left_apply p
  · refine point_ext fun i j => ?_
    simp only [mul_val, Fin.sum_univ_two, rootPoint_val]
    cases b <;> fin_cases i <;> fin_cases j <;>
      simp [rootHomGL2_true_x, rootHomGL2_false_x] <;> ring1
  · rw [mul_inv_eq_iff_eq_mul]
    refine point_ext fun i j => ?_
    have hα : universalTorusPoint k XG (Multiplicative.ofAdd (gl2Datum.root b)) *
        universalTorusPoint k XG (Multiplicative.ofAdd (if b then e₂ else e₁)) =
        universalTorusPoint k XG (Multiplicative.ofAdd (if b then e₁ else e₂)) := by
      rw [← map_mul, ← ofAdd_add]
      congr 2
      cases b <;> simp [gl2Datum_root]
    simp only [mul_val, Fin.sum_univ_two, rootPoint_val, torusPoint_val, torusAlgHom_x]
    cases b <;> fin_cases i <;> fin_cases j <;>
      simp [rootHomGL2_true_x, rootHomGL2_false_x, AddMonoidAlgebra.lift_single] at hα ⊢ <;>
      first | ring1 | linear_combination Polynomial.X * hα | linear_combination -Polynomial.X * hα

lemma coroot_gl2 (b : Bool) :
    (rootPoint (rootHomGL2 k b) (universalUnit k : LaurentPolynomial k) *
        rootPoint (rootHomGL2 k (!b)) (-(↑(universalUnit k)⁻¹ : LaurentPolynomial k)) *
        rootPoint (rootHomGL2 k b) (universalUnit k : LaurentPolynomial k)) *
      (rootPoint (rootHomGL2 k b) (1 : LaurentPolynomial k) *
        rootPoint (rootHomGL2 k (!b)) (-1 : LaurentPolynomial k) *
        rootPoint (rootHomGL2 k b) (1 : LaurentPolynomial k))⁻¹ =
      torusPoint (torusGL2 k : GL2 k →ₐ[k] _)
        (cocharacterPoint (gl2Datum.coroot' b) (universalUnit k)) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine point_ext fun i j => ?_
  have hX : (universalUnit k : LaurentPolynomial k) * ↑(universalUnit k)⁻¹ = 1 :=
    Units.mul_inv _
  simp only [mul_val, Fin.sum_univ_two, rootPoint_val, torusPoint_val, torusAlgHom_x]
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp [rootHomGL2_true_x, rootHomGL2_false_x, AddMonoidAlgebra.lift_single, cocharacterPoint,
      gl2Datum_coroot'] <;>
    first | ring1 | linear_combination hX | linear_combination -hX |
      linear_combination (universalUnit k : LaurentPolynomial k) * hX |
      linear_combination -(universalUnit k : LaurentPolynomial k) * hX |
      linear_combination (↑(universalUnit k)⁻¹ : LaurentPolynomial k) * hX |
      linear_combination -(↑(universalUnit k)⁻¹ : LaurentPolynomial k) * hX

variable (k) in
/-- The big-cell comorphism of `GL₂`. -/
abbrev bigCell : GL2 k →ₐ[k] LG k :=
  bigCellMap (torusGL2 k : GL2 k →ₐ[k] AddMonoidAlgebra k XG) (rootHomGL2 k) [false] [true]

lemma bigCell_x (i j : Fin 2) : bigCell k (x i j) =
    ![![cs k e₁, cs k e₁ * MvPolynomial.X true],
      ![MvPolynomial.X false * cs k e₁,
        MvPolynomial.X false * cs k e₁ * MvPolynomial.X true + cs k e₂]] i j := by
  simp only [bigCell, bigCellMap, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]
  change ((_ * _ * _ : Points k (GL2 k) (LG k)).val.ofConv) (x i j) = _
  simp only [mul_val, Fin.sum_univ_two, rootPoint_val, torusPoint_val, torusAlgHom_x]
  fin_cases i <;> fin_cases j <;>
    simp [rootHomGL2_true_x, rootHomGL2_false_x, AddMonoidAlgebra.lift_single,
      AddMonoidAlgebra.of_apply] <;> ring1

lemma bigCell_eq_cellHom : bigCell k = cellHom k :=
  algHom_ext fun i j => by rw [bigCell_x, cellHom_x]

variable [IsDomain k]

lemma bigCell_isDense : IsDenseBasicOpenImmersion (bigCell k) := by
  rw [bigCell_eq_cellHom]
  exact ⟨cellHom_injective, exists_cellHom_denominator⟩

/-- `GL₂` over a domain is split reductive, with the root datum of `GL₂`. -/
def gl2Split : SplitReductiveGroup k (GL2 k) Bool XG (ℤ × ℤ) where
  rootDatum := gl2Datum
  torus := torusGL2 k
  torus_surjective := torus_surjective
  exists_rootHom := ⟨rootHomGL2 k, isRootHom_gl2, fun b => by cases b <;> exact coroot_gl2 _,
    gl2Base, [false], [true], by simp, by simp,
    fun i => by cases i <;> simp [gl2Base_isPos_iff],
    fun i => by cases i <;> simp [gl2Base_isPos_iff], bigCell_isDense⟩

/-- The pinning of `GL₂`: the upper triangular Borel and `u_α(y) = [[1, y], [0, 1]]`. -/
def gl2Pinning : (gl2Split (k := k)).Pinning where
  base := gl2Base
  rootHom i := rootHomGL2 k i
  isRootHom i := isRootHom_gl2 i

end ReductivePinningSanity.GL2
