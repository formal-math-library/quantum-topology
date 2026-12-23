import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Extend

/-!
# Adding coordinate lines on the points of the Grassmannian

Adding coordinate lines sends the point of a matrix `M` to the point of the block matrix of `M`
and the identity.

## Main results

* `Grassmannian.chartPoint_extend`: the image of the point of a matrix.
-/

open MvPolynomial HomogeneousLocalization CategoryTheory AlgebraicGeometry

universe u

noncomputable section

namespace Grassmannian

variable {k : Type u} [CommRing k] {ι : Type u} [Fintype ι] {d b : ℕ} {R : Type u} [CommRing R]
  [Algebra k R]

/-- The block matrix of `M` and an identity. -/
def blockMatrix (M : Matrix (Fin d) ι R) (b : ℕ) : Matrix (Fin (d + b)) (ι ⊕ Fin b) R :=
  (Matrix.fromBlocks M 0 0 1).submatrix finSumFinEquiv.symm id

/-- The value at `M` of an extended element is the value at the block matrix. -/
theorem eval_extendHom (M : Matrix (Fin d) ι R) (s : CoordinateRing k (ι ⊕ Fin b) (d + b)) :
    eval (k := k) M (extendHom k ι d b s) = eval (blockMatrix M b) s := by
  obtain ⟨p, rfl⟩ := (pluckerMap k (ι ⊕ Fin b) (d + b)).rangeRestrict_surjective s
  refine RingHom.congr_fun (f := (eval (k := k) M).toRingHom.comp
      ((extendHom k ι d b).toRingHom.comp
        (pluckerMap k (ι ⊕ Fin b) (d + b)).rangeRestrict.toRingHom))
    (g := (eval (k := k) (blockMatrix M b)).toRingHom.comp
      (pluckerMap k (ι ⊕ Fin b) (d + b)).rangeRestrict.toRingHom) ?_ p
  refine MvPolynomial.ringHom_ext (fun c ↦ ?_) fun J ↦ ?_
  · change eval (k := k) M (extendHom k ι d b ((pluckerMap k _ _).rangeRestrict
      (algebraMap k _ c))) = eval (k := k) _ ((pluckerMap k _ _).rangeRestrict (algebraMap k _ c))
    rw [AlgHom.commutes, AlgHom.commutes,
      show extendHom k ι d b (algebraMap k _ c) = algebraMap k _ c from
        Subtype.ext (AlgHom.commutes (ambientExtend k ι d b) c),
      AlgHom.commutes]
  · change eval (k := k) M (extendHom k ι d b (coordinate J)) = eval (k := k) _ (coordinate J)
    rw [eval_coordinate]
    show Polynomial.aevalTower (aeval fun p ↦ M p.1 p.2) (1 : R)
      (extendHom k ι d b (coordinate J) : Ambient k ι d) = _
    rw [extendHom_coordinate, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.aevalTower_C, Polynomial.aevalTower_X, one_pow, mul_one, AlgHom.map_det]
    congr 1
    ext x y
    rcases hx : finSumFinEquiv.symm x with x' | x' <;> rcases hy : J y with y' | y' <;>
      simp [blockMatrix, extendedMatrix, genericMatrix, hx, hy, Matrix.one_apply]

/-- Adding coordinate lines sends the point of `M` to that of the block matrix, in any chart. -/
theorem chartPoint_extend (M : Matrix (Fin d) ι R) (J : Fin d → ι)
    (h : IsUnit (M.submatrix id J).det) (J' : Fin (d + b) → ι ⊕ Fin b)
    (h' : IsUnit ((blockMatrix M b).submatrix id J').det) :
    chartPoint (k := k) M J h ≫ extend k ι d b = chartPoint (blockMatrix M b) J' h' := by
  have h'' : IsUnit (eval (k := k) M (extendHom k ι d b (coordinate J'))) := by
    rw [eval_extendHom, eval_coordinate]; exact h'
  rw [chartPoint, point_eq_point M (coordinate_mem_grading J) one_pos (isUnit_eval_coordinate h)
    (GradedFunLike.map_mem (extendHom k ι d b) (coordinate_mem_grading J')) one_pos h'',
    chartPoint, point, point, extend, Category.assoc,
    Proj.awayι_comp_map _ _ one_pos _ (coordinate_mem_grading J'), ← Spec.map_comp_assoc]
  congr 2
  ext z
  obtain ⟨n, t, ht, rfl⟩ := Away.mk_surjective _ (coordinate_mem_grading J') z
  show liftPoint M h'' (Away.map (extendHom k ι d b) (coordinate J') (Away.mk _ _ n t ht)) =
    liftPoint (blockMatrix M b) _ (Away.mk _ _ n t ht)
  rw [Away.map_mk, liftPoint_mk, liftPoint_mk, eval_extendHom]
  congr 2
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [IsUnit.unit_spec]
  exact (congrArg (· * _) (eval_extendHom M _)).trans (IsUnit.mul_val_inv _)

omit [Fintype ι] in
/-- The minor of the block matrix on the columns of a minor of `M` and the new ones. -/
theorem det_blockMatrix_submatrix (M : Matrix (Fin d) ι R) (J : Fin d → ι) :
    ((blockMatrix M b).submatrix id (Sum.map J id ∘ finSumFinEquiv.symm)).det =
      (M.submatrix id J).det := by
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv]
  have hM : ((blockMatrix M b).submatrix id (Sum.map J id ∘ finSumFinEquiv.symm)).submatrix
      finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks (M.submatrix id J) 0 0 1 := by
    ext x y
    rcases x with x | x <;> rcases y with y | y <;> simp [blockMatrix]
  rw [hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

end Grassmannian
