import Canon.AlgebraicGeometry.Group.Cocharacter
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Notation

universe u

open CategoryTheory LaurentPolynomial TensorProduct

noncomputable section

namespace AlgebraicGroup.cocharacterParabolic.WideningProbe

variable (k : Type u) [Field k]

/-- The group functor `GL₂ : R ↦ GL₂(R)` over `k`, on the units of `2 × 2` matrices.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §2.1, unnumbered, p. 10.

Catalogue: nt-def-opposite-parabolic-subgroups. -/
def glTwo : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Matrix (Fin 2) (Fin 2) R)ˣ
  map f := GrpCat.ofHom (Units.map
    (f.hom.toRingHom.mapMatrix : Matrix (Fin 2) (Fin 2) _ →+* Matrix (Fin 2) (Fin 2) _))
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext (Matrix.ext fun _ _ => rfl))
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext (Matrix.ext fun _ _ => rfl))

/-- The unipotent `[[1, b], [0, 1]]` of `GL₂(R)`.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §2.1, unnumbered, p. 10.

Catalogue: nt-def-opposite-parabolic-subgroups. -/
def upperUnit {R : Type u} [CommRing R] (b : R) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![1, b; 0, 1]
  inv := !![1, -b; 0, 1]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

/-- The diagonal unit `diag(a, 1)` of `GL₂(R)`.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §2.1, unnumbered, p. 10.

Catalogue: nt-def-opposite-parabolic-subgroups. -/
def diagUnit {R : Type u} [CommRing R] (a : Rˣ) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![(a : R), 0; 0, 1]
  inv := !![((a⁻¹ : Rˣ) : R), 0; 0, 1]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

/-- `lid : k ⊗ A ≅ A` is natural in the `k`-algebra `A`.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §2.1, unnumbered, p. 10.

Catalogue: nt-def-opposite-parabolic-subgroups. -/
theorem lid_map (A B : CommAlgCat.{u} k) (f : A ⟶ B) (x : k ⊗[k] A) :
    Algebra.TensorProduct.lid k B (Algebra.TensorProduct.map (AlgHom.id k k) f.hom x) =
      f.hom (Algebra.TensorProduct.lid k A x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a y => simp [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lid_tmul, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The cocharacter `µ(t) = diag(t, 1)` of `GL₂`.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §2.1, unnumbered, p. 10.

Catalogue: nt-def-opposite-parabolic-subgroups. -/
def glCocharacter :
    AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶ glTwo k where
  app A := GrpCat.ofHom
    { toFun := fun t => diagUnit (Units.map (Algebra.TensorProduct.lid k A : k ⊗[k] A →* A) t)
      map_one' := by
        show diagUnit (Units.map (Algebra.TensorProduct.lid k A : k ⊗[k] A →* A)
          (1 : (k ⊗[k] A)ˣ)) = 1
        rw [map_one]
        exact Units.ext (by simp [diagUnit, Matrix.one_fin_two])
      map_mul' := fun s t => by
        show diagUnit (Units.map (Algebra.TensorProduct.lid k A : k ⊗[k] A →* A)
          ((show (k ⊗[k] A)ˣ from s) * (show (k ⊗[k] A)ˣ from t))) =
            diagUnit (Units.map (Algebra.TensorProduct.lid k A : k ⊗[k] A →* A) s) *
              diagUnit (Units.map (Algebra.TensorProduct.lid k A : k ⊗[k] A →* A) t)
        rw [map_mul]
        exact Units.ext (by simp [diagUnit]) }
  naturality A B f := GrpCat.hom_ext (MonoidHom.ext fun t => Units.ext (by
    show (diagUnit (Units.map (Algebra.TensorProduct.lid k B : k ⊗[k] B →* B)
        (Units.map (Algebra.TensorProduct.map (AlgHom.id k k) f.hom : k ⊗[k] A →* k ⊗[k] B)
          t)) : Matrix (Fin 2) (Fin 2) B) =
      f.hom.toRingHom.mapMatrix
        (diagUnit (Units.map (Algebra.TensorProduct.lid k A : k ⊗[k] A →* A) t) :
          Matrix (Fin 2) (Fin 2) A)
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact lid_map k A B f _
    all_goals simp [diagUnit]))

/-- The orbit map of `µ(t) = diag(t, 1)` on a unipotent: `ad(µ(t)) [[1, b], [0, 1]]` is
`[[1, t b], [0, 1]]` at the universal point `t = T`.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §2.1, unnumbered, p. 10.
Catalogue: nt-def-opposite-parabolic-subgroups. -/
theorem cocharacterConj_upperUnit (R : CommAlgCat.{u} k) (b : R) :
    cocharacterConj (glCocharacter k) R (upperUnit b) =
      upperUnit (T 1 * algebraMap R R[T;T⁻¹] b) := by
  let τ : (R[T;T⁻¹])ˣ := Units.map
    (Algebra.TensorProduct.lid k R[T;T⁻¹] : k ⊗[k] R[T;T⁻¹] →* R[T;T⁻¹])
    (Units.map (Algebra.TensorProduct.includeRight (R := k) (A := k)
      (B := R[T;T⁻¹])).toMonoidHom (isUnit_T 1).unit)
  have hτ : (τ : R[T;T⁻¹]) = T 1 := by
    show (1 : k) • (T 1 : R[T;T⁻¹]) = T 1
    exact one_smul _ _
  let τ₀ : (AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat).obj
      (CommAlgCat.of k R[T;T⁻¹]) :=
    Units.map (Algebra.TensorProduct.includeRight (R := k) (A := k)
      (B := R[T;T⁻¹])).toMonoidHom (isUnit_T 1).unit
  let m : (Matrix (Fin 2) (Fin 2) R[T;T⁻¹])ˣ :=
    ((glTwo k).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R R[T;T⁻¹]))).hom (upperUnit b)
  have e : cocharacterConj (glCocharacter k) R (upperUnit b) =
      ((glCocharacter k).app (CommAlgCat.of k R[T;T⁻¹])).hom τ₀ *
        ((glTwo k).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R R[T;T⁻¹]))).hom
          (upperUnit b) *
        (((glCocharacter k).app (CommAlgCat.of k R[T;T⁻¹])).hom τ₀)⁻¹ := rfl
  have hm : (m : Matrix (Fin 2) (Fin 2) R[T;T⁻¹]) = !![1, algebraMap R R[T;T⁻¹] b; 0, 1] := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      first
      | exact map_one (IsScalarTower.toAlgHom k R R[T;T⁻¹])
      | exact map_zero (IsScalarTower.toAlgHom k R R[T;T⁻¹])
      | rfl
  have key : diagUnit τ * m = upperUnit (T 1 * algebraMap R R[T;T⁻¹] b) * diagUnit τ := by
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, hm]
    show !![(τ : R[T;T⁻¹]), 0; 0, 1] * !![1, algebraMap R R[T;T⁻¹] b; 0, 1] =
      !![1, T 1 * algebraMap R R[T;T⁻¹] b; 0, 1] * !![(τ : R[T;T⁻¹]), 0; 0, 1]
    rw [hτ, Matrix.mul_fin_two, Matrix.mul_fin_two]
    simp only [mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
  rw [e]
  exact mul_inv_eq_of_eq_mul key

/-- Every unipotent `[[1, b], [0, 1]]` lies in `P_µ` for `µ(t) = diag(t, 1)`: its orbit
`[[1, t b], [0, 1]]` tends to `1` as `t → 0` (it comes from `[[1, X b], [0, 1]] ∈ GL₂(R[X])`).
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §2.1, unnumbered, p. 10.
Catalogue: nt-def-opposite-parabolic-subgroups. -/
theorem upperUnit_mem_cocharacterParabolic (R : CommAlgCat.{u} k) (b : R) :
    (upperUnit b : (Matrix (Fin 2) (Fin 2) R)ˣ) ∈ cocharacterParabolic (glCocharacter k) R := by
  refine ⟨upperUnit (Polynomial.X * Polynomial.C b), ?_⟩
  rw [cocharacterConj_upperUnit]
  refine Units.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j
  · exact map_one (Polynomial.toLaurentAlg (R := R))
  · show Polynomial.toLaurentAlg (Polynomial.X * Polynomial.C b) =
      T 1 * algebraMap R R[T;T⁻¹] b
    rw [Polynomial.toLaurentAlg_apply, map_mul, Polynomial.toLaurent_X, Polynomial.toLaurent_C,
      C_eq_algebraMap]
  · exact map_zero (Polynomial.toLaurentAlg (R := R))
  · exact map_one (Polynomial.toLaurentAlg (R := R))

/-- The unipotent `[[1, 1], [0, 1]]` does not lie in `P_µ^std` for `µ(t) = diag(t, 1)`: its orbit
`[[1, t], [0, 1]]` has no limit as `t → ∞`.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §2.1, unnumbered, p. 10.
Catalogue: nt-def-opposite-parabolic-subgroups. -/
theorem upperUnit_one_not_mem_cocharacterParabolicStd :
    (upperUnit (1 : k) : (Matrix (Fin 2) (Fin 2) k)ˣ) ∉
      cocharacterParabolicStd (glCocharacter k) (CommAlgCat.of k k) := by
  rintro ⟨y, hy⟩
  rw [cocharacterConj_upperUnit] at hy
  let y' : (Matrix (Fin 2) (Fin 2) (Polynomial k))ˣ := y
  have hb : LaurentPolynomial.invert
      (Polynomial.toLaurentAlg ((y' : Matrix (Fin 2) (Fin 2) (Polynomial k)) 0 1)) =
        T 1 * algebraMap k k[T;T⁻¹] 1 :=
    congrArg (fun g : (Matrix (Fin 2) (Fin 2) k[T;T⁻¹])ˣ =>
      (g : Matrix (Fin 2) (Fin 2) k[T;T⁻¹]) 0 1) hy
  rw [map_one, mul_one, Polynomial.toLaurentAlg_apply] at hb
  have h2 : Polynomial.toLaurent ((y' : Matrix (Fin 2) (Fin 2) (Polynomial k)) 0 1) = T (-1) := by
    rw [← involutive_invert (Polynomial.toLaurent _), hb, invert_T]
  have ht : (T (-1) : k[T;T⁻¹]) = C 1 * T (-1) := by rw [map_one, one_mul]
  have h3 := congrArg trunc h2
  rw [Polynomial.trunc_toLaurent, ht, trunc_C_mul_T, if_neg (by norm_num)] at h3
  rw [h3, map_zero] at h2
  exact (isUnit_T (R := k) (-1)).ne_zero h2.symm

/-- Over `ZMod 2`, which is not of characteristic `0` (so it is none of `ℚ`, `E`, `ℂ`), the
unipotent `[[1, 1], [0, 1]]` of `GL₂` lies in `P_µ` and not in `P_µ^std` for `µ(t) = diag(t, 1)`.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §2.1, unnumbered, p. 10.
Catalogue: nt-def-opposite-parabolic-subgroups. -/
theorem gl_over_zmod_two :
    ¬ CharZero (ZMod 2) ∧
      (upperUnit (1 : ZMod 2) : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ) ∈
          cocharacterParabolic (glCocharacter (ZMod 2)) (CommAlgCat.of (ZMod 2) (ZMod 2)) ∧
        (upperUnit (1 : ZMod 2) : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ) ∉
          cocharacterParabolicStd (glCocharacter (ZMod 2))
            (CommAlgCat.of (ZMod 2) (ZMod 2)) := by
  refine ⟨fun _ => ?_, upperUnit_mem_cocharacterParabolic (ZMod 2) _ 1,
    upperUnit_one_not_mem_cocharacterParabolicStd (ZMod 2)⟩
  have h2 : ((2 : ℕ) : ZMod 2) = ((0 : ℕ) : ZMod 2) := rfl
  exact absurd (Nat.cast_injective h2) (by norm_num)

/-- The same two facts over `ℚ` (characteristic `0`): for the reductive group `GL₂` and
`µ(t) = diag(t, 1)`, the unipotent `[[1, 1], [0, 1]]` lies in `P_µ` and not in `P_µ^std`.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §2.1, unnumbered, p. 10.
Catalogue: nt-def-opposite-parabolic-subgroups. -/
theorem gl_over_rat :
    CharZero ℚ ∧
      (upperUnit (1 : ℚ) : (Matrix (Fin 2) (Fin 2) ℚ)ˣ) ∈
          cocharacterParabolic (glCocharacter ℚ) (CommAlgCat.of ℚ ℚ) ∧
        (upperUnit (1 : ℚ) : (Matrix (Fin 2) (Fin 2) ℚ)ˣ) ∉
          cocharacterParabolicStd (glCocharacter ℚ) (CommAlgCat.of ℚ ℚ) :=
  ⟨inferInstance, upperUnit_mem_cocharacterParabolic ℚ _ 1,
    upperUnit_one_not_mem_cocharacterParabolicStd ℚ⟩

end AlgebraicGroup.cocharacterParabolic.WideningProbe
