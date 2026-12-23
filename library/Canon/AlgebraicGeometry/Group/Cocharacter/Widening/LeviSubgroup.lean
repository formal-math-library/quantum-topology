import Canon.AlgebraicGeometry.Group.Cocharacter
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Notation

universe u

open CategoryTheory LaurentPolynomial TensorProduct

noncomputable section

namespace AlgebraicGroup.cocharacterLevi.WideningProbe

variable (k : Type u) [Field k]

/-- The group functor `GL₂ : R ↦ GL₂(R)` over `k`, on the units of `2 × 2` matrices.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §2.1, unnumbered, p. 10.

Catalogue: nt-def-levi-subgroup-2. -/
def glTwo : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Matrix (Fin 2) (Fin 2) R)ˣ
  map f := GrpCat.ofHom (Units.map
    (f.hom.toRingHom.mapMatrix : Matrix (Fin 2) (Fin 2) _ →+* Matrix (Fin 2) (Fin 2) _))
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext (Matrix.ext fun _ _ => rfl))
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext (Matrix.ext fun _ _ => rfl))

/-- The unipotent `[[1, b], [0, 1]]` of `GL₂(R)`.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §2.1, unnumbered, p. 10.

Catalogue: nt-def-levi-subgroup-2. -/
def upperUnit {R : Type u} [CommRing R] (b : R) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![1, b; 0, 1]
  inv := !![1, -b; 0, 1]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

/-- The diagonal unit `diag(a, 1)` of `GL₂(R)`.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §2.1, unnumbered, p. 10.

Catalogue: nt-def-levi-subgroup-2. -/
def diagUnit {R : Type u} [CommRing R] (a : Rˣ) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![(a : R), 0; 0, 1]
  inv := !![((a⁻¹ : Rˣ) : R), 0; 0, 1]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

/-- `lid : k ⊗ A ≅ A` is natural in the `k`-algebra `A`.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §2.1, unnumbered, p. 10.

Catalogue: nt-def-levi-subgroup-2. -/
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

Catalogue: nt-def-levi-subgroup-2. -/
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

/-- The diagonal units `diag(a, 1)` lie in `M_µ` for `µ(t) = diag(t, 1)`: diagonal matrices
commute.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §2.1, unnumbered, p. 10.
Catalogue: nt-def-levi-subgroup-2. -/
theorem diagUnit_mem_cocharacterLevi (R : CommAlgCat.{u} k) (a : Rˣ) :
    (diagUnit a : (Matrix (Fin 2) (Fin 2) R)ˣ) ∈ cocharacterLevi (glCocharacter k) R := by
  intro S f t
  let d : (Matrix (Fin 2) (Fin 2) S)ˣ := ((glTwo k).map f).hom (diagUnit a)
  let u : Sˣ := Units.map (Algebra.TensorProduct.lid k S : k ⊗[k] S →* S) t
  have hd : (d : Matrix (Fin 2) (Fin 2) S) = !![f.hom (a : R), 0; 0, 1] := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      first
      | exact map_zero f.hom
      | exact map_one f.hom
      | rfl
  have key : d * diagUnit u = diagUnit u * d := by
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, hd]
    show !![f.hom (a : R), 0; 0, 1] * !![(u : S), 0; 0, 1] =
      !![(u : S), 0; 0, 1] * !![f.hom (a : R), 0; 0, 1]
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two, mul_comm (f.hom (a : R))]
    simp only [mul_zero, zero_mul, add_zero]
  exact key

/-- The unipotent `[[1, 1], [0, 1]]` does not lie in `M_µ` for `µ(t) = diag(t, 1)`: at the
universal point `t = T` of `𝔾_m(k[T, T⁻¹])` the two products have upper right entries `1` and
`T`.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §2.1, unnumbered, p. 10.
Catalogue: nt-def-levi-subgroup-2. -/
theorem upperUnit_one_not_mem_cocharacterLevi :
    (upperUnit (1 : k) : (Matrix (Fin 2) (Fin 2) k)ˣ) ∉
      cocharacterLevi (glCocharacter k) (CommAlgCat.of k k) := by
  intro h
  let τ₀ : (k ⊗[k] k[T;T⁻¹])ˣ := Units.map (Algebra.TensorProduct.includeRight (R := k) (A := k)
    (B := k[T;T⁻¹])).toMonoidHom (isUnit_T 1).unit
  have hc := h (CommAlgCat.of k k[T;T⁻¹]) (CommAlgCat.ofHom (Algebra.ofId k k[T;T⁻¹])) τ₀
  let m : (Matrix (Fin 2) (Fin 2) k[T;T⁻¹])ˣ :=
    ((glTwo k).map (CommAlgCat.ofHom (Algebra.ofId k k[T;T⁻¹]))).hom (upperUnit 1)
  let c : (Matrix (Fin 2) (Fin 2) k[T;T⁻¹])ˣ :=
    ((glCocharacter k).app (CommAlgCat.of k k[T;T⁻¹])).hom τ₀
  have hm : (m : Matrix (Fin 2) (Fin 2) k[T;T⁻¹]) = !![1, 1; 0, 1] := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      first
      | exact map_one (Algebra.ofId k k[T;T⁻¹])
      | exact map_zero (Algebra.ofId k k[T;T⁻¹])
  have hcv : (c : Matrix (Fin 2) (Fin 2) k[T;T⁻¹]) = !![T 1, 0; 0, 1] := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j
    · show (1 : k) • (T 1 : k[T;T⁻¹]) = T 1
      exact one_smul _ _
    all_goals rfl
  have e : m * c = c * m := hc.eq
  have h01 := congrArg (fun g : (Matrix (Fin 2) (Fin 2) k[T;T⁻¹])ˣ =>
    (g : Matrix (Fin 2) (Fin 2) k[T;T⁻¹]) 0 1) e
  simp only [Units.val_mul, hm, hcv, Matrix.mul_fin_two] at h01
  have hb : (1 : k[T;T⁻¹]) = T 1 := by simpa using h01
  have h1 := congrArg (fun p : k[T;T⁻¹] => p.coeff 1) hb
  simp only [T_apply, if_true] at h1
  rw [← T_zero, T_apply, if_neg (by norm_num)] at h1
  exact zero_ne_one h1

/-- Over `ZMod 2`, which is not of characteristic `0` (so it is not `ℚ`), the Levi subgroup of
`µ(t) = diag(t, 1)` in `GL₂` contains the diagonal unit `diag(1, 1)` and not the unipotent
`[[1, 1], [0, 1]]`.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §2.1, unnumbered, p. 10.
Catalogue: nt-def-levi-subgroup-2. -/
theorem gl_over_zmod_two :
    ¬ CharZero (ZMod 2) ∧
      (diagUnit (1 : (ZMod 2)ˣ) : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ) ∈
          cocharacterLevi (glCocharacter (ZMod 2)) (CommAlgCat.of (ZMod 2) (ZMod 2)) ∧
        (upperUnit (1 : ZMod 2) : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ) ∉
          cocharacterLevi (glCocharacter (ZMod 2)) (CommAlgCat.of (ZMod 2) (ZMod 2)) := by
  refine ⟨fun _ => ?_, diagUnit_mem_cocharacterLevi (ZMod 2) _ 1,
    upperUnit_one_not_mem_cocharacterLevi (ZMod 2)⟩
  have h2 : ((2 : ℕ) : ZMod 2) = ((0 : ℕ) : ZMod 2) := rfl
  exact absurd (Nat.cast_injective h2) (by norm_num)

/-- The printed case given back: over `ℚ` (characteristic `0`), for the reductive group `GL₂` and
`µ(t) = diag(t, 1)`, the Levi subgroup contains `diag(2, 1)` and not `[[1, 1], [0, 1]]`.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §2.1, unnumbered, p. 10.
Catalogue: nt-def-levi-subgroup-2. -/
theorem gl_over_rat :
    CharZero ℚ ∧
      (diagUnit (Units.mk0 (2 : ℚ) two_ne_zero) : (Matrix (Fin 2) (Fin 2) ℚ)ˣ) ∈
          cocharacterLevi (glCocharacter ℚ) (CommAlgCat.of ℚ ℚ) ∧
        (upperUnit (1 : ℚ) : (Matrix (Fin 2) (Fin 2) ℚ)ˣ) ∉
          cocharacterLevi (glCocharacter ℚ) (CommAlgCat.of ℚ ℚ) :=
  ⟨inferInstance, diagUnit_mem_cocharacterLevi ℚ _ _, upperUnit_one_not_mem_cocharacterLevi ℚ⟩

end AlgebraicGroup.cocharacterLevi.WideningProbe
