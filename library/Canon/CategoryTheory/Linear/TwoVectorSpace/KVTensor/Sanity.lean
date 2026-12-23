import Canon.CategoryTheory.Linear.TwoVectorSpace.KVLinear
import Canon.Lemmas.TwoVectorSpace.MatrixCalculus
import Canon.CategoryTheory.Linear.TwoVectorSpace.KVTensor
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.Tactic.Linarith

namespace KV2Vect.TensorSanity

open CategoryTheory

open scoped MonoidalCategory

universe u

variable {k : Type u} [Field k]

theorem tensorObj_rank : (tensorObj (⟨2⟩ : KV2Vect ℚ) ⟨3⟩).rank = 6 := rfl

theorem tensorObj_rank_ne : (tensorObj (⟨2⟩ : KV2Vect ℚ) ⟨3⟩).rank ≠ 2 + 3 := by decide

theorem tensorUnit_rank : (tensorUnit k).rank = 1 := rfl

theorem tensorObj_unit_rank (X : KV2Vect k) : (tensorObj X (tensorUnit k)).rank = X.rank :=
  Nat.mul_one X.rank

theorem kronecker_apply {m n m' n' : ℕ} (A : Fin m → Fin n → FGModuleCat.{u} k)
    (B : Fin m' → Fin n' → FGModuleCat.{u} k) (i : Fin m) (i' : Fin m') (j : Fin n)
    (j' : Fin n') :
    kronecker A B (finProdFinEquiv (i, i')) (finProdFinEquiv (j, j')) = A i j ⊗ B i' j' := by
  unfold kronecker
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem finrank_kronecker {m n m' n' : ℕ} (A : Fin m → Fin n → FGModuleCat.{u} k)
    (B : Fin m' → Fin n' → FGModuleCat.{u} k) (p : Fin (m * m')) (q : Fin (n * n')) :
    Module.finrank k (kronecker A B p q) =
      Module.finrank k (A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1) *
        Module.finrank k (B (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2) :=
  Module.finrank_tensorProduct (R := k) (S := k)
    (M := A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1)
    (M' := B (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2)

theorem finrank_kronecker_two_three (p q : Fin (1 * 1)) :
    Module.finrank ℚ
        (kronecker (fun (_ _ : Fin 1) => FGModuleCat.of ℚ (Fin 2 → ℚ))
          (fun (_ _ : Fin 1) => FGModuleCat.of ℚ (Fin 3 → ℚ)) p q) = 6 := by
  rw [finrank_kronecker]
  show Module.finrank ℚ (Fin 2 → ℚ) * Module.finrank ℚ (Fin 3 → ℚ) = 6
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun]

theorem tensorHom_eq {X X' Y Y' : KV2Vect k} (F : X ⟶ X') (G : Y ⟶ Y') :
    tensorHom F G = ofMatrix (kronecker (Hom.matrix F) (Hom.matrix G)) := rfl

/-- The 2-morphism of the matrix of identity maps is the identity 2-morphism. -/
theorem ofMatrixMap_id {X Y : KV2Vect k} (M : Fin X.rank → Fin Y.rank → FGModuleCat.{u} k) :
    ofMatrixMap (fun i j => 𝟙 (M i j)) = 𝟙 (ofMatrix M) := by
  apply NatTrans.ext
  funext V
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext j i
  exact LinearMap.congr_fun (LinearMap.lTensor_id _ _) (x j i)

/-- The 2-morphism of an entrywise composite of matrices of linear maps is the composite of the
2-morphisms. -/
theorem ofMatrixMap_comp {X Y : KV2Vect k} {M N P : Fin X.rank → Fin Y.rank → FGModuleCat.{u} k}
    (φ : ∀ i j, M i j ⟶ N i j) (ψ : ∀ i j, N i j ⟶ P i j) :
    ofMatrixMap (fun i j => φ i j ≫ ψ i j) = ofMatrixMap φ ≫ ofMatrixMap ψ := by
  apply NatTrans.ext
  funext V
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext j i
  exact LinearMap.congr_fun (LinearMap.lTensor_comp _ _ _) (x j i)

/-- The tensor product of two identity 2-morphisms of `Vect₂` is the identity 2-morphism of the
tensor product of the 1-morphisms. -/
theorem tensorHom₂_id {X X' Y Y' : KV2Vect k} (F : X ⟶ X') (G : Y ⟶ Y') :
    tensorHom₂ (𝟙 F) (𝟙 G) = 𝟙 (tensorHom F G) := by
  have h : kroneckerMap (Hom.matrixMap (F := F) (G := F) (𝟙 F))
      (Hom.matrixMap (F := G) (G := G) (𝟙 G)) =
      fun p q => 𝟙 (kronecker (Hom.matrix F) (Hom.matrix G) p q) := by
    funext p q
    unfold kroneckerMap Hom.matrixMap
    erw [NatTrans.id_app, NatTrans.id_app]
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact MonoidalCategory.id_tensorHom_id _ _
  unfold tensorHom₂
  rw [h]
  exact ofMatrixMap_id _

/-- The tensor product of 2-morphisms of `Vect₂` respects vertical composition in both
factors. -/
theorem tensorHom₂_comp {X X' Y Y' : KV2Vect k} {F F' F'' : X ⟶ X'} {G G' G'' : Y ⟶ Y'}
    (η : F ⟶ F') (η' : F' ⟶ F'') (θ : G ⟶ G') (θ' : G' ⟶ G'') :
    tensorHom₂ (η ≫ η') (θ ≫ θ') = tensorHom₂ η θ ≫ tensorHom₂ η' θ' := by
  have h : kroneckerMap (Hom.matrixMap (F := F) (G := F'') (η ≫ η'))
      (Hom.matrixMap (F := G) (G := G'') (θ ≫ θ')) =
      fun p q => kroneckerMap (Hom.matrixMap (F := F) (G := F') η)
          (Hom.matrixMap (F := G) (G := G') θ) p q ≫
        kroneckerMap (Hom.matrixMap (F := F') (G := F'') η')
          (Hom.matrixMap (F := G') (G := G'') θ') p q := by
    funext p q
    unfold kroneckerMap Hom.matrixMap
    erw [NatTrans.comp_app, NatTrans.comp_app]
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    exact (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm
  exact (congrArg ofMatrixMap h).trans (ofMatrixMap_comp _ _)

/-! ### The tensor product of 2-morphisms is bilinear -/

/-- The 2-morphism of a matrix of linear maps depends linearly on the matrix: scalars. -/
theorem ofMatrixMap_smul {X Y : KV2Vect k} {M N : Fin X.rank → Fin Y.rank → FGModuleCat.{u} k}
    (c : k) (φ : ∀ i j, M i j ⟶ N i j) :
    ofMatrixMap (fun i j => c • φ i j) = c • ofMatrixMap φ := by
  apply NatTrans.ext
  funext V
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext j i
  exact LinearMap.congr_fun (LinearMap.lTensor_smul _ c (φ i j).hom.hom) (x j i)

/-- The 2-morphism of a matrix of linear maps depends linearly on the matrix: sums. -/
theorem ofMatrixMap_add {X Y : KV2Vect k} {M N : Fin X.rank → Fin Y.rank → FGModuleCat.{u} k}
    (φ ψ : ∀ i j, M i j ⟶ N i j) :
    ofMatrixMap (fun i j => φ i j + ψ i j) = ofMatrixMap φ + ofMatrixMap ψ := by
  apply NatTrans.ext
  funext V
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext j i
  exact LinearMap.congr_fun (LinearMap.lTensor_add _ (φ i j).hom.hom (ψ i j).hom.hom) (x j i)

/-- The Kronecker product of matrices of linear maps multiplies scalars. -/
theorem kroneckerMap_smul_smul {m n m' n' : ℕ} {A A' : Fin m → Fin n → FGModuleCat.{u} k}
    {B B' : Fin m' → Fin n' → FGModuleCat.{u} k} (a b : k) (φ : ∀ i j, A i j ⟶ A' i j)
    (ψ : ∀ i j, B i j ⟶ B' i j) (p : Fin (m * m')) (q : Fin (n * n')) :
    kroneckerMap (fun i j => a • φ i j) (fun i j => b • ψ i j) p q =
      (a * b) • kroneckerMap φ ψ p q := by
  unfold kroneckerMap
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, smul_smul]
  rfl

/-- The Kronecker product of matrices of linear maps is additive in its first factor. -/
theorem kroneckerMap_add_left {m n m' n' : ℕ} {A A' : Fin m → Fin n → FGModuleCat.{u} k}
    {B B' : Fin m' → Fin n' → FGModuleCat.{u} k} (φ φ' : ∀ i j, A i j ⟶ A' i j)
    (ψ : ∀ i j, B i j ⟶ B' i j) (p : Fin (m * m')) (q : Fin (n * n')) :
    kroneckerMap (fun i j => φ i j + φ' i j) ψ p q =
      kroneckerMap φ ψ p q + kroneckerMap φ' ψ p q := by
  unfold kroneckerMap
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
    MonoidalCategory.tensorHom_def, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp]
  rfl

/-- The Kronecker product of matrices of linear maps is additive in its second factor. -/
theorem kroneckerMap_add_right {m n m' n' : ℕ} {A A' : Fin m → Fin n → FGModuleCat.{u} k}
    {B B' : Fin m' → Fin n' → FGModuleCat.{u} k} (φ : ∀ i j, A i j ⟶ A' i j)
    (ψ ψ' : ∀ i j, B i j ⟶ B' i j) (p : Fin (m * m')) (q : Fin (n * n')) :
    kroneckerMap φ (fun i j => ψ i j + ψ' i j) p q =
      kroneckerMap φ ψ p q + kroneckerMap φ ψ' p q := by
  unfold kroneckerMap
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
    MonoidalCategory.tensorHom_def, MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add]
  rfl

/-- **The tensor product of 2-morphisms multiplies scalars**:
`(a • η) ⊗ (b • θ) = (a b) • (η ⊗ θ)`. Both factors count: a tensor product that forgot `θ` would
give `a • (η ⊗ θ)`. -/
theorem tensorHom₂_smul_smul {X X' Y Y' : KV2Vect k} {F F' : X ⟶ X'} {G G' : Y ⟶ Y'}
    (a b : k) (η : F ⟶ F') (θ : G ⟶ G') :
    tensorHom₂ (a • η) (b • θ) = (a * b) • tensorHom₂ η θ := by
  have h : kroneckerMap (Hom.matrixMap (F := F) (G := F') (a • η))
      (Hom.matrixMap (F := G) (G := G') (b • θ)) =
      fun p q => (a * b) • kroneckerMap (Hom.matrixMap (F := F) (G := F') η)
        (Hom.matrixMap (F := G) (G := G') θ) p q := by
    funext p q
    rw [← kroneckerMap_smul_smul]
    congr 1
  exact (congrArg ofMatrixMap h).trans (ofMatrixMap_smul _ _)

/-- The tensor product of 2-morphisms is linear in its first factor. -/
theorem tensorHom₂_smul_left {X X' Y Y' : KV2Vect k} {F F' : X ⟶ X'} {G G' : Y ⟶ Y'}
    (a : k) (η : F ⟶ F') (θ : G ⟶ G') : tensorHom₂ (a • η) θ = a • tensorHom₂ η θ := by
  have h := tensorHom₂_smul_smul a 1 η θ
  rwa [one_smul, mul_one] at h

/-- The tensor product of 2-morphisms is linear in its second factor. -/
theorem tensorHom₂_smul_right {X X' Y Y' : KV2Vect k} {F F' : X ⟶ X'} {G G' : Y ⟶ Y'}
    (b : k) (η : F ⟶ F') (θ : G ⟶ G') : tensorHom₂ η (b • θ) = b • tensorHom₂ η θ := by
  have h := tensorHom₂_smul_smul 1 b η θ
  rwa [one_smul, one_mul] at h

/-- The tensor product of 2-morphisms is additive in its first factor. -/
theorem tensorHom₂_add_left {X X' Y Y' : KV2Vect k} {F F' : X ⟶ X'} {G G' : Y ⟶ Y'}
    (η η' : F ⟶ F') (θ : G ⟶ G') :
    tensorHom₂ (η + η') θ = tensorHom₂ η θ + tensorHom₂ η' θ := by
  have h : kroneckerMap (Hom.matrixMap (F := F) (G := F') (η + η'))
      (Hom.matrixMap (F := G) (G := G') θ) =
      fun p q => kroneckerMap (Hom.matrixMap (F := F) (G := F') η)
          (Hom.matrixMap (F := G) (G := G') θ) p q +
        kroneckerMap (Hom.matrixMap (F := F) (G := F') η')
          (Hom.matrixMap (F := G) (G := G') θ) p q := by
    funext p q
    rw [← kroneckerMap_add_left]
    congr 1
  exact (congrArg ofMatrixMap h).trans (ofMatrixMap_add _ _)

/-- The tensor product of 2-morphisms is additive in its second factor. -/
theorem tensorHom₂_add_right {X X' Y Y' : KV2Vect k} {F F' : X ⟶ X'} {G G' : Y ⟶ Y'}
    (η : F ⟶ F') (θ θ' : G ⟶ G') :
    tensorHom₂ η (θ + θ') = tensorHom₂ η θ + tensorHom₂ η θ' := by
  have h : kroneckerMap (Hom.matrixMap (F := F) (G := F') η)
      (Hom.matrixMap (F := G) (G := G') (θ + θ')) =
      fun p q => kroneckerMap (Hom.matrixMap (F := F) (G := F') η)
          (Hom.matrixMap (F := G) (G := G') θ) p q +
        kroneckerMap (Hom.matrixMap (F := F) (G := F') η)
          (Hom.matrixMap (F := G) (G := G') θ') p q := by
    funext p q
    rw [← kroneckerMap_add_right]
    congr 1
  exact (congrArg ofMatrixMap h).trans (ofMatrixMap_add _ _)

/-- The tensor product with the zero 2-morphism on the right is zero. -/
theorem tensorHom₂_zero_right {X X' Y Y' : KV2Vect k} {F F' : X ⟶ X'} {G G' : Y ⟶ Y'}
    (η : F ⟶ F') : tensorHom₂ η (0 : G ⟶ G') = 0 := by
  have h := tensorHom₂_smul_right (0 : k) η (0 : G ⟶ G')
  rwa [zero_smul, zero_smul] at h

/-- The tensor product with the zero 2-morphism on the left is zero. -/
theorem tensorHom₂_zero_left {X X' Y Y' : KV2Vect k} {F F' : X ⟶ X'} {G G' : Y ⟶ Y'}
    (θ : G ⟶ G') : tensorHom₂ (0 : F ⟶ F') θ = 0 := by
  have h := tensorHom₂_smul_left (0 : k) (0 : F ⟶ F') θ
  rwa [zero_smul, zero_smul] at h

/-- **The value on scalar 2-morphisms**: the tensor product of the scalar `a` on `F` and the
scalar `b` on `G` is the scalar `a b` on `F ⊗ G`. -/
theorem tensorHom₂_smul_id {X X' Y Y' : KV2Vect k} (a b : k) (F : X ⟶ X') (G : Y ⟶ Y') :
    tensorHom₂ (a • 𝟙 F) (b • 𝟙 G) = (a * b) • 𝟙 (tensorHom F G) := by
  rw [tensorHom₂_smul_smul, tensorHom₂_id]

/-- Over `ℂ`, on the identity 1-morphism of the unit object: `2 ⊗ 3 = 6`. -/
theorem tensorHom₂_two_three :
    tensorHom₂ ((2 : ℂ) • 𝟙 (𝟙 (tensorUnit ℂ))) ((3 : ℂ) • 𝟙 (𝟙 (tensorUnit ℂ))) =
      (6 : ℂ) • 𝟙 (tensorHom (𝟙 (tensorUnit ℂ)) (𝟙 (tensorUnit ℂ))) := by
  rw [tensorHom₂_smul_id]
  norm_num

/-- The matrix of the tensor product of two 1-morphisms is the Kronecker product of their
matrices, on dimensions. -/
theorem finrank_matrix_tensorHom {X X' Y Y' : KV2Vect k} (F : X ⟶ X') (G : Y ⟶ Y')
    (p : Fin (X.rank * Y.rank)) (q : Fin (X'.rank * Y'.rank)) :
    Module.finrank k (Hom.matrix (tensorHom F G) p q) =
      Module.finrank k (Hom.matrix F (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1) *
        Module.finrank k (Hom.matrix G (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2) :=
  (finrank_matrix_ofMatrix _ p q).trans (finrank_kronecker _ _ p q)

/-- Non-degeneracy: over `ℂ`, the identity 2-morphism of `𝟙 ⊗ 𝟙` on the unit object is not
zero. -/
theorem id_tensorHom_id_tensorUnit_ne_zero :
    𝟙 (tensorHom (𝟙 (tensorUnit ℂ)) (𝟙 (tensorUnit ℂ))) ≠ 0 := by
  intro h
  have hz : Limits.IsZero (tensorHom (𝟙 (tensorUnit ℂ)) (𝟙 (tensorUnit ℂ))) :=
    (Limits.IsZero.iff_id_eq_zero _).2 h
  have h0 := finrank_matrix_eq_zero_of_isZero _ hz (0 : Fin (1 * 1)) (0 : Fin (1 * 1))
  rw [finrank_matrix_tensorHom, finrank_matrix_id, finrank_matrix_id,
    if_pos (Subsingleton.elim _ _), if_pos (Subsingleton.elim _ _)] at h0
  exact absurd h0 (by decide)

/-- **The tensor product of 2-morphisms depends on its second factor**: over `ℂ`, on the unit
object, `1 ⊗ 2 ≠ 1 ⊗ 1`. -/
theorem tensorHom₂_id_two_smul_ne :
    tensorHom₂ (𝟙 (𝟙 (tensorUnit ℂ))) ((2 : ℂ) • 𝟙 (𝟙 (tensorUnit ℂ))) ≠
      tensorHom₂ (𝟙 (𝟙 (tensorUnit ℂ))) (𝟙 (𝟙 (tensorUnit ℂ))) := by
  intro h
  rw [tensorHom₂_smul_right, tensorHom₂_id] at h
  have h2 : ((2 : ℂ) - 1) • 𝟙 (tensorHom (𝟙 (tensorUnit ℂ)) (𝟙 (tensorUnit ℂ))) = 0 := by
    rw [sub_smul, one_smul, h, sub_self]
  have h3 : ((2 : ℂ) - 1) = 1 := by norm_num
  rw [h3, one_smul] at h2
  exact id_tensorHom_id_tensorUnit_ne_zero h2

/-- **The tensor product of 2-morphisms depends on its first factor**: over `ℂ`, on the unit
object, `2 ⊗ 1 ≠ 1 ⊗ 1`. -/
theorem tensorHom₂_two_smul_id_ne :
    tensorHom₂ ((2 : ℂ) • 𝟙 (𝟙 (tensorUnit ℂ))) (𝟙 (𝟙 (tensorUnit ℂ))) ≠
      tensorHom₂ (𝟙 (𝟙 (tensorUnit ℂ))) (𝟙 (𝟙 (tensorUnit ℂ))) := by
  intro h
  rw [tensorHom₂_smul_left, tensorHom₂_id] at h
  have h2 : ((2 : ℂ) - 1) • 𝟙 (tensorHom (𝟙 (tensorUnit ℂ)) (𝟙 (tensorUnit ℂ))) = 0 := by
    rw [sub_smul, one_smul, h, sub_self]
  have h3 : ((2 : ℂ) - 1) = 1 := by norm_num
  rw [h3, one_smul] at h2
  exact id_tensorHom_id_tensorUnit_ne_zero h2

/-! ### The entries of the tensor product of 2-morphisms: lexicographic order -/

/-- The 2-endomorphism of a 1-morphism `H : Z ⟶ W` that multiplies the values of `H` by an
element `w` of `kⁿ`, `n` the rank of `W`: the scalar `w j` on the `j`-th coordinate. -/
noncomputable def scale {Z W : KV2Vect k} (w : Fin W.rank → k) (H : Z ⟶ W) : H ⟶ H :=
  ({ app := fun V => w • 𝟙 (H.functor.obj V)
     naturality := fun V V' f => by
        rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp] } :
    H.functor ⟶ H.functor)

open ModuleCat in
/-- On the `j`-th component of a module over `kⁿ`, multiplication by `a ∈ kⁿ` is the scalar
`a j`. -/
theorem component_map_smul_id (X : KV2Vect k) (j : Fin X.rank) (a : Fin X.rank → k)
    (V : X.Carrier) :
    (component X j).map (a • 𝟙 V) = a j • 𝟙 ((component X j).obj V) := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨_, ⟨w, rfl⟩⟩
  apply Subtype.ext
  show a • ((Pi.single j (1 : k) : Fin X.rank → k) • w) =
    a j • ((Pi.single j (1 : k) : Fin X.rank → k) • w)
  rw [smul_smul, ← smul_assoc]
  congr 1
  funext i
  by_cases h : i = j
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

/-- The matrix of the 2-endomorphism `scale a (𝟙 X)` of the identity: the scalar `a j` in
column `j`. -/
theorem matrixMap_scale_id (X : KV2Vect k) (a : Fin X.rank → k) (i j : Fin X.rank) :
    Hom.matrixMap (F := 𝟙 X) (G := 𝟙 X) (scale a (𝟙 X)) i j =
      a j • 𝟙 (Hom.matrix (𝟙 X) i j) :=
  component_map_smul_id X j a (simple X i)

/-- **The entries of the tensor product of 2-morphisms, in lexicographic order**: on the identity
1-morphisms of `X` (rank `m`) and `Y` (rank `n`), the tensor product of multiplication by
`a ∈ kᵐ` and multiplication by `b ∈ kⁿ` is multiplication by the element of `kᵐⁿ` whose
coordinate `p = i n + i'` (`i = p / n`, `i' = p % n`) is `a i * b i'`. -/
theorem tensorHom₂_scale_scale (X Y : KV2Vect k) (a : Fin X.rank → k) (b : Fin Y.rank → k) :
    tensorHom₂ (scale a (𝟙 X)) (scale b (𝟙 Y)) =
      scale (fun p : Fin (X.rank * Y.rank) => a p.divNat * b p.modNat)
        (tensorHom (𝟙 X) (𝟙 Y)) := by
  have h : kroneckerMap (Hom.matrixMap (F := 𝟙 X) (G := 𝟙 X) (scale a (𝟙 X)))
      (Hom.matrixMap (F := 𝟙 Y) (G := 𝟙 Y) (scale b (𝟙 Y))) =
      fun p q => (a q.divNat * b q.modNat) •
        𝟙 (kronecker (Hom.matrix (𝟙 X)) (Hom.matrix (𝟙 Y)) p q) := by
    funext p q
    unfold kroneckerMap
    rw [matrixMap_scale_id, matrixMap_scale_id, MonoidalCategory.tensorHom_def,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, smul_smul, MonoidalCategory.id_whiskerRight,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
    rfl
  unfold tensorHom₂
  rw [h]
  apply NatTrans.ext
  funext V
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext j i
  show LinearMap.lTensor _ ((a j.divNat * b j.modNat) •
      (LinearMap.id : kronecker (Hom.matrix (𝟙 X)) (Hom.matrix (𝟙 Y)) i j →ₗ[k] _)) (x j i) =
    (a j.divNat * b j.modNat) • x j i
  rw [LinearMap.lTensor_smul, LinearMap.lTensor_id]
  rfl

/-- Over `ℂ`, with `X = 2` and `Y = 3`: the tensor product of the coordinate idempotents
`e₀ ∈ ℂ²` and `e₁ ∈ ℂ³` is the coordinate idempotent `e₁ ∈ ℂ⁶`. The pair `(0, 1)` has the
lexicographic number `0 · 3 + 1 = 1`. -/
theorem tensorHom₂_single_single :
    tensorHom₂ (scale (Pi.single (0 : Fin 2) (1 : ℂ)) (𝟙 (⟨2⟩ : KV2Vect ℂ)))
        (scale (Pi.single (1 : Fin 3) (1 : ℂ)) (𝟙 (⟨3⟩ : KV2Vect ℂ))) =
      scale (Pi.single (1 : Fin (2 * 3)) (1 : ℂ))
        (tensorHom (𝟙 (⟨2⟩ : KV2Vect ℂ)) (𝟙 (⟨3⟩ : KV2Vect ℂ))) := by
  rw [tensorHom₂_scale_scale]
  congr 1
  funext p
  fin_cases p <;> simp [Fin.divNat, Fin.modNat]

/-- The entries of `𝟙 ⊗ 𝟙` on the diagonal are lines. -/
theorem finrank_matrix_tensorHom_id_id (X Y : KV2Vect k) (p : Fin (X.rank * Y.rank)) :
    Module.finrank k (Hom.matrix (tensorHom (𝟙 X) (𝟙 Y)) p p) = 1 := by
  rw [finrank_matrix_tensorHom, finrank_matrix_id, finrank_matrix_id, if_pos rfl, if_pos rfl]

/-- Multiplications by elements of `kᵐⁿ` with different coordinates are different
2-endomorphisms of `𝟙 ⊗ 𝟙`. -/
theorem scale_tensorHom_id_id_injective (X Y : KV2Vect k) :
    Function.Injective fun w : Fin (X.rank * Y.rank) → k => scale w (tensorHom (𝟙 X) (𝟙 Y)) := by
  intro w w' h
  by_contra hne
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hne
  refine smul_id_obj_simple_ne (tensorHom (𝟙 X) (𝟙 Y)) p p ?_ hp ?_
  · rw [finrank_matrix_tensorHom_id_id]
    exact one_ne_zero
  · exact congrArg (fun η : tensorHom (𝟙 X) (𝟙 Y) ⟶ tensorHom (𝟙 X) (𝟙 Y) =>
      NatTrans.app (F := (tensorHom (𝟙 X) (𝟙 Y)).functor)
        (G := (tensorHom (𝟙 X) (𝟙 Y)).functor) η (simple (tensorObj X Y) p)) h

/-- **The order of the index pairs is lexicographic**: over `ℂ`, with `X = 2` and `Y = 3`, the
tensor product of `e₀ ∈ ℂ²` and `e₁ ∈ ℂ³` is not `e₂ ∈ ℂ⁶`, the coordinate `0 + 2 · 1` that the
pair `(0, 1)` has in the other (colexicographic) order. -/
theorem tensorHom₂_single_single_ne :
    tensorHom₂ (scale (Pi.single (0 : Fin 2) (1 : ℂ)) (𝟙 (⟨2⟩ : KV2Vect ℂ)))
        (scale (Pi.single (1 : Fin 3) (1 : ℂ)) (𝟙 (⟨3⟩ : KV2Vect ℂ))) ≠
      scale (Pi.single (2 : Fin (2 * 3)) (1 : ℂ))
        (tensorHom (𝟙 (⟨2⟩ : KV2Vect ℂ)) (𝟙 (⟨3⟩ : KV2Vect ℂ))) := by
  rw [tensorHom₂_single_single]
  intro h
  have h2 := congrFun (scale_tensorHom_id_id_injective (⟨2⟩ : KV2Vect ℂ) ⟨3⟩ h) (1 : Fin (2 * 3))
  simp at h2

/-! ### The unit object -/

/-- The unit law on objects, on the right: `X ⊗ 1 = X`. -/
theorem tensorObj_tensorUnit (X : KV2Vect k) : tensorObj X (tensorUnit k) = X :=
  congrArg KV2Vect.mk (Nat.mul_one X.rank)

/-- The unit law on objects, on the left: `1 ⊗ X = X`. -/
theorem tensorUnit_tensorObj (X : KV2Vect k) : tensorObj (tensorUnit k) X = X :=
  congrArg KV2Vect.mk (Nat.one_mul X.rank)

/-- The right unitor exists: `X ⊗ 1` and `X` are equivalent objects of the bicategory `Vect₂`. -/
theorem nonempty_equivalence_tensorObj_tensorUnit (X : KV2Vect k) :
    Nonempty (Bicategory.Equivalence (tensorObj X (tensorUnit k)) X) := by
  rw [tensorObj_tensorUnit]
  exact ⟨Bicategory.Equivalence.id X⟩

/-- The left unitor exists: `1 ⊗ X` and `X` are equivalent objects of the bicategory `Vect₂`. -/
theorem nonempty_equivalence_tensorUnit_tensorObj (X : KV2Vect k) :
    Nonempty (Bicategory.Equivalence (tensorObj (tensorUnit k) X) X) := by
  rw [tensorUnit_tensorObj]
  exact ⟨Bicategory.Equivalence.id X⟩

/-- Over `ℂ`: the object `2 ⊗ 1` is equivalent to the object `2`. -/
theorem nonempty_equivalence_tensorObj_two_tensorUnit :
    Nonempty (Bicategory.Equivalence (tensorObj (⟨2⟩ : KV2Vect ℂ) (tensorUnit ℂ)) ⟨2⟩) :=
  nonempty_equivalence_tensorObj_tensorUnit _

/-- The unit law on 1-morphisms, on matrices: `F ⊗ 𝟙` on the unit object has the matrix of `F`
(the entry at `((i, 0), (j, 0))` has the dimension of the entry of `F` at `(i, j)`). -/
theorem finrank_matrix_tensorHom_id_tensorUnit {X X' : KV2Vect k} (F : X ⟶ X')
    (i : Fin X.rank) (j : Fin X'.rank) :
    Module.finrank k (Hom.matrix (tensorHom F (𝟙 (tensorUnit k)))
        (finProdFinEquiv (i, (0 : Fin 1))) (finProdFinEquiv (j, (0 : Fin 1)))) =
      Module.finrank k (Hom.matrix F i j) := by
  rw [finrank_matrix_tensorHom, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    finrank_matrix_id, if_pos rfl, mul_one]

/-- The unit object over `ℂ` is not a zero object: its identity 1-morphism is not a zero object
of the hom-category. -/
theorem not_isZero_id_tensorUnit : ¬ Limits.IsZero (𝟙 (tensorUnit ℂ)) := fun h =>
  one_ne_zero (((finrank_matrix_id (tensorUnit ℂ) (0 : Fin 1) (0 : Fin 1)).trans
    (if_pos rfl)).symm.trans (finrank_matrix_eq_zero_of_isZero _ h _ _))

end KV2Vect.TensorSanity

section SourceRows

open CategoryTheory

open scoped MonoidalCategory

noncomputable def KV2Vect.TensorSanity.natTransIdOneScalar
    (η : 𝟭 (FGModuleCat.{0} (Fin 1 → ℂ)) ⟶ 𝟭 (FGModuleCat.{0} (Fin 1 → ℂ))) : ℂ :=
  (@id (Fin 1 → ℂ) ((η.app (FGModuleCat.of (Fin 1 → ℂ) (Fin 1 → ℂ))).hom.hom (1 : Fin 1 → ℂ))) 0

theorem KV2Vect.TensorSanity.natTransIdOne_one
    (η : 𝟭 (FGModuleCat.{0} (Fin 1 → ℂ)) ⟶ 𝟭 (FGModuleCat.{0} (Fin 1 → ℂ))) :
    @Eq (Fin 1 → ℂ) ((η.app (FGModuleCat.of (Fin 1 → ℂ) (Fin 1 → ℂ))).hom.hom (1 : Fin 1 → ℂ))
      (fun _ => KV2Vect.TensorSanity.natTransIdOneScalar η) := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

theorem KV2Vect.TensorSanity.natTransIdOne_apply
    (η : 𝟭 (FGModuleCat.{0} (Fin 1 → ℂ)) ⟶ 𝟭 (FGModuleCat.{0} (Fin 1 → ℂ)))
    (V : FGModuleCat.{0} (Fin 1 → ℂ)) (v : V) :
    (η.app V).hom.hom v =
      (fun _ : Fin 1 => KV2Vect.TensorSanity.natTransIdOneScalar η) • v := by
  have h := congrArg
    (fun g : FGModuleCat.of (Fin 1 → ℂ) (Fin 1 → ℂ) ⟶ V => g.hom.hom (1 : Fin 1 → ℂ))
    (η.naturality (X := FGModuleCat.of (Fin 1 → ℂ) (Fin 1 → ℂ)) (Y := V)
      (ConcreteCategory.ofHom (LinearMap.toSpanSingleton (Fin 1 → ℂ) V v)))
  change (η.app V).hom.hom ((1 : Fin 1 → ℂ) • v) =
    (@id (Fin 1 → ℂ)
      ((η.app (FGModuleCat.of (Fin 1 → ℂ) (Fin 1 → ℂ))).hom.hom (1 : Fin 1 → ℂ))) • v at h
  rw [one_smul, KV2Vect.TensorSanity.natTransIdOne_one] at h
  exact h

theorem KV2Vect.TensorSanity.natTransIdOneScalar_comp
    (η θ : 𝟭 (FGModuleCat.{0} (Fin 1 → ℂ)) ⟶ 𝟭 (FGModuleCat.{0} (Fin 1 → ℂ))) :
    KV2Vect.TensorSanity.natTransIdOneScalar (η ≫ θ) =
      KV2Vect.TensorSanity.natTransIdOneScalar θ * KV2Vect.TensorSanity.natTransIdOneScalar η := by
  have h := KV2Vect.TensorSanity.natTransIdOne_apply θ
    (FGModuleCat.of (Fin 1 → ℂ) (Fin 1 → ℂ))
    ((η.app (FGModuleCat.of (Fin 1 → ℂ) (Fin 1 → ℂ))).hom.hom (1 : Fin 1 → ℂ))
  exact congrFun h 0

noncomputable def KV2Vect.TensorSanity.scalarNatTransOne (a : ℂ) :
    𝟭 (FGModuleCat.{0} (Fin 1 → ℂ)) ⟶ 𝟭 (FGModuleCat.{0} (Fin 1 → ℂ)) where
  app V := ConcreteCategory.ofHom (LinearMap.lsmul (Fin 1 → ℂ) V (fun _ => a))
  naturality V W f := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    exact (map_smul f.hom.hom (fun _ : Fin 1 => a) v).symm

theorem KV2Vect.TensorSanity.natTransIdOneScalar_scalarNatTransOne (a : ℂ) :
    KV2Vect.TensorSanity.natTransIdOneScalar (KV2Vect.TensorSanity.scalarNatTransOne a) = a := by
  exact mul_one a

noncomputable def KV2Vect.TensorSanity.scalarIsoOne (c : ℂˣ) :
    𝟭 (FGModuleCat.{0} (Fin 1 → ℂ)) ≅ 𝟭 (FGModuleCat.{0} (Fin 1 → ℂ)) where
  hom := KV2Vect.TensorSanity.scalarNatTransOne c
  inv := KV2Vect.TensorSanity.scalarNatTransOne ((c⁻¹ : ℂˣ) : ℂ)
  hom_inv_id := by
    apply NatTrans.ext
    funext V
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change (fun _ : Fin 1 => ((c⁻¹ : ℂˣ) : ℂ)) • (fun _ : Fin 1 => (c : ℂ)) • v = v
    rw [smul_smul, show ((fun _ : Fin 1 => ((c⁻¹ : ℂˣ) : ℂ)) * fun _ : Fin 1 => (c : ℂ)) = 1 from
      funext fun _ => c.inv_mul, one_smul]
  inv_hom_id := by
    apply NatTrans.ext
    funext V
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change (fun _ : Fin 1 => (c : ℂ)) • (fun _ : Fin 1 => ((c⁻¹ : ℂˣ) : ℂ)) • v = v
    rw [smul_smul, show ((fun _ : Fin 1 => (c : ℂ)) * fun _ : Fin 1 => ((c⁻¹ : ℂˣ) : ℂ)) = 1 from
      funext fun _ => c.mul_inv, one_smul]

theorem KV2Vect.TensorSanity.real_not_isAlgClosed : ¬ IsAlgClosed ℝ := by
  intro h
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℝ) (n := 2) (by norm_num)
  nlinarith [sq_nonneg z]

noncomputable def KV2Vect.TensorSanity.autIdTensorUnitEquiv :
    Aut (𝟙 (KV2Vect.tensorUnit ℂ)) ≃* ℂˣ where
  toFun e :=
    { val := KV2Vect.TensorSanity.natTransIdOneScalar e.hom
      inv := KV2Vect.TensorSanity.natTransIdOneScalar e.inv
      val_inv := (KV2Vect.TensorSanity.natTransIdOneScalar_comp e.inv e.hom).symm.trans
        ((congrArg KV2Vect.TensorSanity.natTransIdOneScalar e.inv_hom_id).trans rfl)
      inv_val := (KV2Vect.TensorSanity.natTransIdOneScalar_comp e.hom e.inv).symm.trans
        ((congrArg KV2Vect.TensorSanity.natTransIdOneScalar e.hom_inv_id).trans rfl) }
  invFun c := KV2Vect.isoMk (KV2Vect.TensorSanity.scalarIsoOne c)
  left_inv e := by
    apply Iso.ext
    apply NatTrans.ext
    funext V
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    exact (KV2Vect.TensorSanity.natTransIdOne_apply e.hom V v).symm
  right_inv c := Units.ext (KV2Vect.TensorSanity.natTransIdOneScalar_scalarNatTransOne (c : ℂ))
  map_mul' e f := Units.ext (KV2Vect.TensorSanity.natTransIdOneScalar_comp f.hom e.hom)

theorem KV2Vect.TensorSanity.nonempty_aut_id_tensorUnit_mulEquiv :
    Nonempty (Aut (𝟙 (KV2Vect.tensorUnit ℂ)) ≃* ℂˣ) :=
  ⟨KV2Vect.TensorSanity.autIdTensorUnitEquiv⟩

theorem KV2Vect.TensorSanity.carrier_complex_eq :
    ∀ N : ℕ, KV2Vect.Carrier (⟨N⟩ : KV2Vect ℂ) = FGModuleCat (Fin N → ℂ) :=
  fun _ => rfl

theorem KV2Vect.TensorSanity.finrank_tensorProduct_eq_rank_tensorObj :
    Module.finrank ℂ (TensorProduct ℂ (Fin 2 → ℂ) (Fin 3 → ℂ)) =
      (KV2Vect.tensorObj (⟨2⟩ : KV2Vect ℂ) ⟨3⟩).rank := by
  rw [Module.finrank_tensorProduct, Module.finrank_fin_fun, Module.finrank_fin_fun]

theorem KV2Vect.TensorSanity.isSemisimpleRing_tensorObj_complex :
    IsSemisimpleRing (Fin (KV2Vect.tensorObj (⟨2⟩ : KV2Vect ℂ) ⟨3⟩).rank → ℂ) ∧
      Module.Finite ℂ (Fin (KV2Vect.tensorObj (⟨2⟩ : KV2Vect ℂ) ⟨3⟩).rank → ℂ) :=
  ⟨inferInstance, inferInstance⟩

theorem KV2Vect.TensorSanity.carrier_tensorObj_complex :
    (KV2Vect.tensorObj (⟨2⟩ : KV2Vect ℂ) ⟨3⟩).Carrier = FGModuleCat.{0} (Fin 6 → ℂ) :=
  rfl

noncomputable def KV2Vect.TensorSanity.kroneckerOverReal :
    Σ' (K : Type) (_ : Field K), ∃ M : Fin (1 * 1) → Fin (1 * 1) → FGModuleCat.{0} K,
      M = KV2Vect.kronecker (fun (_ _ : Fin 1) => FGModuleCat.of K K)
        (fun (_ _ : Fin 1) => FGModuleCat.of K K) :=
  ⟨ℝ, inferInstance, _, rfl⟩

theorem KV2Vect.TensorSanity.kroneckerOverReal_not_isAlgClosed :
    ¬ @IsAlgClosed KV2Vect.TensorSanity.kroneckerOverReal.1
      KV2Vect.TensorSanity.kroneckerOverReal.2.1 :=
  fun h => KV2Vect.TensorSanity.real_not_isAlgClosed h

noncomputable def KV2Vect.TensorSanity.kroneckerMapOverReal :
    Σ' (K : Type) (_ : Field K), ∃ φ,
      φ = KV2Vect.kroneckerMap (fun (_ _ : Fin 1) => 𝟙 (FGModuleCat.of K K))
        (fun (_ _ : Fin 1) => 𝟙 (FGModuleCat.of K K)) :=
  ⟨ℝ, inferInstance, _, rfl⟩

theorem KV2Vect.TensorSanity.kroneckerMapOverReal_not_isAlgClosed :
    ¬ @IsAlgClosed KV2Vect.TensorSanity.kroneckerMapOverReal.1
      KV2Vect.TensorSanity.kroneckerMapOverReal.2.1 :=
  fun h => KV2Vect.TensorSanity.real_not_isAlgClosed h

end SourceRows

