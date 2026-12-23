import Canon.CategoryTheory.Linear.TwoVectorSpace.KVMatrix
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Complex.Basic

open CategoryTheory

universe u

namespace KV2Vect.MatrixSanity

variable {k : Type u} [Field k]

/-- `kⁿ` acts on the `i`-th coordinate module through the `i`-th coordinate. -/
theorem coordModule_smul {n : ℕ} (i : Fin n) (a : Fin n → k) (v : k) :
    (a • (show CoordModule n i k from v) : CoordModule n i k) = (show k from a i * v) := rfl

/-- The underlying type of the simple module `Sᵢ` is `k`. -/
theorem simple_carrier (X : KV2Vect k) (i : Fin X.rank) :
    ((simple X i : X.Carrier) : Type u) = CoordModule X.rank i k := rfl

open ModuleCat in
/-- The coordinate idempotent `eⱼ` acts on the simple module `Sᵢ` by the scalar `(eⱼ)ᵢ = δᵢⱼ`. -/
theorem coordIdem_simple_apply (X : KV2Vect k) (i j : Fin X.rank) (w : k) :
    (coordIdem X j (simple X i) w : k) = (Pi.single j (1 : k) : Fin X.rank → k) i * w := rfl

open ModuleCat in
/-- The simple module `Sᵢ`, as a vector space over `k` (through the diagonal `k → kⁿ`), is `k`. -/
def simpleEquiv (X : KV2Vect k) (i : Fin X.rank) : (simple X i) ≃ₗ[k] k where
  toFun w := w
  invFun c := c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

open ModuleCat in
/-- The simple module `Sᵢ` is one-dimensional over `k`. -/
theorem finrank_simple (X : KV2Vect k) (i : Fin X.rank) : Module.finrank k (simple X i) = 1 :=
  (LinearEquiv.finrank_eq (simpleEquiv X i)).trans (Module.finrank_self k)

open ModuleCat in
/-- The `j`-th component of the simple module `Sᵢ` has dimension `δᵢⱼ`. -/
theorem finrank_component_simple (X : KV2Vect k) (i j : Fin X.rank) :
    Module.finrank k ((component X j).obj (simple X i)) = if i = j then 1 else 0 := by
  show Module.finrank k (LinearMap.range (coordIdem X j (simple X i))) = _
  by_cases h : i = j
  · subst h
    rw [if_pos rfl]
    have hid : coordIdem X i (simple X i) = LinearMap.id := by
      apply LinearMap.ext
      intro w
      show (Pi.single i (1 : k) : Fin X.rank → k) i * (show k from w) = (show k from w)
      rw [Pi.single_eq_same, one_mul]
    rw [hid, LinearMap.range_id, finrank_top]
    exact finrank_simple X i
  · rw [if_neg h]
    have h0 : coordIdem X j (simple X i) = 0 := by
      apply LinearMap.ext
      intro w
      show (Pi.single j (1 : k) : Fin X.rank → k) i * (show k from w) = (0 : k)
      rw [Pi.single_eq_of_ne h, zero_mul]
    rw [h0, LinearMap.range_zero, finrank_bot]

/-- **The matrix of the identity 1-morphism is the identity matrix**: the `(i, j)` entry of the
matrix of `𝟙 X` has dimension `1` if `i = j` and `0` otherwise. -/
theorem finrank_matrix_id (X : KV2Vect k) (i j : Fin X.rank) :
    Module.finrank k (Hom.matrix (𝟙 X : X ⟶ X) i j) = if i = j then 1 else 0 :=
  finrank_component_simple X i j

/-- The object `2` of `Vect₂` over `ℚ`. -/
abbrev two : KV2Vect ℚ := ⟨2⟩

/-- Non-degeneracy on the object `2` over `ℚ`: the diagonal entry `(0, 0)` of the matrix of the
identity is one-dimensional, so the matrix read-out is not the zero matrix. -/
theorem finrank_matrix_id_two_diag :
    Module.finrank ℚ (Hom.matrix (𝟙 two : two ⟶ two) (0 : Fin 2) (0 : Fin 2)) = 1 :=
  (finrank_matrix_id two (0 : Fin 2) (0 : Fin 2)).trans (if_pos rfl)

/-- Non-degeneracy on the object `2` over `ℚ`: the off-diagonal entry `(0, 1)` of the matrix of
the identity is zero, so the matrix read-out is not a constant matrix. -/
theorem finrank_matrix_id_two_off :
    Module.finrank ℚ (Hom.matrix (𝟙 two : two ⟶ two) (0 : Fin 2) (1 : Fin 2)) = 0 :=
  (finrank_matrix_id two (0 : Fin 2) (1 : Fin 2)).trans
    (if_neg (show ¬ ((0 : Fin 2) = (1 : Fin 2)) by decide))

/-- The value of the 1-morphism of a matrix `M` at a module `V` is the family
`(⊕ᵢ eᵢV ⊗ Mᵢⱼ)ⱼ`. -/
theorem ofMatrix_obj {X Y : KV2Vect k} (M : Fin X.rank → Fin Y.rank → FGModuleCat.{u} k)
    (V : X.Carrier) :
    (((ofMatrix M : X ⟶ Y).functor.obj V : Y.Carrier) : Type u) =
      ∀ j : Fin Y.rank, ∀ i : Fin X.rank, TensorProduct k ((component X i).obj V) (M i j) := rfl

/-- `kⁿ` acts on the value of the 1-morphism of a matrix through the target index `j`. -/
theorem ofMatrix_smul {X Y : KV2Vect k} (M : Fin X.rank → Fin Y.rank → FGModuleCat.{u} k)
    (V : X.Carrier) (a : Fin Y.rank → k) (x : OfMatrixObj M V) (j : Fin Y.rank) :
    (a • x) j = a j • x j := rfl

/-- The 1-morphism of a matrix acts on a morphism `f` by `eᵢ f ⊗ 1` entrywise. -/
theorem ofMatrix_map {X Y : KV2Vect k} (M : Fin X.rank → Fin Y.rank → FGModuleCat.{u} k)
    {V W : X.Carrier} (f : V ⟶ W) (x : OfMatrixObj M V) (j : Fin Y.rank) (i : Fin X.rank) :
    ((ofMatrix M : X ⟶ Y).functor.map f).hom.hom x j i =
      LinearMap.rTensor (M i j) ((component X i).map f).hom.hom (x j i) := rfl

/-- The 2-morphism of a matrix of linear maps acts by `1 ⊗ φ i j` entrywise. -/
theorem ofMatrixMap_app {X Y : KV2Vect k} {M N : Fin X.rank → Fin Y.rank → FGModuleCat.{u} k}
    (φ : ∀ i j, M i j ⟶ N i j) (V : X.Carrier) (x : OfMatrixObj M V) (j : Fin Y.rank)
    (i : Fin X.rank) :
    ((NatTrans.app (F := ofMatrixFunctor M) (G := ofMatrixFunctor N) (ofMatrixMap φ) V).hom.hom
        x) j i =
      LinearMap.lTensor ((component X i).obj V) (φ i j).hom.hom (x j i) := rfl

open ModuleCat in
/-- The `j`-th component of the value at `V` of the 1-morphism of a matrix `M` is the `j`-th
column `⊕ᵢ eᵢV ⊗ Mᵢⱼ` (equality of dimensions). -/
theorem finrank_component_ofMatrix {X Y : KV2Vect k}
    (M : Fin X.rank → Fin Y.rank → FGModuleCat.{u} k) (V : X.Carrier) (j : Fin Y.rank) :
    Module.finrank k ((component Y j).obj ((ofMatrix M : X ⟶ Y).functor.obj V)) =
      Module.finrank k
        (∀ i : Fin X.rank, TensorProduct k ((component X i).obj V) (M i j)) := by
  let g : (LinearMap.range (coordIdem Y j ((ofMatrix M : X ⟶ Y).functor.obj V))) →ₗ[k]
      (∀ i : Fin X.rank, TensorProduct k ((component X i).obj V) (M i j)) :=
    { toFun := fun x => (x.1 : OfMatrixObj M V) j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective g := by
    rintro ⟨_, ⟨w, rfl⟩⟩ ⟨_, ⟨w', rfl⟩⟩ hxx
    apply Subtype.ext
    show (fun j' : Fin Y.rank =>
        (Pi.single j (1 : k) : Fin Y.rank → k) j' • (w : OfMatrixObj M V) j') =
      (fun j' : Fin Y.rank =>
        (Pi.single j (1 : k) : Fin Y.rank → k) j' • (w' : OfMatrixObj M V) j')
    funext j'
    by_cases h : j' = j
    · subst h
      exact hxx
    · show (Pi.single j (1 : k) : Fin Y.rank → k) j' • (w : OfMatrixObj M V) j' =
        (Pi.single j (1 : k) : Fin Y.rank → k) j' • (w' : OfMatrixObj M V) j'
      rw [Pi.single_eq_of_ne h, zero_smul, zero_smul]
  have hsurj : Function.Surjective g := by
    intro y
    refine ⟨⟨coordIdem Y j ((ofMatrix M : X ⟶ Y).functor.obj V)
      (Pi.single j y : ∀ j' : Fin Y.rank, ∀ i : Fin X.rank,
        TensorProduct k ((component X i).obj V) (M i j')), ⟨_, rfl⟩⟩, ?_⟩
    show (Pi.single j (1 : k) : Fin Y.rank → k) j •
        (Pi.single j y : ∀ j' : Fin Y.rank, ∀ i : Fin X.rank,
          TensorProduct k ((component X i).obj V) (M i j')) j = y
    rw [Pi.single_eq_same, Pi.single_eq_same, one_smul]
  exact LinearEquiv.finrank_eq (LinearEquiv.ofBijective g ⟨hinj, hsurj⟩)

open ModuleCat in
/-- **The matrix of the 1-morphism of a matrix has the dimensions of the matrix**: the `(i, j)`
entry of the matrix of `ofMatrix M` has the dimension of `M i j`. -/
theorem finrank_matrix_ofMatrix {X Y : KV2Vect k}
    (M : Fin X.rank → Fin Y.rank → FGModuleCat.{u} k) (i : Fin X.rank) (j : Fin Y.rank) :
    Module.finrank k (Hom.matrix (ofMatrix M : X ⟶ Y) i j) = Module.finrank k (M i j) := by
  show Module.finrank k
    ((component Y j).obj ((ofMatrix M : X ⟶ Y).functor.obj (simple X i))) = _
  rw [finrank_component_ofMatrix, Module.finrank_pi_fintype]
  have h : ∀ i' : Fin X.rank,
      Module.finrank k (TensorProduct k ((component X i').obj (simple X i)) (M i' j)) =
        (if i = i' then 1 else 0) * Module.finrank k (M i' j) := fun i' => by
    rw [← finrank_component_simple X i i']
    exact Module.finrank_tensorProduct (R := k) (S := k)
      (M := (component X i').obj (simple X i)) (M' := M i' j)
  rw [Finset.sum_congr rfl (fun i' _ => h i')]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- A sanity check on `finrank_matrix_ofMatrix`: for the `2 × 2` matrix whose `(a, b)` entry is
`ℚ^(2a + b + 1)`, the `(i, j)` entry of the matrix of the 1-morphism `ofMatrix` has dimension
`2 * i + j + 1` over `ℚ`. -/
theorem finrank_matrix_ofMatrix_two (i j : Fin 2) :
    Module.finrank ℚ
        (Hom.matrix (ofMatrix (X := two) (Y := two)
          (fun a b : Fin 2 => FGModuleCat.of ℚ (Fin (2 * a.val + b.val + 1) → ℚ))) i j) =
      2 * i.val + j.val + 1 :=
  (finrank_matrix_ofMatrix (X := two) (Y := two)
    (fun a b : Fin 2 => FGModuleCat.of ℚ (Fin (2 * a.val + b.val + 1) → ℚ)) i j).trans
    (Module.finrank_fin_fun ℚ)

end KV2Vect.MatrixSanity

#print axioms KV2Vect.MatrixSanity.coordModule_smul
#print axioms KV2Vect.MatrixSanity.coordIdem_simple_apply
#print axioms KV2Vect.MatrixSanity.finrank_simple
#print axioms KV2Vect.MatrixSanity.finrank_component_simple
#print axioms KV2Vect.MatrixSanity.finrank_matrix_id
#print axioms KV2Vect.MatrixSanity.finrank_matrix_id_two_diag
#print axioms KV2Vect.MatrixSanity.finrank_matrix_id_two_off
#print axioms KV2Vect.MatrixSanity.ofMatrix_obj
#print axioms KV2Vect.MatrixSanity.ofMatrix_smul
#print axioms KV2Vect.MatrixSanity.ofMatrix_map
#print axioms KV2Vect.MatrixSanity.ofMatrixMap_app
#print axioms KV2Vect.MatrixSanity.finrank_component_ofMatrix
#print axioms KV2Vect.MatrixSanity.finrank_matrix_ofMatrix
#print axioms KV2Vect.MatrixSanity.finrank_matrix_ofMatrix_two

section MatrixSanityRows

open CategoryTheory ModuleCat KV2Vect KV2Vect.MatrixSanity

/-- `k⁴` acts on the coordinate module of index `2` through the coordinate `2`:
`e₂·5 • 3 = 15`. -/
theorem KV2Vect.MatrixSanity.coordModule_smul_four_two :
    ((Pi.single (2 : Fin 4) (5 : ℚ) : Fin 4 → ℚ) • (show CoordModule 4 2 ℚ from (3 : ℚ)) :
      CoordModule 4 2 ℚ) = (show CoordModule 4 2 ℚ from (15 : ℚ)) := by
  show (Pi.single (2 : Fin 4) (5 : ℚ) : Fin 4 → ℚ) 2 * 3 = 15
  rw [Pi.single_eq_same]
  norm_num

/-- `k⁴` acts on the coordinate module of index `3` through the coordinate `3`:
`e₃·2 • 4 = 8`. -/
theorem KV2Vect.MatrixSanity.coordModule_smul_four_three :
    ((Pi.single (3 : Fin 4) (2 : ℚ) : Fin 4 → ℚ) • (show CoordModule 4 3 ℚ from (4 : ℚ)) :
      CoordModule 4 3 ℚ) = (show CoordModule 4 3 ℚ from (8 : ℚ)) := by
  show (Pi.single (3 : Fin 4) (2 : ℚ) : Fin 4 → ℚ) 3 * 4 = 8
  rw [Pi.single_eq_same]
  norm_num

/-- The coordinate `2` of `k⁴` does not act on the coordinate module of index `3`:
`e₂·5 • 3 = 0` there. -/
theorem KV2Vect.MatrixSanity.coordModule_smul_four_two_on_three :
    ((Pi.single (2 : Fin 4) (5 : ℚ) : Fin 4 → ℚ) • (show CoordModule 4 3 ℚ from (3 : ℚ)) :
      CoordModule 4 3 ℚ) = (show CoordModule 4 3 ℚ from (0 : ℚ)) := by
  show (Pi.single (2 : Fin 4) (5 : ℚ) : Fin 4 → ℚ) 3 * 3 = 0
  rw [Pi.single_eq_of_ne (show (3 : Fin 4) ≠ 2 by decide)]
  norm_num

/-- The value of the `i`-th coordinate inclusion at `V` is `V`, as a vector space over `k`
(through the diagonal `k → kⁿ`). -/
def KV2Vect.MatrixSanity.inclusionEquiv {k : Type u} [Field k] (X : KV2Vect k) (i : Fin X.rank)
    (V : FGModuleCat.{u} k) : ((inclusion X i).obj V) ≃ₗ[k] V where
  toFun v := v
  invFun v := v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coordinate inclusion keeps the dimension. -/
theorem KV2Vect.MatrixSanity.finrank_inclusion {k : Type u} [Field k] (X : KV2Vect k)
    (i : Fin X.rank) (V : FGModuleCat.{u} k) :
    Module.finrank k ((inclusion X i).obj V) = Module.finrank k V :=
  LinearEquiv.finrank_eq (inclusionEquiv X i V)

/-- The `j`-th component of the `i`-th coordinate inclusion of `V` is `V` if `i = j` and `0`
otherwise (in dimension). -/
theorem KV2Vect.MatrixSanity.finrank_component_inclusion {k : Type u} [Field k] (X : KV2Vect k)
    (i j : Fin X.rank) (V : FGModuleCat.{u} k) :
    Module.finrank k ((component X j).obj ((inclusion X i).obj V)) =
      if i = j then Module.finrank k V else 0 := by
  show Module.finrank k (LinearMap.range (coordIdem X j ((inclusion X i).obj V))) = _
  by_cases h : i = j
  · subst h
    rw [if_pos rfl]
    have hid : coordIdem X i ((inclusion X i).obj V) = LinearMap.id := by
      apply LinearMap.ext
      intro w
      show (Pi.single i (1 : k) : Fin X.rank → k) i • (show (V : Type u) from w) =
        (show (V : Type u) from w)
      rw [Pi.single_eq_same, one_smul]
    rw [hid, LinearMap.range_id, finrank_top]
    exact finrank_inclusion X i V
  · rw [if_neg h]
    have h0 : coordIdem X j ((inclusion X i).obj V) = 0 := by
      apply LinearMap.ext
      intro w
      show (Pi.single j (1 : k) : Fin X.rank → k) i • (show (V : Type u) from w) =
        (0 : (V : Type u))
      rw [Pi.single_eq_of_ne h, zero_smul]
    rw [h0, LinearMap.range_zero, finrank_bot]

/-- The coordinate inclusion of index `1` of the object `2` over `ℚ` takes `ℚ³` to a module of
dimension `3`. -/
theorem KV2Vect.MatrixSanity.finrank_inclusion_two_one :
    Module.finrank ℚ ((inclusion two (1 : Fin 2)).obj (FGModuleCat.of ℚ (Fin 3 → ℚ))) = 3 :=
  (finrank_inclusion two (1 : Fin 2) (FGModuleCat.of ℚ (Fin 3 → ℚ))).trans
    (Module.finrank_fin_fun ℚ)

/-- Positive: the component `1` of the coordinate inclusion of index `1` of `ℚ³` is `ℚ³`. -/
theorem KV2Vect.MatrixSanity.finrank_component_inclusion_two_same :
    Module.finrank ℚ ((component two (1 : Fin 2)).obj
      ((inclusion two (1 : Fin 2)).obj (FGModuleCat.of ℚ (Fin 3 → ℚ)))) = 3 :=
  ((finrank_component_inclusion two (1 : Fin 2) (1 : Fin 2)
    (FGModuleCat.of ℚ (Fin 3 → ℚ))).trans (if_pos rfl)).trans (Module.finrank_fin_fun ℚ)

/-- Negative: the component `0` of the coordinate inclusion of index `1` of `ℚ³` is zero. -/
theorem KV2Vect.MatrixSanity.finrank_component_inclusion_two_other :
    Module.finrank ℚ ((component two (0 : Fin 2)).obj
      ((inclusion two (1 : Fin 2)).obj (FGModuleCat.of ℚ (Fin 3 → ℚ)))) = 0 :=
  (finrank_component_inclusion two (1 : Fin 2) (0 : Fin 2)
    (FGModuleCat.of ℚ (Fin 3 → ℚ))).trans
    (if_neg (show ¬ ((1 : Fin 2) = (0 : Fin 2)) by decide))

/-- The simple module `S₁` of the object `2` over `ℚ` is one-dimensional (not zero). -/
theorem KV2Vect.MatrixSanity.finrank_simple_two_one :
    Module.finrank ℚ (simple two (1 : Fin 2)) = 1 :=
  finrank_simple two (1 : Fin 2)

/-- The coordinate idempotent is multiplication by Mathlib's `Pi.single j 1`. -/
theorem KV2Vect.MatrixSanity.coordIdem_eq_pi_single_smul {k : Type u} [Field k]
    (X : KV2Vect k) (j : Fin X.rank) (W : X.Carrier) (w : W) :
    coordIdem X j W w = (Pi.single j (1 : k) : Fin X.rank → k) • w := rfl

/-- The idempotent `e₁` fixes the simple module `S₁` of the object `2` over `ℚ`: `e₁ · 3 = 3`. -/
theorem KV2Vect.MatrixSanity.coordIdem_two_one_simple_one :
    (coordIdem two (1 : Fin 2) (simple two (1 : Fin 2)) (3 : ℚ) : ℚ) = (3 : ℚ) := by
  show (Pi.single (1 : Fin 2) (1 : ℚ) : Fin 2 → ℚ) 1 * 3 = 3
  rw [Pi.single_eq_same, one_mul]

/-- The idempotent `e₀` kills the simple module `S₁` of the object `2` over `ℚ`: `e₀ · 3 = 0`. -/
theorem KV2Vect.MatrixSanity.coordIdem_two_zero_simple_one :
    (coordIdem two (0 : Fin 2) (simple two (1 : Fin 2)) (3 : ℚ) : ℚ) = (0 : ℚ) := by
  show (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ) 1 * 3 = 0
  rw [Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), zero_mul]

/-- The component `1` of the simple module `S₁` of the object `2` over `ℚ` is one-dimensional. -/
theorem KV2Vect.MatrixSanity.finrank_component_two_one_simple_one :
    Module.finrank ℚ ((component two (1 : Fin 2)).obj (simple two (1 : Fin 2))) = 1 :=
  (finrank_component_simple two (1 : Fin 2) (1 : Fin 2)).trans (if_pos rfl)

/-- The docstring of `KV2Vect.component`: the vector space `eⱼ W` is the image of multiplication
by `eⱼ`. -/
theorem KV2Vect.MatrixSanity.component_obj_eq_range {k : Type u} [Field k] (X : KV2Vect k)
    (j : Fin X.rank) (W : X.Carrier) :
    (((component X j).obj W : FGModuleCat.{u} k) : Type u) =
      ↥(LinearMap.range (coordIdem X j W)) := rfl

/-- The regular module `kⁿ` is the direct sum (a finite product) of the simple modules `Sᵢ`, as a
module over `kⁿ`. -/
def KV2Vect.MatrixSanity.regularEquivPiSimple {k : Type u} [Field k] (X : KV2Vect k) :
    (X.regular : Type u) ≃ₗ[Fin X.rank → k] (∀ i : Fin X.rank, (simple X i : Type u)) where
  toFun a i := a i
  invFun f i := f i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The docstring of `KV2Vect.simple`: the regular module `kⁿ` is the sum of the `Sᵢ`. -/
theorem KV2Vect.MatrixSanity.regular_isSum_simple {k : Type u} [Field k] (X : KV2Vect k) :
    Nonempty ((X.regular : Type u) ≃ₗ[Fin X.rank → k] (∀ i : Fin X.rank, (simple X i : Type u))) :=
  ⟨regularEquivPiSimple X⟩

/-- The matrix of the identity 2-morphism is the identity matrix of linear maps. -/
theorem KV2Vect.MatrixSanity.matrixMap_id {k : Type u} [Field k] {X Y : KV2Vect k} (F : Hom X Y)
    (i : Fin X.rank) (j : Fin Y.rank) :
    Hom.matrixMap (F := F) (G := F) (𝟙 F.functor) i j = 𝟙 (Hom.matrix F i j) := by
  show (component Y j).map (𝟙 (F.functor.obj (simple X i))) = _
  exact (component Y j).map_id _

/-- The identity of a one-dimensional vector space is not zero. -/
theorem KV2Vect.MatrixSanity.fgModuleCat_id_ne_zero (A : FGModuleCat.{0} ℚ)
    (h : Module.finrank ℚ A = 1) : 𝟙 A ≠ 0 := by
  intro h0
  have hz : Limits.IsZero A := (Limits.IsZero.iff_id_eq_zero A).mpr h0
  have hz' := (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).map_isZero hz
  have : Subsingleton ((forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).obj A) :=
    ModuleCat.subsingleton_of_isZero hz'
  have : Subsingleton (A : Type) := this
  rw [Module.finrank_zero_of_subsingleton] at h
  exact zero_ne_one h

/-- On the object `2` over `ℚ`, the `(0, 0)` entry of the matrix of the identity 2-morphism of
the identity 1-morphism is not zero. -/
theorem KV2Vect.MatrixSanity.matrixMap_id_two_ne_zero :
    Hom.matrixMap (F := (𝟙 two : two ⟶ two)) (G := (𝟙 two : two ⟶ two))
      (𝟙 (𝟙 two : two ⟶ two).functor) (0 : Fin 2) (0 : Fin 2) ≠ 0 := by
  rw [matrixMap_id]
  exact fgModuleCat_id_ne_zero _ finrank_matrix_id_two_diag

/-- The `2 × 2` matrix over `ℚ` with entries `ℚ^{2a + b + 1}` at `(a, b)`. -/
abbrev KV2Vect.MatrixSanity.matTwo : Fin 2 → Fin 2 → FGModuleCat.{0} ℚ :=
  fun a b => FGModuleCat.of ℚ (Fin (2 * a.val + b.val + 1) → ℚ)

/-- `OfMatrixObj M V` is the family `(⊕ᵢ eᵢV ⊗ Mᵢⱼ)ⱼ`, as a vector space over `k`. -/
def KV2Vect.MatrixSanity.ofMatrixObjEquiv {k : Type u} [Field k] {X Y : KV2Vect k}
    (M : Fin X.rank → Fin Y.rank → FGModuleCat.{u} k) (V : X.Carrier) :
    OfMatrixObj M V ≃ₗ[k]
      (∀ j : Fin Y.rank, ∀ i : Fin X.rank, TensorProduct k ((component X i).obj V) (M i j)) where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The value of the functor of a matrix at `V`, as a vector space over `k`, is `OfMatrixObj`. -/
def KV2Vect.MatrixSanity.ofMatrixFunctorObjEquiv {k : Type u} [Field k] {X Y : KV2Vect k}
    (M : Fin X.rank → Fin Y.rank → FGModuleCat.{u} k) (V : X.Carrier) :
    ((ofMatrixFunctor M).obj V) ≃ₗ[k] OfMatrixObj M V where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- At the simple module `S₁` of the object `2` over `ℚ`, `OfMatrixObj` of `matTwo` is the second
row `ℚ³ ⊕ ℚ⁴`, of dimension `7`. -/
theorem KV2Vect.MatrixSanity.finrank_ofMatrixObj_two_simple_one :
    Module.finrank ℚ (OfMatrixObj (X := two) (Y := two) matTwo (simple two (1 : Fin 2))) = 7 := by
  rw [LinearEquiv.finrank_eq (ofMatrixObjEquiv (X := two) (Y := two) matTwo
    (simple two (1 : Fin 2)))]
  simp [Module.finrank_pi_fintype, Module.finrank_tensorProduct, finrank_component_simple,
    Fin.sum_univ_two, matTwo]

/-- The functor of `matTwo` takes the simple module `S₁` of the object `2` over `ℚ` to a module of
dimension `7` (the second row `ℚ³ ⊕ ℚ⁴`). -/
theorem KV2Vect.MatrixSanity.finrank_ofMatrixFunctor_two_simple_one :
    Module.finrank ℚ ((ofMatrixFunctor (X := two) (Y := two) matTwo).obj
      (simple two (1 : Fin 2))) = 7 :=
  (LinearEquiv.finrank_eq (ofMatrixFunctorObjEquiv (X := two) (Y := two) matTwo
    (simple two (1 : Fin 2)))).trans finrank_ofMatrixObj_two_simple_one

/-- The 2-morphism of the identity matrix of linear maps is the identity 2-morphism. -/
theorem KV2Vect.MatrixSanity.ofMatrixMap_id {k : Type u} [Field k] {X Y : KV2Vect k}
    (M : Fin X.rank → Fin Y.rank → FGModuleCat.{u} k) :
    (ofMatrixMap (fun i j => 𝟙 (M i j)) : ofMatrixFunctor M ⟶ ofMatrixFunctor M) =
      𝟙 (ofMatrixFunctor M) := by
  apply NatTrans.ext
  funext V
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext j i
  exact LinearMap.congr_fun (LinearMap.lTensor_id _ _) (x j i)

/-- The identity law of `ofMatrixMap` at the matrix `matTwo` on the object `2` over `ℚ`. -/
theorem KV2Vect.MatrixSanity.ofMatrixMap_id_two :
    (ofMatrixMap (X := two) (Y := two) (fun i j => 𝟙 (matTwo i j)) :
      ofMatrixFunctor (X := two) (Y := two) matTwo ⟶ ofMatrixFunctor matTwo) =
      𝟙 (ofMatrixFunctor (X := two) (Y := two) matTwo) :=
  ofMatrixMap_id matTwo

/-- An example: the object `2` of `Vect₂` over `ℂ`, the algebra `ℂ ⊕ ℂ` of the
Morita 2-category. -/
def KV2Vect.MatrixSanity.vect2TwoComplex : KV2Vect ℂ := ⟨2⟩

/-- The example is not degenerate: its simple module `S₁` is one-dimensional over `ℂ`. -/
theorem KV2Vect.MatrixSanity.finrank_simple_vect2TwoComplex :
    Module.finrank ℂ (simple vect2TwoComplex (1 : Fin 2)) = 1 :=
  finrank_simple vect2TwoComplex (1 : Fin 2)

/-- A worked example: the carrier of the object `N` of `KV2Vect ℂ` is the category of finitely
generated modules over `ℂᴺ` (that is, `FGModuleCat (Fin N → ℂ)`), by definition. -/
theorem KV2Vect.MatrixSanity.carrier_eq_fgModuleCat_complex :
    ∀ N : ℕ, KV2Vect.Carrier (⟨N⟩ : KV2Vect ℂ) = FGModuleCat (Fin N → ℂ) :=
  fun _ => rfl

end MatrixSanityRows

