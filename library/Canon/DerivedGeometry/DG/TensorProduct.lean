import Canon.AlgebraicTopology.Quasicategory.DGAlgebra
import Mathlib.LinearAlgebra.TensorProduct.Graded.Internal

/-!
# The tensor product of commutative dg algebras

The tensor product over the ground ring of two commutative dg algebras, with the Koszul sign in
the product, the differential `d(a ⊗ b) = da ⊗ b + (-1)^i a ⊗ db` for `a` of degree `i`, and the
grading in which `a ⊗ b` has the sum of the degrees.

## Main definitions

* `CommDGAlgCat.tensor A B`: the tensor product.

Its maps are in `Canon.DerivedGeometry.DG.TensorMaps`.
-/

universe u v

open CategoryTheory DirectSum
open scoped TensorProduct

namespace DGAlgCat

variable {R : Type u} [CommRing R]

/-- The differential of the unit vanishes. -/
theorem d_unit (A : DGAlgCat.{v} R) : A.d 1 = 0 := by
  have h := A.d_mul (1 : A.carrier) (SetLike.one_mem_graded A.deg)
  simpa using h

end DGAlgCat

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] (A B : CommDGAlgCat.{v} k)

/-- The underlying algebra of the tensor product: the graded tensor product. -/
abbrev TensorCarrier : Type v :=
  GradedTensorProduct k A.obj.deg B.obj.deg

variable {A B}

/-- An element `a ⊗ b` of the tensor product. -/
noncomputable abbrev tm (a : A.obj.carrier) (b : B.obj.carrier) : TensorCarrier A B :=
  GradedTensorProduct.tmul k a b

theorem add_tm (a a' : A.obj.carrier) (b : B.obj.carrier) :
    tm (a + a') b = tm a b + tm a' b := by
  rw [tm, GradedTensorProduct.tmul, TensorProduct.add_tmul, map_add]

theorem tm_add (a : A.obj.carrier) (b b' : B.obj.carrier) :
    tm a (b + b') = tm a b + tm a b' := by
  rw [tm, GradedTensorProduct.tmul, TensorProduct.tmul_add, map_add]

theorem smul_tm (c : k) (a : A.obj.carrier) (b : B.obj.carrier) :
    tm (c • a) b = c • tm a b := by
  rw [tm, GradedTensorProduct.tmul, ← TensorProduct.smul_tmul', map_smul]

theorem tm_smul (c : k) (a : A.obj.carrier) (b : B.obj.carrier) :
    tm a (c • b) = c • tm a b := by
  rw [tm, GradedTensorProduct.tmul, TensorProduct.tmul_smul, map_smul]

theorem zero_tm (b : B.obj.carrier) : tm (0 : A.obj.carrier) b = 0 := by
  rw [tm, GradedTensorProduct.tmul, TensorProduct.zero_tmul, map_zero]

theorem tm_zero (a : A.obj.carrier) : tm a (0 : B.obj.carrier) = 0 := by
  rw [tm, GradedTensorProduct.tmul, TensorProduct.tmul_zero, map_zero]

theorem zsmul_tm (c : ℤ) (a : A.obj.carrier) (b : B.obj.carrier) :
    tm (c • a) b = c • tm a b :=
  map_zsmul (AddMonoidHom.mk' (fun a => tm a b) fun a a' => add_tm a a' b) c a

theorem tm_zsmul (c : ℤ) (a : A.obj.carrier) (b : B.obj.carrier) :
    tm a (c • b) = c • tm a b :=
  map_zsmul (AddMonoidHom.mk' (fun b => tm a b) fun b b' => tm_add a b b') c b

theorem smul_mul_left (c : k) (x y : TensorCarrier A B) : c • x * y = c • (x * y) := by
  rw [GradedTensorProduct.mul_def, GradedTensorProduct.mul_def, LinearMap.map_smul₂]

theorem mul_smul_right (c : k) (x y : TensorCarrier A B) : x * c • y = c • (x * y) := by
  rw [GradedTensorProduct.mul_def, GradedTensorProduct.mul_def, map_smul]

theorem zsmul_mul_left (c : ℤ) (x y : TensorCarrier A B) : c • x * y = c • (x * y) :=
  map_zsmul ((GradedTensorProduct.mulHom A.obj.deg B.obj.deg).flip y) c x

theorem mul_zsmul_right (c : ℤ) (x y : TensorCarrier A B) : x * c • y = c • (x * y) :=
  map_zsmul (GradedTensorProduct.mulHom A.obj.deg B.obj.deg x) c y

/-- Linear maps out of the tensor product agree when they agree on homogeneous tensors. -/
theorem tensor_lhom_ext {M : Type*} [AddCommGroup M] [Module k M]
    {f g : TensorCarrier A B →ₗ[k] M}
    (h : ∀ (i j : ℤ) (a : A.obj.carrier) (b : B.obj.carrier), a ∈ A.obj.deg i →
      b ∈ B.obj.deg j → f (tm a b) = g (tm a b)) : f = g := by
  refine GradedTensorProduct.hom_ext A.obj.deg B.obj.deg (TensorProduct.ext ?_)
  refine decompose_lhom_ext A.obj.deg fun i => LinearMap.ext fun a => ?_
  refine decompose_lhom_ext B.obj.deg fun j => LinearMap.ext fun b => ?_
  exact h i j a.1 b.1 a.2 b.2

/-- A predicate closed under addition that holds on homogeneous tensors holds everywhere. -/
theorem tensor_induction {C : TensorCarrier A B → Prop} (h0 : C 0)
    (hadd : ∀ x y, C x → C y → C (x + y))
    (h : ∀ (i j : ℤ) (a : A.obj.carrier) (b : B.obj.carrier), a ∈ A.obj.deg i →
      b ∈ B.obj.deg j → C (tm a b)) (x : TensorCarrier A B) : C x := by
  change A.obj.carrier ⊗[k] B.obj.carrier at x
  induction x using TensorProduct.induction_on with
  | zero => exact h0
  | add x y hx hy => exact hadd x y hx hy
  | tmul a b =>
    show C (tm a b)
    induction a using DirectSum.Decomposition.inductionOn A.obj.deg with
    | zero => rw [tm, GradedTensorProduct.tmul, TensorProduct.zero_tmul, map_zero]; exact h0
    | add a a' ha ha' =>
      rw [tm, GradedTensorProduct.tmul, TensorProduct.add_tmul, map_add]; exact hadd _ _ ha ha'
    | @homogeneous i a =>
      induction b using DirectSum.Decomposition.inductionOn B.obj.deg with
      | zero => rw [tm, GradedTensorProduct.tmul, TensorProduct.tmul_zero, map_zero]; exact h0
      | add b b' hb hb' =>
        rw [tm, GradedTensorProduct.tmul, TensorProduct.tmul_add, map_add]; exact hadd _ _ hb hb'
      | @homogeneous j b => exact h i j a.1 b.1 a.2 b.2

theorem tm_mul {i j : ℤ} (a : A.obj.carrier) {b : B.obj.carrier} {a' : A.obj.carrier}
    (b' : B.obj.carrier) (hb : b ∈ B.obj.deg j) (ha' : a' ∈ A.obj.deg i) :
    tm a b * tm a' b' = ((j * i).negOnePow : ℤ) • tm (a * a') (b * b') :=
  GradedTensorProduct.tmul_coe_mul_coe_tmul A.obj.deg B.obj.deg a ⟨b, hb⟩ ⟨a', ha'⟩ b'

theorem tm_one : (1 : TensorCarrier A B) = tm 1 1 :=
  rfl

variable (A B)

/-- The elements of degree `n` of the tensor product. -/
noncomputable def tensorDeg (n : ℤ) : Submodule k (TensorCarrier A B) :=
  Submodule.span k {x | ∃ (i j : ℤ) (a : A.obj.carrier) (b : B.obj.carrier),
    i + j = n ∧ a ∈ A.obj.deg i ∧ b ∈ B.obj.deg j ∧ tm a b = x}

variable {A B}

theorem tm_mem {i j : ℤ} {a : A.obj.carrier} {b : B.obj.carrier} (ha : a ∈ A.obj.deg i)
    (hb : b ∈ B.obj.deg j) : tm a b ∈ tensorDeg A B (i + j) :=
  Submodule.subset_span ⟨i, j, a, b, rfl, ha, hb, rfl⟩

/-- The product of the homogeneous elements stays homogeneous. -/
theorem tensorDeg_mul {m n : ℤ} {x y : TensorCarrier A B} (hx : x ∈ tensorDeg A B m)
    (hy : y ∈ tensorDeg A B n) : x * y ∈ tensorDeg A B (m + n) := by
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add x x' _ _ hx hx' => rw [add_mul]; exact add_mem hx hx'
  | smul c x _ hx => rw [smul_mul_left]; exact Submodule.smul_mem _ c hx
  | mem x hx =>
    obtain ⟨i, j, a, b, rfl, ha, hb, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => rw [mul_zero]; exact zero_mem _
    | add y y' _ _ hy hy' => rw [mul_add]; exact add_mem hy hy'
    | smul c y _ hy => rw [mul_smul_right]; exact Submodule.smul_mem _ c hy
    | mem y hy =>
      obtain ⟨i', j', a', b', rfl, ha', hb', rfl⟩ := hy
      rw [tm_mul a b' hb ha', show i + j + (i' + j') = i + i' + (j + j') by ring]
      exact zsmul_mem (tm_mem (SetLike.mul_mem_graded ha ha') (SetLike.mul_mem_graded hb hb')) _

variable (A B)

/-- The tensors with a fixed homogeneous left factor, as a map into homogeneous parts. -/
noncomputable def tensorPiece (i j : ℤ) (a : A.obj.deg i) :
    B.obj.deg j →ₗ[k] tensorDeg A B (i + j) where
  toFun b := ⟨tm a.1 b.1, tm_mem a.2 b.2⟩
  map_add' _ _ := Subtype.ext (tm_add _ _ _)
  map_smul' c b := Subtype.ext (tm_smul c a.1 b.1)

/-- The splitting of the tensors with a fixed homogeneous left factor. -/
noncomputable def tensorRow (i : ℤ) (a : A.obj.deg i) :
    B.obj.carrier →ₗ[k] ⨁ n, tensorDeg A B n :=
  DirectSum.toModule k ℤ _ (fun j =>
      (lof k ℤ (fun n => tensorDeg A B n) (i + j)).comp (tensorPiece A B i j a)) ∘ₗ
    (decomposeLinearEquiv B.obj.deg).toLinearMap

theorem tensorRow_coe (i j : ℤ) (a : A.obj.deg i) (b : B.obj.deg j) :
    tensorRow A B i a b.1 =
      lof k ℤ (fun n => tensorDeg A B n) (i + j) ⟨tm a.1 b.1, tm_mem a.2 b.2⟩ := by
  rw [tensorRow, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof]
  rfl

/-- The splitting of the tensors with left factor in a fixed degree. -/
noncomputable def tensorRows (i : ℤ) :
    A.obj.deg i →ₗ[k] B.obj.carrier →ₗ[k] ⨁ n, tensorDeg A B n where
  toFun := tensorRow A B i
  map_add' a a' := decompose_lhom_ext B.obj.deg fun j => LinearMap.ext fun b => by
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.add_apply, tensorRow_coe,
      ← map_add]
    exact congrArg _ (Subtype.ext (add_tm _ _ _))
  map_smul' c a := decompose_lhom_ext B.obj.deg fun j => LinearMap.ext fun b => by
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.smul_apply,
      RingHom.id_apply, tensorRow_coe, ← map_smul]
    exact congrArg _ (Subtype.ext (smul_tm c a.1 b.1))

/-- The map that splits an element into its homogeneous parts. -/
noncomputable def tensorSplit : TensorCarrier A B →ₗ[k] ⨁ n, tensorDeg A B n :=
  TensorProduct.lift
      (DirectSum.toModule k ℤ _ (tensorRows A B) ∘ₗ
        (decomposeLinearEquiv A.obj.deg).toLinearMap) ∘ₗ
    (GradedTensorProduct.of k A.obj.deg B.obj.deg).symm.toLinearMap

variable {A B}

theorem tensorSplit_tm {i j : ℤ} {a : A.obj.carrier} {b : B.obj.carrier} (ha : a ∈ A.obj.deg i)
    (hb : b ∈ B.obj.deg j) :
    tensorSplit A B (tm a b) = lof k ℤ (fun n => tensorDeg A B n) (i + j)
      ⟨tm a b, tm_mem ha hb⟩ := by
  have h₁ : decomposeLinearEquiv A.obj.deg a = lof k ℤ _ i ⟨a, ha⟩ :=
    decomposeLinearEquiv_apply_coe _ i ⟨a, ha⟩
  rw [tensorSplit, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, TensorProduct.lift.tmul, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, h₁, DirectSum.toModule_lof]
  exact tensorRow_coe A B i j ⟨a, ha⟩ ⟨b, hb⟩

noncomputable instance tensorGradedAlgebra : GradedAlgebra (tensorDeg A B) where
  one_mem := Submodule.subset_span
    ⟨0, 0, 1, 1, zero_add 0, SetLike.one_mem_graded _, SetLike.one_mem_graded _, rfl⟩
  mul_mem _ _ _ _ := tensorDeg_mul
  decompose' := tensorSplit A B
  left_inv x := by
    induction x using tensor_induction with
    | h0 => rw [map_zero, map_zero]
    | hadd x y hx hy => rw [map_add, map_add, hx, hy]
    | h i j a b ha hb => rw [tensorSplit_tm ha hb, lof_eq_of, DirectSum.coeAddMonoidHom_of]
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | of n x =>
      rw [DirectSum.coeAddMonoidHom_of]
      obtain ⟨x, hx⟩ := x
      induction hx using Submodule.span_induction with
      | zero => rw [map_zero]; exact (map_zero (DirectSum.of (fun n => tensorDeg A B n) n)).symm
      | add x y hx hy ihx ihy =>
        rw [map_add, ihx, ihy, ← map_add]; rfl
      | smul c x hx ihx =>
        rw [map_smul, ihx, ← lof_eq_of k, ← map_smul]; rfl
      | mem x hx =>
        obtain ⟨i, j, a, b, rfl, ha, hb, rfl⟩ := hx
        rw [tensorSplit_tm ha hb]
        rfl

variable (A B)

/-- The sign of the degree: `a ↦ (-1)^i a` on elements of degree `i`. -/
noncomputable def degreeSign : A.obj.carrier →ₗ[k] A.obj.carrier :=
  (DirectSum.toModule k ℤ _ fun i => (i.negOnePow : ℤ) • (A.obj.deg i).subtype) ∘ₗ
    (decomposeLinearEquiv A.obj.deg).toLinearMap

variable {A B}

theorem degreeSign_apply {i : ℤ} {a : A.obj.carrier} (ha : a ∈ A.obj.deg i) :
    degreeSign A a = (i.negOnePow : ℤ) • a := by
  have h : decomposeLinearEquiv A.obj.deg a = lof k ℤ _ i ⟨a, ha⟩ :=
    decomposeLinearEquiv_apply_coe _ i ⟨a, ha⟩
  simp [degreeSign, h]

variable (A B)

/-- The differential of the tensor product. -/
noncomputable def tensorD : TensorCarrier A B →ₗ[k] TensorCarrier A B :=
  (GradedTensorProduct.of k A.obj.deg B.obj.deg).toLinearMap ∘ₗ
    (TensorProduct.map A.obj.d LinearMap.id + TensorProduct.map (degreeSign A) B.obj.d) ∘ₗ
    (GradedTensorProduct.of k A.obj.deg B.obj.deg).symm.toLinearMap

variable {A B}

theorem tensorD_tm {i : ℤ} {a : A.obj.carrier} (b : B.obj.carrier) (ha : a ∈ A.obj.deg i) :
    tensorD A B (tm a b) = tm (A.obj.d a) b + (i.negOnePow : ℤ) • tm a (B.obj.d b) := by
  rw [tensorD, LinearMap.comp_apply, LinearMap.comp_apply, tm, GradedTensorProduct.tmul,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, map_add,
    degreeSign_apply ha]
  exact congrArg _ (zsmul_tm _ _ _)

theorem tensorD_mem {n : ℤ} {x : TensorCarrier A B} (hx : x ∈ tensorDeg A B n) :
    tensorD A B x ∈ tensorDeg A B (n - 1) := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  | mem x hx =>
    obtain ⟨i, j, a, b, rfl, ha, hb, rfl⟩ := hx
    rw [tensorD_tm b ha]
    refine add_mem ?_ (zsmul_mem ?_ _)
    · rw [show i + j - 1 = i - 1 + j by ring]; exact tm_mem (A.obj.d_mem ha) hb
    · rw [show i + j - 1 = i + (j - 1) by ring]; exact tm_mem ha (B.obj.d_mem hb)

theorem tensorD_tensorD (x : TensorCarrier A B) : tensorD A B (tensorD A B x) = 0 := by
  induction x using tensor_induction with
  | h0 => rw [map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | h i j a b ha hb =>
    rw [tensorD_tm b ha, map_add, map_zsmul, tensorD_tm b (A.obj.d_mem ha),
      tensorD_tm (B.obj.d b) ha, A.obj.d_d, B.obj.d_d]
    simp only [zero_tm, tm_zero, smul_zero, add_zero, zero_add]
    rw [← add_smul, Int.negOnePow_sub, Int.negOnePow_one, mul_neg_one, Units.val_neg,
      neg_add_cancel, zero_smul]

theorem tensorD_mul {m : ℤ} {x : TensorCarrier A B} (y : TensorCarrier A B)
    (hx : x ∈ tensorDeg A B m) :
    tensorD A B (x * y) = tensorD A B x * y + (m.negOnePow : ℤ) • (x * tensorD A B y) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x x' _ _ hx hx' =>
    rw [add_mul, map_add, hx, hx', map_add, add_mul, add_mul, smul_add]; abel
  | smul c x _ hx =>
    rw [smul_mul_left, map_smul, hx, map_smul, smul_mul_left, smul_mul_left, smul_add,
      smul_comm c (m.negOnePow : ℤ)]
  | mem x hx =>
    obtain ⟨i, j, a, b, rfl, ha, hb, rfl⟩ := hx
    induction y using tensor_induction with
    | h0 => simp
    | hadd y y' hy hy' => rw [mul_add, map_add, hy, hy', mul_add, map_add, mul_add, smul_add]; abel
    | h p q a' b' ha' hb' =>
      rw [tm_mul a b' hb ha', map_zsmul, tensorD_tm _ (SetLike.mul_mem_graded ha ha'),
        A.obj.d_mul a' ha, B.obj.d_mul b' hb, tensorD_tm b ha, tensorD_tm b' ha', add_mul,
        mul_add, zsmul_mul_left, mul_zsmul_right, tm_mul (A.obj.d a) b' hb ha',
        tm_mul a b' (B.obj.d_mem hb) ha', tm_mul a b' hb (A.obj.d_mem ha'),
        tm_mul a (B.obj.d b') hb ha']
      simp only [add_tm, tm_add, zsmul_tm, tm_zsmul, smul_add, smul_smul, Int.negOnePow_add,
        Units.val_mul, mul_sub, sub_mul, one_mul, mul_one, Int.negOnePow_sub]
      have hu : ∀ z : ℤ, (z.negOnePow : ℤ) * (z.negOnePow : ℤ) = 1 := fun z => by
        rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      match_scalars <;> first
        | ring1
        | linear_combination (-((j * p).negOnePow : ℤ) * (i.negOnePow : ℤ)) * hu j

theorem tensor_mul_comm {m n : ℤ} {x y : TensorCarrier A B} (hx : x ∈ tensorDeg A B m)
    (hy : y ∈ tensorDeg A B n) : x * y = ((m * n).negOnePow : ℤ) • (y * x) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x x' _ _ hx hx' => rw [add_mul, hx, hx', ← smul_add, ← mul_add]
  | smul c x _ hx => rw [smul_mul_left, hx, mul_smul_right, smul_comm]
  | mem x hx =>
    obtain ⟨i, j, a, b, rfl, ha, hb, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => simp
    | add y y' _ _ hy hy' => rw [mul_add, hy, hy', ← smul_add, ← add_mul]
    | smul c y _ hy => rw [mul_smul_right, hy, smul_mul_left, smul_comm]
    | mem y hy =>
      obtain ⟨p, q, a', b', rfl, ha', hb', rfl⟩ := hy
      rw [tm_mul a b' hb ha', tm_mul a' b hb' ha, A.property ha ha', B.property hb hb']
      simp only [zsmul_tm, tm_zsmul, smul_smul]
      congr 1
      rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, Units.val_inj, ← Int.negOnePow_add,
        ← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
      exact ⟨-(q * i), by ring⟩

variable (A B)

/-- The tensor product over `k` of two commutative dg algebras.

See more: standard textbooks -/
noncomputable def tensor : CommDGAlgCat.{v} k where
  obj :=
    { carrier := TensorCarrier A B
      deg := tensorDeg A B
      d := tensorD A B
      d_mem := tensorD_mem
      d_d := tensorD_tensorD
      d_mul := tensorD_mul }
  property := fun hx hy => tensor_mul_comm hx hy

end CommDGAlgCat
