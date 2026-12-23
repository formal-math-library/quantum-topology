import Canon.DerivedGeometry.DG.TensorProduct
import Canon.Lemmas.DerivedGeometry.DGHom.Derivation

/-!
# An odd derivation acting on the first factor of a tensor product

## Main definitions

* `CommDGAlgCat.leftDerivation δ`: the derivation `a ⊗ b ↦ δ a ⊗ b` of `A ⊗ B`.
-/

universe u v

open CategoryTheory DirectSum DerivedGeometry DerivedGeometry.Twist
open scoped TensorProduct

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{v} k} (δ : oddDerivations A.obj)

variable (B) in
/-- The map `a ⊗ b ↦ δ a ⊗ b`. -/
noncomputable def leftMap : TensorCarrier A B →ₗ[k] TensorCarrier A B :=
  (GradedTensorProduct.of k A.obj.deg B.obj.deg).toLinearMap ∘ₗ
    TensorProduct.map δ.1 LinearMap.id ∘ₗ
    (GradedTensorProduct.of k A.obj.deg B.obj.deg).symm.toLinearMap

theorem leftMap_tm (a : A.obj.carrier) (b : B.obj.carrier) :
    leftMap B δ (tm a b) = tm (δ.1 a) b := by
  rw [leftMap, LinearMap.comp_apply, LinearMap.comp_apply, tm, GradedTensorProduct.tmul,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    TensorProduct.map_tmul]
  rfl

theorem leftMap_mem {n : ℤ} {x : TensorCarrier A B} (hx : x ∈ tensorDeg A B n) :
    leftMap B δ x ∈ tensorDeg A B (n - 1) := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  | mem x hx =>
    obtain ⟨i, j, a, b, rfl, ha, hb, rfl⟩ := hx
    rw [leftMap_tm, show i + j - 1 = i - 1 + j by ring]
    exact tm_mem (δ.2.1 ha) hb

theorem leftMap_mul {m : ℤ} {x : TensorCarrier A B} (y : TensorCarrier A B)
    (hx : x ∈ tensorDeg A B m) :
    leftMap B δ (x * y) = leftMap B δ x * y + (m.negOnePow : ℤ) • (x * leftMap B δ y) := by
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
      rw [tm_mul a b' hb ha', map_zsmul, leftMap_tm, leftMap_tm, leftMap_tm, δ.2.2.1,
        twist_apply ha, tm_mul (δ.1 a) b' hb ha', tm_mul a b' hb (δ.2.1 ha')]
      simp only [add_tm, zsmul_tm, smul_mul_assoc, smul_add, smul_smul, Int.negOnePow_add,
        Units.val_mul, mul_sub, mul_one, Int.negOnePow_sub]
      have hu : (j.negOnePow : ℤ) * (j.negOnePow : ℤ) = 1 := by
        rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      match_scalars <;> first
        | ring1
        | linear_combination (-((j * p).negOnePow : ℤ) * (i.negOnePow : ℤ)) * hu

theorem leftMap_tensorD (x : TensorCarrier A B) :
    leftMap B δ (tensorD A B x) = -tensorD A B (leftMap B δ x) := by
  induction x using tensor_induction with
  | h0 => simp
  | hadd x y hx hy => simp only [map_add, hx, hy, neg_add]
  | h i j a b ha hb =>
    rw [tensorD_tm b ha, map_add, map_zsmul, leftMap_tm, leftMap_tm, leftMap_tm,
      tensorD_tm b (δ.2.1 ha), δ.2.2.2, Int.negOnePow_sub]
    have h : tm (-A.obj.d (δ.1 a)) b = -tm (A.obj.d (δ.1 a)) b :=
      map_neg (AddMonoidHom.mk' (fun a => tm a b) fun a a' => add_tm a a' b) _
    rw [h]
    simp [add_comm]

/-- The Leibniz rule on homogeneous elements gives it everywhere. -/
theorem leibniz_of_homogeneous {C : DGAlgCat.{v} k} {L : C.carrier →ₗ[k] C.carrier}
    (h : ∀ {m : ℤ} {x : C.carrier} (y : C.carrier), x ∈ C.deg m →
      L (x * y) = L x * y + (m.negOnePow : ℤ) • (x * L y)) (x y : C.carrier) :
    L (x * y) = L x * y + twist C x * L y := by
  induction x using DirectSum.Decomposition.inductionOn C.deg with
  | zero => simp
  | add x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add, map_add, add_mul, add_mul]; abel
  | @homogeneous m x => rw [twist_apply x.2, smul_mul_assoc, h y x.2]

variable (B) in
/-- The derivation `a ⊗ b ↦ δ a ⊗ b` of the tensor product. -/
noncomputable def leftDerivation : oddDerivations (tensor A B).obj :=
  ⟨leftMap B δ, fun hx => leftMap_mem δ hx,
    leibniz_of_homogeneous (C := (tensor A B).obj) fun y hx => leftMap_mul δ y hx,
    leftMap_tensorD δ⟩

end CommDGAlgCat
