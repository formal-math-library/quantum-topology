import Canon.DerivedGeometry.DG.TensorProduct

/-!
# Maps of tensor products of commutative dg algebras

The maps of the two factors into their tensor product, which together are jointly epimorphic, and
the functoriality of the tensor product in both factors.

## Main definitions

* `CommDGAlgCat.tensorLeft`, `CommDGAlgCat.tensorRight`: the two maps into it;
* `CommDGAlgCat.tensorMap f g`: the map induced by two maps;
* `CommDGAlgCat.tensor_hom_ext`: a map out of it is known on the two factors.
-/

universe u v

open CategoryTheory DirectSum
open scoped TensorProduct

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] (A B : CommDGAlgCat.{v} k)

/-- The map `a ↦ a ⊗ 1`, as a map of dg algebras. -/
noncomputable def tensorLeftHom : DGAlgCat.Hom A.obj (tensor A B).obj where
  toAlgHom := GradedTensorProduct.includeLeft A.obj.deg B.obj.deg
  map_mem {n a} ha := by
    have h := tm_mem (B := B) ha (SetLike.one_mem_graded B.obj.deg)
    rw [add_zero] at h
    exact h
  map_d a := by
    show tm (A.obj.d a) 1 = tensorD A B (tm a 1)
    induction a using DirectSum.Decomposition.inductionOn A.obj.deg with
    | zero => rw [map_zero, zero_tm, map_zero]
    | add a a' ha ha' => rw [map_add, add_tm, ha, ha', add_tm, map_add]
    | @homogeneous i a =>
      rw [tensorD_tm 1 a.2, DGAlgCat.d_unit, tm_zero, smul_zero, add_zero]

/-- The map `b ↦ 1 ⊗ b`, as a map of dg algebras. -/
noncomputable def tensorRightHom : DGAlgCat.Hom B.obj (tensor A B).obj where
  toAlgHom := GradedTensorProduct.includeRight A.obj.deg B.obj.deg
  map_mem {n b} hb := by
    have h := tm_mem (A := A) (SetLike.one_mem_graded A.obj.deg) hb
    rw [zero_add] at h
    exact h
  map_d b := by
    show tm 1 (B.obj.d b) = tensorD A B (tm 1 b)
    rw [tensorD_tm b (SetLike.one_mem_graded A.obj.deg), DGAlgCat.d_unit, zero_tm,
      Int.negOnePow_zero, Units.val_one, one_smul, zero_add]

/-- The first map into the tensor product, `a ↦ a ⊗ 1`. -/
noncomputable def tensorLeft : A ⟶ tensor A B :=
  ObjectProperty.homMk (tensorLeftHom A B)

/-- The second map into the tensor product, `b ↦ 1 ⊗ b`. -/
noncomputable def tensorRight : B ⟶ tensor A B :=
  ObjectProperty.homMk (tensorRightHom A B)

variable {A B}

/-- A map out of the tensor product is known on the two factors. -/
theorem tensor_hom_ext {C : CommDGAlgCat.{v} k} {f g : tensor A B ⟶ C}
    (ha : tensorLeft A B ≫ f = tensorLeft A B ≫ g)
    (hb : tensorRight A B ≫ f = tensorRight A B ≫ g) : f = g := by
  refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext ?_)
  refine GradedTensorProduct.algHom_ext A.obj.deg B.obj.deg ?_ ?_
  · exact congrArg (fun h : A ⟶ C => h.hom.toAlgHom) ha
  · exact congrArg (fun h : B ⟶ C => h.hom.toAlgHom) hb

variable {A' B' : CommDGAlgCat.{v} k}

/-- The linear map `a ⊗ b ↦ f a ⊗ g b`. -/
noncomputable def tensorMapLinear (f : A ⟶ A') (g : B ⟶ B') :
    TensorCarrier A B →ₗ[k] TensorCarrier A' B' :=
  (GradedTensorProduct.of k A'.obj.deg B'.obj.deg).toLinearMap ∘ₗ
    TensorProduct.map f.hom.toAlgHom.toLinearMap g.hom.toAlgHom.toLinearMap ∘ₗ
    (GradedTensorProduct.of k A.obj.deg B.obj.deg).symm.toLinearMap

theorem tensorMapLinear_tm (f : A ⟶ A') (g : B ⟶ B') (a : A.obj.carrier) (b : B.obj.carrier) :
    tensorMapLinear f g (tm a b) = tm (f.hom.toAlgHom a) (g.hom.toAlgHom b) :=
  rfl

theorem tensorMapLinear_mul (f : A ⟶ A') (g : B ⟶ B') (x y : TensorCarrier A B) :
    tensorMapLinear f g (x * y) = tensorMapLinear f g x * tensorMapLinear f g y := by
  induction x using tensor_induction with
  | h0 => rw [zero_mul, map_zero, zero_mul]
  | hadd x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add, add_mul]
  | h i j a b ha hb =>
    induction y using tensor_induction with
    | h0 => rw [mul_zero, map_zero, mul_zero]
    | hadd y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add, mul_add]
    | h p q a' b' ha' hb' =>
      rw [tm_mul a b' hb ha', map_zsmul, tensorMapLinear_tm, tensorMapLinear_tm,
        tensorMapLinear_tm, map_mul, map_mul,
        tm_mul _ _ (g.hom.map_mem hb) (f.hom.map_mem ha')]

theorem tensorMapLinear_one (f : A ⟶ A') (g : B ⟶ B') : tensorMapLinear f g 1 = 1 := by
  rw [tm_one, tensorMapLinear_tm, map_one, map_one, tm_one]

theorem tensorMapLinear_mem (f : A ⟶ A') (g : B ⟶ B') {n : ℤ} {x : TensorCarrier A B}
    (hx : x ∈ tensorDeg A B n) : tensorMapLinear f g x ∈ tensorDeg A' B' n := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  | mem x hx =>
    obtain ⟨i, j, a, b, rfl, ha, hb, rfl⟩ := hx
    rw [tensorMapLinear_tm]
    exact tm_mem (f.hom.map_mem ha) (g.hom.map_mem hb)

theorem tensorMapLinear_d (f : A ⟶ A') (g : B ⟶ B') (x : TensorCarrier A B) :
    tensorMapLinear f g (tensorD A B x) = tensorD A' B' (tensorMapLinear f g x) := by
  induction x using tensor_induction with
  | h0 => rw [map_zero, map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | h i j a b ha hb =>
    rw [tensorD_tm b ha, map_add, map_zsmul, tensorMapLinear_tm, tensorMapLinear_tm,
      tensorMapLinear_tm, tensorD_tm _ (f.hom.map_mem ha), f.hom.map_d, g.hom.map_d]

/-- The map induced by two maps, as a map of dg algebras. -/
noncomputable def tensorMapHom (f : A ⟶ A') (g : B ⟶ B') :
    DGAlgCat.Hom (tensor A B).obj (tensor A' B').obj where
  toAlgHom := AlgHom.ofLinearMap (A := TensorCarrier A B) (B := TensorCarrier A' B')
    (tensorMapLinear f g) (tensorMapLinear_one f g) (tensorMapLinear_mul f g)
  map_mem hx := tensorMapLinear_mem f g hx
  map_d := tensorMapLinear_d f g

/-- The map `a ⊗ b ↦ f a ⊗ g b` of tensor products induced by two maps. -/
noncomputable def tensorMap (f : A ⟶ A') (g : B ⟶ B') : tensor A B ⟶ tensor A' B' :=
  ObjectProperty.homMk (tensorMapHom f g)

theorem tensorLeft_tensorMap (f : A ⟶ A') (g : B ⟶ B') :
    tensorLeft A B ≫ tensorMap f g = f ≫ tensorLeft A' B' := by
  refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun a => ?_))
  show tensorMapLinear f g (tm a 1) = tm (f.hom.toAlgHom a) 1
  rw [tensorMapLinear_tm, map_one]

theorem tensorRight_tensorMap (f : A ⟶ A') (g : B ⟶ B') :
    tensorRight A B ≫ tensorMap f g = g ≫ tensorRight A' B' := by
  refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun b => ?_))
  show tensorMapLinear f g (tm 1 b) = tm 1 (g.hom.toAlgHom b)
  rw [tensorMapLinear_tm, map_one]

@[simp]
theorem tensorMap_id : tensorMap (𝟙 A) (𝟙 B) = 𝟙 (tensor A B) :=
  tensor_hom_ext (by simp [tensorLeft_tensorMap]) (by simp [tensorRight_tensorMap])

theorem tensorMap_comp {A'' B'' : CommDGAlgCat.{v} k} (f : A ⟶ A') (g : B ⟶ B') (f' : A' ⟶ A'')
    (g' : B' ⟶ B'') : tensorMap (f ≫ f') (g ≫ g') = tensorMap f g ≫ tensorMap f' g' :=
  tensor_hom_ext
    (by simp [tensorLeft_tensorMap, reassoc_of% tensorLeft_tensorMap])
    (by simp [tensorRight_tensorMap, reassoc_of% tensorRight_tensorMap])

end CommDGAlgCat
