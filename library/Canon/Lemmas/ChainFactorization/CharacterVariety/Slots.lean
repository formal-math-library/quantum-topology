import Canon.ChainFactorization.MatrixGenerators

/-!
# Matrices on the factors of a triple tensor product

For modules `U`, `V`, `W`, an endomorphism of two of them acts on `(U ⊗ V) ⊗ W`, and so does an
endomorphism of one of them; matrices with entries in an algebra `B` do the same. Endomorphisms
of different factors commute, and so does a scalar matrix with a matrix of another factor.

A linear map `F : U → U'` intertwines a matrix on `U` with one on `U'` when both products with
`F` agree; intertwined matrices are closed under products and tensor with scalars.

## Main definitions

* `ChainFactorization.Slot.p12`, `p13`, `p23`, `s1`, `s2`, `s3`: the factors.
* `ChainFactorization.Slot.mat`: a matrix along such a map.
* `ChainFactorization.EndIntertwines`: intertwining of matrices.
-/

open TensorProduct

noncomputable section

namespace ChainFactorization

namespace Slot

variable (k : Type*) [CommRing k] (U V W : Type*) [AddCommGroup U] [Module k U] [AddCommGroup V]
  [Module k V] [AddCommGroup W] [Module k W]

/-- The first two factors. -/
def p12 : Module.End k (U ⊗[k] V) →ₐ[k] Module.End k ((U ⊗[k] V) ⊗[k] W) :=
  Module.End.rTensorAlgHom k (U ⊗[k] V) W

/-- The exchange of the last two factors. -/
def exchangeLast : (U ⊗[k] W) ⊗[k] V ≃ₗ[k] (U ⊗[k] V) ⊗[k] W :=
  TensorProduct.assoc k U W V ≪≫ₗ LinearEquiv.lTensor U (TensorProduct.comm k W V) ≪≫ₗ
    (TensorProduct.assoc k U V W).symm

/-- The outer two factors. -/
def p13 : Module.End k (U ⊗[k] W) →ₐ[k] Module.End k ((U ⊗[k] V) ⊗[k] W) :=
  (exchangeLast k U V W).conjAlgEquiv k |>.toAlgHom.comp
    (Module.End.rTensorAlgHom k (U ⊗[k] W) V)

/-- The last two factors. -/
def p23 : Module.End k (V ⊗[k] W) →ₐ[k] Module.End k ((U ⊗[k] V) ⊗[k] W) :=
  (TensorProduct.assoc k U V W).symm.conjAlgEquiv k |>.toAlgHom.comp
    (Module.End.lTensorAlgHom k (V ⊗[k] W) U)

/-- The first factor. -/
def s1 : Module.End k U →ₐ[k] Module.End k ((U ⊗[k] V) ⊗[k] W) :=
  (p12 k U V W).comp (Module.End.rTensorAlgHom k U V)

/-- The middle factor. -/
def s2 : Module.End k V →ₐ[k] Module.End k ((U ⊗[k] V) ⊗[k] W) :=
  (p12 k U V W).comp (Module.End.lTensorAlgHom k V U)

/-- The last factor. -/
def s3 : Module.End k W →ₐ[k] Module.End k ((U ⊗[k] V) ⊗[k] W) :=
  Module.End.lTensorAlgHom k W (U ⊗[k] V)

variable {k U V W}

@[simp]
theorem p12_tmul (f : Module.End k (U ⊗[k] V)) (u : U) (v : V) (w : W) :
    p12 k U V W f ((u ⊗ₜ v) ⊗ₜ w) = f (u ⊗ₜ v) ⊗ₜ w := rfl

@[simp]
theorem p13_map_tmul (f : Module.End k U) (g : Module.End k W) (u : U) (v : V) (w : W) :
    p13 k U V W (TensorProduct.map f g) ((u ⊗ₜ v) ⊗ₜ w) = (f u ⊗ₜ v) ⊗ₜ g w := rfl

@[simp]
theorem p23_map_tmul (f : Module.End k V) (g : Module.End k W) (u : U) (v : V) (w : W) :
    p23 k U V W (TensorProduct.map f g) ((u ⊗ₜ v) ⊗ₜ w) = (u ⊗ₜ f v) ⊗ₜ g w := rfl

/-- The first factor inside the outer two. -/
theorem p13_rTensor :
    (p13 k U V W).comp (Module.End.rTensorAlgHom k U W) = s1 k U V W := by
  ext f u v w; rfl

/-- The last factor inside the outer two. -/
theorem p13_lTensor :
    (p13 k U V W).comp (Module.End.lTensorAlgHom k W U) = s3 k U V W := by
  ext f u v w; rfl

/-- The middle factor inside the last two. -/
theorem p23_rTensor :
    (p23 k U V W).comp (Module.End.rTensorAlgHom k V W) = s2 k U V W := by
  ext f u v w; rfl

/-- The last factor inside the last two. -/
theorem p23_lTensor :
    (p23 k U V W).comp (Module.End.lTensorAlgHom k W V) = s3 k U V W := by
  ext f u v w; rfl

/-- The first factor commutes with the last two. -/
theorem commute_s1_p23 (a : Module.End k U) (t : Module.End k (V ⊗[k] W)) :
    Commute (s1 k U V W a) (p23 k U V W t) := by
  refine TensorProduct.ext_threefold fun u v w => ?_
  change s1 k U V W a (p23 k U V W t ((u ⊗ₜ v) ⊗ₜ w)) =
    (TensorProduct.assoc k U V W).symm (a u ⊗ₜ t (v ⊗ₜ w))
  change s1 k U V W a ((TensorProduct.assoc k U V W).symm (u ⊗ₜ t (v ⊗ₜ w))) = _
  generalize t (v ⊗ₜ w) = x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v w => rfl
  | add x y hx hy => simp [TensorProduct.tmul_add, hx, hy]

/-- The middle factor commutes with the outer two. -/
theorem commute_s2_p13 (b : Module.End k V) (t : Module.End k (U ⊗[k] W)) :
    Commute (s2 k U V W b) (p13 k U V W t) := by
  refine TensorProduct.ext_threefold fun u v w => ?_
  change s2 k U V W b (exchangeLast k U V W (t (u ⊗ₜ w) ⊗ₜ v)) =
    exchangeLast k U V W (t (u ⊗ₜ w) ⊗ₜ b v)
  generalize t (u ⊗ₜ w) = x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u w => rfl
  | add x y hx hy => simp [TensorProduct.add_tmul, hx, hy]

/-- The last factor commutes with the first two. -/
theorem commute_s3_p12 (c : Module.End k W) (t : Module.End k (U ⊗[k] V)) :
    Commute (s3 k U V W c) (p12 k U V W t) :=
  TensorProduct.ext_threefold fun _ _ _ => rfl

variable {E E' : Type*} [AddCommGroup E] [Module k E] [AddCommGroup E'] [Module k E'] {F : Type*}
  [AddCommGroup F] [Module k F] {B : Type*} [Ring B] [Algebra k B]

variable (B) in
/-- A matrix along a map of endomorphism algebras. -/
def mat (p : Module.End k E →ₐ[k] Module.End k F) :
    Module.End k E ⊗[k] B →ₐ[k] Module.End k F ⊗[k] B :=
  Algebra.TensorProduct.map p (AlgHom.id k B)

variable (B) in
/-- A scalar matrix. -/
abbrev sc : Module.End k E →ₐ[k] Module.End k E ⊗[k] B :=
  Algebra.TensorProduct.includeLeft

/-- A matrix along a scalar matrix. -/
@[simp]
theorem mat_sc (p : Module.End k E →ₐ[k] Module.End k F) (t : Module.End k E) :
    mat B p (sc B t) = sc B (p t) := by
  simp [mat]

/-- Matrices along composites. -/
theorem mat_mat (p : Module.End k E' →ₐ[k] Module.End k F)
    (r : Module.End k E →ₐ[k] Module.End k E') (m : Module.End k E ⊗[k] B) :
    mat B p (mat B r m) = mat B (p.comp r) m := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul e b => rfl
  | add x y hx hy => simp [hx, hy]

/-- A scalar matrix commutes with the matrices of the factors with which it commutes. -/
theorem commute_sc_mat {t : Module.End k F} {p : Module.End k E →ₐ[k] Module.End k F}
    (h : ∀ e, Commute t (p e)) (m : Module.End k E ⊗[k] B) : Commute (sc B t) (mat B p m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul e b =>
    show _ * _ = _ * _
    simp [mat, Algebra.TensorProduct.tmul_mul_tmul, (h e).eq]
  | add x y hx hy => rw [map_add]; exact hx.add_right hy

end Slot

section EndIntertwines

variable {k : Type*} [CommRing k] {U U' : Type*} [AddCommGroup U] [Module k U] [AddCommGroup U']
  [Module k U'] {B : Type*} [Ring B] [Algebra k B]

variable (B) in
/-- The product of `F` with a matrix on its source. -/
def afterMap (F : U →ₗ[k] U') : Module.End k U ⊗[k] B →ₗ[k] (U →ₗ[k] U') ⊗[k] B :=
  TensorProduct.map (LinearMap.compRight k F (M := U)) LinearMap.id

variable (B) in
/-- The product of a matrix on the target of `F` with `F`. -/
def beforeMap (F : U →ₗ[k] U') : Module.End k U' ⊗[k] B →ₗ[k] (U →ₗ[k] U') ⊗[k] B :=
  TensorProduct.map (LinearMap.lcomp k U' F) LinearMap.id

/-- `F m = m' F`. -/
def EndIntertwines (F : U →ₗ[k] U') (m : Module.End k U ⊗[k] B) (m' : Module.End k U' ⊗[k] B) :
    Prop :=
  afterMap B F m = beforeMap B F m'

/-- The product of maps, with entries. -/
def mapMul : (U →ₗ[k] U') ⊗[k] B →ₗ[k] Module.End k U ⊗[k] B →ₗ[k] (U →ₗ[k] U') ⊗[k] B :=
  TensorProduct.map₂ (LinearMap.llcomp k U U U') (LinearMap.mul k B)

/-- A product with entries from the left. -/
def mapMul' : Module.End k U' ⊗[k] B →ₗ[k] (U →ₗ[k] U') ⊗[k] B →ₗ[k] (U →ₗ[k] U') ⊗[k] B :=
  TensorProduct.map₂ (LinearMap.llcomp k U U' U') (LinearMap.mul k B)

@[simp]
theorem afterMap_tmul (F : U →ₗ[k] U') (e : Module.End k U) (b : B) :
    afterMap B F (e ⊗ₜ b) = (F ∘ₗ e) ⊗ₜ b := rfl

@[simp]
theorem beforeMap_tmul (F : U →ₗ[k] U') (e : Module.End k U') (b : B) :
    beforeMap B F (e ⊗ₜ b) = (e ∘ₗ F) ⊗ₜ b := rfl

@[simp]
theorem mapMul_tmul (e : U →ₗ[k] U') (b : B) (e' : Module.End k U) (b' : B) :
    mapMul (e ⊗ₜ[k] b) (e' ⊗ₜ b') = (e ∘ₗ e') ⊗ₜ (b * b') := rfl

@[simp]
theorem mapMul'_tmul (e : Module.End k U') (b : B) (e' : U →ₗ[k] U') (b' : B) :
    mapMul' (e ⊗ₜ[k] b) (e' ⊗ₜ b') = (e ∘ₗ e') ⊗ₜ (b * b') := rfl

theorem afterMap_mul (F : U →ₗ[k] U') (m n : Module.End k U ⊗[k] B) :
    afterMap B F (m * n) = mapMul (afterMap B F m) n := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul e b =>
    induction n using TensorProduct.induction_on with
    | zero => simp
    | tmul e' b' => simp [LinearMap.comp_assoc, Module.End.mul_eq_comp]
    | add x y hx hy => simp [mul_add, hx, hy]
  | add x y hx hy => simp [add_mul, hx, hy]

theorem beforeMap_mul (F : U →ₗ[k] U') (m n : Module.End k U' ⊗[k] B) :
    beforeMap B F (m * n) = mapMul' m (beforeMap B F n) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul e b =>
    induction n using TensorProduct.induction_on with
    | zero => simp
    | tmul e' b' => simp [LinearMap.comp_assoc, Module.End.mul_eq_comp]
    | add x y hx hy => simp [mul_add, hx, hy]
  | add x y hx hy => simp [add_mul, hx, hy]

theorem mapMul_beforeMap (F : U →ₗ[k] U') (m : Module.End k U' ⊗[k] B)
    (n : Module.End k U ⊗[k] B) :
    mapMul (beforeMap B F m) n = mapMul' m (afterMap B F n) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul e b =>
    induction n using TensorProduct.induction_on with
    | zero => simp
    | tmul e' b' => simp [LinearMap.comp_assoc]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | add x y hx hy => rw [map_add, map_add, LinearMap.add_apply, hx, hy, map_add,
      LinearMap.add_apply]

/-- **Products of intertwined matrices are intertwined.** -/
theorem EndIntertwines.mul {F : U →ₗ[k] U'} {m n : Module.End k U ⊗[k] B}
    {m' n' : Module.End k U' ⊗[k] B} (h : EndIntertwines F m m') (h' : EndIntertwines F n n') :
    EndIntertwines F (m * n) (m' * n') := by
  unfold EndIntertwines at *
  rw [afterMap_mul, h, mapMul_beforeMap, h', ← beforeMap_mul]

/-- Scalar matrices that `F` intertwines. -/
theorem intertwines_sc {F : U →ₗ[k] U'} {a : Module.End k U} {a' : Module.End k U'}
    (h : F ∘ₗ a = a' ∘ₗ F) : EndIntertwines F (Slot.sc B a) (Slot.sc B a') := by
  simp [EndIntertwines, h]

variable (W : Type*) [AddCommGroup W] [Module k W]

/-- Intertwining next to a further factor. -/
theorem EndIntertwines.leftFactor {F : U →ₗ[k] U'} {m : Module.End k U ⊗[k] B}
    {m' : Module.End k U' ⊗[k] B} (h : EndIntertwines F m m') :
    EndIntertwines (F.rTensor W) (leftFactor W m) (leftFactor W m') := by
  let Φ : (U →ₗ[k] U') ⊗[k] B →ₗ[k] (U ⊗[k] W →ₗ[k] U' ⊗[k] W) ⊗[k] B :=
    TensorProduct.map (LinearMap.rTensorHom W) LinearMap.id
  have h₁ : ∀ x : Module.End k U ⊗[k] B,
      afterMap B (F.rTensor W) (ChainFactorization.leftFactor W x) = Φ (afterMap B F x) := fun x =>
    by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul e b => simp [ChainFactorization.leftFactor, Φ, LinearMap.rTensor_comp,
          Module.End.rTensorAlgHom]; rfl
      | add a b ha hb => simp [ha, hb]
  have h₂ : ∀ x : Module.End k U' ⊗[k] B,
      beforeMap B (F.rTensor W) (ChainFactorization.leftFactor W x) = Φ (beforeMap B F x) :=
    fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul e b => simp [ChainFactorization.leftFactor, Φ, LinearMap.rTensor_comp,
          Module.End.rTensorAlgHom]; rfl
      | add a b ha hb => simp [ha, hb]
  unfold EndIntertwines at *
  rw [h₁, h₂, h]

/-- A matrix of a further factor is intertwined with itself. -/
theorem intertwines_rightFactor (F : U →ₗ[k] U') (m : Module.End k W ⊗[k] B) :
    EndIntertwines (F.rTensor W) (rightFactor U m) (rightFactor U' m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp [EndIntertwines]
  | tmul e b =>
    change (F.rTensor W ∘ₗ e.lTensor U) ⊗ₜ[k] b = (e.lTensor U' ∘ₗ F.rTensor W) ⊗ₜ[k] b
    rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
  | add a b ha hb => unfold EndIntertwines at *; simp [ha, hb]

end EndIntertwines

end ChainFactorization

end
