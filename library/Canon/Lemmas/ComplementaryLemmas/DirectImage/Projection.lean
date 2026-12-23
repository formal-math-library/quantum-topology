import Canon.Lemmas.ComplementaryLemmas.DirectImage.Identity

/-!
# The direct image along a projection

The direct image of a module along a projection `X × Y → X` of smooth affine schemes is, in degree
zero, the quotient of the module by the images of the transposes of the vector fields on `Y`
(`directImageProjIso`). The operators on `X` act on the quotient as operators on `X × Y`. If `Y` has
coordinates and the volume form is constant in them, these are the images of the `∂/∂y_j`
(`verticalPart_eq_span`).
-/

noncomputable section

open CategoryTheory MulOpposite TensorProduct

universe u

namespace ComplementaryLemmas.DirectImage

section extend

variable {k A B : Type*} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- An operator from the functions on `X` to the functions on `X × Y` extends to the functions on
`X × Y`, with the functions on `Y` as constants. -/
def extendOp : (A →ₗ[k] A ⊗[k] B) →ₗ[k] Module.End k (A ⊗[k] B) where
  toFun T := LinearMap.mul' k (A ⊗[k] B) ∘ₗ
    TensorProduct.map T (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).toLinearMap
  map_add' S T := by rw [TensorProduct.map_add_left, LinearMap.comp_add]
  map_smul' c T := by rw [TensorProduct.map_smul_left, LinearMap.comp_smul]; rfl

theorem extendOp_tmul (T : A →ₗ[k] A ⊗[k] B) (a : A) (b : B) :
    extendOp T (a ⊗ₜ b) = T a * 1 ⊗ₜ b := rfl

theorem extendOp_smul (c : A ⊗[k] B) (T : A →ₗ[k] A ⊗[k] B) :
    extendOp (c • T) = c • extendOp T :=
  TensorProduct.ext' fun a b => mul_assoc c (T a) (1 ⊗ₜ b)

/-- The commutator of an extension with a product of functions. -/
theorem diffOpCommutator_extendOp (T : A →ₗ[k] A ⊗[k] B) (a : A) (b : B) :
    Algebra.diffOpCommutator (AlgHom.id k (A ⊗[k] B)) (extendOp T) (a ⊗ₜ b) =
      (1 ⊗ₜ b : A ⊗[k] B) • extendOp
        (Algebra.diffOpCommutator Algebra.TensorProduct.includeLeft T a) :=
  TensorProduct.ext' fun a' b' => by
    have h1 : (1 ⊗ₜ (b * b') : A ⊗[k] B) = 1 ⊗ₜ b * 1 ⊗ₜ b' := by simp
    have h2 : (a ⊗ₜ b : A ⊗[k] B) = a ⊗ₜ 1 * 1 ⊗ₜ b := by simp
    simp only [Algebra.diffOpCommutator, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.smul_apply, AlgHom.id_apply,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.includeLeft_apply, smul_eq_mul,
      extendOp_tmul]
    rw [h1, h2]
    ring

theorem extendOp_mem_diffOpOrderLT (n : ℕ) : ∀ T ∈
    Algebra.diffOpOrderLT (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B) n,
      extendOp T ∈ Algebra.diffOpOrderLT (AlgHom.id k (A ⊗[k] B)) n := by
  induction n with
  | zero =>
    intro T hT
    rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot] at hT ⊢
    rw [hT, map_zero]
  | succ n ih =>
    intro T hT
    refine (Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun c => ?_
    induction c using TensorProduct.induction_on with
    | zero =>
      have h1 : Algebra.diffOpCommutator (AlgHom.id k (A ⊗[k] B)) (extendOp T) 0 = 0 :=
        LinearMap.ext fun x => by simp [Algebra.diffOpCommutator]
      rw [h1]
      exact zero_mem _
    | tmul a b =>
      rw [diffOpCommutator_extendOp]
      exact Submodule.smul_mem _ _ (ih _ ((Algebra.mem_diffOpOrderLT_succ _ _ _).1 hT a))
    | add c d hc hd =>
      convert add_mem hc hd using 1
      refine LinearMap.ext fun x => ?_
      simp only [Algebra.diffOpCommutator, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, LinearMap.add_apply, map_add, add_mul]
      abel

theorem extendOp_mem_diffOp {T : A →ₗ[k] A ⊗[k] B}
    (hT : T ∈ Algebra.diffOpAlong (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B)) :
    extendOp T ∈ Algebra.diffOp k (A ⊗[k] B) := by
  induction hT using Submodule.iSup_induction' with
  | mem n T hT => exact Submodule.mem_iSup_of_mem n (extendOp_mem_diffOpOrderLT n T hT)
  | zero => rw [map_zero]; exact zero_mem _
  | add S T _ _ hS hT => rw [map_add]; exact add_mem hS hT

end extend

section projection

variable {k A B : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- The pullback of functions along the projection `X × Y → X`. -/
abbrev projHom (k A B : Type u) [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] :
    A →ₐ[k] A ⊗[k] B := Algebra.TensorProduct.includeLeft

/-- The extension of an operator along the projection `X × Y → X` to an operator on `X × Y`. -/
def liftOp (T : Algebra.diffOpAlong (projHom k A B)) : Algebra.diffOp k (A ⊗[k] B) :=
  ⟨extendOp T.1, extendOp_mem_diffOp T.2⟩

/-- The pullback of functions along the projection, as a differential operator. -/
def pullOp (k A B : Type u) [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] :
    Algebra.diffOpAlong (projHom k A B) :=
  ⟨(projHom k A B).toLinearMap, Submodule.mem_iSup_of_mem 1 <|
    (Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun b => by
      rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
      exact LinearMap.ext fun a => by simp [Algebra.diffOpCommutator]⟩

theorem liftOp_smul_pullOp (T : Algebra.diffOpAlong (projHom k A B)) :
    liftOp T • pullOp k A B = T :=
  Subtype.ext <| LinearMap.ext fun a => by
    change extendOp T.1 (a ⊗ₜ 1) = T.1 a
    rw [extendOp_tmul]
    exact mul_one (T.1 a)

theorem rTensor_eq_extendOp (Q : Algebra.diffOp k A) :
    LinearMap.rTensor B Q.1 = extendOp (op Q • pullOp k A B).1 :=
  TensorProduct.ext' fun a b => by
    rw [extendOp_tmul, LinearMap.rTensor_tmul]
    change _ = Q.1 a ⊗ₜ 1 * 1 ⊗ₜ b
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

variable (B) in
/-- The operators on `X` act on the functions on `X × Y`. -/
def leftOp : Algebra.diffOp k A →ₐ[k] Algebra.diffOp k (A ⊗[k] B) :=
  AlgHom.codRestrict ((Module.End.rTensorAlgHom k A B).comp (Algebra.diffOp k A).val) _ fun Q => by
    change LinearMap.rTensor B Q.1 ∈ _
    rw [rTensor_eq_extendOp]
    exact extendOp_mem_diffOp (op Q • pullOp k A B).2

theorem leftOp_tmul (Q : Algebra.diffOp k A) (a : A) (b : B) :
    (leftOp B Q).1 (a ⊗ₜ b) = Q.1 a ⊗ₜ b := rfl

/-- Composition with an operator on `X` extends to composition with its extension. -/
theorem liftOp_op_smul (Q : Algebra.diffOp k A) (T : Algebra.diffOpAlong (projHom k A B)) :
    liftOp (op Q • T) = liftOp T * leftOp B Q :=
  Subtype.ext <| TensorProduct.ext' fun _ _ => rfl

variable (A) in
/-- A vector field on `Y` as a vector field on `X × Y`. -/
def vertDer (θ : Derivation k B B) : Derivation k (A ⊗[k] B) (A ⊗[k] B) :=
  Derivation.mk' (LinearMap.lTensor A θ.toLinearMap) fun x y => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => 
      rw [add_mul, map_add, hx, hx', map_add, add_smul, smul_add]
      abel
    | tmul a b =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => 
        rw [mul_add, map_add, hy, hy', map_add, add_smul, smul_add]
        abel
      | tmul a' b' =>
        simp [mul_comm a' a, mul_comm b', TensorProduct.tmul_add]

theorem vertDer_tmul (θ : Derivation k B B) (a : A) (b : B) :
    vertDer A θ (a ⊗ₜ b) = a ⊗ₜ θ b := rfl

variable (k A B) in
/-- The left ideal generated by the vector fields on `Y`. -/
def verticalIdeal :
    Submodule (Algebra.diffOp k (A ⊗[k] B)) (Algebra.diffOp k (A ⊗[k] B)) :=
  Submodule.span _ (Set.range fun θ : Derivation k B B => derOp (vertDer A θ))

/-- Extending an operator and composing it with a vector field commute modulo the vector fields
on `Y`. -/
theorem derOp_mul_liftOp_sub_mem [Algebra.FormallySmooth k B] [Algebra.FiniteType k B]
    (θ : Derivation k (A ⊗[k] B) (A ⊗[k] B)) (T : Algebra.diffOpAlong (projHom k A B)) :
    derOp θ * liftOp T - liftOp (derOp θ • T) ∈ verticalIdeal k A B := by
  obtain ⟨n, x, d, hd⟩ := exists_derivation_generators_module k B
  let := Algebra.TensorProduct.rightAlgebra (R := k) (A := A) (B := B)
  have h1 (b : B) : θ (1 ⊗ₜ b) = ∑ i, θ (1 ⊗ₜ x i) * 1 ⊗ₜ d i b := by
    refine (hd (θ.compAlgebraMap B) b).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Algebra.smul_def, mul_comm]
    rfl
  have h2 : derOp θ * liftOp T - liftOp (derOp θ • T) =
      ∑ i, (funOp k (θ (1 ⊗ₜ x i)) * liftOp T) • derOp (vertDer A (d i)) := by
    refine Subtype.ext (TensorProduct.ext' fun a b => ?_)
    change θ (T.1 a * 1 ⊗ₜ b) - θ (T.1 a) * 1 ⊗ₜ b = (Subalgebra.val _ (∑ i,
      (funOp k (θ (1 ⊗ₜ x i)) * liftOp T) • derOp (vertDer A (d i)))) (a ⊗ₜ b)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (1 ⊗ₜ b), add_sub_cancel_right, h1,
      Finset.mul_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = θ (1 ⊗ₜ x i) * (T.1 a * 1 ⊗ₜ d i b)
    rw [mul_left_comm]
  rw [h2]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨d i, rfl⟩)

variable [CharZero k] [Algebra.FormallySmooth k A] [Algebra.FiniteType k A]
  [Algebra.FormallySmooth k B] [Algebra.FiniteType k B]

/-- Extending an operator and composing it with an operator on `X × Y` commute modulo the vector
fields on `Y`. -/
theorem mul_liftOp_sub_mem (P : Algebra.diffOp k (A ⊗[k] B))
    (T : Algebra.diffOpAlong (projHom k A B)) :
    P * liftOp T - liftOp (P • T) ∈ verticalIdeal k A B := by
  have : Algebra.FormallySmooth k (A ⊗[k] B) := .comp k A (A ⊗[k] B)
  have h0 : Algebra.FiniteType A (A ⊗[k] B) := inferInstance
  have : Algebra.FiniteType k (A ⊗[k] B) := .trans ‹_› h0
  have h1 (S T : Algebra.diffOpAlong (projHom k A B)) : liftOp (S + T) = liftOp S + liftOp T :=
    Subtype.ext (map_add extendOp S.1 T.1)
  have h2 (c : A ⊗[k] B) (T : Algebra.diffOpAlong (projHom k A B)) :
      liftOp (funOp k c • T) = funOp k c * liftOp T := Subtype.ext (extendOp_smul c T.1)
  induction P using diffOp_induction with
  | one =>
    convert zero_mem (verticalIdeal k A B) using 1
    rw [one_mul, one_smul]
    exact sub_self (liftOp T)
  | add P Q hP hQ =>
    convert add_mem hP hQ using 1
    rw [add_mul, add_smul, h1]
    abel
  | fun_mul c P hP =>
    convert Submodule.smul_mem _ (funOp k c) hP using 1
    rw [mul_smul, h2, mul_assoc]
    exact (mul_sub (funOp k c) (P * liftOp T) (liftOp (P • T))).symm
  | der_mul θ P hP =>
    have h3 := mul_sub (derOp θ) (P * liftOp T) (liftOp (P • T))
    convert add_mem (Submodule.smul_mem _ (derOp θ) hP)
      (derOp_mul_liftOp_sub_mem θ (P • T)) using 1
    rw [mul_smul, smul_eq_mul, h3, mul_assoc]
    abel

end projection

section image

variable {k A B : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  (V : ModuleCat.{u} (Algebra.diffOp k (A ⊗[k] B))) (s : Algebra.SideChange k (A ⊗[k] B))
  (t : Algebra.SideChange k A)

/-- A module on `X × Y` as a module over the operators on `X`. -/
abbrev baseModule : ModuleCat.{u} (Algebra.diffOp k A) :=
  (ModuleCat.restrictScalars (leftOp B : Algebra.diffOp k A →ₐ[k] _).toRingHom).obj V

/-- An element of a module on `X × Y` as an element of the module over the operators on `X`. -/
def baseMk : V →+ baseModule V := AddMonoidHom.id V

variable {V} in
theorem smul_baseMk (Q : Algebra.diffOp k A) (v : V) :
    Q • baseMk V v = baseMk V (leftOp B Q • v) := rfl

/-- The part of a module on `X × Y` which is spanned by the images of the transposes of the vector
fields on `Y`. -/
def verticalPart : Submodule (Algebra.diffOp k A) (baseModule V) :=
  Submodule.span _ (Set.range fun x : Derivation k B B × V =>
    baseMk V (s.adjoint (op (derOp (vertDer A x.1))) • x.2))

variable {V s} in
theorem adjoint_smul_mem_verticalPart {P : Algebra.diffOp k (A ⊗[k] B)}
    (hP : P ∈ verticalIdeal k A B) (v : V) :
    baseMk V (s.adjoint (op P) • v) ∈ verticalPart V s := by
  induction hP using Submodule.span_induction generalizing v with
  | mem P hP =>
    obtain ⟨θ, rfl⟩ := hP
    exact Submodule.subset_span ⟨(θ, v), rfl⟩
  | zero =>
    rw [op_zero, map_zero, zero_smul, map_zero]
    exact zero_mem _
  | add P Q _ _ hP hQ =>
    rw [MulOpposite.op_add, map_add, add_smul, map_add]
    exact add_mem (hP v) (hQ v)
  | smul Q P _ hP =>
    rw [smul_eq_mul, op_mul, map_mul, mul_smul]
    exact hP _

/-- If every vector field on `Y` is a combination of `∂_j`, and the transpose of `∂_j` is `-∂_j`,
the vertical part is spanned by the images of the `∂_j`. -/
theorem verticalPart_eq_span {κ : Type*} [Fintype κ] {y : κ → B} {d : κ → Derivation k B B}
    (hd : ∀ (θ : Derivation k B B) (b : B), θ b = ∑ j, θ (y j) * d j b)
    (hs : ∀ j, s.adjoint (op (derOp (vertDer A (d j)))) = -derOp (vertDer A (d j))) :
    verticalPart V s = Submodule.span _ (Set.range fun x : κ × V =>
      baseMk V (derOp (vertDer A (d x.1)) • x.2)) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨⟨θ, v⟩, rfl⟩
    have h1 : derOp (vertDer A θ) = ∑ j, funOp k (1 ⊗ₜ θ (y j)) * derOp (vertDer A (d j)) := by
      refine Subtype.ext (TensorProduct.ext' fun a b => ?_)
      change a ⊗ₜ θ b = (Algebra.diffOp k (A ⊗[k] B)).val
        (∑ j, funOp k (1 ⊗ₜ θ (y j)) * derOp (vertDer A (d j))) (a ⊗ₜ b)
      rw [hd, map_sum, LinearMap.sum_apply, tmul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change _ = (1 ⊗ₜ θ (y j) * a ⊗ₜ d j b : A ⊗[k] B)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    change baseMk V (s.adjoint (op (derOp (vertDer A θ))) • v) ∈ _
    rw [h1, Finset.op_sum, map_sum, Finset.sum_smul, map_sum]
    refine sum_mem fun j _ => Submodule.subset_span ⟨(j, -(s.adjoint (op (funOp k (1 ⊗ₜ θ (y j)))) •
      v)), ?_⟩
    rw [op_mul, map_mul, hs, mul_smul]
    exact congrArg (baseMk V) ((smul_neg _ _).trans (neg_smul _ _).symm)
  · rintro _ ⟨⟨j, v⟩, rfl⟩
    refine Submodule.subset_span ⟨(d j, -v), ?_⟩
    change baseMk V (s.adjoint (op (derOp (vertDer A (d j)))) • -v) = _
    rw [hs]
    exact congrArg (baseMk V) (neg_smul_neg _ v)

variable {s t} in
/-- The transpose of the extension of `T` applied to `v`, modulo the vertical part. -/
def transposeMk : Algebra.TransferLeft s t (projHom k A B) →+ V →+
    baseModule V ⧸ verticalPart V s :=
  AddMonoidHom.mk' (fun T => AddMonoidHom.mk'
      (fun v => (verticalPart V s).mkQ (baseMk V (s.adjoint (op (liftOp ⟨T.1, T.2⟩)) • v)))
      fun v w => by rw [smul_add, map_add, map_add])
    fun S T => AddMonoidHom.ext fun v => by
      have h1 : liftOp ⟨(S + T).1, (S + T).2⟩ = liftOp ⟨S.1, S.2⟩ + liftOp ⟨T.1, T.2⟩ :=
        Subtype.ext (map_add extendOp S.1 T.1)
      change (verticalPart V s).mkQ
          (baseMk V (s.adjoint (op (liftOp ⟨(S + T).1, (S + T).2⟩)) • v)) =
        (verticalPart V s).mkQ (baseMk V (s.adjoint (op (liftOp ⟨S.1, S.2⟩)) • v)) +
          (verticalPart V s).mkQ (baseMk V (s.adjoint (op (liftOp ⟨T.1, T.2⟩)) • v))
      rw [h1, MulOpposite.op_add, map_add, add_smul, map_add, map_add]

variable {V s t} in
theorem transposeMk_smul (h : ∀ Q, s.adjoint (op (leftOp B Q)) = leftOp B (t.adjoint (op Q)))
    (Q : Algebra.diffOp k A) (T : Algebra.TransferLeft s t (projHom k A B)) (v : V) :
    transposeMk V (Q • T) v = Q • transposeMk V T v := by
  have h1 : liftOp ⟨(Q • T).1, (Q • T).2⟩ =
      liftOp ⟨T.1, T.2⟩ * leftOp B (t.adjoint.symm Q).unop := liftOp_op_smul _ _
  change (verticalPart V s).mkQ (baseMk V (s.adjoint (op (liftOp ⟨(Q • T).1, (Q • T).2⟩)) • v)) =
    (verticalPart V s).mkQ (baseMk V (leftOp B Q • s.adjoint (op (liftOp ⟨T.1, T.2⟩)) • v))
  rw [h1, op_mul, map_mul, h, op_unop, AlgEquiv.apply_symm_apply, mul_smul]

variable {V s t} in
theorem transposeMk_op_smul [CharZero k] [Algebra.FormallySmooth k A] [Algebra.FiniteType k A]
    [Algebra.FormallySmooth k B] [Algebra.FiniteType k B] (P : Algebra.diffOp k (A ⊗[k] B))
    (T : Algebra.TransferLeft s t (projHom k A B)) (v : V) :
    transposeMk V (op P • T) v = transposeMk V T (P • v) := by
  let T' : Algebra.diffOpAlong (projHom k A B) := ⟨T.1, T.2⟩
  have h1 := mul_liftOp_sub_mem (s.adjoint (op P)) T'
  have h2 : s.adjoint (op (liftOp T')) * P = s.adjoint (op (liftOp (s.adjoint (op P) • T'))) +
      s.adjoint (op (s.adjoint (op P) * liftOp T' - liftOp (s.adjoint (op P) • T'))) := by
    have h3 := add_sub_cancel (liftOp (s.adjoint (op P) • T')) (s.adjoint (op P) * liftOp T')
    rw [← map_add, ← MulOpposite.op_add, h3, op_mul, map_mul, s.adjoint_adjoint]
  change (verticalPart V s).mkQ (baseMk V (s.adjoint (op (liftOp (s.adjoint (op P) • T'))) • v)) =
    (verticalPart V s).mkQ (baseMk V (s.adjoint (op (liftOp T')) • P • v))
  rw [← mul_smul, h2, add_smul, map_add, map_add, left_eq_add]
  exact (Submodule.Quotient.mk_eq_zero _).2 (adjoint_smul_mem_verticalPart h1 v)

/-- The pullback of functions as an element of the transfer bimodule. -/
def transferPull : Algebra.TransferLeft s t (projHom k A B) := pullOp k A B

theorem op_smul_transferPull (T : Algebra.TransferLeft s t (projHom k A B)) :
    op (s.adjoint (op (liftOp ⟨T.1, T.2⟩))) • transferPull s t = T := by
  refine Eq.trans ?_ (liftOp_smul_pullOp ⟨T.1, T.2⟩)
  exact congrArg (· • pullOp k A B) (s.adjoint_adjoint _)

variable {s t} (h : ∀ Q, s.adjoint (op (leftOp B Q)) = leftOp B (t.adjoint (op Q)))

include h in
theorem smul_transferPull (Q : Algebra.diffOp k A) :
    Q • transferPull s t = op (leftOp B Q) • transferPull s t := by
  have h1 : t.adjoint.symm Q = op (t.adjoint (op Q)) := by
    rw [AlgEquiv.symm_apply_eq, t.adjoint_adjoint]
  change t.adjoint.symm Q • pullOp k A B = s.adjoint (op (leftOp B Q)) • pullOp k A B
  rw [h1, h]
  rfl

/-- The map from a module on `X × Y` to its direct image. -/
def toDirectImage :
    baseModule V →ₗ[Algebra.diffOp k A] (Algebra.directImage s t (projHom k A B)).obj V where
  toFun v := balancedMk (transferPull s t) (show V from v)
  map_add' v w := balancedMk_add _ (show V from v) (show V from w)
  map_smul' Q v := (balancedMk_smul _ _ (show V from v)).trans
    (congrArg (balancedMk · (show V from v)) (smul_transferPull h Q).symm)

theorem balancedMk_eq_toDirectImage (T : Algebra.TransferLeft s t (projHom k A B)) (v : V) :
    balancedMk (E := Algebra.diffOp k A) T v =
      toDirectImage V h (baseMk V (s.adjoint (op (liftOp ⟨T.1, T.2⟩)) • v)) :=
  (congrArg (balancedMk · v) (op_smul_transferPull s t T).symm).trans (balancedMk_smul _ _ v).symm

theorem verticalPart_le_ker : verticalPart V s ≤ LinearMap.ker (toDirectImage V h) :=
  Submodule.span_le.2 <| by
    rintro _ ⟨⟨θ, v⟩, rfl⟩
    have h1 : op (s.adjoint (op (derOp (vertDer A θ)))) • transferPull s t = 0 := by
      change s.adjoint (op (s.adjoint (op (derOp (vertDer A θ))))) • pullOp k A B = 0
      rw [s.adjoint_adjoint]
      refine Subtype.ext (LinearMap.ext fun a => ?_)
      change (a ⊗ₜ θ 1 : A ⊗[k] B) = 0
      rw [Derivation.map_one_eq_zero, tmul_zero]
    exact (balancedMk_smul _ _ v).trans ((congrArg (balancedMk · v) h1).trans (zero_balancedMk v))

theorem transposeMk_transferPull (v : V) :
    transposeMk V (transferPull s t) v = (verticalPart V s).mkQ (baseMk V v) := by
  have h1 : liftOp (pullOp k A B) = 1 := Subtype.ext <| TensorProduct.ext' fun a b => by
    change (a ⊗ₜ 1 * 1 ⊗ₜ b : A ⊗[k] B) = a ⊗ₜ b
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  change (verticalPart V s).mkQ (baseMk V (s.adjoint (op (liftOp (pullOp k A B))) • v)) = _
  rw [h1, op_one, map_one, one_smul]

variable [CharZero k] [Algebra.FormallySmooth k A] [Algebra.FiniteType k A]
  [Algebra.FormallySmooth k B] [Algebra.FiniteType k B]

/-- **The direct image along a projection `X × Y → X`** is, in degree zero, the quotient of the
module by the images of the transposes of the vector fields on `Y`. -/
def directImageProjIso : (Algebra.directImage s t (projHom k A B)).obj V ≅
    ModuleCat.of (Algebra.diffOp k A) (baseModule V ⧸ verticalPart V s) :=
  LinearEquiv.toModuleIso <| LinearEquiv.ofLinearMap
    (balancedLift (M := V) (transposeMk V) (transposeMk_smul h) transposeMk_op_smul)
    ((verticalPart V s).liftQ (toDirectImage V h) (verticalPart_le_ker V h))
    (Submodule.linearMap_qext _ (LinearMap.ext fun v => transposeMk_transferPull (t := t) V v))
    (LinearMap.ext fun x => by
      induction x using balanced_induction with
      | zero => exact map_zero _
      | mk T v => exact (balancedMk_eq_toDirectImage V h T v).symm
      | add x y hx hy => exact (map_add _ x y).trans (congrArg₂ (· + ·) hx hy))

end image

end ComplementaryLemmas.DirectImage
