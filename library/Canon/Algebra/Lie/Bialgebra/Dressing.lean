import Canon.Algebra.Lie.Bialgebra.QuasiPoisson


noncomputable section

universe u v w

open TensorProduct

namespace HopfAlgebra

section Contraction

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]

theorem rid_lTensor_eq_lid_rTensor_comm (ξ : Module.Dual R L) (x : L ⊗[R] L) :
    TensorProduct.rid R L (ξ.lTensor L x) =
      TensorProduct.lid R L (ξ.rTensor L (TensorProduct.comm R L L x)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

theorem comm_eq_neg_of_mem_span {t : L ⊗[R] L}
    (ht : t ∈ Submodule.span R {s | ∃ a b : L, s = a ⊗ₜ b - b ⊗ₜ a}) :
    TensorProduct.comm R L L t = -t := by
  induction ht using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨a, b, rfl⟩ := hs
    simp
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, neg_add]
  | smul a x _ hx => rw [map_smul, hx, smul_neg]

def dressingEmbedding (r : L ⊗[R] L) : Module.Dual R L →ₗ[R] L × L where
  toFun ξ := (TensorProduct.lid R L (ξ.rTensor L r), -TensorProduct.rid R L (ξ.lTensor L r))
  map_add' ξ η := by
    simp only [LinearMap.rTensor_add, LinearMap.lTensor_add, LinearMap.add_apply, map_add,
      neg_add, Prod.mk_add_mk]
  map_smul' a ξ := by
    simp only [LinearMap.rTensor_smul, LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul,
      RingHom.id_apply, Prod.smul_mk, smul_neg]

theorem dressingEmbedding_apply (r : L ⊗[R] L) (ξ : Module.Dual R L) :
    dressingEmbedding r ξ =
      (TensorProduct.lid R L (ξ.rTensor L r), -TensorProduct.rid R L (ξ.lTensor L r)) :=
  rfl

theorem dressingEmbedding_add (r r' : L ⊗[R] L) :
    dressingEmbedding (r + r') = dressingEmbedding r + dressingEmbedding r' := by
  ext ξ
  · simp [dressingEmbedding_apply]
  · simp only [dressingEmbedding_apply, LinearMap.add_apply, map_add, Prod.snd_add, neg_add]

theorem dressingEmbedding_tmul (x y : L) (ξ : Module.Dual R L) :
    dressingEmbedding (x ⊗ₜ[R] y) ξ = (ξ x • y, -(ξ y • x)) := by
  simp [dressingEmbedding_apply]

theorem dressingEmbedding_fst_sub_snd {c t : L ⊗[R] L} (hc : TensorProduct.comm R L L c = c)
    (ht : t ∈ Submodule.span R {s | ∃ a b : L, s = a ⊗ₜ b - b ⊗ₜ a}) (ξ : Module.Dual R L) :
    (dressingEmbedding (t + c) ξ).1 - (dressingEmbedding (t + c) ξ).2 =
      (2 : R) • TensorProduct.lid R L (ξ.rTensor L c) := by
  simp only [dressingEmbedding_apply, sub_neg_eq_add, rid_lTensor_eq_lid_rTensor_comm, map_add,
    comm_eq_neg_of_mem_span ht, hc, map_neg, two_smul]
  abel

end Contraction

section Leibniz

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [Bialgebra R H]
  {A : Type w} [CommRing A] [Algebra R A]

theorem lid_rTensor_mul (D : Module.Dual R H)
    (hD : ∀ a b : H, D (a * b) = Coalgebra.counit a * D b + D a * Coalgebra.counit b)
    (x y : H ⊗[R] A) :
    TensorProduct.lid R A (D.rTensor A (x * y)) =
      TensorProduct.lid R A ((Coalgebra.counit (R := R) (A := H)).rTensor A x) *
          TensorProduct.lid R A (D.rTensor A y) +
        TensorProduct.lid R A (D.rTensor A x) *
          TensorProduct.lid R A ((Coalgebra.counit (R := R) (A := H)).rTensor A y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']; ring
  | tmul h a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']; ring
    | tmul k b =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul, hD, smul_mul_smul_comm, add_smul]

theorem coactionField_mul (ρ : A →ₗ[R] H ⊗[R] A) (hmul : ∀ f g, ρ (f * g) = ρ f * ρ g)
    (hcounit : ∀ f,
      TensorProduct.lid R A ((Coalgebra.counit (R := R) (A := H)).rTensor A (ρ f)) = f)
    (D : Module.Dual R H)
    (hD : ∀ a b : H, D (a * b) = Coalgebra.counit a * D b + D a * Coalgebra.counit b) (f g : A) :
    coactionField ρ D (f * g) = f * coactionField ρ D g + coactionField ρ D f * g := by
  simp only [coactionField, LinearMap.mk₂_apply, hmul, lid_rTensor_mul D hD, hcounit]

end Leibniz

variable {R : Type u} [CommRing R] (G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ)

theorem rightInvariantField_mul (X : TangentLieAlgebra R G) (f g : FunctionAlgebra R G) :
    rightInvariantField G X (f * g) =
      f * rightInvariantField G X g + rightInvariantField G X f * g :=
  coactionField_mul _ (fun f g => Bialgebra.comul_mul f g)
    (fun f => by rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul])
    (TangentLieAlgebra.toDual R G X) X.2 f g

theorem leftInvariantField_mul (X : TangentLieAlgebra R G) (f g : FunctionAlgebra R G) :
    leftInvariantField G X (f * g) =
      f * leftInvariantField G X g + leftInvariantField G X f * g := by
  refine coactionField_mul _ (fun f g => ?_) (fun f => ?_) (TangentLieAlgebra.toDual R G X) X.2 f g
  · simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, Bialgebra.comul_mul]
    exact (Algebra.TensorProduct.comm R _ _).map_mul _ _
  · simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    rw [← rid_lTensor_eq_lid_rTensor_comm, Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul,
      one_smul]

theorem counit_rightInvariantField (X : TangentLieAlgebra R G) (h : FunctionAlgebra R G) :
    Coalgebra.counit (R := R) (rightInvariantField G X h) = TangentLieAlgebra.toDual R G X h := by
  have key : ∀ (D : Module.Dual R (FunctionAlgebra R G))
      (x : FunctionAlgebra R G ⊗[R] FunctionAlgebra R G),
      Coalgebra.counit (R := R) (TensorProduct.lid R _ (D.rTensor _ x)) =
        D (TensorProduct.rid R _ ((Coalgebra.counit (R := R)).lTensor _ x)) := by
    intro D x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, smul_eq_mul,
        LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
      ring
    | add x y hx hy => simp only [map_add, hx, hy]
  simp only [rightInvariantField, LinearMap.coe_comp, Function.comp_apply, coactionField,
    LinearMap.mk₂_apply]
  rw [key, Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]

theorem counit_leftInvariantField (X : TangentLieAlgebra R G) (h : FunctionAlgebra R G) :
    Coalgebra.counit (R := R) (leftInvariantField G X h) = TangentLieAlgebra.toDual R G X h := by
  have key : ∀ (D : Module.Dual R (FunctionAlgebra R G))
      (x : FunctionAlgebra R G ⊗[R] FunctionAlgebra R G),
      Coalgebra.counit (R := R) (TensorProduct.lid R _ (D.rTensor _ (TensorProduct.comm R _ _ x))) =
        D (TensorProduct.lid R _ ((Coalgebra.counit (R := R)).rTensor _ x)) := by
    intro D x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.comm_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        map_smul, smul_eq_mul]
      ring
    | add x y hx hy => simp only [map_add, hx, hy]
  simp only [leftInvariantField, LinearMap.coe_comp, Function.comp_apply, coactionField,
    LinearMap.mk₂_apply, LinearEquiv.coe_coe]
  rw [key, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

def dressingField (r : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) :
    Module.Dual R (TangentLieAlgebra R G) →ₗ[R] FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G :=
  rightInvariantField G ∘ₗ LinearMap.fst R _ _ ∘ₗ dressingEmbedding r -
    leftInvariantField G ∘ₗ LinearMap.snd R _ _ ∘ₗ dressingEmbedding r

theorem dressingField_apply (r : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G)
    (ξ : Module.Dual R (TangentLieAlgebra R G)) :
    dressingField G r ξ = rightInvariantField G (dressingEmbedding r ξ).1 -
      leftInvariantField G (dressingEmbedding r ξ).2 :=
  rfl

theorem dressingField_add (r r' : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) :
    dressingField G (r + r') = dressingField G r + dressingField G r' := by
  ext ξ f
  simp only [dressingField_apply, dressingEmbedding_add, Prod.fst_add, Prod.snd_add, map_add,
    LinearMap.add_apply, LinearMap.sub_apply]
  abel

theorem dressingField_zero : dressingField G 0 = 0 := by
  ext ξ f
  simp [dressingField_apply, dressingEmbedding_apply]

theorem dressingField_mul (r : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G)
    (ξ : Module.Dual R (TangentLieAlgebra R G)) (f g : FunctionAlgebra R G) :
    dressingField G r ξ (f * g) = f * dressingField G r ξ g + dressingField G r ξ f * g := by
  simp only [dressingField_apply, LinearMap.sub_apply, rightInvariantField_mul,
    leftInvariantField_mul]
  ring

def dressingAction (c t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G)
    (_hc : LieAlgebra.IsInvariantPairing R c) (_ht : LieAlgebra.IsClassicalTwist R c t) :
    Module.Dual R (TangentLieAlgebra R G) →ₗ[R] Derivation R (FunctionAlgebra R G)
      (FunctionAlgebra R G) where
  toFun ξ := Derivation.mk' (dressingField G (t + c) ξ) fun f g => by
    rw [dressingField_mul, smul_eq_mul, smul_eq_mul, mul_comm (dressingField G (t + c) ξ f) g]
  map_add' ξ η := Derivation.ext fun f => by
    simp only [Derivation.coe_mk', map_add, LinearMap.add_apply, Derivation.add_apply]
  map_smul' a ξ := Derivation.ext fun f => by
    simp only [Derivation.coe_mk', map_smul, LinearMap.smul_apply, Derivation.smul_apply,
      RingHom.id_apply]

theorem coe_dressingAction (c t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G)
    (hc : LieAlgebra.IsInvariantPairing R c) (ht : LieAlgebra.IsClassicalTwist R c t)
    (ξ : Module.Dual R (TangentLieAlgebra R G)) :
    (dressingAction G c t hc ht ξ : FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G) =
      rightInvariantField G (dressingEmbedding (t + c) ξ).1 -
        leftInvariantField G (dressingEmbedding (t + c) ξ).2 :=
  rfl

theorem counit_dressingAction (c t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G)
    (hc : LieAlgebra.IsInvariantPairing R c) (ht : LieAlgebra.IsClassicalTwist R c t)
    (ξ : Module.Dual R (TangentLieAlgebra R G)) (h : FunctionAlgebra R G) :
    Coalgebra.counit (R := R) (dressingAction G c t hc ht ξ h) =
      2 * TangentLieAlgebra.toDual R G (TensorProduct.lid R _ (ξ.rTensor _ c)) h := by
  have e : dressingAction G c t hc ht ξ h = dressingField G (t + c) ξ h := rfl
  rw [e, dressingField_apply, LinearMap.sub_apply, map_sub, counit_rightInvariantField,
    counit_leftInvariantField, ← LinearMap.sub_apply, ← map_sub,
    dressingEmbedding_fst_sub_snd hc.1 ht.2.1, map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem dressingAction_free_at_unit (c t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G)
    (hc : LieAlgebra.IsInvariantPairing R c) (ht : LieAlgebra.IsClassicalTwist R c t)
    (h2 : IsUnit (2 : R)) :
    Function.Injective fun ξ : Module.Dual R (TangentLieAlgebra R G) =>
      Coalgebra.counit (R := R) ∘ₗ
        (dressingAction G c t hc ht ξ : FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G) := by
  intro ξ η hξη
  have hD : TangentLieAlgebra.toDual R G (TensorProduct.lid R _ (ξ.rTensor _ c)) =
      TangentLieAlgebra.toDual R G (TensorProduct.lid R _ (η.rTensor _ c)) := by
    ext h
    have := LinearMap.congr_fun hξη h
    simp only [LinearMap.coe_comp, Function.comp_apply, Derivation.coeFn_coe] at this
    rw [counit_dressingAction, counit_dressingAction] at this
    exact h2.mul_left_cancel this
  have hinj : Function.Injective (TangentLieAlgebra.toDual R G) := fun a b h =>
    Subtype.ext (congrArg WithConv.toConv h)
  exact hc.2.2.1 (hinj hD)

theorem isMomentMapOfTensor_iff_sum_dressingField {A : Type w} [CommRing A] [Algebra R A]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι R (TangentLieAlgebra R G))
    (ρ : A →ₐ[R] FunctionAlgebra R G ⊗[R] A) (bracket : A →ₗ[R] A →ₗ[R] A)
    (r : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) (μ : FunctionAlgebra R G →ₐ[R] A) :
    IsMomentMapOfTensor ρ bracket r μ ↔
      ρ.toLinearMap ∘ₗ μ.toLinearMap = μ.toLinearMap.lTensor _ ∘ₗ conjCoaction ∧
        ∀ h f, bracket (μ h) f = ∑ i, μ (dressingField G r (b.coord i) h) *
          coactionField ρ.toLinearMap (TangentLieAlgebra.toDual R G (b i)) f := by
  have key : ∀ (h : FunctionAlgebra R G) (f : A), TensorProduct.lift
      ((LinearMap.mul R A).compl₁₂
          ((coactionField ρ.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G).flip f)
          (μ.toLinearMap ∘ₗ (rightInvariantField G).flip h) +
        (LinearMap.mul R A).compl₁₂ (μ.toLinearMap ∘ₗ (leftInvariantField G).flip h)
          ((coactionField ρ.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G).flip f)) r =
      ∑ i, μ (dressingField G r (b.coord i) h) *
        coactionField ρ.toLinearMap (TangentLieAlgebra.toDual R G (b i)) f := by
    intro h f
    let a : TangentLieAlgebra R G →ₗ[R] A :=
      (coactionField ρ.toLinearMap ∘ₗ TangentLieAlgebra.toDual R G).flip f
    have hcf : ∀ X, coactionField ρ.toLinearMap (TangentLieAlgebra.toDual R G X) f = a X :=
      fun X => rfl
    have hsum : ∀ x : TangentLieAlgebra R G, ∑ i, b.coord i x • a (b i) = a x := by
      intro x
      conv_rhs => rw [← b.sum_repr x]
      simp only [map_sum, map_smul, Module.Basis.coord_apply]
    simp only [hcf]
    induction r using TensorProduct.induction_on with
    | zero => simp [dressingField_zero]
    | add r r' hr hr' =>
      rw [map_add, hr, hr', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dressingField_add, LinearMap.add_apply, LinearMap.add_apply, map_add, add_mul]
    | tmul x y =>
      have hi : ∀ i, μ (dressingField G (x ⊗ₜ y) (b.coord i) h) * a (b i) =
          μ (rightInvariantField G y h) * (b.coord i x • a (b i)) +
            μ (leftInvariantField G x h) * (b.coord i y • a (b i)) := by
        intro i
        simp only [dressingField_apply, dressingEmbedding_tmul, map_smul, map_neg,
          sub_neg_eq_add, LinearMap.add_apply, LinearMap.smul_apply, map_add, add_mul,
          smul_mul_assoc, mul_smul_comm]
      rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hsum, hsum]
      simp only [TensorProduct.lift.tmul, LinearMap.add_apply, LinearMap.compl₁₂_apply,
        LinearMap.mul_apply', LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply]
      rw [mul_comm]
      rfl
  simp only [IsMomentMapOfTensor, key]

end HopfAlgebra
