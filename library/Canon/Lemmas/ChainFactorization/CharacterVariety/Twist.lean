import Canon.Lemmas.ChainFactorization.CharacterVariety.Slots
import Canon.Lemmas.LinearAlgebra.ProjectiveCoevaluation

/-!
# Twisting an endomorphism of a tensor product by another one

For modules `U`, `W` an element `a = ∑ x ⊗ y` of `End U ⊗ End W` gives the endomorphism
`T ↦ ∑ (1 ⊗ y) T (x ⊗ 1)` of `End (U ⊗ W)`.  It is natural in `U`, and it is bijective for finite
free modules as soon as `a` has an inverse for the product in `End U ⊗ (End W)ᵒᵖ`; such an
inverse is the transpose of an endomorphism of `U ⊗ W*` that undoes the element next to the
coevaluation.

The file also contains the permutations of the factors of a triple tensor product used with
`ChainFactorization.Slot`.
-/

open TensorProduct

noncomputable section

namespace ChainFactorization

namespace Slot

variable {k : Type*} [CommRing k] {U V W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V]
  [Module k V] [AddCommGroup W] [Module k W]

variable (k U V W) in
/-- The exchange of the first two factors. -/
def exchangeFirst : (U ⊗[k] V) ⊗[k] W ≃ₗ[k] (V ⊗[k] U) ⊗[k] W :=
  LinearEquiv.rTensor W (TensorProduct.comm k U V)

theorem exchangeFirst_comp_p23 (t : Module.End k (V ⊗[k] W)) :
    (exchangeFirst k U V W).toLinearMap ∘ₗ p23 k U V W t =
      p13 k V U W t ∘ₗ (exchangeFirst k U V W).toLinearMap := by
  refine TensorProduct.ext_threefold fun u v w => ?_
  change exchangeFirst k U V W ((TensorProduct.assoc k U V W).symm (u ⊗ₜ t (v ⊗ₜ w))) =
    exchangeLast k V U W (t (v ⊗ₜ w) ⊗ₜ u)
  generalize t (v ⊗ₜ w) = x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v w => rfl
  | add x y hx hy => simp [TensorProduct.tmul_add, TensorProduct.add_tmul, hx, hy]

theorem exchangeFirst_comp_p13 (t : Module.End k (U ⊗[k] W)) :
    (exchangeFirst k U V W).toLinearMap ∘ₗ p13 k U V W t =
      p23 k V U W t ∘ₗ (exchangeFirst k U V W).toLinearMap := by
  refine TensorProduct.ext_threefold fun u v w => ?_
  change exchangeFirst k U V W (exchangeLast k U V W (t (u ⊗ₜ w) ⊗ₜ v)) =
    (TensorProduct.assoc k V U W).symm (v ⊗ₜ t (u ⊗ₜ w))
  generalize t (u ⊗ₜ w) = x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u w => rfl
  | add x y hx hy => simp [TensorProduct.tmul_add, TensorProduct.add_tmul, hx, hy]

theorem exchangeLast_symm_comp_p12 (t : Module.End k (U ⊗[k] V)) :
    (exchangeLast k U V W).symm.toLinearMap ∘ₗ p12 k U V W t =
      p13 k U W V t ∘ₗ (exchangeLast k U V W).symm.toLinearMap := by
  refine TensorProduct.ext_threefold fun u v w => ?_
  change (exchangeLast k U V W).symm (t (u ⊗ₜ v) ⊗ₜ w) =
    exchangeLast k U W V (t (u ⊗ₜ v) ⊗ₜ w)
  generalize t (u ⊗ₜ v) = x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u w => rfl
  | add x y hx hy => simp [TensorProduct.add_tmul, hx, hy]

theorem exchangeLast_symm_comp_p13 (t : Module.End k (U ⊗[k] W)) :
    (exchangeLast k U V W).symm.toLinearMap ∘ₗ p13 k U V W t =
      p12 k U W V t ∘ₗ (exchangeLast k U V W).symm.toLinearMap := by
  refine TensorProduct.ext_threefold fun u v w => ?_
  exact (exchangeLast k U V W).symm_apply_apply _

variable (k U V W) in
/-- The cyclic permutation `(u ⊗ v) ⊗ w ↦ (w ⊗ u) ⊗ v`. -/
def rotate : (U ⊗[k] V) ⊗[k] W ≃ₗ[k] (W ⊗[k] U) ⊗[k] V :=
  TensorProduct.comm k (U ⊗[k] V) W ≪≫ₗ (TensorProduct.assoc k W U V).symm

theorem p13_comp_rotate (t : Module.End k (W ⊗[k] V)) :
    p13 k W U V t ∘ₗ (rotate k U V W).toLinearMap =
      (rotate k U V W).toLinearMap ∘ₗ
        p23 k U V W ((TensorProduct.comm k W V).conjAlgEquiv k t) := by
  refine TensorProduct.ext_threefold fun u v w => ?_
  change exchangeLast k W U V (t (w ⊗ₜ v) ⊗ₜ u) = rotate k U V W
    ((TensorProduct.assoc k U V W).symm (u ⊗ₜ (TensorProduct.comm k W V (t (w ⊗ₜ v)))))
  generalize t (w ⊗ₜ v) = x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul w v => rfl
  | add x y hx hy => simp [TensorProduct.tmul_add, TensorProduct.add_tmul, hx, hy]

theorem p12_comp_rotate (t : Module.End k (W ⊗[k] U)) :
    p12 k W U V t ∘ₗ (rotate k U V W).toLinearMap =
      (rotate k U V W).toLinearMap ∘ₗ
        p13 k U V W ((TensorProduct.comm k W U).conjAlgEquiv k t) := by
  refine TensorProduct.ext_threefold fun u v w => ?_
  change t (w ⊗ₜ u) ⊗ₜ v = rotate k U V W
    (exchangeLast k U V W ((TensorProduct.comm k W U (t (w ⊗ₜ u))) ⊗ₜ v))
  generalize t (w ⊗ₜ u) = x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul w v => rfl
  | add x y hx hy => simp [TensorProduct.add_tmul, hx, hy]

variable (k U V W) in
/-- The cyclic permutation `(u ⊗ v) ⊗ w ↦ (v ⊗ w) ⊗ u`. -/
def rotate' : (U ⊗[k] V) ⊗[k] W ≃ₗ[k] (V ⊗[k] W) ⊗[k] U :=
  TensorProduct.assoc k U V W ≪≫ₗ TensorProduct.comm k U (V ⊗[k] W)

theorem p13_comp_rotate' (t : Module.End k (V ⊗[k] U)) :
    p13 k V W U t ∘ₗ (rotate' k U V W).toLinearMap =
      (rotate' k U V W).toLinearMap ∘ₗ
        p12 k U V W ((TensorProduct.comm k V U).conjAlgEquiv k t) := by
  refine TensorProduct.ext_threefold fun u v w => ?_
  change exchangeLast k V W U (t (v ⊗ₜ u) ⊗ₜ w) = rotate' k U V W
    ((TensorProduct.comm k V U (t (v ⊗ₜ u))) ⊗ₜ w)
  generalize t (v ⊗ₜ u) = x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul w v => rfl
  | add x y hx hy => simp [TensorProduct.add_tmul, hx, hy]

theorem p23_comp_rotate' (t : Module.End k (W ⊗[k] U)) :
    p23 k V W U t ∘ₗ (rotate' k U V W).toLinearMap =
      (rotate' k U V W).toLinearMap ∘ₗ
        p13 k U V W ((TensorProduct.comm k W U).conjAlgEquiv k t) := by
  refine TensorProduct.ext_threefold fun u v w => ?_
  change (TensorProduct.assoc k V W U).symm (v ⊗ₜ t (w ⊗ₜ u)) = rotate' k U V W
    (exchangeLast k U V W ((TensorProduct.comm k W U (t (w ⊗ₜ u))) ⊗ₜ v))
  generalize t (w ⊗ₜ u) = x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul w v => rfl
  | add x y hx hy => simp [TensorProduct.tmul_add, TensorProduct.add_tmul, hx, hy]

end Slot

section Twist

variable {k : Type*} [CommRing k] {U U' W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup U']
  [Module k U'] [AddCommGroup W] [Module k W]

variable {W₀ W' : Type*} [AddCommGroup W₀] [Module k W₀] [AddCommGroup W'] [Module k W']

/-- `T ↦ ∑ (1 ⊗ y) T (x ⊗ 1)` for `a = ∑ x ⊗ y`, on maps between any two tensor products. -/
def sandwich (P : Type*) [AddCommGroup P] [Module k P] :
    (U →ₗ[k] U') ⊗[k] (W →ₗ[k] W') →ₗ[k]
      (U' ⊗[k] W₀ →ₗ[k] P ⊗[k] W) →ₗ[k] U ⊗[k] W₀ →ₗ[k] P ⊗[k] W' :=
  TensorProduct.lift (LinearMap.mk₂ k
    (fun x y => (LinearMap.llcomp k (U ⊗[k] W₀) (P ⊗[k] W) (P ⊗[k] W') (y.lTensor P)) ∘ₗ
      LinearMap.lcomp k (P ⊗[k] W) (x.rTensor W₀))
    (fun x x' y => LinearMap.ext fun T => by simp [LinearMap.lcomp_apply', LinearMap.llcomp_apply',
      LinearMap.rTensor_add, LinearMap.comp_add])
    (fun c x y => LinearMap.ext fun T => by simp [LinearMap.lcomp_apply',
      LinearMap.llcomp_apply', LinearMap.rTensor_smul, LinearMap.comp_smul])
    (fun x y y' => LinearMap.ext fun T => by simp [LinearMap.lcomp_apply', LinearMap.llcomp_apply',
      LinearMap.lTensor_add, LinearMap.add_comp])
    (fun c x y => LinearMap.ext fun T => by simp [LinearMap.lcomp_apply',
      LinearMap.llcomp_apply', LinearMap.lTensor_smul, LinearMap.smul_comp]))

@[simp]
theorem sandwich_tmul (P : Type*) [AddCommGroup P] [Module k P] (x : U →ₗ[k] U')
    (y : W →ₗ[k] W') (T : U' ⊗[k] W₀ →ₗ[k] P ⊗[k] W) :
    sandwich P (x ⊗ₜ[k] y) T = y.lTensor P ∘ₗ T ∘ₗ x.rTensor W₀ := rfl

/-- `T ↦ ∑ (1 ⊗ y) T (x ⊗ 1)` for `a = ∑ x ⊗ y`. -/
abbrev twist :
    Module.End k U ⊗[k] Module.End k W →ₗ[k] Module.End k (Module.End k (U ⊗[k] W)) :=
  sandwich U

/-- The product of `End U ⊗ (End W)ᵒᵖ`, for which `twist` is a homomorphism up to order. -/
def twistMul : Module.End k U ⊗[k] Module.End k W →ₗ[k]
    Module.End k U ⊗[k] Module.End k W →ₗ[k] Module.End k U ⊗[k] Module.End k W :=
  TensorProduct.map₂ (LinearMap.mul k (Module.End k U)).flip (LinearMap.mul k (Module.End k W))

@[simp]
theorem twistMul_tmul (x x' : Module.End k U) (y y' : Module.End k W) :
    twistMul (x ⊗ₜ[k] y) (x' ⊗ₜ y') = (x' * x) ⊗ₜ (y * y') := rfl

theorem sandwich_twistMul (a b : Module.End k U ⊗[k] Module.End k W)
    (T : U ⊗[k] W₀ →ₗ[k] U ⊗[k] W) :
    sandwich U (twistMul a b) T = sandwich U a (sandwich U b T) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul x' y' =>
      simp [LinearMap.rTensor_comp, LinearMap.lTensor_comp, Module.End.mul_eq_comp,
        LinearMap.comp_assoc]
    | add b b' hb hb' =>
      simp only [map_add, LinearMap.add_apply, hb, hb']
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']

theorem twist_twistMul (a b : Module.End k U ⊗[k] Module.End k W) :
    twist (twistMul a b) = twist a * twist b :=
  LinearMap.ext (sandwich_twistMul a b)

theorem sandwich_one (T : U ⊗[k] W₀ →ₗ[k] U ⊗[k] W) :
    sandwich U (1 : Module.End k U ⊗[k] Module.End k W) T = T := by
  simp [Algebra.TensorProduct.one_def, Module.End.one_eq_id]

theorem twist_one : twist (1 : Module.End k U ⊗[k] Module.End k W) = 1 := by
  refine LinearMap.ext fun T => ?_
  simp [Algebra.TensorProduct.one_def, Module.End.one_eq_id]

theorem twistMul_assoc (a b c : Module.End k U ⊗[k] Module.End k W) :
    twistMul (twistMul a b) c = twistMul a (twistMul b c) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul x' y' =>
      induction c using TensorProduct.induction_on with
      | zero => simp
      | tmul x'' y'' => simp [mul_assoc]
      | add c c' hc hc' => simp only [map_add, hc, hc']
    | add b b' hb hb' => simp only [map_add, LinearMap.add_apply, hb, hb']
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']

theorem twistMul_one_left (a : Module.End k U ⊗[k] Module.End k W) : twistMul 1 a = a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [Algebra.TensorProduct.one_def]
  | add a a' ha ha' => simp only [map_add, ha, ha']

theorem twistMul_one_right (a : Module.End k U ⊗[k] Module.End k W) : twistMul a 1 = a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [Algebra.TensorProduct.one_def]
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']

/-- A one-sided inverse for the product `twistMul` is two-sided. -/
theorem twistMul_eq_one_symm [Module.Finite k U] [Module.Free k U] [Module.Finite k W]
    [Module.Free k W] {a b : Module.End k U ⊗[k] Module.End k W} (h : twistMul a b = 1) :
    twistMul b a = 1 := by
  refine OrzechProperty.injective_of_surjective_endomorphism (twistMul a)
    (fun c => ⟨twistMul b c, by rw [← twistMul_assoc, h, twistMul_one_left]⟩) ?_
  rw [← twistMul_assoc, h, twistMul_one_left, twistMul_one_right]

/-- **Twisting by elements which multiply to one is inverse to each other.** -/
theorem twist_mul_twist_eq_one [Module.Finite k U] [Module.Free k U] [Module.Finite k W]
    [Module.Free k W] {a b : Module.End k U ⊗[k] Module.End k W} (h : twistMul a b = 1) :
    twist a * twist b = 1 ∧ twist b * twist a = 1 := by
  rw [← twist_twistMul, ← twist_twistMul, h, twistMul_eq_one_symm h, twist_one]
  exact ⟨rfl, rfl⟩

/-- Twisting commutes with intertwining, for natural elements. -/
theorem twist_intertwines {F : U →ₗ[k] U'} {a : Module.End k U ⊗[k] Module.End k W}
    {a' : Module.End k U' ⊗[k] Module.End k W} (ha : EndIntertwines F a a') {B : Type*} [Ring B]
    [Algebra k B] {T : Module.End k (U ⊗[k] W) ⊗[k] B}
    {T' : Module.End k (U' ⊗[k] W) ⊗[k] B} (hT : EndIntertwines (F.rTensor W) T T') :
    EndIntertwines (F.rTensor W) (TensorProduct.map (twist a) LinearMap.id T)
      (TensorProduct.map (twist a') LinearMap.id T') := by
  -- after the twist
  have h₁ : ∀ (a : Module.End k U ⊗[k] Module.End k W) (S : Module.End k (U ⊗[k] W)),
      F.rTensor W ∘ₗ twist a S = sandwich U' a (F.rTensor W ∘ₗ S) := fun a S => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp [← LinearMap.comp_assoc, LinearMap.rTensor_comp_lTensor,
        LinearMap.lTensor_comp_rTensor]
    | add u v hu hv => simp [hu, hv, LinearMap.comp_add]
  -- the twist passes over `F`
  have h₂ : ∀ (a : Module.End k U ⊗[k] Module.End k W) (S : Module.End k (U' ⊗[k] W)),
      sandwich U' a (S ∘ₗ F.rTensor W) = sandwich U' (afterMap (Module.End k W) F a) S :=
    fun a S => by
      induction a using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [LinearMap.rTensor_comp, LinearMap.comp_assoc]
      | add u v hu hv => simp [hu, hv]
  have h₃ : ∀ (a : Module.End k U' ⊗[k] Module.End k W) (S : Module.End k (U' ⊗[k] W)),
      twist a S ∘ₗ F.rTensor W = sandwich U' (beforeMap (Module.End k W) F a) S := fun a S => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [LinearMap.rTensor_comp, LinearMap.comp_assoc]
    | add u v hu hv => simp [hu, hv, LinearMap.add_comp]
  unfold EndIntertwines at *
  have e₁ : ∀ T : Module.End k (U ⊗[k] W) ⊗[k] B,
      afterMap B (F.rTensor W) (TensorProduct.map (twist a) LinearMap.id T) =
        (sandwich U' a).rTensor B (afterMap B (F.rTensor W) T) := fun T => by
    induction T using TensorProduct.induction_on with
    | zero => simp
    | tmul S b => simp [h₁]
    | add u v hu hv => simp [hu, hv]
  have e₂ : ∀ T : Module.End k (U' ⊗[k] W) ⊗[k] B,
      beforeMap B (F.rTensor W) (TensorProduct.map (twist a') LinearMap.id T) =
        (sandwich U' a).rTensor B (beforeMap B (F.rTensor W) T) := fun T => by
    induction T using TensorProduct.induction_on with
    | zero => simp
    | tmul S b => simp [h₂, h₃, ha]
    | add u v hu hv => simp [hu, hv]
  rw [e₁, e₂, hT]

end Twist

section Transpose

variable {k : Type*} [CommRing k] {U W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup W]
  [Module k W] [Module.Finite k W] [Module.Free k W]

variable (k W) in
/-- The endomorphism of a reflexive module with a given transpose. -/
def untranspose : Module.End k (Module.Dual k W) →ₗ[k] Module.End k W :=
  (Module.evalEquiv k W).symm.conj.toLinearMap ∘ₗ Module.Dual.transpose

theorem apply_untranspose (f : Module.End k (Module.Dual k W)) (φ : Module.Dual k W) (w : W) :
    φ (untranspose k W f w) = f φ w := by
  simp [untranspose, LinearEquiv.conj_apply, Module.Dual.transpose_apply]

variable [Module.Finite k U] [Module.Free k U]

variable (k U W) in
/-- Endomorphisms of a tensor product as tensors of endomorphisms. -/
abbrev endTensor : Module.End k U ⊗[k] Module.End k W ≃ₗ[k] Module.End k (U ⊗[k] W) :=
  homTensorHomEquiv k U W U W

/-- **An endomorphism of `U ⊗ W*` that undoes `r` next to the coevaluation gives an element by
which twisting inverts twisting by `r`.** -/
theorem twistMul_eq_one_of_coevaluation (r : Module.End k (U ⊗[k] W))
    (s : Module.End k (U ⊗[k] Module.Dual k W))
    (h : ∀ u : U, (Slot.p13 k U W (Module.Dual k W) s * Slot.p12 k U W (Module.Dual k W) r)
        ((TensorProduct.assoc k U W _).symm
          (u ⊗ₜ Module.projectiveCoevaluationElement k W)) =
      (TensorProduct.assoc k U W _).symm (u ⊗ₜ Module.projectiveCoevaluationElement k W)) :
    twistMul ((endTensor k U W).symm r)
      (TensorProduct.map LinearMap.id (untranspose k W)
        ((endTensor k U (Module.Dual k W)).symm s)) = 1 := by
  set x := (endTensor k U W).symm r
  set y := (endTensor k U (Module.Dual k W)).symm s
  have key : ∀ (x : Module.End k U ⊗[k] Module.End k W)
      (y : Module.End k U ⊗[k] Module.End k (Module.Dual k W)) (e : W ⊗[k] Module.Dual k W)
      (u : U) (w : W),
      TensorProduct.rid k (U ⊗[k] W) ((Module.Dual.eval k W w).lTensor (U ⊗[k] W)
        ((Slot.p13 k U W (Module.Dual k W) (endTensor k U (Module.Dual k W) y) *
            Slot.p12 k U W (Module.Dual k W) (endTensor k U W x))
          ((TensorProduct.assoc k U W _).symm (u ⊗ₜ e)))) =
        endTensor k U W (twistMul x ((1 : Module.End k U) ⊗ₜ
          dualTensorHom k W W (TensorProduct.comm k W _ e) *
            TensorProduct.map LinearMap.id (untranspose k W) y)) (u ⊗ₜ w) := by
    intro x y e u w
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul y₁ y₂ =>
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul x₁ x₂ =>
        induction e using TensorProduct.induction_on with
        | zero => simp
        | tmul v φ =>
          simp [Algebra.TensorProduct.tmul_mul_tmul, tmul_smul, apply_untranspose]
        | add e e' he he' =>
          simp only [map_add, TensorProduct.tmul_add, add_mul, LinearMap.add_apply, he, he']
      | add a b ha hb => simp only [map_add, mul_add, LinearMap.add_apply, ha, hb]
    | add a b ha hb => simp only [map_add, add_mul, mul_add, LinearMap.add_apply, ha, hb]
  have base : ∀ (e : W ⊗[k] Module.Dual k W) (u : U) (w : W),
      TensorProduct.rid k (U ⊗[k] W) ((Module.Dual.eval k W w).lTensor (U ⊗[k] W)
        ((TensorProduct.assoc k U W _).symm (u ⊗ₜ e))) =
        u ⊗ₜ dualTensorHom k W W (TensorProduct.comm k W _ e) w := by
    intro e u w
    induction e using TensorProduct.induction_on with
    | zero => simp
    | tmul v φ => simp [tmul_smul]
    | add e e' he he' => simp [TensorProduct.tmul_add, he, he']
  apply (endTensor k U W).injective
  refine TensorProduct.ext' fun u w => ?_
  have h1 := key x y (Module.projectiveCoevaluationElement k W) u w
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, h, base,
    Module.dualTensorHom_comm_projectiveCoevaluationElement, LinearMap.id_apply,
    ← Module.End.one_eq_id, ← Algebra.TensorProduct.one_def, one_mul] at h1
  rw [← h1, Algebra.TensorProduct.one_def]
  simp

end Transpose

end ChainFactorization

end
