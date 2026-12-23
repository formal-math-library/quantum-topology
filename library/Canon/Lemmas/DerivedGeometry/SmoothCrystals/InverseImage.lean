import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Complexes
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Transfer
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Inverse images of modules over the operators of an algebra

Along a map of algebras `R → S` a module `M` over the operators of `R` has the inverse image
`S ⊗_R M` over those of `S`.  At a point of `S` with algebra `A` its value `A ⊗_S (S ⊗_R M)` is
`A ⊗_R M`, and this identification commutes with transport between infinitesimally close points.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.inverseImage k R S`: the functor;
* `DerivedGeometry.SmoothCrystals.inverseImageCancel`: the values at a point, with
  `inverseImageCancel_transport`.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry.SmoothCrystals

attribute [local instance] functionsModule

section Functor

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)]

/-- The induced action is natural in the module. -/
theorem inducedAction_lTensor_functionsMap {M N : ModuleCat.{u} (differentialOperators k R)}
    (u : M ⟶ N) (P : differentialOperators k S) (x : S ⊗[R] M) :
    LinearMap.lTensor S (functionsMap u) (inducedAction M (mulOperator_smul M) P x) =
      inducedAction N (mulOperator_smul N) P (LinearMap.lTensor S (functionsMap u) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s m =>
    rw [inducedAction_tmul, LinearMap.lTensor_tmul, inducedAction_tmul,
      ← LinearMap.lTensor_comp_apply]
    refine LinearMap.congr_fun (congrArg (LinearMap.lTensor S) ?_) _
    exact LinearMap.ext fun Q => u.hom.map_smul (toDifferentialOperator k R Q) m

variable (S) in
/-- The inverse image of a module, over the operators of the target. -/
def inverseImageObj (M : ModuleCat.{u} (differentialOperators k R)) :
    ModuleCat.{u} (differentialOperators k S) :=
  @ModuleCat.of (differentialOperators k S) _ (S ⊗[R] M) _
    (inverseImageModule M (mulOperator_smul M))

/-- An element of the inverse image as an element of the tensor product. -/
def toTensor (M : ModuleCat.{u} (differentialOperators k R)) :
    inverseImageObj S M →+ S ⊗[R] M :=
  AddMonoidHom.id (S ⊗[R] M)

/-- An operator acts on the inverse image by the induced action. -/
theorem toTensor_smul (M : ModuleCat.{u} (differentialOperators k R))
    (P : differentialOperators k S) (x : inverseImageObj S M) :
    toTensor M (P • x) = inducedAction M (mulOperator_smul M) P (toTensor M x) :=
  rfl

/-- The inverse image of a map. -/
def inverseImageMap {M N : ModuleCat.{u} (differentialOperators k R)} (u : M ⟶ N) :
    inverseImageObj S M ⟶ inverseImageObj S N :=
  ModuleCat.ofHom (X := inverseImageObj S M) (Y := inverseImageObj S N)
    { toFun := fun x => LinearMap.lTensor S (functionsMap u) (toTensor M x)
      map_add' := fun x y => (congrArg _ (map_add (toTensor M) x y)).trans (map_add _ _ _)
      map_smul' := fun P x =>
        (congrArg _ (toTensor_smul M P x)).trans
          (inducedAction_lTensor_functionsMap u P (toTensor M x)) }

variable (k R S) in
/-- The inverse image functor on modules over the operators. -/
def inverseImage :
    ModuleCat.{u} (differentialOperators k R) ⥤ ModuleCat.{u} (differentialOperators k S) where
  obj := inverseImageObj S
  map := inverseImageMap
  map_id M := ModuleCat.hom_ext (LinearMap.ext fun x =>
    LinearMap.congr_fun (LinearMap.lTensor_id S M) (toTensor M x))
  map_comp {M N P} u v := ModuleCat.hom_ext (LinearMap.ext fun x =>
    LinearMap.lTensor_comp_apply S (functionsMap v) (functionsMap u) (toTensor M x))

instance : (inverseImage k R S).Additive where
  map_add {M N u v} := ModuleCat.hom_ext (LinearMap.ext fun x =>
    (LinearMap.congr_fun (congrArg (LinearMap.lTensor S)
      (show functionsMap (u + v) = functionsMap u + functionsMap v from rfl)) _).trans
        (LinearMap.congr_fun (LinearMap.lTensor_add S _ _) (toTensor M x)))

/-- The inverse image over functions is the extension of scalars. -/
def inverseImageFunctions (M : ModuleCat.{u} (differentialOperators k R)) :
    (inverseImage k R S).obj M ≃ₗ[S] S ⊗[R] M where
  toFun := toTensor M
  map_add' := map_add (toTensor M)
  map_smul' a x := inducedAction_mulOperator M (mulOperator_smul M) a (toTensor M x)
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl

/-- Along a flat map the inverse image keeps exact sequences. -/
theorem exact_map_inverseImage [Module.Flat R S]
    {T : ShortComplex (ModuleCat.{u} (differentialOperators k R))} (hT : T.Exact) :
    (T.map (inverseImage k R S)).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hT ⊢
  exact Module.Flat.lTensor_exact S (f := functionsMap T.f) (g := functionsMap T.g) hT

/-- Along a flat map the inverse image is exact. -/
theorem preservesFiniteLimits_colimits_inverseImage [Module.Flat R S] :
    Limits.PreservesFiniteLimits (inverseImage k R S) ∧
      Limits.PreservesFiniteColimits (inverseImage k R S) := by
  have h : (∀ T : ShortComplex (ModuleCat.{u} (differentialOperators k R)), T.Exact →
      (T.map (inverseImage k R S)).Exact) ↔ (Limits.PreservesFiniteLimits (inverseImage k R S) ∧
        Limits.PreservesFiniteColimits (inverseImage k R S)) :=
    (Functor.exact_tfae _).out 1 3
  exact h.1 fun _ => exact_map_inverseImage

end Functor

section Points

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)]
  {A : Type u} [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

/-- The value of the inverse image at a point is the value of the module. -/
def inverseImageCancel (M : ModuleCat.{u} (differentialOperators k R)) :
    A ⊗[S] ((inverseImage k R S).obj M) ≃ₗ[A] A ⊗[R] M :=
  TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl A A) (inverseImageFunctions M) ≪≫ₗ
    TensorProduct.AlgebraTensorModule.cancelBaseChange R S A A M

theorem inverseImageCancel_tmul (M : ModuleCat.{u} (differentialOperators k R)) (a : A)
    (x : (inverseImage k R S).obj M) :
    inverseImageCancel M (a ⊗ₜ[S] x) =
      TensorProduct.AlgebraTensorModule.cancelBaseChange R S A A M (a ⊗ₜ[S] toTensor M x) :=
  rfl

variable [Algebra k A] [IsScalarTower k R A] [IsScalarTower k S A]
  {B : Type u} [CommRing B] [Algebra k B] [Algebra R B] [Algebra S B]
  [IsScalarTower k R B] [IsScalarTower k S B] [IsScalarTower R S B]
  [∀ n, Module.Finite S (PrincipalParts k S n)]
  [∀ n, Module.Projective S (PrincipalParts k S n)]

/-- **The values of inverse images commute with transport and with maps of modules.** -/
theorem inverseImageCancel_transport (g : B →ₐ[k] A)
    (hg : (g.comp (IsScalarTower.toAlgHom k S B)).toLinearMap ∈ operators k S A)
    (hg' : (g.comp (IsScalarTower.toAlgHom k R B)).toLinearMap ∈ operators k R A)
    {M N : ModuleCat.{u} (differentialOperators k R)} (u : M ⟶ N)
    (x : B ⊗[S] ((inverseImage k R S).obj M)) :
    inverseImageCancel N (LinearMap.lTensor A (functionsMap ((inverseImage k R S).map u))
        (transport ((inverseImage k R S).obj M) (mulOperator_smul _) g hg x)) =
      LinearMap.lTensor A (functionsMap u)
        (transport M (mulOperator_smul M) g hg' (inverseImageCancel M x)) := by
  let : Module (differentialOperators k S) (S ⊗[R] M) := inverseImageModule M (mulOperator_smul M)
  let hT : ∀ (a : S) (y : S ⊗[R] M), (mulOperator a : differentialOperators k S) • y = a • y :=
    fun a y => inducedAction_mulOperator M (mulOperator_smul M) a y
  have hcancel : ∀ y : A ⊗[S] ((inverseImage k R S).obj M),
      inverseImageCancel N (LinearMap.lTensor A (functionsMap ((inverseImage k R S).map u)) y) =
        LinearMap.lTensor A (functionsMap u) (inverseImageCancel M y) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul a v =>
      rw [LinearMap.lTensor_tmul, inverseImageCancel_tmul, inverseImageCancel_tmul]
      show TensorProduct.AlgebraTensorModule.cancelBaseChange R S A A N
        (a ⊗ₜ[S] LinearMap.lTensor S (functionsMap u) (toTensor M v)) = _
      induction (toTensor M v) using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.tmul_zero]
      | add w w' hw hw' => simp only [map_add, TensorProduct.tmul_add, hw, hw']
      | tmul s m => simp
  rw [hcancel]
  refine congrArg (LinearMap.lTensor A (functionsMap u)) ?_
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | tmul b v =>
    have hfun := transport_lTensor ((inverseImage k R S).obj M) (mulOperator_smul _)
      (S ⊗[R] M) hT g hg (inverseImageFunctions M).toLinearMap (fun _ _ => rfl) (b ⊗ₜ[S] v)
    have hsplit : ∀ y : A ⊗[S] ((inverseImage k R S).obj M), inverseImageCancel M y =
        TensorProduct.AlgebraTensorModule.cancelBaseChange R S A A M
          (LinearMap.lTensor A (inverseImageFunctions M).toLinearMap y) := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add y y' hy hy' => simp only [map_add, hy, hy']
      | tmul a w => rfl
    rw [hsplit, ← hfun, LinearMap.lTensor_tmul, inverseImageCancel_tmul]
    show TensorProduct.AlgebraTensorModule.cancelBaseChange R S A A M
        (transport (S ⊗[R] M) hT g hg (b ⊗ₜ[S] toTensor M v)) =
      transport M (mulOperator_smul M) g hg'
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R S B B M (b ⊗ₜ[S] toTensor M v))
    induction (toTensor M v) using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add w w' hw hw' => simp only [TensorProduct.tmul_add, map_add, hw, hw']
    | tmul s m =>
      rw [show s ⊗ₜ[R] m = s • ((1 : S) ⊗ₜ[R] m) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
        ← TensorProduct.smul_tmul, transport_tmul, map_smul,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul, transport_tmul]
      have he : (g.comp (IsScalarTower.toAlgHom k S B)).comp (IsScalarTower.toAlgHom k R S) =
          g.comp (IsScalarTower.toAlgHom k R B) :=
        AlgHom.ext fun r => congrArg g (IsScalarTower.algebraMap_apply R S B r).symm
      refine congrArg (g (s • b) • ·) ?_
      have h := transportSection_inverseImage M (mulOperator_smul M)
        (g.comp (IsScalarTower.toAlgHom k S B)) hg (by rw [he]; exact hg') m
      simp only [he] at h
      exact h

end Points

end DerivedGeometry.SmoothCrystals

end
