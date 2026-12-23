import Canon.AffineGroup.LieAlgebra
import Canon.Comodule.Monoidal
import Canon.Lemmas.Comodule.ActComm
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.RingTheory.Coalgebra.TensorProduct
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.RingTheory.Bialgebra.TensorProduct

/-!
# The infinitesimal action of an affine group scheme on its representations

Let `G` be the affine group scheme over a field `k` with coordinate ring `O`.  The finite
dimensional representations of `G` are the finite-dimensional comodules over `O`.  An element
`D` of the Lie algebra of `G`, a point derivation on `O`, acts on a comodule `M` by
`m ↦ (id ⊗ D) (coact m)`, and an element of `g ⊗ g` acts on a tensor product of two comodules,
the first leg on the first factor and the second leg on the second.

An element `t` of `g ⊗ g` gives the linear form `a ⊗ b ↦ t(a ⊗ b)` on `O ⊗ O`, the coordinate
ring of `G × G`.  It is fixed by `G`, acting diagonally by the adjoint action, exactly when this
form commutes under convolution with the multiplication `O ⊗ O → O`, the diagonal point of
`G × G` over `O`; then it acts on tensor products of representations by morphisms of
representations and is killed by the Lie algebra.

## Main definitions

* `AffineGroup.infinitesimalAction M`: the action of the Lie algebra on a comodule `M`.
* `AffineGroup.pairAction M N`: the action of `g ⊗ g` on `M ⊗ N`.
* `AffineGroup.pairForm`: the linear form on `O ⊗ O` of an element of `g ⊗ g`.
* `AffineGroup.IsFixedTensor t`: the tensor `t` is fixed by `G`.

## Main results

* `AffineGroup.infinitesimalAction_tensorObj`: the Leibniz rule.
* `AffineGroup.IsFixedTensor.pairAction_mem_homSubmodule`: a fixed tensor acts by comodule maps.
* `AffineGroup.IsFixedTensor.lie_eq_zero`: a fixed tensor is killed by the Lie algebra.
-/

open Coalgebra WithConv
open scoped TensorProduct

universe u v

attribute [local instance] LieRing.ofAssociativeRing

namespace AffineGroup

variable {k : Type u} [Field k] {O : Type v} [CommRing O] [Bialgebra k O]

/-- The action of the Lie algebra of `G` on a representation `M`: the point derivation `D` acts
by `m ↦ (id ⊗ D) (coact m)`. -/
def infinitesimalAction (M : FDComod k O) : lieAlgebra k O →ₗ⁅k⁆ Module.End k M where
  toFun D := FDComod.act D.1.ofConv M
  map_add' D E := FDComod.act_add D.1.ofConv E.1.ofConv M
  map_smul' c D := by
    change FDComod.act (c • D.1.ofConv) M = c • FDComod.act D.1.ofConv M
    rw [FDComod.act, LinearMap.lTensor_smul, LinearMap.smul_comp, LinearMap.comp_smul]
    rfl
  map_lie' {D E} := by
    rw [LieSubalgebra.coe_bracket, Ring.lie_def, Ring.lie_def, Module.End.mul_eq_comp,
      Module.End.mul_eq_comp, FDComod.act_comp_act, FDComod.act_comp_act]
    refine eq_sub_of_add_eq ?_
    rw [← FDComod.act_add]
    refine congrArg (FDComod.act · M) ?_
    exact congrArg WithConv.ofConv (sub_add_cancel (D.1 * E.1) (E.1 * D.1))

theorem infinitesimalAction_apply (M : FDComod k O) (D : lieAlgebra k O) :
    infinitesimalAction M D = FDComod.act D.1.ofConv M :=
  rfl

/-- The action of the Lie algebra commutes with morphisms of representations. -/
theorem infinitesimalAction_comm {M N : FDComod k O} (f : M ⟶ N) (D : lieAlgebra k O) :
    FDComod.Hom.toLinearMap f ∘ₗ infinitesimalAction M D =
      infinitesimalAction N D ∘ₗ FDComod.Hom.toLinearMap f :=
  FDComod.act_comm _ f

variable (O) in
/-- The action of `g ⊗ g` on `M ⊗ N`: the tensor `D ⊗ E` acts by `D` on `M` and by `E` on
`N`. -/
noncomputable def pairAction (M N : FDComod k O) :
    lieAlgebra k O ⊗[k] lieAlgebra k O →ₗ[k] Module.End k (M.carrier ⊗[k] N.carrier) :=
  TensorProduct.lift ((TensorProduct.mapBilinear (RingHom.id k) M.carrier N.carrier M.carrier
    N.carrier).compl₁₂ (infinitesimalAction M).toLinearMap (infinitesimalAction N).toLinearMap)

theorem pairAction_tmul (M N : FDComod k O) (D E : lieAlgebra k O) :
    pairAction O M N (D ⊗ₜ E) =
      TensorProduct.map (infinitesimalAction M D) (infinitesimalAction N E) :=
  rfl

/-- The linear form `a ⊗ b ↦ D a * E b` on `O ⊗ O` of `D ⊗ E`, extended linearly to `g ⊗ g`. -/
noncomputable def pairForm :
    lieAlgebra k O ⊗[k] lieAlgebra k O →ₗ[k] WithConv (O ⊗[k] O →ₗ[k] k) :=
  TensorProduct.lift (LinearMap.mk₂ k
    (fun D E => toConv (LinearMap.mul' k k ∘ₗ TensorProduct.map D.1.ofConv E.1.ofConv))
    (fun D D' E => by
      ext a b; exact add_mul (D.1 a) (D'.1 a) (E.1 b))
    (fun c D E => by
      ext a b; exact mul_assoc c (D.1 a) (E.1 b))
    (fun D E E' => by
      ext a b; exact mul_add (D.1 a) (E.1 b) (E'.1 b))
    (fun c D E => by
      ext a b; exact mul_left_comm (D.1 a) c (E.1 b)))

theorem pairForm_tmul_tmul (D E : lieAlgebra k O) (a b : O) :
    pairForm (D ⊗ₜ E) (a ⊗ₜ b) = D.1 a * E.1 b :=
  rfl

/-- The element `t` of `g ⊗ g` is **fixed by** `G`, for the adjoint action on both legs: in the
algebra of linear maps `O ⊗ O → O` under convolution, its form, with values taken in `O`,
commutes with the multiplication, which is the diagonal point `(γ, γ)` of `G × G` at the
universal point `γ = id` of `G`. -/
def IsFixedTensor (t : lieAlgebra k O ⊗[k] lieAlgebra k O) : Prop :=
  Commute (toConv (Algebra.linearMap k O ∘ₗ (pairForm t).ofConv))
    (toConv (LinearMap.mul' k O))

section Leibniz

/-- The Leibniz rule: the Lie algebra acts on a tensor product by `D ⊗ 1 + 1 ⊗ D`. -/
theorem infinitesimalAction_tensorObj (M N : FDComod k O) (D : lieAlgebra k O) :
    infinitesimalAction (FDComod.tensorObj M N) D =
      (infinitesimalAction M D).rTensor N + (infinitesimalAction N D).lTensor M := by
  have key : ∀ (x : M ⊗[k] O) (y : N ⊗[k] O),
      TensorProduct.rid k (M ⊗[k] N) (D.1.ofConv.lTensor (M ⊗[k] N)
        (FDComod.mulTensor k M N O (x ⊗ₜ y))) =
      TensorProduct.rid k M (D.1.ofConv.lTensor M x) ⊗ₜ
          TensorProduct.rid k N ((counit (R := k) (A := O)).lTensor N y) +
        TensorProduct.rid k M ((counit (R := k) (A := O)).lTensor M x) ⊗ₜ
          TensorProduct.rid k N (D.1.ofConv.lTensor N y) := by
    intro x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' h h' =>
      simp only [TensorProduct.add_tmul, map_add, h, h']; abel
    | tmul m a =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' h h' =>
        simp only [TensorProduct.tmul_add, map_add, h, h']; abel
      | tmul n b =>
        have hD : D.1.ofConv (a * b) =
            counit a * D.1.ofConv b + D.1.ofConv a * counit b := D.2 a b
        simp only [FDComod.mulTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hD,
          TensorProduct.smul_tmul_smul, add_smul]
        exact add_comm _ _
  apply TensorProduct.ext'
  intro m n
  refine (key (M.coact m) (N.coact n)).trans ?_
  simp only [infinitesimalAction_apply, LinearMap.add_apply, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, FDComod.act_apply, FDComod.counit_apply, TensorProduct.rid_tmul,
    one_smul]

/-- The Lie algebra kills the trivial representation. -/
theorem infinitesimalAction_unitObj (D : lieAlgebra k O) :
    infinitesimalAction (FDComod.unitObj k O) D = 0 := by
  refine LinearMap.ext_ring ?_
  have h := D.2 1 1
  rw [mul_one, Bialgebra.counit_one, one_mul, mul_one] at h
  have h1 : D.1.ofConv 1 = 0 := left_eq_add.mp h
  show TensorProduct.rid k k (D.1.ofConv.lTensor k ((1 : k) ⊗ₜ[k] (1 : O))) = 0
  rw [LinearMap.lTensor_tmul, h1, TensorProduct.tmul_zero, map_zero]

end Leibniz

section Fixed

/-- The tensor product of a comodule `M` over `O` with a comodule `N` over `O`, as a comodule
over the coordinate ring `O ⊗ O` of `G × G`. -/
noncomputable def boxTensor (M N : FDComod k O) : FDComod k (O ⊗[k] O) where
  carrier := M ⊗[k] N
  coact := (TensorProduct.tensorTensorTensorComm k M O N O).toLinearMap ∘ₗ
    TensorProduct.map M.coact N.coact
  coassoc := by
    have key : ∀ (x : (M ⊗[k] O) ⊗[k] O) (y : (N ⊗[k] O) ⊗[k] O),
        TensorProduct.assoc k (M ⊗[k] N) (O ⊗[k] O) (O ⊗[k] O)
            ((TensorProduct.tensorTensorTensorComm k M O N O).toLinearMap.rTensor (O ⊗[k] O)
              (TensorProduct.tensorTensorTensorComm k (M ⊗[k] O) O (N ⊗[k] O) O (x ⊗ₜ y))) =
          (TensorProduct.tensorTensorTensorComm k O O O O).toLinearMap.lTensor (M ⊗[k] N)
            (TensorProduct.tensorTensorTensorComm k M (O ⊗[k] O) N (O ⊗[k] O)
              (TensorProduct.assoc k M O O x ⊗ₜ TensorProduct.assoc k N O O y)) := by
      intro x y
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x x' h h' => simp only [TensorProduct.add_tmul, map_add, h, h']
      | tmul x a =>
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add x x' h h' => simp only [TensorProduct.add_tmul, map_add, h, h']
        | tmul m a' =>
          induction y using TensorProduct.induction_on with
          | zero => simp
          | add y y' h h' => simp only [TensorProduct.tmul_add, map_add, h, h']
          | tmul y b =>
            induction y using TensorProduct.induction_on with
            | zero => simp
            | add y y' h h' =>
              simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, h, h']
            | tmul n b' => simp
    have pre : ∀ (x : M ⊗[k] O) (y : N ⊗[k] O),
        ((TensorProduct.tensorTensorTensorComm k M O N O).toLinearMap ∘ₗ
            TensorProduct.map M.coact N.coact).rTensor (O ⊗[k] O)
          (TensorProduct.tensorTensorTensorComm k M O N O (x ⊗ₜ y)) =
        (TensorProduct.tensorTensorTensorComm k M O N O).toLinearMap.rTensor (O ⊗[k] O)
          (TensorProduct.tensorTensorTensorComm k (M ⊗[k] O) O (N ⊗[k] O) O
            (M.coact.rTensor O x ⊗ₜ N.coact.rTensor O y)) := by
      intro x y
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x x' h h' => simp only [TensorProduct.add_tmul, map_add, h, h']
      | tmul m a =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y y' h h' => simp only [TensorProduct.tmul_add, map_add, h, h']
        | tmul n b => simp
    have post : ∀ (x : M ⊗[k] O) (y : N ⊗[k] O),
        (comul (R := k) (A := O ⊗[k] O)).lTensor (M ⊗[k] N)
            (TensorProduct.tensorTensorTensorComm k M O N O (x ⊗ₜ y)) =
          (TensorProduct.tensorTensorTensorComm k O O O O).toLinearMap.lTensor (M ⊗[k] N)
            (TensorProduct.tensorTensorTensorComm k M (O ⊗[k] O) N (O ⊗[k] O)
              ((comul (R := k) (A := O)).lTensor M x ⊗ₜ
                (comul (R := k) (A := O)).lTensor N y)) := by
      intro x y
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x x' h h' => simp only [TensorProduct.add_tmul, map_add, h, h']
      | tmul m a =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y y' h h' => simp only [TensorProduct.tmul_add, map_add, h, h']
        | tmul n b => rfl
    apply TensorProduct.ext'
    intro m n
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul]
    rw [pre, key, FDComod.coassoc_apply, FDComod.coassoc_apply, post]
  counit := by
    have key : ∀ (x : M ⊗[k] O) (y : N ⊗[k] O),
        (counit (R := k) (A := O ⊗[k] O)).lTensor (M ⊗[k] N)
            (TensorProduct.tensorTensorTensorComm k M O N O (x ⊗ₜ y)) =
          (LinearMap.mul' k k).lTensor (M ⊗[k] N)
            (TensorProduct.tensorTensorTensorComm k M k N k
              ((counit (R := k) (A := O)).lTensor M x ⊗ₜ
                (counit (R := k) (A := O)).lTensor N y)) := by
      intro x y
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x x' h h' => simp only [TensorProduct.add_tmul, map_add, h, h']
      | tmul m a =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y y' h h' => simp only [TensorProduct.tmul_add, map_add, h, h']
        | tmul n b => simp [TensorProduct.counit_def, mul_comm]
    apply TensorProduct.ext'
    intro m n
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul]
    rw [key, FDComod.counit_apply, FDComod.counit_apply]
    simp

/-- A tensor acts on `M ⊗ N` by its form. -/
theorem pairAction_eq_act (M N : FDComod k O) (t : lieAlgebra k O ⊗[k] lieAlgebra k O) :
    pairAction O M N t = FDComod.act (pairForm t).ofConv (boxTensor M N) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; exact (FDComod.act_zero (boxTensor M N)).symm
  | add t t' h h' =>
    rw [map_add, map_add, h, h']
    exact (FDComod.act_add (pairForm t).ofConv (pairForm t').ofConv (boxTensor M N)).symm
  | tmul D E =>
    have key : ∀ (x : M ⊗[k] O) (y : N ⊗[k] O),
        TensorProduct.rid k (M ⊗[k] N) ((pairForm (D ⊗ₜ E)).ofConv.lTensor (M ⊗[k] N)
          (TensorProduct.tensorTensorTensorComm k M O N O (x ⊗ₜ y))) =
        TensorProduct.rid k M (D.1.ofConv.lTensor M x) ⊗ₜ
          TensorProduct.rid k N (E.1.ofConv.lTensor N y) := by
      intro x y
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x x' h h' => simp only [TensorProduct.add_tmul, map_add, h, h']
      | tmul m a =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y y' h h' => simp only [TensorProduct.tmul_add, map_add, h, h']
        | tmul n b =>
          simp only [TensorProduct.tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul,
            TensorProduct.rid_tmul, TensorProduct.smul_tmul_smul]
          rfl
    apply TensorProduct.ext'
    intro m n
    exact (key (M.coact m) (N.coact n)).symm

/-- A linear form acts on a tensor product of two representations through its composite with
the multiplication. -/
theorem act_tensorObj_eq_act_boxTensor (φ : O →ₗ[k] k) (M N : FDComod k O) :
    FDComod.act φ (FDComod.tensorObj M N) =
      FDComod.act (φ ∘ₗ LinearMap.mul' k O) (boxTensor M N) := by
  have key : ∀ (x : M ⊗[k] O) (y : N ⊗[k] O),
      φ.lTensor (M ⊗[k] N) (FDComod.mulTensor k M N O (x ⊗ₜ y)) =
        (φ ∘ₗ LinearMap.mul' k O).lTensor (M ⊗[k] N)
          (TensorProduct.tensorTensorTensorComm k M O N O (x ⊗ₜ y)) := by
    intro x y
    rw [LinearMap.lTensor_comp]
    rfl
  apply TensorProduct.ext'
  intro m n
  exact congrArg (TensorProduct.rid k (M ⊗[k] N)) (key (M.coact m) (N.coact n))

/-- The form of a fixed tensor commutes with the composite of any linear form with the
multiplication. -/
theorem IsFixedTensor.commute_comp_mul' {t : lieAlgebra k O ⊗[k] lieAlgebra k O}
    (ht : IsFixedTensor t) (φ : O →ₗ[k] k) :
    Commute (pairForm t) (toConv (φ ∘ₗ LinearMap.mul' k O)) := by
  have hl : ∀ z : (O ⊗[k] O) ⊗[k] (O ⊗[k] O),
      φ (LinearMap.mul' k O (TensorProduct.map (Algebra.linearMap k O ∘ₗ (pairForm t).ofConv)
        (LinearMap.mul' k O) z)) =
      LinearMap.mul' k k (TensorProduct.map (pairForm t).ofConv (φ ∘ₗ LinearMap.mul' k O) z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' h h' => simp only [map_add, h, h']
    | tmul x y => simp [Algebra.algebraMap_eq_smul_one]
  have hr : ∀ z : (O ⊗[k] O) ⊗[k] (O ⊗[k] O),
      φ (LinearMap.mul' k O (TensorProduct.map (LinearMap.mul' k O)
        (Algebra.linearMap k O ∘ₗ (pairForm t).ofConv) z)) =
      LinearMap.mul' k k (TensorProduct.map (φ ∘ₗ LinearMap.mul' k O) (pairForm t).ofConv z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' h h' => simp only [map_add, h, h']
    | tmul x y => simp [Algebra.algebraMap_eq_smul_one, mul_comm]
  refine WithConv.ofConv_injective (LinearMap.ext fun x => ?_)
  have h := congrArg φ (LinearMap.congr_fun (congrArg WithConv.ofConv ht.eq) x)
  exact (hl _).symm.trans (h.trans (hr _))

/-- A fixed tensor acts on a tensor product of representations by a morphism of
representations. -/
theorem IsFixedTensor.pairAction_mem_homSubmodule {t : lieAlgebra k O ⊗[k] lieAlgebra k O}
    (ht : IsFixedTensor t) (M N : FDComod k O) :
    (pairAction O M N t : M ⊗[k] N →ₗ[k] M ⊗[k] N) ∈
      FDComod.homSubmodule (FDComod.tensorObj M N) (FDComod.tensorObj M N) := by
  refine FDComod.mem_homSubmodule_of_forall_act_comm (M := FDComod.tensorObj M N)
    (N := FDComod.tensorObj M N) (pairAction O M N t) fun φ => ?_
  rw [act_tensorObj_eq_act_boxTensor, pairAction_eq_act]
  exact (FDComod.act_comp_act _ _ (boxTensor M N)).trans
    ((congrArg (fun F => FDComod.act (WithConv.ofConv F) (boxTensor M N))
      (ht.commute_comp_mul' φ).eq).trans (FDComod.act_comp_act _ _ (boxTensor M N)).symm)

/-- The linear form `a ⊗ b ↦ f a * g b` on `O ⊗ O` of two linear forms on `O`. -/
noncomputable def boxForm (f g : WithConv (O →ₗ[k] k)) : WithConv (O ⊗[k] O →ₗ[k] k) :=
  toConv (LinearMap.mul' k k ∘ₗ TensorProduct.map f.ofConv g.ofConv)

/-- Forms on `O ⊗ O` of pairs of forms on `O` multiply pair by pair. -/
theorem boxForm_mul (f g f' g' : WithConv (O →ₗ[k] k)) :
    boxForm f g * boxForm f' g' = boxForm (f * f') (g * g') := by
  have key : ∀ x y : O ⊗[k] O,
      LinearMap.mul' k k (TensorProduct.map (boxForm f g).ofConv (boxForm f' g').ofConv
        (TensorProduct.tensorTensorTensorComm k O O O O (x ⊗ₜ y))) =
      LinearMap.mul' k k (TensorProduct.map f.ofConv f'.ofConv x) *
        LinearMap.mul' k k (TensorProduct.map g.ofConv g'.ofConv y) := by
    intro x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' h h' => simp only [TensorProduct.add_tmul, map_add, h, h', add_mul]
    | tmul a a' =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' h h' => simp only [TensorProduct.tmul_add, map_add, h, h', mul_add]
      | tmul b b' =>
        simp only [TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
          LinearMap.mul'_apply]
        exact mul_mul_mul_comm (f a) (g b) (f' a') (g' b')
  refine WithConv.ofConv_injective (TensorProduct.ext' fun a b => ?_)
  exact key (comul a) (comul b)

/-- The form of `⁅x, t⁆` is the commutator of the form of `t` with the composite of `x` with the
multiplication. -/
theorem pairForm_lie (x : lieAlgebra k O) (t : lieAlgebra k O ⊗[k] lieAlgebra k O) :
    pairForm ⁅x, t⁆ = toConv (x.1.ofConv ∘ₗ LinearMap.mul' k O) * pairForm t -
      pairForm t * toConv (x.1.ofConv ∘ₗ LinearMap.mul' k O) := by
  have hx : toConv (x.1.ofConv ∘ₗ LinearMap.mul' k O) = boxForm x.1 1 + boxForm 1 x.1 := by
    refine WithConv.ofConv_injective (TensorProduct.ext' fun a b => ?_)
    exact (x.2 a b).trans (add_comm _ _)
  rw [hx]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' h h' =>
    rw [lie_add, map_add, map_add, h, h']; simp only [mul_add, add_mul]; abel
  | tmul D E =>
    have hDE : ∀ D E : lieAlgebra k O, pairForm (D ⊗ₜ E) = boxForm D.1 E.1 := fun _ _ => rfl
    have hsub : ∀ f f' g : WithConv (O →ₗ[k] k),
        boxForm (f - f') g = boxForm f g - boxForm f' g := fun f f' g => by
      refine WithConv.ofConv_injective (TensorProduct.ext' fun a b => ?_)
      exact sub_mul (f a) (f' a) (g b)
    have hsub' : ∀ f g g' : WithConv (O →ₗ[k] k),
        boxForm f (g - g') = boxForm f g - boxForm f g' := fun f g g' => by
      refine WithConv.ofConv_injective (TensorProduct.ext' fun a b => ?_)
      exact mul_sub (f a) (g b) (g' b)
    rw [TensorProduct.LieModule.lie_tmul_right, map_add, hDE, hDE, hDE,
      LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket, Ring.lie_def, Ring.lie_def, hsub,
      hsub', add_mul, mul_add, boxForm_mul, boxForm_mul, boxForm_mul, boxForm_mul, one_mul,
      one_mul, mul_one, mul_one]
    abel

/-- A tensor is determined by its form. -/
theorem pairForm_injective :
    Function.Injective (pairForm : lieAlgebra k O ⊗[k] lieAlgebra k O →ₗ[k] _) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro t ht
  let b := Module.Basis.ofVectorSpace k (lieAlgebra k O)
  have key : ∀ (s : lieAlgebra k O ⊗[k] lieAlgebra k O) (x y : O),
      pairForm s (x ⊗ₜ y) =
        (TensorProduct.equivFinsuppOfBasisLeft b s).sum fun i E => (b i).1 x * E.1 y := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => intro x y; rw [map_zero, map_zero, Finsupp.sum_zero_index]; rfl
    | add s s' h h' =>
      intro x y
      rw [map_add, map_add, Finsupp.sum_add_index' (fun i => mul_zero _)
        (fun i E E' => mul_add ((b i).1 x) (E.1 y) (E'.1 y))]
      exact congrArg₂ (· + ·) (h x y) (h' x y)
    | tmul D E =>
      intro x y
      have hD : (b.repr D).sum (fun i c => c * (b i).1 x) = D.1 x := by
        conv_rhs => rw [← b.linearCombination_repr D, Finsupp.linearCombination_apply]
        let ev : lieAlgebra k O →ₗ[k] k :=
          { toFun := fun D => D.1 x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        change _ = ev _
        rw [map_finsuppSum]
        rfl
      rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul, Finsupp.sum_mapRange_index
        (fun i => mul_zero _)]
      refine (congrArg (· * E.1 y) hD.symm).trans ?_
      rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (mul_right_comm (b.repr D i) ((b i).1 x) (E.1 y)).trans
        (mul_comm _ _)
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  rw [map_zero]
  ext i : 1
  rw [Finsupp.zero_apply]
  refine Subtype.ext (WithConv.ofConv_injective (LinearMap.ext fun y => ?_))
  have h0 : ∑ j ∈ (TensorProduct.equivFinsuppOfBasisLeft b t).support,
      (TensorProduct.equivFinsuppOfBasisLeft b t j).1 y • b j = 0 := by
    refine Subtype.ext (WithConv.ofConv_injective (LinearMap.ext fun x => ?_))
    let ev : lieAlgebra k O →ₗ[k] k :=
      { toFun := fun D => D.1 x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    show ev _ = ev 0
    rw [map_sum, map_zero]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) ((key t x y).symm.trans (by rw [ht]; exact rfl))
    exact mul_comm _ _
  by_cases hi : i ∈ (TensorProduct.equivFinsuppOfBasisLeft b t).support
  · exact linearIndependent_iff'.1 b.linearIndependent _ _ h0 i hi
  · rw [Finsupp.notMem_support_iff.1 hi]

/-- A fixed tensor is killed by the Lie algebra. -/
theorem IsFixedTensor.lie_eq_zero {t : lieAlgebra k O ⊗[k] lieAlgebra k O}
    (ht : IsFixedTensor t) (x : lieAlgebra k O) : ⁅x, t⁆ = 0 := by
  refine pairForm_injective ?_
  rw [map_zero, pairForm_lie, (ht.commute_comp_mul' x.1.ofConv).eq, sub_self]

end Fixed

end AffineGroup
