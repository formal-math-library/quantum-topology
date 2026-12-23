/-
A theory over the complex numbers in any universe.
-/
import Canon.Bordism.PartitionFunction
import Canon.Bordism.SemisimpleFusionAlgebra
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Module.ULift
import Mathlib.Analysis.Complex.Basic

/-!
# Theories over the complex numbers in any universe

Lifting modules over `ℂ` to a universe is a symmetric monoidal functor to the modules over the
lifted field.  A theory followed by it has the lifted values, and is semisimple if the theory is,
the algebras being lifted.

## Main definitions

* `BordismB.HandleCalculus.SquareFree.liftFunctor`: the functor.
* `BordismB.HandleCalculus.SquareFree.liftTQFT`: the lifted theory.

## Main results

* `BordismB.HandleCalculus.SquareFree.isSemisimple_liftTQFT`, `partitionFunction_liftTQFT`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct

noncomputable section

universe u

namespace BordismB.HandleCalculus.SquareFree

/-- Lifting modules over the complex numbers to a universe. -/
def liftFunctor : ModuleCat.{0} ℂ ⥤ ModuleCat.{u} (ULift.{u} ℂ) where
  obj M := ModuleCat.of (ULift.{u} ℂ) (ULift.{u} M)
  map f := ModuleCat.ofHom
    { toFun := fun x => ULift.up (f.hom x.down)
      map_add' := fun x y => ULift.ext _ _ (f.hom.map_add x.down y.down)
      map_smul' := fun a x => ULift.ext _ _ (f.hom.map_smul a.down x.down) }
  map_id _ := rfl
  map_comp _ _ := rfl

variable (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The product of the lifts to the lift of the product. -/
def liftProduct :
    ULift.{u} V ⊗[ULift.{u} ℂ] ULift.{u} W →ₗ[ULift.{u} ℂ] ULift.{u} (V ⊗[ℂ] W) :=
  TensorProduct.lift (LinearMap.mk₂ (ULift.{u} ℂ) (fun x y => ULift.up (x.down ⊗ₜ[ℂ] y.down))
    (fun x x' y => ULift.ext _ _ (TensorProduct.add_tmul x.down x'.down y.down))
    (fun a x y => ULift.ext _ _ (TensorProduct.smul_tmul' a.down x.down y.down).symm)
    (fun x y y' => ULift.ext _ _ (TensorProduct.tmul_add x.down y.down y'.down))
    fun a x y => ULift.ext _ _ (TensorProduct.tmul_smul a.down x.down y.down))

/-- The product of the lifts is the lift of the product. -/
def liftProductEquiv :
    ULift.{u} V ⊗[ULift.{u} ℂ] ULift.{u} W ≃ₗ[ULift.{u} ℂ] ULift.{u} (V ⊗[ℂ] W) :=
  let g : V ⊗[ℂ] W →+ ULift.{u} V ⊗[ULift.{u} ℂ] ULift.{u} W :=
    TensorProduct.liftAddHom
      (AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
        (fun y => (ULift.up x : ULift.{u} V) ⊗ₜ[ULift.{u} ℂ] (ULift.up y : ULift.{u} W))
        fun y y' => TensorProduct.tmul_add (ULift.up x) (ULift.up y) (ULift.up y'))
        fun x x' => AddMonoidHom.ext fun y =>
          TensorProduct.add_tmul (ULift.up x) (ULift.up x') (ULift.up y))
      fun a x y => TensorProduct.smul_tmul (ULift.up.{u} a) (ULift.up x) (ULift.up y)
  { liftProduct V W with
    invFun := fun z => g z.down
    left_inv := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => exact map_zero g
      | tmul x y => rfl
      | add z z' hz hz' =>
        show g ((liftProduct V W (z + z')).down) = z + z'
        rw [map_add]
        exact (map_add g _ _).trans (congrArg₂ _ hz hz')
    right_inv := fun ⟨z⟩ => by
      show liftProduct V W (g z) = ULift.up z
      induction z using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]; rfl
      | tmul x y => rfl
      | add z z' hz hz' => rw [map_add, map_add, hz, hz']; rfl }

/-- The monoidal structure of the lifting. -/
def liftCore : liftFunctor.{u}.CoreMonoidal where
  εIso := LinearEquiv.toModuleIso
    { toFun := fun a => ULift.up a.down
      invFun := fun a => ULift.up a.down
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  μIso M N := (liftProductEquiv M N).toModuleIso
  μIso_hom_natural_left _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  μIso_hom_natural_right _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  associativity _ _ _ := ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  left_unitality _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  right_unitality _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- **The lifting is symmetric monoidal.** -/
@[instance_reducible]
def liftBraided : liftFunctor.{u}.Braided :=
  { liftCore.toMonoidal with
    braided := fun _ _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl) }

variable {m : ℕ}

/-- The partition function, carried to the value on the empty manifold. -/
theorem ε_partitionFunction {k : Type u} [CommRing k] (Z : TQFT m (ModuleCat.{u} k))
    (X : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m)) :
    (ε Z.toFunctor).hom (Z.partitionFunction X) =
      (Z.map (Hom.mk X : ClosedOrientedManifold.empty m ⟶ ClosedOrientedManifold.empty m)).hom
        ((ε Z.toFunctor).hom (1 : k)) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (Functor.Monoidal.η_ε Z.toFunctor)) _

/-- A theory over the complex numbers lifted to a universe. -/
def liftTQFT (Z : TQFT m (ModuleCat.{0} ℂ)) : TQFT m (ModuleCat.{u} (ULift.{u} ℂ)) :=
  let _ := liftBraided.{u}
  TQFT.ofBraided (Z.toFunctor ⋙ liftFunctor) inferInstance

variable {V W} {m₂ : V →ₗ[ℂ] V →ₗ[ℂ] V} {e : V}

/-- A semisimple algebra on a module lifts. -/
theorem exists_lift_algebra
    (h : ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℂ R) (φ : V ≃ₗ[ℂ] R),
      φ e = 1 ∧ (∀ x y, φ (m₂ x y) = φ x * φ y) ∧ IsSemisimpleRing R) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra (ULift.{u} ℂ) R)
      (φ : ULift.{u} V ≃ₗ[ULift.{u} ℂ] R),
      φ (ULift.up e) = 1 ∧
        (∀ x y, φ (ULift.up (m₂ x.down y.down)) = φ x * φ y) ∧ IsSemisimpleRing R := by
  obtain ⟨R, _, _, φ, h1, hmul, hR⟩ := h
  let _ : Algebra (ULift.{u} ℂ) (ULift.{u} R) :=
    { algebraMap := ((ULift.ringEquiv (R := R)).symm.toRingHom.comp (algebraMap ℂ R)).comp
        (ULift.ringEquiv (R := ℂ)).toRingHom
      smul := (· • ·)
      commutes' := fun a x => ULift.ext _ _ (Algebra.commutes a.down x.down)
      smul_def' := fun a x => ULift.ext _ _ (Algebra.smul_def a.down x.down) }
  refine ⟨ULift.{u} R, inferInstance, inferInstance,
    { toFun := fun x => ULift.up (φ x.down)
      invFun := fun x => ULift.up (φ.symm x.down)
      map_add' := fun x y => ULift.ext _ _ (map_add φ x.down y.down)
      map_smul' := fun a x => ULift.ext _ _ (map_smul φ a.down x.down)
      left_inv := fun x => ULift.ext _ _ (φ.symm_apply_apply x.down)
      right_inv := fun x => ULift.ext _ _ (φ.apply_symm_apply x.down) },
    ULift.ext _ _ h1, fun x y => ULift.ext _ _ (hmul x.down y.down), ?_⟩
  exact (ULift.ringEquiv (R := R)).symm.isSemisimpleRing

/-- The lift of a semisimple theory is semisimple. -/
theorem isSemisimple_liftTQFT {Z : TQFT 3 (ModuleCat.{0} ℂ)} (hZ : Z.IsSemisimple) :
    (liftTQFT.{u} Z).IsSemisimple := by
  refine ⟨fun W ι P ι' hW hP => ?_, fun Y e W ι P ι' he hW hP => ?_⟩
  · exact exists_lift_algebra (m₂ := TensorProduct.curry (μ Z.toFunctor _ _ ≫ Z.map (Hom.mk P :
      ClosedOrientedManifold.sphere 3 ⊗ ClosedOrientedManifold.sphere 3 ⟶
        ClosedOrientedManifold.sphere 3)).hom) (hZ.1 W ι P ι' hW hP)
  · exact exists_lift_algebra (m₂ := TensorProduct.curry (μ Z.toFunctor _ _ ≫
      Z.map (Hom.mk P : Y ⊗ Y ⟶ Y)).hom) (hZ.2 Y e W ι P ι' he hW hP)

/-- The partition functions of the lift are the lifted ones. -/
theorem partitionFunction_liftTQFT (Z : TQFT m (ModuleCat.{0} ℂ))
    (X : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m)) :
    (liftTQFT.{u} Z).partitionFunction X = ULift.up (Z.partitionFunction X) := by
  have hinj := ((CategoryTheory.asIso (ε (liftTQFT.{u} Z).toFunctor)).toLinearEquiv).injective
  refine hinj ((ε_partitionFunction _ X).trans ?_)
  exact (congrArg ULift.up (ε_partitionFunction Z X)).symm

end BordismB.HandleCalculus.SquareFree

end
