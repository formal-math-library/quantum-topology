/-
Vector spaces in a larger universe.
-/
import Mathlib.Algebra.Field.ULift
import Canon.Lemmas.DefectTQFT.Gray.TensorValue

/-!
# Theories with values in a larger universe

Vector spaces and their scalars can be lifted to a larger universe together. The lift is a braided
monoidal functor, so a theory stays a theory, and the vectors and bilinear maps that it gives to
morphisms are the lifts of the original ones.

## Main definitions

* `DefectTQFT.liftModules`: the functor.

## Main results

* `DefectTQFT.TensorValue.vec_lift`, `DefectTQFT.TensorValue.bilin_lift`: the lifted values.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct ModuleCat.MonoidalCategory

universe w v u u₁

namespace DefectTQFT

/-- The functor that lifts vector spaces, together with their scalars, to a larger universe. -/
def liftModules (k : Type v) [Field k] : ModuleCat.{v} k ⥤ ModuleCat.{max w v} (ULift.{w} k) where
  obj M := ModuleCat.of (ULift.{w} k) (ULift.{w} M)
  map f := ModuleCat.ofHom
    { toFun x := ⟨f x.down⟩
      map_add' x y := congrArg ULift.up (map_add f.hom x.down y.down)
      map_smul' c x := congrArg ULift.up (map_smul f.hom c.down x.down) }

variable {k : Type v} [Field k]

/-- The lift of a tensor product is the tensor product of the lifts. -/
def liftTensor (M N : Type v) [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N] :
    ULift.{w} M ⊗[ULift.{w} k] ULift.{w} N ≃ₗ[ULift.{w} k] ULift.{w} (M ⊗[k] N) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift (LinearMap.mk₂ (ULift.{w} k) (fun x y => ⟨x.down ⊗ₜ y.down⟩)
      (fun _ _ _ => congrArg ULift.up (add_tmul _ _ _)) (fun _ _ _ => rfl)
      (fun _ _ _ => congrArg ULift.up (tmul_add _ _ _))
      (fun _ _ _ => congrArg ULift.up (tmul_smul _ _ _))))
    { toFun t := TensorProduct.lift (LinearMap.mk₂ k
        (fun x y => (⟨x⟩ ⊗ₜ ⟨y⟩ : ULift.{w} M ⊗[ULift.{w} k] ULift.{w} N))
        (fun _ _ _ => add_tmul (ULift.up _) (ULift.up _) (ULift.up _)) (fun _ _ _ => rfl)
        (fun _ _ _ => tmul_add (ULift.up _) (ULift.up _) (ULift.up _))
        (fun c _ _ => tmul_smul (ULift.up c) (ULift.up _) (ULift.up _))) t.down
      map_add' _ _ := map_add _ _ _
      map_smul' c t := map_smul _ c.down t.down }
    (LinearMap.ext fun ⟨t⟩ => by
      induction t with
      | zero => exact map_zero _
      | tmul => rfl
      | add x y hx hy => exact (map_add _ (ULift.up x) (ULift.up y)).trans (congrArg₂ _ hx hy))
    (TensorProduct.ext' fun _ _ => rfl)

instance : (liftModules.{w} k).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (LinearEquiv.refl (ULift.{w} k) (ULift.{w} k)).toModuleIso
      μIso M N := (liftTensor M N).toModuleIso
      μIso_hom_natural_left _ _ := tensor_ext fun _ _ => rfl
      μIso_hom_natural_right _ _ := tensor_ext fun _ _ => rfl
      associativity M N P := tensor_ext₃' fun x y z =>
        (congrArg ULift.up (associator_hom_apply x.down y.down z.down)).trans
          (congrArg (fun t => ((liftModules.{w} k).obj M ◁ (liftTensor N P).toModuleIso.hom ≫
            (liftTensor M (N ⊗ P : ModuleCat.{v} k)).toModuleIso.hom) t)
            (associator_hom_apply (R := ULift.{w} k) x y z).symm)
      left_unitality _ := tensor_ext fun _ _ => rfl
      right_unitality M := tensor_ext fun x y =>
        (rightUnitor_hom_apply (R := ULift.{w} k) x y).trans
          (congrArg ULift.up (rightUnitor_hom_apply (M := M) x.down y.down).symm) }

instance : (liftModules.{w} k).Braided where
  toMonoidal := inferInstance
  braided _ _ := tensor_ext fun _ _ => rfl

namespace TensorValue

variable {C : Type u} [Category.{u₁} C] [MonoidalCategory C] (Z : C ⥤ ModuleCat.{v} k) [Z.Monoidal]

/-- The vector of a morphism under the lifted theory. -/
theorem vec_lift {N : C} (f : 𝟙_ C ⟶ N) :
    vec (k := ULift.{w} k) (Z ⋙ liftModules.{w} k) f = ULift.up (vec Z f) :=
  rfl

/-- The bilinear map of a morphism under the lifted theory. -/
theorem bilin_lift {A B N : C} (f : A ⊗ B ⟶ N) (x : Z.obj A) (y : Z.obj B) :
    bilin (k := ULift.{w} k) (Z ⋙ liftModules.{w} k) f (ULift.up x) (ULift.up y) =
      ULift.up (bilin Z f x y) :=
  rfl

end TensorValue

end DefectTQFT

end
