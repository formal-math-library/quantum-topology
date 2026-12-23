import Canon.Lemmas.ComplementaryLemmas.GroupCoinvariants.Coefficients
import Canon.Lemmas.PrTensor.Tensor
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Colimits of comodules

Maps of comodules over a Hopf algebra form vector spaces, and the underlying vector space of a
comodule is left adjoint to the cofree comodule, so it preserves colimits.  So the action of the
comodules on vector spaces is linear and preserves colimits in each variable.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct Coalgebra PrTensor

open ComplementaryLemmas.BalancedAction

universe u

namespace ComplementaryLemmas.ComoduleAction

variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H]

/-- The maps between two comodules form an abelian group. -/
@[reducible]
def preadditive : Preadditive (ComodCat.{u} k H) where
  homGroup c d := inferInstanceAs (AddCommGroup (c.comodule.hom d.comodule))
  add_comp _ _ _ f f' g := Subtype.ext (LinearMap.comp_add f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (LinearMap.add_comp f.1 g'.1 g.1)

attribute [local instance] preadditive

/-- The maps between two comodules form a vector space. -/
@[reducible]
def linear : Linear k (ComodCat.{u} k H) where
  homModule c d := inferInstanceAs (Module k (c.comodule.hom d.comodule))
  smul_comp _ _ _ a f g := Subtype.ext (LinearMap.comp_smul g.1 a f.1)
  comp_smul _ _ _ f a g := Subtype.ext (LinearMap.smul_comp a g.1 f.1)

attribute [local instance] linear

/-- The underlying vector space of a comodule. -/
def forget : ComodCat.{u} k H ⥤ ModuleCat.{u} k where
  obj c := c.carrier
  map f := underlying f

/-- The cofree comodule on a vector space, as a functor. -/
def cofreeFunctor : ModuleCat.{u} k ⥤ ComodCat.{u} k H where
  obj Y := cofree H Y
  map {Y Z} g := ⟨g.hom.lTensor H, by
    refine TensorProduct.ext' fun h y => ?_
    change TensorProduct.assoc k H H Z (comul (R := k) h ⊗ₜ g.hom y) =
      (g.hom.lTensor H).lTensor H (TensorProduct.assoc k H H Y (comul (R := k) h ⊗ₜ y))
    induction comul (R := k) h using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => rw [add_tmul, map_add, hs, ht, add_tmul, map_add, map_add]
    | tmul a b => rfl⟩
  map_id Y := Subtype.ext (LinearMap.lTensor_id H Y)
  map_comp f g := Subtype.ext (LinearMap.lTensor_comp H g.hom f.hom)

/-- The underlying vector space is left adjoint to the cofree comodule. -/
def adjunction : forget k H ⊣ cofreeFunctor k H where
  unit := { app := fun c => coactHom c, naturality := fun c d f => Subtype.ext f.2 }
  counit :=
    { app := fun Y => cofreeCounit Y
      naturality := fun Y Z g => by
        refine ModuleCat.hom_ext (TensorProduct.ext' fun h y => ?_)
        exact (map_smul g.hom (counit (R := k) h) y).symm }
  left_triangle_components c := ModuleCat.hom_ext c.comodule.counit_coact
  right_triangle_components Y := by
    refine Subtype.ext (TensorProduct.ext' fun h y => ?_)
    have key (t : H ⊗[k] H) : ((TensorProduct.lid k Y).toLinearMap ∘ₗ
        (counit (A := H)).rTensor Y).lTensor H (TensorProduct.assoc k H H Y (t ⊗ₜ y)) =
          TensorProduct.rid k H ((counit (R := k)).lTensor H t) ⊗ₜ[k] y := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => rw [add_tmul, map_add, map_add, hs, ht, map_add, map_add, add_tmul]
      | tmul a b => exact (TensorProduct.smul_tmul (counit (R := k) b) a y).symm
    refine (key (comul (R := k) h)).trans ?_
    rw [lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]
    rfl

/-- The underlying vector space of a comodule is linear in it and preserves colimits. -/
theorem isCocontinuousLinear_forget : IsCocontinuousLinear k (forget k H) :=
  ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩, (adjunction k H).leftAdjoint_preservesColimits⟩

attribute [local instance] leftAction

/-- The action of comodules on vector spaces is linear and preserves colimits in each variable. -/
theorem isCocontinuousBilinear_curriedAction : IsCocontinuousBilinear k
    (MonoidalLeftAction.curriedAction (ComodCat.{u} k H) (ModuleCat.{u} k)) := by
  have h := (isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor
  exact ⟨fun c => h.1 c.carrier, fun V => (isCocontinuousLinear_forget k H).comp k (h.2 V)⟩

end ComplementaryLemmas.ComoduleAction
