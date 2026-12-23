import Canon.Lemmas.Comodule.Comonadic
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# Cofree comodules

The cofree comodule on a vector space `V` is `V ⊗ A`.  It is right adjoint to the forgetful
functor, it is injective, and the coaction embeds every comodule in a cofree one.

## Main results

* `Comod.cofree`, `Comod.forgetCofreeAdj`: the right adjoint of the forgetful functor.
* `Comod.injective_cofree`, `Comod.coactHom`, `Comod.instEnoughInjectives`.
-/

open scoped TensorProduct

open CategoryTheory Limits

universe u

noncomputable section

namespace Comod

variable (k : Type u) [Field k] (A : Type u) [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- The cofree comodule functor `V ↦ V ⊗ A`. -/
def cofree : ModuleCat.{u} k ⥤ Comod.{u, u, u} k A :=
  (tensorComonad k A).cofree ⋙ (equivCoalgebra k A).inverse

/-- Cofree comodules are right adjoint to the forgetful functor. -/
def forgetCofreeAdj : forget k A ⊣ cofree k A :=
  ((equivCoalgebra k A).toAdjunction.comp (tensorComonad k A).adj)

instance : (forget k A).IsLeftAdjoint := ⟨_, ⟨forgetCofreeAdj k A⟩⟩

instance : (cofree k A).IsRightAdjoint := ⟨_, ⟨forgetCofreeAdj k A⟩⟩

instance : (cofree k A).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The coaction as a map to the cofree comodule on the underlying space. -/
def coactHom (M : Comod.{u, u, u} k A) : M ⟶ (cofree k A).obj ((forget k A).obj M) :=
  (forgetCofreeAdj k A).unit.app M

variable {k A}

/-- The map to the cofree comodule is the coaction. -/
theorem toLinearMap_coactHom (M : Comod.{u, u, u} k A) :
    Hom.toLinearMap (coactHom k A M) = M.coact := by
  refine (congrArg Hom.toLinearMap (show coactHom k A M = _ from
    Adjunction.comp_unit_app _ _ _)).trans ?_
  simp [equivCoalgebra, Comonad.adj, Adjunction.mkOfHomEquiv]
  change (LinearMap.id : M.carrier →ₗ[k] M.carrier).rTensor A ∘ₗ M.coact ∘ₗ LinearMap.id = _
  rw [LinearMap.rTensor_id, LinearMap.id_comp, LinearMap.comp_id]

/-- The coaction is injective. -/
theorem injective_coact (M : Comod.{u, u, u} k A) : Function.Injective M.coact := fun v w h => by
  have := congrArg ((Coalgebra.counit (R := k) (A := A)).lTensor M.carrier) h
  rw [M.counit_apply, M.counit_apply] at this
  simpa using congrArg (TensorProduct.rid k M.carrier) this

/-- A map of comodules with injective linear map is a monomorphism. -/
theorem mono_of_injective' {M N : Comod.{u, u, u} k A} (f : M ⟶ N)
    (h : Function.Injective (Hom.toLinearMap f)) : Mono f :=
  (forget k A).mono_of_mono_map ((ModuleCat.mono_iff_injective ((forget k A).map f)).2 h)

instance (M : Comod.{u, u, u} k A) : Mono (coactHom k A M) :=
  mono_of_injective' _ (by rw [toLinearMap_coactHom]; exact injective_coact M)

/-- Cofree comodules are injective. -/
theorem injective_cofree (V : ModuleCat.{u} k) : Injective ((cofree k A).obj V) := by
  have : Module.Injective k V := Module.injective_of_isSemisimpleRing k V
  exact (forgetCofreeAdj k A).map_injective _
    (Module.injective_object_of_injective_module k V)

instance instEnoughInjectives : EnoughInjectives (Comod.{u, u, u} k A) :=
  ⟨fun M => ⟨⟨(cofree k A).obj ((forget k A).obj M), injective_cofree _, coactHom k A M,
    inferInstance⟩⟩⟩

end Comod
