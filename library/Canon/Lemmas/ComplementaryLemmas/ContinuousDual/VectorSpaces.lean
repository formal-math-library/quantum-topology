import Canon.Lemmas.ComplementaryLemmas.GroupCoinvariants.TwoVariables
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# The dual of the category of vector spaces

A cocontinuous linear functor from the vector spaces over `k` to a linear category with colimits is
determined by its value at `k`, which is arbitrary. In particular the cocontinuous linear functors
from the vector spaces to themselves are the vector spaces. This fails for all functors.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits PrTensor

open ComplementaryLemmas.ModuleFunctors

universe u

namespace ComplementaryLemmas.ContinuousDual

variable {k : Type u} [Field k]

section Evaluation

variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

variable (k L) in
/-- The value at `k` of a cocontinuous linear functor on the vector spaces. -/
def fieldEvaluation : (cocontinuousLinear k (ModuleCat.{u} k) L).FullSubcategory ⥤ L :=
  ObjectProperty.ι _ ⋙ (evaluation _ _).obj (ModuleCat.of k k)

variable (k L) in
/-- Cocontinuous linear functors on the vector spaces are the objects of the target. -/
theorem isEquivalence_fieldEvaluation [HasColimitsOfSize.{u, u} L] :
    (fieldEvaluation k L).IsEquivalence where
  faithful := ⟨fun {F G} η η' h => by
    have := F.property.2.2
    exact ObjectProperty.hom_ext _ (natTrans_ext_of_app_ring h)⟩
  full := ⟨fun {F G} f => by
    obtain ⟨α, hα⟩ := TwoVariables.exists_natTrans_app_field F.property G.property f
    exact ⟨ObjectProperty.homMk α, hα⟩⟩
  essSurj := ⟨fun X => by
    obtain ⟨G, e, hG, -⟩ := exists_functor_of_action (Algebra.ofId k (End X)ᵐᵒᵖ)
    exact ⟨⟨G, hG⟩, ⟨e⟩⟩⟩

end Evaluation

variable (k) in
/-- The category of vector spaces is its own dual: a cocontinuous linear functor from the vector
spaces to themselves is determined by its value at `k`. -/
def vectorDual : (cocontinuousLinear k (ModuleCat.{u} k) (ModuleCat.{u} k)).FullSubcategory ≌
    ModuleCat.{u} k :=
  have := isEquivalence_fieldEvaluation k (ModuleCat.{u} k)
  (fieldEvaluation k (ModuleCat.{u} k)).asEquivalence

/-- The equivalence takes a functor to its value at `k`. -/
theorem vectorDual_functor_obj
    (F : (cocontinuousLinear k (ModuleCat.{u} k) (ModuleCat.{u} k)).FullSubcategory) :
    (vectorDual k).functor.obj F = F.obj.obj (ModuleCat.of k k) :=
  rfl

variable (k) in
/-- The category of all functors from the vector spaces to themselves is not the category of vector
spaces: there is no map from the constant functor `k` to the identity, except zero. -/
theorem isEmpty_equivalence_functor :
    IsEmpty (ModuleCat.{u} k ≌ (ModuleCat.{u} k ⥤ ModuleCat.{u} k)) := by
  refine ⟨fun e => ?_⟩
  let C : ModuleCat.{u} k ⥤ ModuleCat.{u} k := (Functor.const _).obj (ModuleCat.of k k)
  -- an object of the functor category whose value at `k` is `k` comes from a nonzero vector space
  have h₁ : ∀ F : ModuleCat.{u} k ⥤ ModuleCat.{u} k, Nontrivial (F.obj (ModuleCat.of k k)) →
      Nontrivial (e.inverse.obj F) := fun F hF => by
    by_contra! h
    have h₂ : e.inverse.map (𝟙 F) = e.inverse.map 0 := by
      ext x
      exact Subsingleton.elim _ _
    obtain ⟨x, hx⟩ := exists_ne (0 : F.obj (ModuleCat.of k k))
    exact hx (ConcreteCategory.congr_hom
      (congrArg (fun t => t.app (ModuleCat.of k k)) (e.inverse.map_injective h₂)) x)
  have : Nontrivial (e.inverse.obj C) := h₁ C (inferInstanceAs (Nontrivial k))
  have : Nontrivial (e.inverse.obj (𝟭 _)) := h₁ (𝟭 _) (inferInstanceAs (Nontrivial k))
  obtain ⟨v, hv⟩ := exists_ne (0 : e.inverse.obj C)
  obtain ⟨w, hw⟩ := exists_ne (0 : e.inverse.obj (𝟭 _))
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k (e.inverse.obj C), φ v ≠ 0 := by
    by_contra! h
    exact hv ((Module.forall_dual_apply_eq_zero_iff k v).1 h)
  obtain ⟨α, hα⟩ := e.inverse.map_surjective (ModuleCat.ofHom (φ.smulRight w))
  have h₂ : α = 0 := NatTrans.ext (funext fun V =>
    (Category.id_comp (α.app V)).symm.trans ((α.naturality (0 : V ⟶ V)).trans comp_zero))
  rw [h₂, Functor.map_zero] at hα
  exact smul_ne_zero hφ hw (ConcreteCategory.congr_hom hα v).symm

end ComplementaryLemmas.ContinuousDual
