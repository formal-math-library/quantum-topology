import Canon.CategoryTheory.Monoidal.Tannakian.FiberFunctor
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.LinearAlgebra.Trace

/-!
# Tensor functors keep the dimension

An object `X` of a symmetric monoidal category with a dual `Y` has a dimension, the endomorphism
`𝟙 ⟶ X ⊗ Y ⟶ Y ⊗ X ⟶ 𝟙` of the unit.  A symmetric monoidal functor keeps it, and for a vector space
it is the ordinary dimension.  So a linear symmetric monoidal functor from the representations of a
group to vector spaces over a field of characteristic zero takes a representation of dimension `n`
to a space of dimension `n`.

## Main results

* `ComplementaryLemmas.finite_and_map_braiding_eq`: the image of an object with a dual is a space of finite
  dimension, and its dimension is the value of the dimension of the object.
* `ComplementaryLemmas.moduleFinite_obj`: symmetric monoidal functors take representations of finite
  dimension to spaces of finite dimension.
* `ComplementaryLemmas.finrank_obj_eq_finrank`: linear symmetric monoidal functors keep the dimension of
  representations.
* `ComplementaryLemmas.finrank_tannakianTorsor`: the vector bundles associated with a torsor have the rank
  of the representation.
-/

universe u v v₁ u₁

open CategoryTheory MonoidalCategory TensorProduct

namespace ComplementaryLemmas

variable {k : Type u} [Field k]

/-- A vector space `M` with a copairing and a pairing that cancel has finite dimension, and the
pairing takes the copairing to this dimension. -/
theorem finite_and_natCast_finrank_eq {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (c : N ⊗[k] M) (e : N →ₗ[k] Module.Dual k M)
    (h : dualTensorHom k M M (LinearMap.rTensor M e c) = LinearMap.id) :
    Module.Finite k M ∧ (Module.finrank k M : k) = contractLeft k M (LinearMap.rTensor M e c) := by
  have hM : Module.Finite k M := Module.Finite.of_one_mem_range_dualTensorHom ⟨_, h⟩
  refine ⟨hM, ?_⟩
  rw [← LinearMap.trace_eq_contract_apply, h, LinearMap.trace_id]

/-- The dimension of an object of `ModuleCat k` with a copairing and a pairing that cancel. -/
theorem finite_and_hom_braiding_eq {M N : ModuleCat.{u} k} (c : 𝟙_ (ModuleCat.{u} k) ⟶ M ⊗ N)
    (e : N ⊗ M ⟶ 𝟙_ (ModuleCat.{u} k))
    (h : c ▷ M ≫ (α_ M N M).hom ≫ M ◁ e = (λ_ M).hom ≫ (ρ_ M).inv) :
    Module.Finite k M ∧ (c ≫ (β_ M N).hom ≫ e).hom (1 : k) = (Module.finrank k M : k) := by
  let e' : N →ₗ[k] Module.Dual k M := TensorProduct.curry e.hom
  have key : ∀ (s : M ⊗[k] N) (m : M), TensorProduct.rid k M (LinearMap.lTensor M e.hom
      (TensorProduct.assoc k M N M (s ⊗ₜ m))) =
        dualTensorHom k M M (LinearMap.rTensor M e' (TensorProduct.comm k M N s)) m := fun s m => by
    induction s with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy, LinearMap.add_apply]
    | tmul x y => simp [e']
  have h1 := finite_and_natCast_finrank_eq (TensorProduct.comm k M N (c.hom (1 : k))) e' (by
    ext m
    rw [← key]
    have h2 : LinearMap.lTensor M e.hom (TensorProduct.assoc k M N M (c.hom (1 : k) ⊗ₜ m)) =
        ((1 : k) • m) ⊗ₜ[k] (1 : k) := congrArg (fun f => f.hom ((1 : k) ⊗ₜ[k] m)) h
    rw [h2]
    simp)
  refine ⟨h1.1, h1.2.symm ▸ ?_⟩
  have h3 : ∀ s : M ⊗[k] N, e.hom (TensorProduct.comm k M N s) =
      contractLeft k M (LinearMap.rTensor M e' (TensorProduct.comm k M N s)) := fun s => by
    induction s with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [e']
  exact h3 _

section Functor

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- A monoidal functor takes a coevaluation and an evaluation to maps that cancel. -/
theorem map_coevaluation_evaluation {D : Type*} [Category* D] [MonoidalCategory D] (F : C ⥤ D)
    [F.Monoidal] (X Y : C) [ExactPairing X Y] :
    (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ▷ F.obj X ≫ (α_ (F.obj X) (F.obj Y) (F.obj X)).hom ≫
      F.obj X ◁ (μ F Y X ≫ F.map (ε_ X Y) ≫ η F) = (λ_ (F.obj X)).hom ≫ (ρ_ (F.obj X)).inv := by
  have h := congrArg
    (fun f => ε F ▷ F.obj X ≫ μ F (𝟙_ C) X ≫ F.map f ≫ δ F X (𝟙_ C) ≫ F.obj X ◁ η F)
    (ExactPairing.evaluation_coevaluation X Y)
  refine Eq.trans ?_ (h.trans ?_)
  · simp only [Functor.map_comp, map_whiskerRight, map_whiskerLeft, map_associator,
      comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_δ_assoc]
  · simp

variable [BraidedCategory C]

/-- A symmetric monoidal functor to vector spaces takes an object with a dual to a space of finite
dimension, and the dimension of this space is the value of the dimension of the object. -/
theorem finite_and_map_braiding_eq (F : C ⥤ ModuleCat.{u} k) [F.Braided] (X Y : C)
    [ExactPairing X Y] : Module.Finite k (F.obj X) ∧
      (ε F ≫ F.map (η_ X Y ≫ (β_ X Y).hom ≫ ε_ X Y) ≫ η F).hom (1 : k) =
        (Module.finrank k (F.obj X) : k) := by
  have h := finite_and_hom_braiding_eq _ _ (map_coevaluation_evaluation F X Y)
  refine ⟨h.1, Eq.trans ?_ h.2⟩
  rw [show ε F ≫ F.map (η_ X Y ≫ (β_ X Y).hom ≫ ε_ X Y) ≫ η F =
    (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫ (β_ (F.obj X) (F.obj Y)).hom ≫
      μ F Y X ≫ F.map (ε_ X Y) ≫ η F by simp [Functor.map_braiding]]

/-- Two linear symmetric monoidal functors to vector spaces over a field of characteristic zero take
an object with a dual to spaces of the same dimension, if its own dimension is a scalar. -/
theorem finrank_obj_eq_finrank_obj [CharZero k] [Preadditive C] [Linear k C]
    (F F' : C ⥤ ModuleCat.{u} k) [F.Braided] [F'.Braided] [F.Additive] [F'.Additive] [F.Linear k]
    [F'.Linear k] (X Y : C) [ExactPairing X Y] {a : k}
    (h : η_ X Y ≫ (β_ X Y).hom ≫ ε_ X Y = a • 𝟙 (𝟙_ C)) :
    Module.finrank k (F.obj X) = Module.finrank k (F'.obj X) := by
  have h1 := (finite_and_map_braiding_eq F X Y).2
  have h2 := (finite_and_map_braiding_eq F' X Y).2
  rw [h] at h1 h2
  refine Nat.cast_injective (R := k) (h1.symm.trans (Eq.trans ?_ h2))
  simp

end Functor

section Representation

variable {G : Type v} [Group G]

/-- A symmetric monoidal functor, applied to representations, is symmetric monoidal. -/
abbrev mapActionBraided {V W : Type*} [Category* V] [Category* W] [MonoidalCategory V]
    [MonoidalCategory W] [BraidedCategory V] [BraidedCategory W] (F : V ⥤ W) [F.Braided] :
    (F.mapAction G).Braided where
  braided X Y := Action.Hom.ext (Functor.LaxBraided.braided (F := F) X.V Y.V)

attribute [local instance] mapActionBraided

/-- An endomorphism of the trivial representation of dimension one is a scalar. -/
theorem exists_eq_smul_id
    (f : 𝟙_ (Action (FGModuleCat.{u} k) G) ⟶ 𝟙_ (Action (FGModuleCat.{u} k) G)) :
    ∃ a : k, f = a • 𝟙 _ := by
  refine ⟨f.hom.hom.hom (1 : k), ?_⟩
  refine Action.Hom.ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext_ring ?_)))
  exact (mul_one _).symm

/-- A representation of finite dimension, in the category of spaces of finite dimension. -/
abbrev toFGModuleCat (V : Action (ModuleCat.{u} k) G) [Module.Finite k V.V] :
    Action (FGModuleCat.{u} k) G where
  V := FGModuleCat.of k V.V
  ρ := {
    toFun g := ObjectProperty.homMk (V.ρ g)
    map_one' := by rw [map_one]; rfl
    map_mul' g h := by rw [map_mul]; rfl }

variable (F : Action (ModuleCat.{u} k) G ⥤ ModuleCat.{u} k) [F.Braided]
  (V : Action (ModuleCat.{u} k) G) [Module.Finite k V.V]

/-- A symmetric monoidal functor takes a representation of finite dimension to a space of finite
dimension. -/
theorem moduleFinite_obj : Module.Finite k (F.obj V) :=
  (finite_and_map_braiding_eq ((ModuleCat.isFG k).ι.mapAction G ⋙ F) (toFGModuleCat V)
    (toFGModuleCat V)ᘁ).1

/-- **Tensor functors keep the dimension.**  A linear symmetric monoidal functor from the
representations of a group to vector spaces over a field of characteristic zero takes a
representation of finite dimension to a space of the same dimension. -/
theorem finrank_obj_eq_finrank [CharZero k] [F.Additive] [F.Linear k] :
    Module.finrank k (F.obj V) = Module.finrank k V.V := by
  obtain ⟨a, ha⟩ := exists_eq_smul_id (η_ (toFGModuleCat V) (toFGModuleCat V)ᘁ ≫
    (β_ (toFGModuleCat V) (toFGModuleCat V)ᘁ).hom ≫ ε_ (toFGModuleCat V) (toFGModuleCat V)ᘁ)
  exact finrank_obj_eq_finrank_obj ((ModuleCat.isFG k).ι.mapAction G ⋙ F)
    (Action.forget (FGModuleCat.{u} k) G ⋙ (ModuleCat.isFG k).ι) _ _ ha

/-- The vector bundle over a point that a torsor associates with a representation has the rank of
this representation. -/
theorem finrank_tannakianTorsor (k : Type u) [Field k] [CharZero k] {G : Type v} [Group G]
    (T : TannakianTorsor k (Action (ModuleCat.{u} k) G) (ModuleCat.{u} k))
    (V : Action (ModuleCat.{u} k) G) [Module.Finite k V.V] :
    Module.finrank k (T.toFunctor.obj V) = Module.finrank k V.V :=
  finrank_obj_eq_finrank T.toFunctor V

end Representation

end ComplementaryLemmas
