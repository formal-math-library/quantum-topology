/-
The monoidal structure and the braiding of the category of topologically free modules.
-/
import Mathlib.CategoryTheory.Monoidal.Category
import Canon.Hadic.Bialgebra
import Canon.Hadic.Module
import Canon.Lemmas.Hadic.ModuleMonoidal

/-!
# The tensor category of topologically free modules over an `h`-adic algebra

Let `A` be an algebra over the power series ring `k⟦X⟧`, `h = X`, with a coproduct
`Δ : A → A ⊗̂ A` and a counit `ε : A → k⟦X⟧`.  This file puts the tensor product, the unit and
the constraints on the category of topologically free `A`-modules of `Canon.Hadic.Module`, and
defines the braiding attached to an element `R` of `A ⊗̂ A`.

## Main definitions

* `Hadic.TopologicallyFreeModule.monoidalStruct h`: the tensor product, the unit and the
  constraints, for a proof `h` of the bialgebra axioms `Hadic.IsBialgebra k Δ ε`.
* `Hadic.TopologicallyFreeModule.braidHom Δ R X Y`: the action of `R` followed by the exchange
  of the two factors.
-/

universe u v

open CategoryTheory PowerSeries
open scoped TensorProduct

namespace Hadic

section Intertwine

variable {k : Type*} [CommRing k] {V V' W W' : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup V'] [Module k V'] [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']

/-- A two-sided inverse of an intertwining series intertwines in the other direction. -/
theorem Intertwines.inverse {f : ℕ → (V →ₗ[k] W)} {f' : ℕ → (W →ₗ[k] V)}
    {a : FormalSeries (Module.End k V)} {b : FormalSeries (Module.End k W)}
    (h : Intertwines f a b) (h₁ : FormalHom.comp f' f = FormalHom.const LinearMap.id)
    (h₂ : FormalHom.comp f f' = FormalHom.const LinearMap.id) : Intertwines f' b a :=
  FormalHom.comp_eq_comp_of_inverse h h₁ h₂

theorem toPowerSeries_map_rTensor (a : FormalSeries (Module.End k V)) :
    FormalSeries.toPowerSeries (FormalSeries.map (Module.End.rTensorAlgHom k V W) a) =
      PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k V W) (FormalSeries.toPowerSeries a) :=
  rfl

theorem toPowerSeries_map_lTensor (a : FormalSeries (Module.End k V)) :
    FormalSeries.toPowerSeries (FormalSeries.map (Module.End.lTensorAlgHom k V W) a) =
      PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k V W) (FormalSeries.toPowerSeries a) :=
  rfl

theorem commute_map_rTensor_map_lTensor (a : FormalSeries (Module.End k V))
    (b : FormalSeries (Module.End k W)) :
    Commute (FormalSeries.map (Module.End.rTensorAlgHom k V W) a)
      (FormalSeries.map (Module.End.lTensorAlgHom k W V) b) :=
  FormalHom.commute_mapAlgHom_rTensor_lTensor (FormalSeries.toPowerSeries a)
    (FormalSeries.toPowerSeries b)

theorem Intertwines.map_rTensor {f : ℕ → (V →ₗ[k] V')} {a : FormalSeries (Module.End k V)}
    {a' : FormalSeries (Module.End k V')} (h : Intertwines f a a') :
    Intertwines (FormalHom.rTensor W f) (FormalSeries.map (Module.End.rTensorAlgHom k V W) a)
      (FormalSeries.map (Module.End.rTensorAlgHom k V' W) a') := by
  unfold Intertwines at h ⊢
  rw [toPowerSeries_map_rTensor, toPowerSeries_map_rTensor, ← FormalHom.rTensor_ofSeries,
    ← FormalHom.rTensor_ofSeries, ← FormalHom.rTensor_comp, ← FormalHom.rTensor_comp, h]

theorem Intertwines.map_lTensor {f : ℕ → (V →ₗ[k] V')} {a : FormalSeries (Module.End k V)}
    {a' : FormalSeries (Module.End k V')} (h : Intertwines f a a') :
    Intertwines (FormalHom.lTensor W f) (FormalSeries.map (Module.End.lTensorAlgHom k V W) a)
      (FormalSeries.map (Module.End.lTensorAlgHom k V' W) a') := by
  unfold Intertwines at h ⊢
  rw [toPowerSeries_map_lTensor, toPowerSeries_map_lTensor, ← FormalHom.lTensor_ofSeries,
    ← FormalHom.lTensor_ofSeries, ← FormalHom.lTensor_comp, ← FormalHom.lTensor_comp, h]

theorem intertwines_rTensor_map_lTensor (f : ℕ → (V →ₗ[k] V'))
    (b : FormalSeries (Module.End k W)) :
    Intertwines (FormalHom.rTensor W f) (FormalSeries.map (Module.End.lTensorAlgHom k W V) b)
      (FormalSeries.map (Module.End.lTensorAlgHom k W V') b) := by
  unfold Intertwines
  rw [toPowerSeries_map_lTensor, toPowerSeries_map_lTensor, ← FormalHom.lTensor_ofSeries,
    ← FormalHom.lTensor_ofSeries]
  exact FormalHom.rTensor_comp_lTensor f _

theorem intertwines_lTensor_map_rTensor (f : ℕ → (W →ₗ[k] W'))
    (a : FormalSeries (Module.End k V)) :
    Intertwines (FormalHom.lTensor V f) (FormalSeries.map (Module.End.rTensorAlgHom k V W) a)
      (FormalSeries.map (Module.End.rTensorAlgHom k V W') a) := by
  unfold Intertwines
  rw [toPowerSeries_map_rTensor, toPowerSeries_map_rTensor, ← FormalHom.rTensor_ofSeries,
    ← FormalHom.rTensor_ofSeries]
  exact (FormalHom.rTensor_comp_lTensor _ f).symm

theorem intertwines_comm_map_rTensor (a : FormalSeries (Module.End k V)) :
    Intertwines (FormalHom.const (TensorProduct.comm k V W).toLinearMap)
      (FormalSeries.map (Module.End.rTensorAlgHom k V W) a)
      (FormalSeries.map (Module.End.lTensorAlgHom k V W) a) := by
  unfold Intertwines
  rw [FormalHom.const_comp, FormalHom.comp_const]
  funext n
  rw [toPowerSeries_map_rTensor, toPowerSeries_map_lTensor, FormalHom.ofSeries_apply,
    FormalHom.ofSeries_apply, FormalHom.coeff_mapAlgHom_rTensor,
    FormalHom.coeff_mapAlgHom_lTensor]
  apply TensorProduct.ext'
  intro v w
  simp

theorem intertwines_comm_map_lTensor (b : FormalSeries (Module.End k W)) :
    Intertwines (FormalHom.const (TensorProduct.comm k V W).toLinearMap)
      (FormalSeries.map (Module.End.lTensorAlgHom k W V) b)
      (FormalSeries.map (Module.End.rTensorAlgHom k W V) b) := by
  unfold Intertwines
  rw [FormalHom.const_comp, FormalHom.comp_const]
  funext n
  rw [toPowerSeries_map_rTensor, toPowerSeries_map_lTensor, FormalHom.ofSeries_apply,
    FormalHom.ofSeries_apply, FormalHom.coeff_mapAlgHom_rTensor,
    FormalHom.coeff_mapAlgHom_lTensor]
  apply TensorProduct.ext'
  intro v w
  simp

theorem intertwines_ofSeries {r a a' : FormalSeries (Module.End k V)} (h : r * a = a' * r) :
    Intertwines (FormalHom.ofSeries (FormalSeries.toPowerSeries r)) a a' := by
  unfold Intertwines
  rw [← FormalHom.ofSeries_mul, ← FormalHom.ofSeries_mul, ← map_mul, ← map_mul, h]

end Intertwine

namespace TopologicallyFreeModule

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A]

/-- A series intertwining the actions on the first factors, tensored with the identity of the
second factor, intertwines the actions of `A ⊗̂ A`. -/
theorem intertwines_rTensor {X X' : TopologicallyFreeModule k A} (Y : TopologicallyFreeModule k A)
    {f : ℕ → (X.V →ₗ[k] X'.V)} (hf : ∀ a : A, Intertwines f (X.ρ a) (X'.ρ a))
    (z : completedTensor k A A) :
    Intertwines (FormalHom.rTensor Y.V f) (tensorAction X Y z) (tensorAction X' Y z) := by
  refine intertwines_of_toCompletion (tensorAction X Y) (tensorAction X' Y) _ (fun s => ?_) z
  induction s using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero, map_zero]
    exact intertwines_zero _
  | tmul a b =>
    change Intertwines _ (tensorAction X Y (tmul k a b)) (tensorAction X' Y (tmul k a b))
    rw [tensorAction_tmul, tensorAction_tmul]
    exact (hf a).map_rTensor.mul (intertwines_rTensor_map_lTensor f (Y.ρ b))
  | add s s' hs hs' =>
    rw [map_add, map_add, map_add]
    exact hs.add hs'

/-- The identity of the first factor tensored with a series intertwining the actions on the
second factors intertwines the actions of `A ⊗̂ A`. -/
theorem intertwines_lTensor (X : TopologicallyFreeModule k A) {Y Y' : TopologicallyFreeModule k A}
    {f : ℕ → (Y.V →ₗ[k] Y'.V)} (hf : ∀ a : A, Intertwines f (Y.ρ a) (Y'.ρ a))
    (z : completedTensor k A A) :
    Intertwines (FormalHom.lTensor X.V f) (tensorAction X Y z) (tensorAction X Y' z) := by
  refine intertwines_of_toCompletion (tensorAction X Y) (tensorAction X Y') _ (fun s => ?_) z
  induction s using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero, map_zero]
    exact intertwines_zero _
  | tmul a b =>
    change Intertwines _ (tensorAction X Y (tmul k a b)) (tensorAction X Y' (tmul k a b))
    rw [tensorAction_tmul, tensorAction_tmul]
    exact (intertwines_lTensor_map_rTensor f (X.ρ a)).mul (hf b).map_lTensor
  | add s s' hs hs' =>
    rw [map_add, map_add, map_add]
    exact hs.add hs'

/-- The exchange of the two factors intertwines the action of the flip of an element of
`A ⊗̂ A` on `(V ⊗ W)[[h]]` and the action of the element on `(W ⊗ V)[[h]]`. -/
theorem intertwines_comm (X Y : TopologicallyFreeModule k A) (z : completedTensor k A A) :
    Intertwines (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
      (tensorAction X Y (completedTensorComm k A A z)) (tensorAction Y X z) := by
  refine intertwines_of_toCompletion ((tensorAction X Y).comp (completedTensorComm k A A))
    (tensorAction Y X) _ (fun s => ?_) z
  induction s using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero, map_zero]
    exact intertwines_zero _
  | tmul a b =>
    change Intertwines _ (tensorAction X Y (completedTensorComm k A A (tmul k a b)))
      (tensorAction Y X (tmul k a b))
    rw [completedTensorComm_tmul, tensorAction_tmul, tensorAction_tmul,
      (commute_map_rTensor_map_lTensor (Y.ρ a) (X.ρ b)).eq]
    exact (intertwines_comm_map_rTensor (X.ρ b)).mul (intertwines_comm_map_lTensor (Y.ρ a))
  | add s s' hs hs' =>
    rw [map_add, map_add, map_add]
    exact hs.add hs'

variable (Δ : A →ₐ[k⟦X⟧] completedTensor k A A)

/-- The morphism `f ⊗ id` of tensor products. -/
def rTensorHom {X X' : TopologicallyFreeModule k A} (f : X ⟶ X')
    (Y : TopologicallyFreeModule k A) : tensorObj Δ X Y ⟶ tensorObj Δ X' Y :=
  ⟨FormalHom.rTensor Y.V f.1, fun _ => intertwines_rTensor Y f.2 _⟩

/-- The morphism `id ⊗ f` of tensor products. -/
def lTensorHom (X : TopologicallyFreeModule k A) {Y Y' : TopologicallyFreeModule k A}
    (f : Y ⟶ Y') : tensorObj Δ X Y ⟶ tensorObj Δ X Y' :=
  ⟨FormalHom.lTensor X.V f.1, fun _ => intertwines_lTensor X f.2 _⟩

/-- The isomorphism of topologically free modules given by a linear equivalence of the modules
of constant terms that intertwines the actions. -/
def isoOfLinearEquiv {X Y : TopologicallyFreeModule k A} :
    ∀ e : X.V ≃ₗ[k] Y.V,
      (∀ a : A, Intertwines (FormalHom.const e.toLinearMap) (X.ρ a) (Y.ρ a)) → (X ≅ Y) :=
  fun e h =>
    { hom := ⟨FormalHom.const e.toLinearMap, h⟩
      inv := ⟨FormalHom.const e.symm.toLinearMap, fun a => (h a).inverse
        (by rw [FormalHom.const_comp_const, LinearEquiv.symm_comp])
        (by rw [FormalHom.const_comp_const, LinearEquiv.comp_symm])⟩
      hom_inv_id := Subtype.ext (by
        change FormalHom.comp (FormalHom.const e.symm.toLinearMap)
          (FormalHom.const e.toLinearMap) = FormalHom.const LinearMap.id
        rw [FormalHom.const_comp_const, LinearEquiv.symm_comp])
      inv_hom_id := Subtype.ext (by
        change FormalHom.comp (FormalHom.const e.toLinearMap)
          (FormalHom.const e.symm.toLinearMap) = FormalHom.const LinearMap.id
        rw [FormalHom.const_comp_const, LinearEquiv.comp_symm]) }

variable {Δ} {ε : A →ₐ[k⟦X⟧] k⟦X⟧}

/-- The tensor product, the unit and the constraints on the category of topologically free
modules over a bialgebra `A` over `k⟦X⟧` with coproduct `Δ : A → A ⊗̂ A` and counit
`ε : A → k⟦X⟧`.  The tensor product of `V[[h]]` and `W[[h]]` is `(V ⊗ W)[[h]]` with `a` acting
through `Δ a`, the tensor product of morphisms is the tensor product of series of linear maps,
and the unit is `k[[h]]` with `a` acting by the scalar `ε a`.  The associativity and unit
constraints are those of `k`-modules, as constant series: `(u ⊗ v) ⊗ w ↦ u ⊗ (v ⊗ w)`,
`c ⊗ v ↦ c v` and `v ⊗ c ↦ c v`.

See more: egno-tensor-categories p.109
See more: habiro-le-unified-simple-lie p.15 -/
@[instance_reducible]
noncomputable def monoidalStruct (h : IsBialgebra k Δ ε) :
    MonoidalCategoryStruct (TopologicallyFreeModule k A) :=
  ⟨tensorObj Δ, fun X _ _ f => lTensorHom Δ X f, fun f Y => rTensorHom Δ f Y,
    fun {_ _ X₂ _} f g => rTensorHom Δ f X₂ ≫ lTensorHom Δ _ g, unit ε,
    fun X Y Z => isoOfLinearEquiv (TensorProduct.assoc k X.V Y.V Z.V)
      (h.intertwines_assoc X Y Z),
    fun X => isoOfLinearEquiv (TensorProduct.lid k X.V) (h.intertwines_lid X),
    fun X => isoOfLinearEquiv (TensorProduct.rid k X.V) (h.intertwines_rid X)⟩

variable (Δ)

open Classical in
/-- The element used for the braiding of `R`: the element `R` itself when
`R Δ(a) = Δᵒᵖ(a) R` for all `a`, and `0` otherwise. -/
noncomputable def braidElement (R : completedTensor k A A) : completedTensor k A A :=
  if ∀ a : A, R * Δ a = completedTensorComm k A A (Δ a) * R then R else 0

theorem braidElement_of_forall {R : completedTensor k A A}
    (hR : ∀ a : A, R * Δ a = completedTensorComm k A A (Δ a) * R) : braidElement Δ R = R :=
  if_pos hR

theorem braidElement_mul (R : completedTensor k A A) (a : A) :
    braidElement Δ R * Δ a = completedTensorComm k A A (Δ a) * braidElement Δ R := by
  unfold braidElement
  split_ifs with h
  · exact h a
  · rw [zero_mul, mul_zero]

/-- The braiding morphism `V ⊗ W → W ⊗ V` of topologically free `A`-modules attached to a
coproduct `Δ` and an element `R` of `A ⊗̂ A` with `R Δ(a) = Δᵒᵖ(a) R` for all `a`, where `Δᵒᵖ`
is `Δ` followed by the flip: the action of `R` on `(V ⊗ W)[[h]]`, the first tensor factor of
`A ⊗̂ A` acting on `V` and the second on `W`, followed by the exchange of the two factors.

Convention: when `R Δ(a) = Δᵒᵖ(a) R` fails for some `a`, the element `R` is replaced by `0`, so that the morphism is zero.

See more: egno-tensor-categories p.215
See more: habiro-le-unified-simple-lie p.15 -/
noncomputable def braidHom (R : completedTensor k A A) (X Y : TopologicallyFreeModule k A) :
    tensorObj Δ X Y ⟶ tensorObj Δ Y X :=
  ⟨FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
      (FormalHom.ofSeries (FormalSeries.toPowerSeries (tensorAction X Y (braidElement Δ R)))),
    fun a => (intertwines_ofSeries (a := tensorAction X Y (Δ a))
      (a' := tensorAction X Y (completedTensorComm k A A (Δ a)))
      (by rw [← map_mul, ← map_mul, braidElement_mul])).comp (intertwines_comm X Y (Δ a))⟩

end TopologicallyFreeModule

end Hadic
