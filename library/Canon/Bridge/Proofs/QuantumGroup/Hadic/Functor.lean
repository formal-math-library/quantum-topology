import Canon.Bridge.Proofs.QuantumGroup.Hadic.Basic
import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.Category
import Canon.QuantumGroup.HadicWeightRepBraiding
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The equivalence of the two categories of weight representations

Reading a weight representation of the h-adic quantum group as one of the root datum is a fully
faithful monoidal functor, linear over the power series, with an inverse that is again monoidal;
both keep the underlying linear maps.
-/

noncomputable section

open PowerSeries CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Bridge.HadicWeight

open QuantumGroup (HadicWeightRep hadicPow)
open QuantumGroup.HadicWeightRep (pairing weightSpace)

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {I : Type*} {Y : Type*} [AddCommGroup Y] {D : Canon.CartanDatum I}
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [QuantumGroup.IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)] {R : Canon.RootDatum D Y}
  {φ : Y →+ Module.Dual ℂ 𝔥} {c : ℂ} {e : I ≃ ι}

/-- A morphism of weight representations of the h-adic quantum group keeps weight spaces. -/
theorem hom_mem {M N : HadicWeightRep Λ B α} (f : M ⟶ N) (l : Module.Dual ℂ 𝔥) {v : M.M}
    (hv : v ∈ weightSpace M.H l) : f.hom v ∈ weightSpace N.H l :=
  QuantumGroup.HadicWeightRep.mem_weightSpace.2 fun x =>
    ((LinearMap.congr_fun (f.comm_H x) v).symm.trans
      (congrArg f.hom (QuantumGroup.HadicWeightRep.mem_weightSpace.1 hv x))).trans
      (map_smul f.hom _ v)

namespace IsRootMatch

variable (h : IsRootMatch Λ B α R φ c e)

/-- Weight representations of the h-adic quantum group as weight representations of the root
datum. -/
@[simps]
def toFunctor :
    HadicWeightRep Λ B α ⥤ Canon.WeightRepresentation R (Canon.QuantumGroup.formalExp c) where
  obj M := h.toOther M
  map f := ⟨f.hom, fun μ _ hv => hom_mem f (φ μ) hv,
    fun i v => LinearMap.congr_fun (f.comm_E (e i)) v,
    fun i v => LinearMap.congr_fun (f.comm_F (e i)) v⟩

/-- The morphism of the h-adic quantum group with the underlying map of a morphism of the root
datum. -/
def liftHom {M N : HadicWeightRep Λ B α} (f : h.toOther M ⟶ h.toOther N) : M ⟶ N where
  hom := f.toLinearMap
  comm_H x := (h.toOther M).ext_weight fun μ v hv => by
    change f.toLinearMap (M.H x v) = N.H x (f.toLinearMap v)
    rw [QuantumGroup.HadicWeightRep.mem_weightSpace.1 hv x,
      QuantumGroup.HadicWeightRep.mem_weightSpace.1 (f.map_mem μ v hv) x]
    exact map_smul f.toLinearMap _ v
  comm_E j := LinearMap.ext fun v => by
    obtain ⟨i, rfl⟩ := e.surjective j
    exact f.comm_E i v
  comm_F j := LinearMap.ext fun v => by
    obtain ⟨i, rfl⟩ := e.surjective j
    exact f.comm_F i v

/-- Reading as representations of the root datum is fully faithful. -/
def fullyFaithful : h.toFunctor.FullyFaithful where
  preimage f := h.liftHom f

instance : h.toFunctor.Faithful := h.fullyFaithful.faithful

instance : h.toFunctor.Full := h.fullyFaithful.full

instance : h.toFunctor.Additive where

instance : Functor.Linear ℂ⟦X⟧ h.toFunctor where

/-- Weight representations of the root datum as weight representations of the h-adic quantum
group. -/
@[simps]
def fromFunctor :
    Canon.WeightRepresentation R (Canon.QuantumGroup.formalExp c) ⥤ HadicWeightRep Λ B α where
  obj V := h.fromOther V
  map {V W} f := h.liftHom (M := h.fromOther V) (N := h.fromOther W)
    ⟨f.toLinearMap,
      fun μ v hv => (h.weightSpace_cartanAction W μ).ge
        (f.map_mem μ v ((h.weightSpace_cartanAction V μ).le hv)),
      fun i v => by simpa using f.comm_E i v, fun i v => by simpa using f.comm_F i v⟩

instance : h.fromFunctor.Additive where

instance : Functor.Linear ℂ⟦X⟧ h.fromFunctor where

/-- Passing to the h-adic quantum group and back gives the representation. -/
def toFromIso (V : Canon.WeightRepresentation R (Canon.QuantumGroup.formalExp c)) :
    h.toOther (h.fromOther V) ≅ V :=
  Canon.WeightRepresentation.isoOfLinearEquiv (LinearEquiv.refl ℂ⟦X⟧ V.space)
    (fun μ _ hv => (h.weightSpace_cartanAction V μ).le hv)
    (fun μ _ hv => (h.weightSpace_cartanAction V μ).ge hv)
    (fun i v => by simp) (fun i v => by simp)

/-- Passing to the root datum and back gives the representation. -/
def fromToIso (M : HadicWeightRep Λ B α) : h.fromOther (h.toOther M) ≅ M :=
  h.fullyFaithful.preimageIso (h.toFromIso (h.toOther M))

/-- The two functors are inverse equivalences. -/
def equivalence :
    HadicWeightRep Λ B α ≌ Canon.WeightRepresentation R (Canon.QuantumGroup.formalExp c) :=
  CategoryTheory.Equivalence.mk h.toFunctor h.fromFunctor
    (NatIso.ofComponents (fun M => (h.fromToIso M).symm)
      fun _ => QuantumGroup.HadicWeightRep.Hom.ext rfl)
    (NatIso.ofComponents h.toFromIso fun _ => Canon.WeightRepresentation.hom_ext rfl)

instance : h.toFunctor.IsEquivalence := h.equivalence.isEquivalence_functor

instance : h.fromFunctor.IsEquivalence := h.equivalence.isEquivalence_inverse

/-- The tensor product of the h-adic quantum group is that of the root datum. -/
def tensorIso (M N : HadicWeightRep Λ B α) :
    Canon.WeightRepresentation.tensor (h.toOther M) (h.toOther N) ≅
      h.toOther (QuantumGroup.HadicWeightRep.tensorObj M N) :=
  have hle : ∀ μ, (h.toOther M).tensorWeightSpace (h.toOther N) μ ≤
      weightSpace (QuantumGroup.HadicWeightRep.tensorObj M N).H (φ μ) := fun μ =>
    (h.toOther M).tensorWeightSpace_le (h.toOther N) fun a b hab v hv w hw => by
      rw [← hab, map_add]
      exact QuantumGroup.HadicWeightRep.tmul_mem_weightSpace M N hv hw
  have heq := (weightSpace_eq_of_le _ h.injective _ hle
    (Canon.WeightRepresentation.tensor (h.toOther M) (h.toOther N)).iSup_weightSpace).1
  Canon.WeightRepresentation.isoOfLinearEquiv (LinearEquiv.refl ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M))
    (fun μ _ hv => hle μ hv) (fun μ _ hv => (heq μ).le hv)
    (fun i x => LinearMap.congr_fun (f := (h.toOther M).tensorE (h.toOther N) i)
      (g := (QuantumGroup.HadicWeightRep.tensorObj M N).E (e i)) (TensorProduct.ext' fun v w => by
        rw [Canon.WeightRepresentation.tensorE_tmul, h.K_toOther]
        rfl) x)
    (fun i x => LinearMap.congr_fun (f := (h.toOther M).tensorF (h.toOther N) i)
      (g := (QuantumGroup.HadicWeightRep.tensorObj M N).F (e i)) (TensorProduct.ext' fun v w => by
        rw [Canon.WeightRepresentation.tensorF_tmul, h.Kinv_toOther]
        rfl) x)

/-- The unit of the h-adic quantum group is that of the root datum. -/
def unitIso :
    Canon.WeightRepresentation.unit R (Canon.QuantumGroup.formalExp c) ≅
      h.toOther (QuantumGroup.HadicWeightRep.trivial Λ B α) :=
  have hle : ∀ μ, (⨆ _ : μ = 0, ⊤ : Submodule ℂ⟦X⟧ ℂ⟦X⟧) ≤
      weightSpace (fun _ : 𝔥 => (0 : Module.End ℂ⟦X⟧ ℂ⟦X⟧)) (φ μ) := fun μ =>
    iSup_le fun hμ v _ => QuantumGroup.HadicWeightRep.mem_weightSpace.2 fun x => by
      subst hμ
      simp
  have heq := (weightSpace_eq_of_le _ h.injective _ hle
    (eq_top_iff.2 (le_iSup_of_le 0 (le_iSup_of_le rfl le_rfl)))).1
  Canon.WeightRepresentation.isoOfLinearEquiv (LinearEquiv.refl ℂ⟦X⟧ ℂ⟦X⟧)
    (fun μ _ hv => hle μ hv) (fun μ _ hv => (heq μ).le hv) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Reading as representations of the root datum is monoidal, with identity linear maps. -/
def toFunctorCore : h.toFunctor.CoreMonoidal where
  εIso := h.unitIso
  μIso := h.tensorIso
  μIso_hom_natural_left _ _ :=
    Canon.WeightRepresentation.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  μIso_hom_natural_right _ _ :=
    Canon.WeightRepresentation.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  associativity _ _ _ :=
    Canon.WeightRepresentation.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  left_unitality _ := Canon.WeightRepresentation.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  right_unitality _ := Canon.WeightRepresentation.hom_ext (TensorProduct.ext' fun _ _ => rfl)

instance toFunctorMonoidal : h.toFunctor.Monoidal := h.toFunctorCore.toMonoidal

/-- The tensor product of the root datum is that of the h-adic quantum group. -/
def fromTensorIso (V W : Canon.WeightRepresentation R (Canon.QuantumGroup.formalExp c)) :
    QuantumGroup.HadicWeightRep.tensorObj (h.fromOther V) (h.fromOther W) ≅
      h.fromOther (Canon.WeightRepresentation.tensor V W) :=
  h.fullyFaithful.preimageIso ((h.tensorIso _ _).symm ≪≫
    (h.toFromIso V ⊗ᵢ h.toFromIso W) ≪≫ (h.toFromIso (Canon.WeightRepresentation.tensor V W)).symm)

/-- The unit of the root datum is that of the h-adic quantum group. -/
def fromUnitIso :
    QuantumGroup.HadicWeightRep.trivial Λ B α ≅
      h.fromOther (Canon.WeightRepresentation.unit R (Canon.QuantumGroup.formalExp c)) :=
  h.fullyFaithful.preimageIso (h.unitIso.symm ≪≫ (h.toFromIso _).symm)

/-- The inverse functor is monoidal, with identity linear maps. -/
def fromFunctorCore : h.fromFunctor.CoreMonoidal where
  εIso := h.fromUnitIso
  μIso := h.fromTensorIso
  μIso_hom_natural_left _ _ :=
    QuantumGroup.HadicWeightRep.Hom.ext (TensorProduct.ext' fun _ _ => rfl)
  μIso_hom_natural_right _ _ :=
    QuantumGroup.HadicWeightRep.Hom.ext (TensorProduct.ext' fun _ _ => rfl)
  associativity _ _ _ :=
    QuantumGroup.HadicWeightRep.Hom.ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  left_unitality _ := QuantumGroup.HadicWeightRep.Hom.ext (TensorProduct.ext' fun _ _ => rfl)
  right_unitality _ := QuantumGroup.HadicWeightRep.Hom.ext (TensorProduct.ext' fun _ _ => rfl)

instance fromFunctorMonoidal : h.fromFunctor.Monoidal := h.fromFunctorCore.toMonoidal

end IsRootMatch

end Bridge.HadicWeight
