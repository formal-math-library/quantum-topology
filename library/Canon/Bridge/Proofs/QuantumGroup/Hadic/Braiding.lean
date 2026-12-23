import Canon.Bridge.Proofs.QuantumGroup.Hadic.Functor
import Canon.Lemmas.QuantumGroup.HadicBraidingSeries
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.BraidingSeries
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The braidings given by the R-matrix

An R-matrix braiding of weight representations of a root datum of finite type is, on the same
modules, a braiding given by the universal R-matrix of the h-adic quantum group, and a braided
structure of this kind makes the two categories equivalent as braided categories.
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

namespace IsRootMatch

variable (h : IsRootMatch Λ B α R φ c e)
include h

/-- An R-matrix braiding of the root datum is the braiding given by the universal R-matrix of the
h-adic quantum group. -/
theorem isRMatrixBraiding {κ : Y → Y → ℂ⟦X⟧ˣ}
    (hκ : ∀ μ ν, κ μ ν = hadicPow (pairing B (φ μ) (φ ν))) {M N : HadicWeightRep Λ B α}
    (f : M ⊗ N ⟶ N ⊗ M)
    (f' : Canon.WeightRepresentation.tensor (h.toOther M) (h.toOther N) ⟶
      Canon.WeightRepresentation.tensor (h.toOther N) (h.toOther M))
    (hf : f.hom = f'.toLinearMap) (hf' : Canon.WeightRepresentation.IsRMatrixBraiding κ f') :
    QuantumGroup.HadicWeightRep.IsRMatrixBraiding f := by
  have hval : ∀ (l m : Module.Dual ℂ 𝔥) (v : M.M) (w : N.M), v ∈ weightSpace M.H l →
      (∀ i, M.E i v = 0) → w ∈ weightSpace N.H m →
      f.hom (v ⊗ₜ[ℂ⟦X⟧] w) = (hadicPow (pairing B l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v) := by
    intro l m v w hv hE hw
    by_cases hl : weightSpace M.H l = ⊥
    · rw [hl, Submodule.mem_bot] at hv
      subst hv
      erw [TensorProduct.zero_tmul, TensorProduct.tmul_zero, smul_zero, map_zero]
      rfl
    by_cases hm : weightSpace N.H m = ⊥
    · rw [hm, Submodule.mem_bot] at hw
      subst hw
      erw [TensorProduct.zero_tmul, TensorProduct.tmul_zero, smul_zero, map_zero]
      rfl
    obtain ⟨μ, rfl⟩ := h.range_eq.ge (M.mem_of_weightSpace_ne_bot l hl)
    obtain ⟨ν, rfl⟩ := h.range_eq.ge (N.mem_of_weightSpace_ne_bot m hm)
    obtain ⟨θ, hθ, hs⟩ := hf'.exists_series
    rw [← hκ]
    exact (LinearMap.congr_fun hf _).trans (hs.apply_singular hθ.1 hv (fun i => hE (e i)) hw)
  refine ⟨hval, fun i l m v w k hv hE hw => ?_⟩
  exact QuantumGroup.HadicWeightRep.apply_pow_F_tmul_eq_comm_sum M N f.hom i (f.comm_F i) hv
    (hE i) (fun m' w' hw' => hval l m' v w' hv hE hw') k hw

/-- The braiding of two weight representations of the h-adic quantum group with the linear map of
a braiding of the root datum. -/
def braidingIso [BraidedCategory (Canon.WeightRepresentation R (Canon.QuantumGroup.formalExp c))]
    (M N : HadicWeightRep Λ B α) : M ⊗ N ≅ N ⊗ M :=
  h.fullyFaithful.preimageIso
    ((h.tensorIso M N).symm ≪≫ β_ (h.toOther M) (h.toOther N) ≪≫ h.tensorIso N M)

/-- A braided structure on the weight representations of the root datum gives one on those of the
h-adic quantum group, with the same linear maps. -/
@[instance_reducible]
def braidedCategory
    [BraidedCategory (Canon.WeightRepresentation R (Canon.QuantumGroup.formalExp c))] :
    BraidedCategory (HadicWeightRep Λ B α) :=
  BraidedCategory.ofFaithful h.toFunctor h.braidingIso fun _ _ =>
    Canon.WeightRepresentation.hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- The inverse functor respects the braidings. -/
@[instance_reducible]
def fromFunctorBraided
    [BraidedCategory (Canon.WeightRepresentation R (Canon.QuantumGroup.formalExp c))] :
    let _ := h.braidedCategory
    h.fromFunctor.Braided :=
  let _ := h.braidedCategory
  { h.fromFunctorMonoidal with
    braided := fun V W => QuantumGroup.HadicWeightRep.Hom.ext (by
      have hn := congrArg Canon.WeightRepresentation.Hom.toLinearMap
        ((BraidedCategory.braiding_naturality (h.toFromIso V).hom (h.toFromIso W).hom))
      refine TensorProduct.ext' fun v w => ?_
      exact (LinearMap.congr_fun hn (v ⊗ₜ w))) }

/-- The braided structure is that of the universal R-matrix if the one it comes from is. -/
theorem isRMatrixBraiding_braidedCategory
    [BraidedCategory (Canon.WeightRepresentation R (Canon.QuantumGroup.formalExp c))]
    {κ : Y → Y → ℂ⟦X⟧ˣ} (hκ : ∀ μ ν, κ μ ν = hadicPow (pairing B (φ μ) (φ ν)))
    (hb : ∀ V W : Canon.WeightRepresentation R (Canon.QuantumGroup.formalExp c),
      Canon.WeightRepresentation.IsRMatrixBraiding κ (β_ V W).hom) :
    let _ := h.braidedCategory
    ∀ M N : HadicWeightRep Λ B α,
      QuantumGroup.HadicWeightRep.IsRMatrixBraiding (β_ M N).hom := fun M N =>
  h.isRMatrixBraiding hκ _ _ rfl (hb (h.toOther M) (h.toOther N))

end IsRootMatch

end Bridge.HadicWeight
