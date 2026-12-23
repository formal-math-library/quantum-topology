/-
A cycle in the first variable of a chain map of two variables.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.CycleMap

/-!
# A cycle in the first variable

The map of a move of the lower circles is `x ↦ f (θ ⊗ x)`.  By associativity up to homotopy it
commutes on homology with the maps that have their cycle in the second variable, so the map of
two handles does not see a move of the first family.

## Main definitions

* `FloerAnalysis.TwoHandle.withCycleLeft f θ`: the map `x ↦ f (θ ⊗ x)`.

## Main results

* `FloerAnalysis.TwoHandle.homologyMap_withCycle_comm`: the commutation.
-/

noncomputable section

open scoped TensorProduct
open HeegaardFloer

namespace FloerAnalysis.TwoHandle

variable {P A B C A' C' : Type*} [AddCommGroup P] [Module (ZMod 2) P] [AddCommGroup A]
  [Module (ZMod 2) A] [AddCommGroup B] [Module (ZMod 2) B] [AddCommGroup C] [Module (ZMod 2) C]
  [AddCommGroup A'] [Module (ZMod 2) A'] [AddCommGroup C'] [Module (ZMod 2) C']
  {dP : P →ₗ[ZMod 2] P} {dA : A →ₗ[ZMod 2] A} {dB : B →ₗ[ZMod 2] B} {dC : C →ₗ[ZMod 2] C}
  {dA' : A' →ₗ[ZMod 2] A'} {dC' : C' →ₗ[ZMod 2] C'}

/-- A map of two variables with its first argument fixed at the chain `θ`. -/
def withCycleLeft (f : P ⊗[ZMod 2] A →ₗ[ZMod 2] C) (θ : P) : A →ₗ[ZMod 2] C :=
  f ∘ₗ TensorProduct.mk (ZMod 2) P A θ

@[simp]
theorem withCycleLeft_apply (f : P ⊗[ZMod 2] A →ₗ[ZMod 2] C) (θ : P) (x : A) :
    withCycleLeft f θ x = f (θ ⊗ₜ x) :=
  rfl

/-- With a cycle in the first argument a chain map is a chain map. -/
theorem withCycleLeft_comm {f : P ⊗[ZMod 2] A →ₗ[ZMod 2] C}
    (hf : dC ∘ₗ f = f ∘ₗ tensorDifferential dP dA) (θ : LinearMap.ker dP) :
    withCycleLeft f θ.1 ∘ₗ dA = dC ∘ₗ withCycleLeft f θ.1 := by
  refine LinearMap.ext fun x => ?_
  have h := LinearMap.congr_fun hf (θ.1 ⊗ₜ x)
  simp only [LinearMap.comp_apply, tensorDifferential, LinearMap.add_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.mem_ker.1 θ.2,
    TensorProduct.zero_tmul, zero_add] at h
  exact h.symm

variable {e : P ⊗[ZMod 2] A →ₗ[ZMod 2] A'} {g' : A' ⊗[ZMod 2] B →ₗ[ZMod 2] C'}
  {g : A ⊗[ZMod 2] B →ₗ[ZMod 2] C} {e' : P ⊗[ZMod 2] C →ₗ[ZMod 2] C'}

/-- **The commutation**: with associativity up to homotopy a move of the first family followed by
the map of the cycle is that map followed by the move. -/
theorem homologyMap_withCycle_comm (he : dA' ∘ₗ e = e ∘ₗ tensorDifferential dP dA)
    (hg' : dC' ∘ₗ g' = g' ∘ₗ tensorDifferential dA' dB)
    (hg : dC ∘ₗ g = g ∘ₗ tensorDifferential dA dB)
    (he' : dC' ∘ₗ e' = e' ∘ₗ tensorDifferential dP dC)
    {H : (P ⊗[ZMod 2] A) ⊗[ZMod 2] B →ₗ[ZMod 2] C'}
    (hH : g' ∘ₗ e.rTensor B -
        (e' ∘ₗ g.lTensor P) ∘ₗ (TensorProduct.assoc (ZMod 2) P A B).toLinearMap =
      dC' ∘ₗ H + H ∘ₗ tensorDifferential (tensorDifferential dP dA) dB)
    (η : LinearMap.ker dP) (θ : LinearMap.ker dB) :
    homologyMap _ (withCycle_comm hg' θ) ∘ₗ homologyMap _ (withCycleLeft_comm he η) =
      homologyMap _ (withCycleLeft_comm he' η) ∘ₗ homologyMap _ (withCycle_comm hg θ) := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨c, rfl⟩ := homologyMk_surjective dA a
  simp only [LinearMap.comp_apply, homologyMap_homologyMk]
  rw [homologyMk_eq_iff]
  refine ⟨H ((η.1 ⊗ₜ c.1) ⊗ₜ θ.1), ?_⟩
  have h := LinearMap.congr_fun hH ((η.1 ⊗ₜ c.1) ⊗ₜ θ.1)
  simp only [LinearMap.comp_apply, tensorDifferential, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.assoc_tmul, LinearMap.mem_ker.1 θ.2, LinearMap.mem_ker.1 η.2,
    LinearMap.mem_ker.1 c.2, TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero,
    map_zero] at h
  exact h.symm

end FloerAnalysis.TwoHandle

end
