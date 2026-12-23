/-
The maps on homology of a chain map of two variables with a cycle in the second one.
-/
import Canon.FloerAnalysis.TriangleMap
import Canon.Lemmas.FloerAnalysis.ALG.Basic

/-!
# A cycle in the second variable

A chain map `f` of two variables and a cycle `θ` give the map `x ↦ f (x ⊗ θ)` of homology.  It
depends only on the class of `θ` and the homotopy class of `f`, and associativity up to homotopy
makes the composite of two of them the map of the product of the cycles.  For a subordinate
triple this is the map of the two-handles (Ozsváth and Szabó, four-manifold invariants, §4.1).

## Main definitions

* `FloerAnalysis.TwoHandle.withCycle f θ`: the map `x ↦ f (x ⊗ θ)`.
* `FloerAnalysis.TwoHandle.cycleMap hf θ`: the map of homology.

## Main results

* `FloerAnalysis.TwoHandle.cycleMap_eq_of_sub_mem_range`: homologous cycles.
* `FloerAnalysis.TwoHandle.cycleMap_eq_of_homotopic`: homotopic maps.
* `FloerAnalysis.TwoHandle.cycleMap_comp`: the composition law.
-/

noncomputable section

open scoped TensorProduct
open HeegaardFloer

namespace FloerAnalysis.TwoHandle

variable {A B C A' B' C' : Type*} [AddCommGroup A] [Module (ZMod 2) A] [AddCommGroup B]
  [Module (ZMod 2) B] [AddCommGroup C] [Module (ZMod 2) C] [AddCommGroup A'] [Module (ZMod 2) A']
  [AddCommGroup B'] [Module (ZMod 2) B'] [AddCommGroup C'] [Module (ZMod 2) C']
  {dA : A →ₗ[ZMod 2] A} {dB : B →ₗ[ZMod 2] B} {dC : C →ₗ[ZMod 2] C}
  {f f' : A ⊗[ZMod 2] B →ₗ[ZMod 2] C}

/-- A map of two variables with its second argument fixed at the chain `θ`. -/
def withCycle (f : A ⊗[ZMod 2] B →ₗ[ZMod 2] C) (θ : B) : A →ₗ[ZMod 2] C :=
  f ∘ₗ (TensorProduct.mk (ZMod 2) A B).flip θ

@[simp]
theorem withCycle_apply (f : A ⊗[ZMod 2] B →ₗ[ZMod 2] C) (θ : B) (x : A) :
    withCycle f θ x = f (x ⊗ₜ θ) :=
  rfl

/-- With a cycle in the second argument a chain map is a chain map. -/
theorem withCycle_comm (hf : dC ∘ₗ f = f ∘ₗ tensorDifferential dA dB) (θ : LinearMap.ker dB) :
    withCycle f θ.1 ∘ₗ dA = dC ∘ₗ withCycle f θ.1 := by
  refine LinearMap.ext fun x => ?_
  have h := LinearMap.congr_fun hf (x ⊗ₜ θ.1)
  simp only [LinearMap.comp_apply, tensorDifferential, LinearMap.add_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.mem_ker.1 θ.2,
    TensorProduct.tmul_zero, add_zero] at h
  exact h.symm

/-- The map of homology of a chain map of two variables with a cycle in the second one. -/
def cycleMap (hf : dC ∘ₗ f = f ∘ₗ tensorDifferential dA dB) (θ : LinearMap.ker dB) :
    differentialHomology dA →ₗ[ZMod 2] differentialHomology dC :=
  homologyMap (withCycle f θ.1) (withCycle_comm hf θ)

/-- The map on the class of a cycle. -/
theorem cycleMap_homologyMk (hf : dC ∘ₗ f = f ∘ₗ tensorDifferential dA dB) (θ : LinearMap.ker dB)
    (c : LinearMap.ker dA) :
    cycleMap hf θ (homologyMk dA c) =
      homologyMk dC ⟨f (c.1 ⊗ₜ θ.1), mem_ker_of_chainMap _ (withCycle_comm hf θ) c⟩ :=
  rfl

/-- **Homologous cycles** give the same map. -/
theorem cycleMap_eq_of_sub_mem_range (hf : dC ∘ₗ f = f ∘ₗ tensorDifferential dA dB)
    {θ θ' : LinearMap.ker dB} (h : θ.1 - θ'.1 ∈ LinearMap.range dB) :
    cycleMap hf θ = cycleMap hf θ' := by
  obtain ⟨η, hη⟩ := h
  refine homologyMap_eq_of_homotopic _ _ (withCycle f η) (LinearMap.ext fun x => ?_)
  have h := LinearMap.congr_fun hf (x ⊗ₜ η)
  simp only [LinearMap.comp_apply, tensorDifferential, LinearMap.add_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add] at h
  simp only [LinearMap.add_apply, LinearMap.comp_apply, withCycle_apply, LinearMap.sub_apply, h,
    ← map_sub, ← TensorProduct.tmul_sub, ← hη]
  linear_combination (norm := module) ZModModule.add_self (f (dA x ⊗ₜ η))

/-- **Homotopic maps** give the same map. -/
theorem cycleMap_eq_of_homotopic (hf : dC ∘ₗ f = f ∘ₗ tensorDifferential dA dB)
    (hf' : dC ∘ₗ f' = f' ∘ₗ tensorDifferential dA dB) {H : A ⊗[ZMod 2] B →ₗ[ZMod 2] C}
    (hH : f - f' = dC ∘ₗ H + H ∘ₗ tensorDifferential dA dB) (θ : LinearMap.ker dB) :
    cycleMap hf θ = cycleMap hf' θ := by
  refine homologyMap_eq_of_homotopic _ _ (withCycle H θ.1) (LinearMap.ext fun x => ?_)
  have h := LinearMap.congr_fun hH (x ⊗ₜ θ.1)
  simp only [LinearMap.comp_apply, tensorDifferential, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.mem_ker.1 θ.2,
    TensorProduct.tmul_zero, add_zero] at h
  exact h.symm

variable {dA' : A' →ₗ[ZMod 2] A'} {dB' : B' →ₗ[ZMod 2] B'} {dC' : C' →ₗ[ZMod 2] C'}
  {f₁ : A ⊗[ZMod 2] B →ₗ[ZMod 2] A'} {f₂ : A' ⊗[ZMod 2] B' →ₗ[ZMod 2] C}
  {f₃ : A ⊗[ZMod 2] C' →ₗ[ZMod 2] C} {f₄ : B ⊗[ZMod 2] B' →ₗ[ZMod 2] C'}

/-- **The composition law**: with associativity up to homotopy the composite of the maps of two
cycles is the map of any cycle homologous to their product. -/
theorem cycleMap_comp (h₁ : dA' ∘ₗ f₁ = f₁ ∘ₗ tensorDifferential dA dB)
    (h₂ : dC ∘ₗ f₂ = f₂ ∘ₗ tensorDifferential dA' dB')
    (h₃ : dC ∘ₗ f₃ = f₃ ∘ₗ tensorDifferential dA dC')
    {H : (A ⊗[ZMod 2] B) ⊗[ZMod 2] B' →ₗ[ZMod 2] C}
    (hH : f₂ ∘ₗ f₁.rTensor B' -
        (f₃ ∘ₗ f₄.lTensor A) ∘ₗ (TensorProduct.assoc (ZMod 2) A B B').toLinearMap =
      dC ∘ₗ H + H ∘ₗ tensorDifferential (tensorDifferential dA dB) dB')
    (θ : LinearMap.ker dB) (θ' : LinearMap.ker dB') (θ'' : LinearMap.ker dC')
    (hprod : f₄ (θ.1 ⊗ₜ θ'.1) - θ''.1 ∈ LinearMap.range dC') :
    cycleMap h₂ θ' ∘ₗ cycleMap h₁ θ = cycleMap h₃ θ'' := by
  obtain ⟨η, hη⟩ := hprod
  refine LinearMap.ext fun a => ?_
  obtain ⟨c, rfl⟩ := homologyMk_surjective dA a
  rw [LinearMap.comp_apply, cycleMap_homologyMk, cycleMap_homologyMk, cycleMap_homologyMk,
    homologyMk_eq_iff]
  refine ⟨H ((c.1 ⊗ₜ θ.1) ⊗ₜ θ'.1) + f₃ (c.1 ⊗ₜ η), ?_⟩
  have h := LinearMap.congr_fun hH ((c.1 ⊗ₜ θ.1) ⊗ₜ θ'.1)
  have h' := LinearMap.congr_fun h₃ (c.1 ⊗ₜ η)
  simp only [LinearMap.comp_apply, tensorDifferential, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.assoc_tmul, LinearMap.mem_ker.1 θ.2, LinearMap.mem_ker.1 θ'.2,
    LinearMap.mem_ker.1 c.2, TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero,
    zero_add, map_zero] at h h'
  show dC (H _ + f₃ _) = f₂ (f₁ (c.1 ⊗ₜ θ.1) ⊗ₜ θ'.1) - f₃ (c.1 ⊗ₜ θ''.1)
  rw [map_add, ← h, h', hη, TensorProduct.tmul_sub, map_sub]
  abel

end FloerAnalysis.TwoHandle

end
