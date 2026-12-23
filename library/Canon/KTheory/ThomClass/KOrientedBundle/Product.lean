/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.KOrientedBundle
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The product of a space with a representation

The product of a space `X` with a finite-dimensional real representation `V` of `G` is an equivariant
vector bundle over `X`.

## Main definitions

* `KTheory.EquivariantVectorBundle.product`: the product bundle.
* `KTheory.EquivariantVectorBundle.productHomeomorph`: its total space is the product.
* `KTheory.EquivariantVectorBundle.productFibre`: its fibres are the representation.
-/

noncomputable section

open Bundle Module Set Topology

namespace KTheory.EquivariantVectorBundle

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {V : Type} [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [MulAction G V]
  [ContinuousSMul G V] (h : FiniteDimensional ℝ V)
  (hV : ∀ g : G, ∃ f : V →ₗ[ℝ] V, ∀ v, f v = g • v)

variable (X) in
/-- The **product** of a space with a finite-dimensional real representation. -/
def product : EquivariantVectorBundle G X :=
  letI : TopologicalSpace (TotalSpace ℝ fun _ : X => V) :=
    .induced (fun v => (v.1, v.2)) instTopologicalSpaceProd
  letI : MulAction G (TotalSpace ℝ fun _ : X => V) :=
    { smul := fun g v => ⟨g • v.1, g • v.2⟩
      one_smul := fun v => congrArg₂ TotalSpace.mk (one_smul G v.1) (one_smul G v.2)
      mul_smul := fun g h v => congrArg₂ TotalSpace.mk (mul_smul g h v.1) (mul_smul g h v.2) }
  have hc : Continuous fun v : TotalSpace ℝ fun _ : X => V => (v.1, v.2) := continuous_induced_dom
  { Fibre := fun _ => V
    exists_trivialization := fun x =>
      let e : V ≃L[ℝ] (Fin (finrank ℝ V) → ℝ) := .ofFinrankEq (finrank_fin_fun ℝ).symm
      let f : (TotalSpace ℝ fun _ : X => V) ≃ X × V :=
        ⟨fun v => (v.1, v.2), fun w => ⟨w.1, w.2⟩, fun _ => rfl, fun _ => rfl⟩
      ⟨_, ⟨((f.toHomeomorphOfIsInducing ⟨rfl⟩).trans ((Homeomorph.refl X).prodCongr
        e.toHomeomorph)).toOpenPartialHomeomorph, univ, isOpen_univ, rfl, univ_prod_univ.symm,
          fun _ _ => rfl⟩, mem_univ x, fun _ _ => e.toLinearMap.isLinear⟩
    continuousSMul := ⟨continuous_induced_rng.2 (continuous_fst.smul (hc.comp continuous_snd))⟩
    exists_linearMap_smul := fun g x =>
      (hV g).imp fun _ hf v => congrArg (TotalSpace.mk (g • x)) (hf v).symm }

variable (X) in
/-- Its total space is the product. -/
def productHomeomorph : (product X h hV).Total ≃ₜ X × V :=
  Equiv.toHomeomorphOfIsInducing
    ⟨fun v => (v.1, v.2), fun w => ⟨w.1, w.2⟩, fun _ => rfl, fun _ => rfl⟩ ⟨rfl⟩

/-- Its fibres are the representation. -/
def productFibre (x : X) : (product X h hV).Fibre x ≃L[ℝ] V where
  toLinearEquiv := .refl ℝ V
  continuous_toFun := continuous_snd.comp ((productHomeomorph X h hV).continuous.comp
    (continuous_induced_dom (f := TotalSpace.mk (F := ℝ) x)))
  continuous_invFun := continuous_induced_rng.2
    ((productHomeomorph X h hV).symm.continuous.comp (Continuous.prodMk_right x))

/-- The stabiliser of a point acts on the fibre as on the representation. -/
theorem smul_product {x : X} (k : MulAction.stabilizer G x) (v : V) :
    k • (show (product X h hV).Fibre x from v) = (k : G) • v :=
  congrArg (fun t : (product X h hV).Total => t.2) (mk_smul _ k v)

end KTheory.EquivariantVectorBundle
