/-
Conformal blocks and relabelling of the marked points.
-/
import Canon.Lemmas.ConformalBlock.Propagation.Blocks

/-!
# Relabelling the marked points

A bijection of the labels of the marked points identifies the conformal blocks, as it identifies
the tensor products of the modules.

## Main results

* `CFT.exists_conformalBlocks_equiv_reindex`.
-/

open scoped TensorProduct Manifold ContDiff
open Function LieAlgebra

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

namespace CFT

namespace InsertionData

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {ι κ : Type*}

/-- The marked points relabelled along a bijection. -/
def reindex (P : InsertionData X ι) (e : κ ≃ ι) : InsertionData X κ :=
  ⟨(e.toEmbedding.trans P.1.1, fun k => P.coord (e k)), fun k => P.2 (e k)⟩

/-- Relabelling relabels the expansions. -/
theorem mem_expansions_reindex (P : InsertionData X ι) (e : κ ≃ ι) {c : κ → LaurentSeries ℂ} :
    c ∈ (P.reindex e).expansions ↔ (fun i => c (e.symm i)) ∈ P.expansions := by
  have hrange : Set.range (P.reindex e).point = Set.range P.point :=
    e.surjective.range_comp P.point
  refine exists_congr fun f => and_congr (by rw [hrange]) ⟨fun h i => ?_, fun h k => ?_⟩
  · have := h (e.symm i)
    rwa [show (P.reindex e).coord (e.symm i) = P.coord (e (e.symm i)) from rfl,
      e.apply_symm_apply] at this
  · have := h (e k)
    simp only [Equiv.symm_apply_apply] at this
    exact this

end InsertionData

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ}
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  (ρ : ∀ i, AffineLaurent.LevelModule hκ hκs ℓ (H i)) (e : ι' ≃ ι)

/-- Relabelling commutes with the actions of tuples of loops. -/
theorem tupleAction_reindex (c : ι → LaurentSeries ℂ) (x : g) (t : ⨂[ℂ] i, H i) :
    tupleAction (fun k => ρ (e k)) (fun k => c (e k)) x (PiTensorProduct.reindex ℂ H e.symm t) =
      PiTensorProduct.reindex ℂ H e.symm (tupleAction ρ c x t) := by
  suffices h : tupleAction (fun k => ρ (e k)) (fun k => c (e k)) x ∘ₗ
      (PiTensorProduct.reindex ℂ H e.symm).toLinearMap =
        (PiTensorProduct.reindex ℂ H e.symm).toLinearMap ∘ₗ tupleAction ρ c x from
    LinearMap.congr_fun h t
  refine PiTensorProduct.ext <| MultilinearMap.ext fun v => ?_
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.reindex_tprod, tupleAction_apply, LinearMap.sum_apply, loopMap_apply,
    map_sum, Equiv.symm_symm]
  refine (Fintype.sum_equiv e _ _ fun k => ?_)
  rw [factorMap_tprod, factorMap_tprod]
  exact (congrArg (PiTensorProduct.tprod ℂ)
    (update_comp_eq_of_injective' v e.injective k _).symm).trans
    (PiTensorProduct.reindex_tprod (R := ℂ) (s := H) e.symm (update v (e k) _)).symm

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] [Nonempty ι] [Nonempty ι']

/-- **Relabelling the marked points identifies the conformal blocks.** -/
theorem exists_conformalBlocks_equiv_reindex (P : InsertionData X ι) :
    ∃ E : conformalBlocks (P.reindex e) (fun k => ρ (e k)) ≃ₗ[ℂ] conformalBlocks P ρ,
      ∀ φ t, (E φ).1 t = φ.1 (PiTensorProduct.reindex ℂ H e.symm t) := by
  have key : ∀ φ : Module.Dual ℂ (⨂[ℂ] k, H (e k)),
      φ ∈ conformalBlocks (P.reindex e) (fun k => ρ (e k)) ↔
        (PiTensorProduct.reindex ℂ H e.symm).dualMap φ ∈ conformalBlocks P ρ := fun φ => by
    simp only [Propagation.mem_conformalBlocks_iff, P.mem_expansions_reindex]
    constructor
    · intro h c hc x
      refine LinearMap.ext fun t => ?_
      have := LinearMap.congr_fun (h (fun k => c (e k)) (by simpa using hc) x)
        (PiTensorProduct.reindex ℂ H e.symm t)
      rwa [LinearMap.comp_apply, tupleAction_reindex] at this
    · intro h c hc x
      refine LinearMap.ext fun t => ?_
      obtain ⟨t, rfl⟩ := (PiTensorProduct.reindex ℂ H e.symm).surjective t
      have := LinearMap.congr_fun (h _ hc x) t
      rw [LinearMap.comp_apply, LinearEquiv.dualMap_apply, ← tupleAction_reindex] at this
      simpa using this
  exact ⟨(PiTensorProduct.reindex ℂ H e.symm).dualMap.ofSubmodules _ _
    (le_antisymm (Submodule.map_le_iff_le_comap.2 fun φ hφ => (key φ).1 hφ) fun ψ hψ => by
      obtain ⟨φ, rfl⟩ := (PiTensorProduct.reindex ℂ H e.symm).dualMap.surjective ψ
      exact ⟨φ, (key φ).2 hψ, rfl⟩), fun φ t => rfl⟩

end CFT
