/-
Limits in the parts of fixed degree of the space of chord diagrams.
-/
import Canon.ChordDiagram.Space
import Canon.Lemmas.ChordDiagram.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Limits in the parts of fixed degree of the space of chord diagrams

The chord diagrams with `n` chords are finite in number, so the part of degree `n` of the space of
chord diagrams is of finite dimension (`ChordDiagram.Space.finite_degree`). In a complex vector
space of finite dimension with its usual topology, points converge as soon as every linear
functional converges along them (`ChordDiagram.tendsto_of_forall_linearMap`).
-/

open Filter Topology

namespace ChordDiagram

/-- The part of fixed degree of the space of chord diagrams is of finite dimension. -/
theorem Space.finite_degree (R : Type*) [CommRing R] (k n : ℕ) :
    Module.Finite R (Space.degree R k n) := by
  refine Module.Finite.span_of_finite R (Set.Finite.image _ ?_)
  refine (OnCircles.ofOrder k n).finite_toSet.subset fun D hD => ?_
  exact OnCircles.mem_ofOrder.2 hD

/-- In a complex vector space of finite dimension, points converge to a point if every linear
functional converges along them to its value at this point. -/
theorem tendsto_of_forall_linearMap {V α : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {l : Filter α} {x : α → V} {a : V}
    (h : ∀ φ : V →ₗ[ℂ] ℂ, Tendsto (fun i => φ (x i)) l (𝓝 (φ a))) :
    letI : TopologicalSpace V := moduleTopology ℂ V
    Tendsto x l (𝓝 a) := by
  let : TopologicalSpace V := moduleTopology ℂ V
  have : IsModuleTopology ℂ V := ⟨rfl⟩
  have : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℂ V
  let b := Module.finBasis ℂ V
  have hc : Continuous b.equivFun.symm := IsModuleTopology.continuous_of_linearMap
    (b.equivFun.symm : (Fin (Module.finrank ℂ V) → ℂ) →ₗ[ℂ] V)
  have h1 : Tendsto (fun i => b.equivFun (x i)) l (𝓝 (b.equivFun a)) :=
    tendsto_pi_nhds.2 fun j => h (b.coord j)
  have h2 := (hc.tendsto (b.equivFun a)).comp h1
  simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using h2

end ChordDiagram
