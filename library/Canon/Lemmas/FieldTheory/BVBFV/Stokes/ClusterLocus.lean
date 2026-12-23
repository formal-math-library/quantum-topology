/-
The configurations where a cluster of points meets.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.StraightCoordinates

/-!
# Loci of clusters

The closed sets of configurations in which the points of a cluster meet, at the boundary or
anywhere, those among them in which no other point meets the cluster, and the configurations
given by an outer configuration with the cluster at its point of collapse.

* `BVBFV.boundaryLocus`, `BVBFV.interiorLocus`: the loci.
* `BVBFV.boundaryGenericLocus`, `BVBFV.interiorGenericLocus`: where only the cluster meets.
* `BVBFV.boundaryCollapse`, `BVBFV.interiorCollapse`: configurations in the loci from outer ones.
* `BVBFV.straightBase`, `BVBFV.configurationHalfSpace`: coordinates of the base configuration and
  the closed half spaces.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ} (P : PolarisedManifold n)

variable (n k m) in
/-- The coordinates with nonnegative heights. -/
def configurationHalfSpace : Set (ConfigurationVector n k m) :=
  {v | ∀ i, 0 ≤ v.1 i 0}

/-- The straight coordinates of the base configuration. -/
def straightBase (x₀ : Fin k → P.M) (y₀ : Fin m → P.N) : ConfigurationVector n k m :=
  (fun i => extChartAt (𝓡∂ (n + 1)) (x₀ i) (x₀ i), fun b => boundaryCoord P (y₀ b) (y₀ b))

theorem straightBase_mem_region (x₀ : Fin k → P.M) (y₀ : Fin m → P.N) :
    straightBase P x₀ y₀ ∈ straightRegion P x₀ y₀ :=
  ⟨fun _ => (extChartAt _ _).map_source (mem_extChartAt_source _),
    fun _ => boundaryCoord_mem_range (mem_extChartAt_source _)⟩

theorem straightBulk_straightBase (x₀ : Fin k → P.M) (y₀ : Fin m → P.N) :
    straightBulk P x₀ (straightBase P x₀ y₀) = x₀ :=
  funext fun i => (extChartAt (𝓡∂ (n + 1)) (x₀ i)).left_inv (mem_extChartAt_source _)

theorem straightBoundary_straightBase (x₀ : Fin k → P.M) (y₀ : Fin m → P.N) :
    straightBoundary P y₀ (straightBase P x₀ y₀) = y₀ :=
  funext fun _ => boundaryParam_boundaryCoord (mem_extChartAt_source _)

section Boundary

variable {k' kOut m' mOut : ℕ} (σ : Fin (k' + 1) ⊕ Fin kOut ≃ Fin k)
  (π : Fin m' ⊕ Fin mOut ≃ Fin m)

/-- The configurations whose cluster is at one point of the boundary. -/
def boundaryLocus : Set ((Fin k → P.M) × (Fin m → P.N)) :=
  {z | (𝓡∂ (n + 1)).IsBoundaryPoint (z.1 (σ (Sum.inl 0))) ∧
    (∀ i, z.1 (σ (Sum.inl i)) = z.1 (σ (Sum.inl 0))) ∧
    ∀ b, P.incl (z.2 (π (Sum.inl b))) = z.1 (σ (Sum.inl 0))}

/-- The configurations whose cluster is at one point of the boundary and alone there. -/
def boundaryGenericLocus : Set ((Fin k → P.M) × (Fin m → P.N)) :=
  {z | z ∈ boundaryLocus P σ π ∧ (∀ i, z.1 (σ (Sum.inr i)) ≠ z.1 (σ (Sum.inl 0))) ∧
    ∀ b, P.incl (z.2 (π (Sum.inr b))) ≠ z.1 (σ (Sum.inl 0))}

/-- The configuration with the cluster at the point of collapse of an outer configuration. -/
def boundaryCollapse (x' : Fin kOut → P.M) (y' : Fin (mOut + 1) → P.N) :
    (Fin k → P.M) × (Fin m → P.N) :=
  (Sum.elim (fun _ => P.incl (y' 0)) x' ∘ σ.symm,
    Sum.elim (fun _ => y' 0) (Fin.tail y') ∘ π.symm)

theorem continuous_boundaryCollapse :
    Continuous fun z : (Fin kOut → P.M) × (Fin (mOut + 1) → P.N) =>
      boundaryCollapse P σ π z.1 z.2 := by
  refine (continuous_pi fun v => ?_).prodMk (continuous_pi fun b => ?_)
  · obtain ⟨i | i, rfl⟩ := σ.surjective v <;> simp only [Function.comp_apply,
      Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    · exact P.smooth_incl.continuous.comp ((continuous_apply 0).comp continuous_snd)
    · exact (continuous_apply i).comp continuous_fst
  · obtain ⟨i | i, rfl⟩ := π.surjective b <;> simp only [Function.comp_apply,
      Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    · exact (continuous_apply 0).comp continuous_snd
    · exact (continuous_apply i.succ).comp continuous_snd

theorem isClosed_boundaryLocus : IsClosed (boundaryLocus P σ π) := by
  have h0 : Continuous fun z : (Fin k → P.M) × (Fin m → P.N) => z.1 (σ (Sum.inl 0)) :=
    (continuous_apply _).comp continuous_fst
  simp only [boundaryLocus, Set.ofPred_and, Set.ofPred_forall]
  refine (?_ : IsClosed _).inter ((isClosed_iInter fun i => isClosed_eq
    ((continuous_apply (σ (Sum.inl i))).comp continuous_fst) h0).inter
    (isClosed_iInter fun b => isClosed_eq (P.smooth_incl.continuous.comp
      ((continuous_apply (π (Sum.inl b))).comp continuous_snd)) h0))
  have hb : IsClosed ((𝓡∂ (n + 1)).boundary P.M) := by
    rw [show (𝓡∂ (n + 1)).boundary P.M = range P.incl from P.isBoundary.2.2.1.symm]
    exact (isCompact_range P.smooth_incl.continuous).isClosed
  exact hb.preimage h0

end Boundary

section Interior

variable {j kOut : ℕ} (σ : Fin (j + 2) ⊕ Fin kOut ≃ Fin k)

/-- The configurations whose cluster is at one point. -/
def interiorLocus : Set ((Fin k → P.M) × (Fin m → P.N)) :=
  {z | ∀ i, z.1 (σ (Sum.inl i)) = z.1 (σ (Sum.inl 0))}

/-- The configurations whose cluster is at one point off the boundary and alone there. -/
def interiorGenericLocus : Set ((Fin k → P.M) × (Fin m → P.N)) :=
  {z | z ∈ interiorLocus P σ ∧ (𝓡∂ (n + 1)).IsInteriorPoint (z.1 (σ (Sum.inl 0))) ∧
    ∀ i, z.1 (σ (Sum.inr i)) ≠ z.1 (σ (Sum.inl 0))}

/-- The configuration with the cluster at the point of collapse of an outer configuration. -/
def interiorCollapse (x' : Fin (kOut + 1) → P.M) (y : Fin m → P.N) :
    (Fin k → P.M) × (Fin m → P.N) :=
  (Sum.elim (fun _ => x' 0) (Fin.tail x') ∘ σ.symm, y)

theorem continuous_interiorCollapse :
    Continuous fun z : (Fin (kOut + 1) → P.M) × (Fin m → P.N) =>
      interiorCollapse P σ z.1 z.2 := by
  refine (continuous_pi fun v => ?_).prodMk continuous_snd
  obtain ⟨i | i, rfl⟩ := σ.surjective v <;> simp only [Function.comp_apply,
    Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  · exact (continuous_apply 0).comp continuous_fst
  · exact (continuous_apply i.succ).comp continuous_fst

theorem isClosed_interiorLocus : IsClosed (interiorLocus (m := m) P σ) := by
  simp only [interiorLocus, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_eq ((continuous_apply (σ (Sum.inl i))).comp continuous_fst)
    ((continuous_apply (σ (Sum.inl 0))).comp continuous_fst)

end Interior

end BVBFV
