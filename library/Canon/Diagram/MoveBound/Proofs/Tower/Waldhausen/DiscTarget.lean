/-
The cut of a target along a system of discs.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.DiscSystem
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.BandTarget

/-!
# The target cut along discs

Discs are injective and keep chains of cuts, so a system of discs that leaves an incompressible
boundary gives a cut of height twice the number of stages.

## Main results

* `LowDimensionalTopology.Tower.IsDiscSystem.exists_target`: the cut along a system of discs.

This file contains auxiliary lemmas only.
-/

open Set Function Topology NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Haken.Hierarchy Diagram Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Finitely many disjoint closed discs are connected componentwise and keep discs. -/
theorem discs_componentwise {Y : Type*} [TopologicalSpace Y] {k : ℕ} {D : Fin k → Set Y}
    (hclosed : ∀ i, IsClosed (D i)) (hdisj : Pairwise fun i j => Disjoint (D i) (D j))
    (hball : ∀ i, Nonempty (D i ≃ₜ Metric.closedBall (0 : ℂ) 1)) :
    (∀ (x : ↥(⋃ i, D i)) (i : Fin k), (x : Y) ∈ D i →
      Subtype.val '' connectedComponent x = D i) ∧ DiscsRetreat univ (⋃ i, D i) := by
  classical
  have hsub : ∀ i, D i ⊆ ⋃ i, D i := fun i => subset_iUnion D i
  have hclopen : ∀ i, IsClopen (Subtype.val ⁻¹' D i : Set ↥(⋃ i, D i)) := fun i => by
    refine ⟨(hclosed i).preimage continuous_subtype_val, isClosed_compl_iff.1 ?_⟩
    convert isClosed_iUnion_of_finite (fun j : {j // j ≠ i} =>
      (hclosed j).preimage (continuous_subtype_val : Continuous ((↑) : ↥(⋃ i, D i) → Y))) using 1
    ext x
    obtain ⟨j, hj⟩ := mem_iUnion.1 x.2
    simp only [mem_compl_iff, mem_preimage, mem_iUnion, Subtype.exists, exists_prop]
    exact ⟨fun h => ⟨j, fun e => h (e ▸ hj), hj⟩,
      fun ⟨l, hl, hxl⟩ hxi => Set.disjoint_left.1 (hdisj hl) hxl hxi⟩
  have hcontr : ∀ i, ContractibleSpace (D i) := fun i =>
    have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace (Metric.nonempty_closedBall.2 zero_le_one)
    (hball i).some.contractibleSpace
  refine ⟨fun x i hx => subset_antisymm ?_ fun y hy => ?_, .of_nullhomotopic fun γ _ _ _ => ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (hclopen i).connectedComponent_subset hx hw
  · have := hcontr i
    have hpre : IsPreconnected (Subtype.val ⁻¹' D i : Set ↥(⋃ i, D i)) := by
      rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image,
        image_preimage_eq_of_subset ((hsub i).trans Subtype.range_coe.superset)]
      exact isPreconnected_iff_preconnectedSpace.2 inferInstance
    exact ⟨⟨y, hsub i hy⟩, hpre.subset_connectedComponent hx hy, rfl⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (γ 1).2
    have := hcontr i
    have hγ : ∀ z, (γ z : Y) ∈ D i := fun z =>
      ((isPreconnected_range γ.continuous).subset_isClopen (hclopen i)
        ⟨γ 1, mem_range_self _, hi⟩) (mem_range_self z)
    let γ₀ : C(Circle, D i) :=
      ⟨fun z => ⟨γ z, hγ z⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
    let lift : C(D i, ↥(⋃ i, D i)) := ⟨inclusion (hsub i), continuous_inclusion (hsub i)⟩
    rw [show γ = lift.comp γ₀ from rfl]
    exact ((id_nullhomotopic (D i)).comp_left γ₀).comp_right lift

/-- The number of stages does not grow in a subspace into which discs retreat. -/
theorem HasStagesLE.of_isEmbedding {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {j : ℕ} {e : Y → Z} (h : HasStagesLE Z j) (he : IsEmbedding e)
    (hr : DiscsRetreat univ (range e)) : HasStagesLE Y j := fun X g n hc => by
  have : Nonempty Y := ⟨(hc.isCutStage 0 n.zero_le).isConnected.nonempty.some⟩
  exact h _ _ n (hc.image he hr)

/-- **The cut of a target along a system of discs with incompressible boundary left over.** -/
theorem IsDiscSystem.exists_target {T K s j : ℕ} {dY d : ℕ × List (List ℕ)}
    {G : Finset (Finset (Fin (d.1 + 1)))} {E : (Fin (d.1 + 1) → ℝ) → Fin (dY.1 + 1) → ℝ}
    {S : Set (tetrahedraSpace dY)} {c : S × ℝ → tetrahedraSpace dY}
    (h : IsDiscSystem T K dY d G E S c)
    (hdY : IsTetrahedronList dY) (hs : (tetraList dY).length ≤ s) (hl : dY.1 ≤ s)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace dY))
    (hirr : Manifold3.IsIrreducible (tetrahedraSpace dY))
    (hemb : ∃ e : tetrahedraSpace dY → EuclideanSpace ℝ (Fin 3), IsEmbedding e)
    (hne : S.Nonempty) (hj : HasStagesLE (tetrahedraSpace dY) j)
    (hinc : DiscsRetreat univ (edgeSet (univ : Set (tetrahedraSpace d)))) :
    ∃ d₁ R V y, IsSubdividedTarget (iteratedExp 4 (s + K + 10)) dY d₁ R ∧
      IsTargetCut (iteratedExp 4 (s + K + 10)) (2 * j) d₁ V y := by
  obtain ⟨k, D, hclosed, hdisj, rfl, hD⟩ := h.exists_discs
  obtain ⟨hcomp, hinj⟩ := discs_componentwise hclosed hdisj fun i => (hD i).1
  obtain ⟨e, he, -, hrange⟩ := h.exists_embedding
  let φ := he.toHomeomorph.trans (Homeomorph.setCongr hrange)
  refine h.isBandFamily.exists_target hdY hs hl hman hirr hemb hne hinj (fun x => ?_)
    (h.isManifold.of_homeomorph φ) (HasLevelHeight.of_homeomorph ⟨j, ?_, .inr ⟨le_rfl, hinc⟩⟩ φ)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 x.2
    obtain ⟨w, hwi, hw⟩ := (hD i).2
    obtain ⟨u, hu, rfl⟩ := (hcomp x i hi).superset hwi
    exact ⟨u, hu, by rwa [edgeSet_univ]⟩
  · exact hj.of_isEmbedding he (hrange.symm ▸ h.discsRetreat)

end LowDimensionalTopology.Tower
