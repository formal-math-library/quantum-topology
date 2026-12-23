/-
Every compact subset of a connected surface lies in a collared domain.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.SurfaceRegion
import Canon.HomologyTheories.Proofs.Surface.CollaredDomain
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveExhaustion

/-!
# Collared domains around compact sets

A compact subset of a connected topological surface lies in a compact region bounded by finitely
many circles with bicollars (`Manifold3.exists_compactRegion`).  The component of this region that
contains a compact connected set around the given one is a collared domain: its bands are those
of the circles that it meets.

## Main results

* `HomologyTheories.exists_isCollaredDomain`
-/

universe u

open Set Topology

noncomputable section

namespace HomologyTheories

/-- **Collared domains around compact sets.**  A compact subset of a connected second countable
Hausdorff space with plane charts lies in a collared domain with finitely many bands. -/
theorem exists_isCollaredDomain {X : Type u} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X] (hX : Canon.HasPlaneCharts X) {C : Set X}
    (hC : IsCompact C) :
    ∃ (D : Set X) (κ : Type) (_ : Finite κ) (β : κ → Circle × ℝ → X),
      C ⊆ D ∧ IsCollaredDomain D β := by
  choose χ hχ using hX
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X :=
    { atlas := range fun x =>
        (χ x).transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph
      chartAt := fun x => (χ x).transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph
      mem_chart_source := hχ
      chart_mem_atlas := fun x => ⟨x, rfl⟩ }
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) X
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  obtain ⟨C', hC', hconn, hCC', -⟩ := Canon.exists_isCompact_isConnected_superset isOpen_univ
    isConnected_univ hC (subset_univ C)
  obtain ⟨m, a, B, hB, hCB, ha, hd, hfr, hside⟩ :=
    Manifold3.exists_compactRegion (fun x => ⟨χ x, hχ x⟩) hC' (D := ∅) fun K _ => by simp
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  have hsub : C' ⊆ B := hCB.trans interior_subset
  set D : Set X := connectedComponentIn B x₀
  have hDB : D ⊆ B := connectedComponentIn_subset B x₀
  have hx₀D : x₀ ∈ D := mem_connectedComponentIn (hsub hx₀)
  have hgrow : ∀ {S : Set X}, IsPreconnected S → S ⊆ B → (S ∩ D).Nonempty → S ⊆ D :=
    fun {S} hS hSB ⟨x, hxS, hxD⟩ =>
      (hS.subset_connectedComponentIn hxS hSB).trans (connectedComponentIn_eq hxD).ge
  have hDc : IsClosed D := isClosed_of_closure_subset <|
    hgrow isPreconnected_connectedComponentIn.closure
      (closure_minimal hDB hB.isClosed) ⟨x₀, subset_closure hx₀D, hx₀D⟩
  have hint : ∀ x ∈ D, x ∈ interior B → x ∈ interior D := fun x hxD hxB => by
    obtain ⟨W, ⟨hW, hxW, hWc⟩, hWB⟩ := (LocallyConnectedSpace.open_connected_basis x).mem_iff.1
      (isOpen_interior.mem_nhds hxB)
    exact interior_maximal
      (hgrow hWc.isPreconnected (hWB.trans interior_subset) ⟨x, hxW, hxD⟩) hW hxW
  have hhalf : ∀ j z₀, a j (z₀, 0) ∈ D → ∀ z t, 0 ≤ t → a j (z, t) ∈ D :=
    fun j z₀ hz₀ z t ht =>
      hgrow ((isPreconnected_univ.prod isPreconnected_Ici).image _ (ha j).1.continuous.continuousOn)
        (image_subset_iff.2 fun p hp => (hside j p).2 hp.2)
        ⟨_, ⟨(z₀, 0), ⟨trivial, mem_Ici.2 le_rfl⟩, rfl⟩, hz₀⟩ ⟨(z, t), ⟨trivial, ht⟩, rfl⟩
  let σ : Circle × ℝ ≃ₜ Circle × ℝ := (Homeomorph.refl Circle).prodCongr (Homeomorph.neg ℝ)
  refine ⟨D, {j : Fin m // ∃ z, a j (z, 0) ∈ D}, inferInstance, fun j => a j.1 ∘ σ,
    hCC'.trans (hgrow hconn.isPreconnected hsub ⟨x₀, hx₀, hx₀D⟩),
    hB.of_isClosed_subset hDc hDB, ⟨⟨x₀, hx₀D⟩, isPreconnected_connectedComponentIn⟩,
    fun j => (ha j.1).1.comp σ.isOpenEmbedding, fun i j hij => ?_, fun j z t => ?_, ?_⟩
  · exact (hd fun h => hij (Subtype.ext h)).mono (range_comp_subset_range _ _)
      (range_comp_subset_range _ _)
  · obtain ⟨z₀, hz₀⟩ := j.2
    refine ⟨fun h => ?_, fun h => hhalf j.1 z₀ hz₀ z (-t) (neg_nonneg.2 h)⟩
    exact neg_nonneg.1 ((hside j.1 _).1 (hDB h))
  · rw [hDc.frontier_eq]
    refine subset_antisymm ?_ (iUnion_subset fun j => ?_)
    · rintro x ⟨hxD, hxi⟩
      have hxB : x ∈ frontier B := by
        rw [hB.isClosed.frontier_eq]
        exact ⟨hDB hxD, fun h => hxi (hint x hxD h)⟩
      rw [hfr] at hxB
      obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hxB
      exact mem_iUnion.2 ⟨⟨j, z, hxD⟩, (z, 0), ⟨trivial, rfl⟩, by simp [σ]⟩
    · rintro _ ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
      obtain rfl : t = 0 := ht
      obtain ⟨z₀, hz₀⟩ := j.2
      have hz : a j.1 (z, 0) ∉ interior D := fun h =>
        (hfr.symm.subset (mem_iUnion.2 ⟨j.1, z, rfl⟩)).2 (interior_mono hDB h)
      simpa [σ] using And.intro (hhalf j.1 z₀ hz₀ z 0 le_rfl) hz

end HomologyTheories

end
