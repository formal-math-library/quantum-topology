/-
Local and global connectedness of tubed positions of split manifolds.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Tubed.OfFilling
import Canon.Lemmas.TopManifold.Basic
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# The surroundings of a tubed surface in a filling

In the tubed position of a split manifold in a filling, the outer side and the tubed surface are
locally simply connected where the second piece and the surface are, and the outer side is path
connected when the second piece is.

## Main results

* `CyclicSurgery.TubedPosition.nice_outer_of_embedding`, `nice_tubed_of_embedding`
* `CyclicSurgery.TubedPosition.isPathConnected_outer`
-/

open Set Topology Real
open scoped Manifold unitInterval

noncomputable section

namespace CyclicSurgery

/-- A manifold, possibly with boundary, has small simply connected open neighbourhoods. -/
theorem nice_of_isTopologicalManifold {X : Type*} [TopologicalSpace X]
    (h : TopManifold.IsTopologicalManifold 3 X) (x : X) :
    ∀ O ∈ 𝓝 x, ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N := fun O hO => by
  obtain ⟨-, -, ⟨_⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1 h
  obtain ⟨U, hUO, hU, hx, hs⟩ := Canon.exists_isOpen_isSimplyConnected_subset (𝓡∂ 3) x O hO
  exact ⟨U, hU, hx, hUO, hs.simplyConnectedSpace⟩

/-- An embedded set with small simply connected neighbourhoods at a point passes them on to any
set that agrees with its image near the image of the point. -/
theorem nice_congr {X W : Type*} [TopologicalSpace X] [TopologicalSpace W] {j : X → W}
    (hj : IsEmbedding j) {A : Set X} {Y : Set W} {n : A} (hn : j n ∈ Y)
    (hY : ∀ᶠ w in 𝓝 (j n), w ∈ Y ↔ w ∈ j '' A)
    (hA : ∀ O ∈ 𝓝 n, ∃ N : Set A, IsOpen N ∧ n ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N) :
    ∀ O ∈ 𝓝 (⟨j n, hn⟩ : Y),
      ∃ N : Set Y, IsOpen N ∧ ⟨j n, hn⟩ ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N := by
  intro O hO
  obtain ⟨u, hu, huO⟩ := (mem_nhds_subtype Y _ O).1 hO
  obtain ⟨V, hVsub, hV, hnV⟩ := mem_nhds_iff.1 (Filter.inter_mem hu hY)
  obtain ⟨N, hN, hnN, hNV, hsc⟩ := hA ((fun a : A => j a) ⁻¹' V)
    ((hj.continuous.comp continuous_subtype_val).continuousAt.preimage_mem_nhds
      (hV.mem_nhds hnV))
  obtain ⟨G, hG, hGN⟩ := (hj.comp IsEmbedding.subtypeVal).isInducing.isOpen_iff.1 hN
  have hmem : ∀ a : N, j a ∈ Y := fun a => (hVsub (hNV a.2)).2.2 ⟨a.1, a.1.2, rfl⟩
  let φ : N → Y := fun a => ⟨j a, hmem a⟩
  have hφ : IsEmbedding φ := IsEmbedding.of_comp
    ((hj.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
    continuous_subtype_val ((hj.comp IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal)
  have hrange : range φ = Subtype.val ⁻¹' (G ∩ V) := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨(hGN ▸ a.2 : a.1 ∈ (j ∘ Subtype.val) ⁻¹' G), hNV a.2⟩
    · rintro ⟨hyG, hyV⟩
      obtain ⟨a, ha, e⟩ := (hVsub hyV).2.1 y.2
      have haN : (⟨a, ha⟩ : A) ∈ N :=
        hGN ▸ (show j a ∈ G from e.symm ▸ hyG)
      exact ⟨⟨⟨a, ha⟩, haN⟩, Subtype.ext e⟩
  refine ⟨range φ, hrange ▸ (hG.inter hV).preimage continuous_subtype_val,
    ⟨⟨n, hnN⟩, rfl⟩, ?_, hφ.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace⟩
  rw [hrange]
  exact fun y hy => huO (hVsub hy.2).1

namespace TubedPosition

variable {W : Type*} [TopologicalSpace W] (P : TubedPosition W)
  {M : Type*} [TopologicalSpace M] {j : M → W} {A₁ A₂ : Set M}

/-- The outer side has small simply connected neighbourhoods when the space has them, and the
second piece has them along the surface. -/
theorem nice_outer_of_embedding (hj : IsEmbedding j) (h₁ : P.pieceOne = j '' A₁)
    (h₂ : P.pieceTwo = j '' A₂)
    (hW : ∀ x : W, ∀ O ∈ 𝓝 x, ∃ N : Set W, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (hA : ∀ n : A₂, (n : M) ∈ A₁ → j n ∉ range P.chart →
      ∀ O ∈ 𝓝 n, ∃ N : Set A₂, IsOpen N ∧ n ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (y : P.outer) :
    ∀ O ∈ 𝓝 y, ∃ N : Set P.outer, IsOpen N ∧ y ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N := by
  refine P.nice_outer hW ?_ y
  rintro ⟨w, hw⟩ ⟨hone, htwo⟩ hr
  change w ∈ P.pieceOne at hone
  change w ∉ range P.chart at hr
  rw [h₂] at htwo
  obtain ⟨n, hn, rfl⟩ := htwo
  have hn₁ : n ∈ A₁ := by
    rw [h₁] at hone
    exact hj.injective.mem_set_image.1 hone
  refine nice_congr (n := (⟨n, hn⟩ : A₂)) hj hw ?_ (hA ⟨n, hn⟩ hn₁ hr)
  have hK : j n ∉ P.solid := fun hK =>
    hr (P.solid_inter ⟨hK, .inr (h₂ ▸ mem_image_of_mem j hn)⟩)
  filter_upwards [P.isClosed_solid.isOpen_compl.mem_nhds hK] with w hw
  rw [outer, mem_union, h₂]
  exact or_iff_right hw

/-- The tubed surface has small simply connected neighbourhoods when the surface has them. -/
theorem nice_tubed_of_embedding (hj : IsEmbedding j) (h₁ : P.pieceOne = j '' A₁)
    (h₂ : P.pieceTwo = j '' A₂)
    (hA : ∀ n : ↥(A₁ ∩ A₂), j n ∉ range P.chart →
      ∀ O ∈ 𝓝 n, ∃ N : Set ↥(A₁ ∩ A₂), IsOpen N ∧ n ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (y : P.tubed) :
    ∀ O ∈ 𝓝 y, ∃ N : Set P.tubed, IsOpen N ∧ y ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N := by
  refine P.nice_tubed ?_ y
  rintro ⟨w, hw⟩ hsurf hr
  change w ∈ P.surface at hsurf
  change w ∉ range P.chart at hr
  have hs : P.surface = j '' (A₁ ∩ A₂) := by
    rw [surface, h₁, h₂, image_inter hj.injective]
  rw [hs] at hsurf
  obtain ⟨n, hn, rfl⟩ := hsurf
  refine nice_congr (n := (⟨n, hn⟩ : ↥(A₁ ∩ A₂))) hj hw ?_ (hA ⟨n, hn⟩ hr)
  have hK : j n ∉ P.solid := fun hK =>
    hr (P.solid_inter ⟨hK, .inr (h₂ ▸ mem_image_of_mem j hn.2)⟩)
  filter_upwards [P.isClosed_solid.isOpen_compl.mem_nhds hK] with w hw
  rw [tubed, mem_union, ← hs]
  exact or_iff_left fun h => hw h.2

/-- The outer side is path connected when the second piece and the solid part are. -/
theorem isPathConnected_outer (hK : IsPathConnected P.solid) (h₂ : IsPathConnected P.pieceTwo) :
    IsPathConnected P.outer := by
  have h1 : P.chart ((1, 1), 0) ∈ P.solid := (P.chart_mem_solid _).2 le_rfl
  have h2 : P.chart ((1, 1), 0) ∈ P.pieceTwo := (P.chart_mem_pieceTwo _).2 ⟨le_rfl, by simp⟩
  exact hK.union h₂ ⟨_, h1, h2⟩

end TubedPosition

end CyclicSurgery
