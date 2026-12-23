/-
Small simply connected neighbourhoods in the subsets of a space that are locally cones.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Subsets with conical charts

A subset that reads, in a chart of the ambient space, as a set star convex about a point near that
point has small simply connected open neighbourhoods there; small loops in such a subset are null
and it is locally path connected.

## Main results

* `CyclicSurgery.exists_simplyConnected_nhd_of_starConvex`
* `CyclicSurgery.locallyPathConnectedSpace_of_nice`, `CyclicSurgery.smallLoops_of_nice`
-/

open Set Metric Topology

namespace CyclicSurgery

variable {W : Type*} [TopologicalSpace W]

/-- A subset that is star convex about a point in a chart there has small simply connected open
neighbourhoods at that point. -/
theorem exists_simplyConnected_nhd_of_starConvex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : Set E} (hV : IsOpen V) {χ : E → W}
    (hχ : IsOpenEmbedding fun x : V => χ x) {Y : Set W} {p : E} (hp : p ∈ V) (hpY : χ p ∈ Y)
    (hstar : ∃ ε > 0, StarConvex ℝ p ({x | χ x ∈ Y} ∩ ball p ε)) :
    ∀ O ∈ 𝓝 (⟨χ p, hpY⟩ : Y),
      ∃ N : Set Y, IsOpen N ∧ (⟨χ p, hpY⟩ : Y) ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N := by
  intro O hO
  obtain ⟨ε, hε, hstar⟩ := hstar
  obtain ⟨u, hu, huO⟩ := (mem_nhds_subtype Y _ O).1 hO
  have hpre : χ ⁻¹' u ∈ 𝓝 p := by
    have h := hχ.continuous.continuousAt (x := ⟨p, hp⟩) hu
    rw [Filter.mem_map, mem_nhds_subtype] at h
    obtain ⟨w, hw, hwu⟩ := h
    exact Filter.mem_of_superset (Filter.inter_mem hw (hV.mem_nhds hp))
      fun x hx => hwu (show (⟨x, hx.2⟩ : V).1 ∈ w from hx.1)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (Filter.inter_mem hpre (hV.mem_nhds hp)) (ball_mem_nhds p hε))
  let P : Set E := {x | χ x ∈ Y} ∩ ball p δ
  have hP : StarConvex ℝ p P := by
    have h : P = ({x | χ x ∈ Y} ∩ ball p ε) ∩ ball p δ := by
      ext x
      exact ⟨fun h => ⟨⟨h.1, (hball h.2).2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [h]
    exact hstar.inter ((convex_ball p δ).starConvex (mem_ball_self hδ))
  have : ContractibleSpace P := hP.contractibleSpace ⟨p, hpY, mem_ball_self hδ⟩
  let b : Set W := (fun x : V => χ x) '' (Subtype.val ⁻¹' ball p δ)
  have hb : IsOpen b := hχ.isOpenMap _ (isOpen_ball.preimage continuous_subtype_val)
  let φ : P → W := fun x => χ x
  have hφ : IsEmbedding φ := hχ.isEmbedding.comp
    (IsEmbedding.inclusion (fun x (hx : x ∈ P) => (hball hx.2).1.2))
  let ψ : P → Y := fun x => ⟨φ x, x.2.1⟩
  have hψ : IsEmbedding ψ :=
    IsEmbedding.of_comp (hφ.continuous.subtype_mk _) continuous_subtype_val hφ
  have hrange : range ψ = (Subtype.val ⁻¹' b : Set Y) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨x.1, (hball x.2.2).1.2⟩, x.2.2, rfl⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨⟨x.1, show χ x.1 ∈ Y from (show χ x.1 = y.1 from hxy) ▸ y.2, hx⟩,
        Subtype.ext hxy⟩
  refine ⟨Subtype.val ⁻¹' b, hb.preimage continuous_subtype_val,
    ⟨⟨p, hp⟩, mem_ball_self hδ, rfl⟩, fun y hy => huO ?_, ?_⟩
  · obtain ⟨x, hx, hxy⟩ := hy
    show (y : W) ∈ u
    rw [← hxy]
    exact (hball hx).1.1
  · rw [← hrange]
    exact hψ.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace

/-- A space with small simply connected open neighbourhoods is locally path connected. -/
theorem locallyPathConnectedSpace_of_nice {Y : Type*} [TopologicalSpace Y]
    (hnice : ∀ y : Y, ∀ O ∈ 𝓝 y,
      ∃ N : Set Y, IsOpen N ∧ y ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N) :
    LocallyPathConnectedSpace Y :=
  LocallyPathConnectedSpace.of_bases (p := fun y (N : Set Y) => IsOpen N ∧ y ∈ N ∧ SimplyConnectedSpace N)
    (s := fun _ N => N)
    (fun y => Filter.hasBasis_iff.2 fun O => ⟨fun hO => by
      obtain ⟨N, h1, h2, h3, h4⟩ := hnice y O hO
      exact ⟨N, ⟨h1, h2, h4⟩, h3⟩,
      fun ⟨N, ⟨h1, h2, _⟩, h3⟩ => Filter.mem_of_superset (h1.mem_nhds h2) h3⟩)
    (fun _ N h => by
      have := h.2.2
      exact isPathConnected_iff_pathConnectedSpace.2 inferInstance)

/-- In a space with small simply connected open neighbourhoods small loops are null. -/
theorem smallLoops_of_nice {Y : Type*} [TopologicalSpace Y]
    (hnice : ∀ y : Y, ∀ O ∈ 𝓝 y,
      ∃ N : Set Y, IsOpen N ∧ y ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N) (y : Y) :
    ∃ N ∈ 𝓝 y, ∀ (a : Y) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a) := by
  obtain ⟨N, hN, hyN, -, hsc⟩ := hnice y univ Filter.univ_mem
  refine ⟨N, hN.mem_nhds hyN, fun a l hl => ?_⟩
  let a' : N := ⟨a, hl ⟨0, l.source⟩⟩
  let l' : Path a' a' :=
    ⟨⟨fun t => ⟨l t, hl (mem_range_self t)⟩, l.continuous.subtype_mk _⟩, Subtype.ext l.source,
      Subtype.ext l.target⟩
  exact (SimplyConnectedSpace.paths_homotopic l' (Path.refl a')).map
    ⟨Subtype.val, continuous_subtype_val⟩

end CyclicSurgery
