/-
Preimages of connected sets which meet the branch set.
-/
import Canon.Lemmas.BranchedCover.TubeLift
import Canon.Lemmas.BranchedCover.Unique
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Connected preimages

A double branched covering is open, and a neighbourhood of a whole fibre contains the preimage of
a neighbourhood of the point.  So the preimage of a preconnected set which contains a point of
the branch set is preconnected: a nonempty part that is open and closed covers the set, and so
contains the one point over that point of the branch set.

## Main results

* `BranchedCover.exists_nhds_preimage_subset_of_fibre_subset`: neighbourhoods of fibres.
* `BranchedCover.image_mem_nhds`: the covering is open.
* `BranchedCover.compactSpace_of_isDoubleBranchedCover`: over a compact space it is compact.
* `BranchedCover.isPreconnected_preimage_of_mem`: the preconnected preimage.
-/

open Set Topology Manifold3 Filter

namespace BranchedCover

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X} {B : Set X}

/-- A double branched covering is surjective. -/
theorem surjective_of_isDoubleBranchedCover (h : IsDoubleBranchedCover p B) :
    Function.Surjective p := fun x => by
  by_cases hx : x ∈ B
  · exact (existsUnique_of_mem h hx).exists
  · obtain ⟨_, U, hxU, -, -, H, hH⟩ := h.1 x hx
    exact ⟨H.symm (⟨x, hxU⟩, 0), by rw [← hH, H.apply_symm_apply]⟩

/-- An open set around a fibre contains the preimage of a neighbourhood. -/
theorem exists_nhds_preimage_subset_of_fibre_subset (h : IsDoubleBranchedCover p B) {x : X}
    {V : Set M} (hV : IsOpen V) (hfib : p ⁻¹' {x} ⊆ V) : ∃ W ∈ 𝓝 x, p ⁻¹' W ⊆ V := by
  by_cases hx : x ∈ B
  · obtain ⟨y, rfl⟩ := surjective_of_isDoubleBranchedCover h x
    exact exists_nhds_preimage_subset h hx (hV.mem_nhds (hfib rfl))
  · obtain ⟨_, U, hxU, hU, -, H, hH⟩ := h.1 x hx
    have hc : ∀ i : Fin 2, Continuous fun u : U => (H.symm (u, i) : M) := fun i =>
      continuous_subtype_val.comp (H.symm.continuous.comp (continuous_id.prodMk continuous_const))
    refine ⟨Subtype.val '' {u : U | ∀ i, (H.symm (u, i) : M) ∈ V}, ?_, ?_⟩
    · refine (hU.isOpenMap_subtype_val _ ?_).mem_nhds
        ⟨⟨x, hxU⟩, fun i => hfib ?_, rfl⟩
      · simp only [ofPred_forall]
        exact isOpen_iInter_of_finite fun i => hV.preimage (hc i)
      · show p (H.symm (⟨x, hxU⟩, i) : M) = x
        rw [← hH, H.apply_symm_apply]
    · rintro y ⟨u, hu, hy⟩
      have hyU : p y ∈ U := hy ▸ u.2
      have he : H.symm (u, (H ⟨y, hyU⟩).2) = ⟨y, hyU⟩ := by
        rw [Homeomorph.symm_apply_eq]
        exact Prod.ext (Subtype.ext (hy.trans (hH ⟨y, hyU⟩).symm)) rfl
      simpa [he] using hu (H ⟨y, hyU⟩).2

/-- A double branched covering is open. -/
theorem image_mem_nhds (h : IsDoubleBranchedCover p B) {V : Set M} (hV : IsOpen V) {y : M}
    (hy : y ∈ V) : p '' V ∈ 𝓝 (p y) := by
  by_cases hx : p y ∈ B
  · obtain ⟨W, hW, hWV⟩ := exists_nhds_preimage_subset h hx (hV.mem_nhds hy)
    refine mem_of_superset hW fun x hxW => ?_
    obtain ⟨z, rfl⟩ := surjective_of_isDoubleBranchedCover h x
    exact mem_image_of_mem p (hWV hxW)
  · obtain ⟨_, U, hxU, hU, -, H, hH⟩ := h.1 _ hx
    have hc : Continuous fun u : U => (H.symm (u, (H ⟨y, hxU⟩).2) : M) :=
      continuous_subtype_val.comp (H.symm.continuous.comp (continuous_id.prodMk continuous_const))
    refine mem_of_superset ((hU.isOpenMap_subtype_val _ (hV.preimage hc)).mem_nhds
      ⟨⟨p y, hxU⟩, ?_, rfl⟩) ?_
    · have he : H.symm (⟨p y, hxU⟩, (H ⟨y, hxU⟩).2) = ⟨y, hxU⟩ := by
        rw [Homeomorph.symm_apply_eq]
        exact Prod.ext (Subtype.ext (hH ⟨y, hxU⟩).symm) rfl
      simpa [he] using hy
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨_, hu, by rw [← hH, H.apply_symm_apply]⟩

/-- A double branched covering is proper. -/
theorem isProperMap_of_isDoubleBranchedCover (h : IsDoubleBranchedCover p B) : IsProperMap p := by
  have hc := continuous_of_isDoubleBranchedCover h
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨hc, fun C hC => ?_, fun x => ?_⟩
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨W, hW, hWC⟩ := exists_nhds_preimage_subset_of_fibre_subset h hC.isOpen_compl
      (fun y hy hyC => hx ⟨y, hyC, hy⟩)
    refine mem_of_superset hW fun z hz ⟨y, hyC, e⟩ => ?_
    exact hWC (show p y ∈ W from e ▸ hz) hyC
  · by_cases hx : x ∈ B
    · obtain ⟨y, hy, huniq⟩ := existsUnique_of_mem h hx
      rw [show p ⁻¹' {x} = {y} from eq_singleton_iff_unique_mem.2 ⟨hy, huniq⟩]
      exact isCompact_singleton
    · have h2 : Nat.card (p ⁻¹' {x}) = 2 := by simpa using (h.1 x hx).natCard_fiber
      have : Finite (p ⁻¹' {x}) := Nat.finite_of_card_ne_zero (by omega)
      exact (Set.toFinite _).isCompact

/-- The space of a double branched covering of a compact space is compact. -/
theorem compactSpace_of_isDoubleBranchedCover [CompactSpace X] (h : IsDoubleBranchedCover p B) :
    CompactSpace M :=
  ⟨by simpa using (isProperMap_of_isDoubleBranchedCover h).isCompact_preimage isCompact_univ⟩

/-- The preimage of a preconnected set which meets the branch set is preconnected. -/
theorem isPreconnected_preimage_of_mem (h : IsDoubleBranchedCover p B) {U : Set X}
    (hU : IsPreconnected U) {b : X} (hbU : b ∈ U) (hb : b ∈ B) : IsPreconnected (p ⁻¹' U) := by
  obtain ⟨y₀, hy₀, huniq⟩ := existsUnique_of_mem h hb
  -- open parts which cover the preimage and miss each other there: the one without `y₀` is empty
  have key : ∀ u v : Set M, IsOpen u → IsOpen v → p ⁻¹' U ⊆ u ∪ v →
      ¬ (p ⁻¹' U ∩ (u ∩ v)).Nonempty → y₀ ∈ u → ∀ y ∈ p ⁻¹' U, y ∉ v := by
    intro u v hu hv huv hd hy₀u
    have hdis : ∀ y ∈ p ⁻¹' U, y ∈ u → y ∉ v := fun y hy h1 h2 => hd ⟨y, hy, h1, h2⟩
    -- the points all of whose preimages are in `u`, and the others
    let A := {x | ∃ W ∈ 𝓝 x, p ⁻¹' W ∩ p ⁻¹' U ⊆ u}
    let C := p '' v
    have hA : IsOpen (interior A) := isOpen_interior
    have hmemA : ∀ x ∈ U, p ⁻¹' {x} ⊆ u → x ∈ interior A := by
      intro x hx hsub
      obtain ⟨W, hW, hWu⟩ := exists_nhds_preimage_subset_of_fibre_subset h hu hsub
      rw [mem_interior_iff_mem_nhds]
      refine mem_of_superset (interior_mem_nhds.2 hW) fun z hz => ?_
      exact ⟨W, mem_interior_iff_mem_nhds.1 hz, inter_subset_left.trans hWu⟩
    have hC : IsOpen C := isOpen_iff_mem_nhds.2 fun x ⟨y, hy, e⟩ =>
      e ▸ image_mem_nhds h hv hy
    have hcov : U ⊆ interior A ∪ C := fun x hx => by
      by_cases hsub : p ⁻¹' {x} ⊆ u
      · exact Or.inl (hmemA x hx hsub)
      · obtain ⟨y, hy, hyu⟩ := not_subset.1 hsub
        have hyU : y ∈ p ⁻¹' U := by rw [mem_preimage, hy]; exact hx
        exact Or.inr ⟨y, (huv hyU).resolve_left hyu, hy⟩
    intro y hy hyv
    obtain ⟨x, hxU, hxA, z, hzv, hzx⟩ := hU _ _ hA hC hcov
      ⟨b, hbU, hmemA b hbU fun w hw => (huniq w hw).symm ▸ hy₀u⟩ ⟨p y, hy, y, hyv, rfl⟩
    obtain ⟨W, hW, hWu⟩ := interior_subset hxA
    have hz : z ∈ p ⁻¹' U := by rw [mem_preimage, hzx]; exact hxU
    exact hdis z hz (hWu ⟨by rw [mem_preimage, hzx]; exact mem_of_mem_nhds hW, hz⟩) hzv
  intro u v hu hv huv ⟨yu, hyu, hyu'⟩ ⟨yv, hyv, hyv'⟩
  by_contra hd
  rcases huv (show y₀ ∈ p ⁻¹' U by rw [mem_preimage, hy₀]; exact hbU) with h0 | h0
  · exact key u v hu hv huv hd h0 yv hyv hyv'
  · exact key v u hv hu (union_comm u v ▸ huv) (inter_comm u v ▸ hd) h0 yu hyu hyu'

end BranchedCover
