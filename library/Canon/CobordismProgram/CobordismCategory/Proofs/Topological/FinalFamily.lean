import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Final topologies and products with locally compact spaces

A space has the final topology of a family of maps into it when a set is open as soon as all its
preimages are.  Closed and open subspaces inherit this, and so do products with a locally compact
space.

## Main definitions

* `CobordismProgram.Topological.IsFinalFamily`: families of maps with these properties.

## Main results

* `CobordismProgram.Topological.IsFinalFamily.restrict`: restriction to closed or open sets.
* `CobordismProgram.Topological.IsFinalFamily.continuous_prod`: continuity on products.
* `CobordismProgram.Topological.IsFinalFamily.exists_eventually_lt`: images of compact spaces are
  locally bounded.
-/

open Set
open scoped Topology

namespace CobordismProgram.Topological

variable {ι : Type*} {Q : ι → Type*} [∀ i, TopologicalSpace (Q i)] {B : Type*} [TopologicalSpace B]

/-- The maps `π i` cover `B`, and `B` has the finest topology for which they are continuous. -/
structure IsFinalFamily (π : ∀ i, Q i → B) : Prop where
  continuous : ∀ i, Continuous (π i)
  exists_eq : ∀ b, ∃ i q, π i q = b
  isOpen : ∀ U : Set B, (∀ i, IsOpen (π i ⁻¹' U)) → IsOpen U

namespace IsFinalFamily

variable {π : ∀ i, Q i → B} (h : IsFinalFamily π)

include h

/-- Closed sets are tested in the same way. -/
theorem isClosed {C : Set B} (hC : ∀ i, IsClosed (π i ⁻¹' C)) : IsClosed C :=
  isOpen_compl_iff.1 (h.isOpen _ fun i ↦ (hC i).isOpen_compl)

/-- A closed or open subset has the final topology of the restricted maps. -/
theorem restrict {C : Set B} (hC : IsClosed C ∨ IsOpen C) :
    IsFinalFamily fun i (q : ↥(π i ⁻¹' C)) ↦ (⟨π i q.1, q.2⟩ : C) where
  continuous i := ((h.continuous i).comp continuous_subtype_val).subtype_mk _
  exists_eq b := by
    obtain ⟨i, q, hq⟩ := h.exists_eq b.1
    exact ⟨i, ⟨q, by rw [mem_preimage, hq]; exact b.2⟩, Subtype.ext hq⟩
  isOpen U hU := by
    have e : ∀ (V : Set C) (i), π i ⁻¹' (Subtype.val '' V) =
        Subtype.val '' ((fun q : ↥(π i ⁻¹' C) ↦ (⟨π i q.1, q.2⟩ : C)) ⁻¹' V) := fun V i ↦ by
      ext q
      constructor
      · rintro ⟨b, hb, hbq⟩
        exact ⟨⟨q, by rw [mem_preimage, ← hbq]; exact b.2⟩, by
          rwa [mem_preimage, show (⟨π i q, _⟩ : C) = b from Subtype.ext hbq.symm], rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨_, hq, rfl⟩
    rcases hC with hC | hC
    · rw [← isClosed_compl_iff, hC.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed]
      refine h.isClosed fun i ↦ ?_
      rw [e]
      exact ((hC.preimage (h.continuous i)).isClosedEmbedding_subtypeVal).isClosedMap _
        (hU i).isClosed_compl
    · rw [hC.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen]
      refine h.isOpen _ fun i ↦ ?_
      rw [e]
      exact ((hC.preimage (h.continuous i)).isOpenEmbedding_subtypeVal).isOpenMap _ (hU i)

/-- On the product with a locally compact space continuity is tested on the products with the
sources. -/
theorem continuous_prod {Y Z : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    [TopologicalSpace Z] {g : Y × B → Z} (hg : ∀ i, Continuous fun p : Y × Q i ↦ g (p.1, π i p.2)) :
    Continuous g := by
  have hb : ∀ b, Continuous fun y ↦ g (y, b) := fun b ↦ by
    obtain ⟨i, q, rfl⟩ := h.exists_eq b
    exact (hg i).comp (Continuous.prodMk_left q)
  let G : B → C(Y, Z) := fun b ↦ ⟨fun y ↦ g (y, b), hb b⟩
  have hG : Continuous G := continuous_def.2 fun U hU ↦ h.isOpen _ fun i ↦
    hU.preimage (ContinuousMap.continuous_of_continuous_uncurry (fun q ↦ G (π i q))
      ((hg i).comp continuous_swap))
  exact (ContinuousMap.continuous_uncurry_of_continuous ⟨G, hG⟩).comp continuous_swap

/-- Open subsets of the product with a locally compact space are tested on the products with the
sources. -/
theorem isOpen_prod {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y] {U : Set (Y × B)}
    (hU : ∀ i, IsOpen {p : Y × Q i | (p.1, π i p.2) ∈ U}) : IsOpen U :=
  isOpen_iff_continuous_mem.2 (h.continuous_prod fun i ↦ isOpen_iff_continuous_mem.1 (hU i))

/-- The images of compact spaces under functions continuous in the parameter are locally
bounded. -/
theorem exists_eventually_lt {K : ι → Type*} [∀ i, TopologicalSpace (K i)]
    [∀ i, CompactSpace (K i)] {w : ∀ i, Q i × K i → ℝ} (hw : ∀ i, Continuous (w i))
    {S : B → Set ℝ} (hS : ∀ i x, S (π i x) = range fun k ↦ w i (x, k)) (b₀ : B) :
    ∃ C, ∀ᶠ b in 𝓝 b₀, ∀ r ∈ S b, r < C := by
  obtain ⟨i, x, rfl⟩ := h.exists_eq b₀
  obtain ⟨C, hC⟩ : BddAbove (S (π i x)) := by
    rw [hS]
    exact (isCompact_range ((hw i).comp (Continuous.prodMk_right x))).bddAbove
  refine ⟨C + 1, (h.isOpen {b | ∀ r ∈ S b, r < C + 1} fun j ↦ ?_).mem_nhds fun r hr ↦
    (hC hr).trans_lt (lt_add_one C)⟩
  have hset : π j ⁻¹' {b | ∀ r ∈ S b, r < C + 1} = (Prod.fst '' {p | C + 1 ≤ w j p})ᶜ := by
    ext x
    simp [hS]
  rw [hset]
  exact (isClosedMap_fst_of_compactSpace _ (isClosed_le continuous_const (hw j))).isOpen_compl

end IsFinalFamily

end CobordismProgram.Topological
