import Mathlib.Logic.Equiv.Set
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Homeomorph.Lemmas
import Canon.FactorizationHomology.Manifold

/-!
# Open and closed pieces of finitary manifolds

A finitary manifold has a finite cover by open sets whose non-empty finite intersections are
copies of `ℝ^n`; such an intersection is connected, so it lies inside an open and closed subset
as soon as it meets it.  Hence the open and closed pieces of a finitary manifold are finitary
manifolds.

## Main results

* `FactorizationHomology.IsFinitaryManifold.of_isOpenEmbedding`: a space that embeds in a
  finitary manifold as an open and closed subset is a finitary manifold.
* `FactorizationHomology.IsFinitaryManifold.of_isClopen`: an open and closed subset of a
  finitary manifold is a finitary manifold.
* `FactorizationHomology.IsFinitaryManifold.of_union_left`: if the union of two disjoint open
  subsets of a space is a finitary manifold, so is the first of them.
* `FactorizationHomology.nonempty_homeomorph_union_sum`: the union of two disjoint open subsets
  of a space is homeomorphic to their disjoint union.
-/

universe u v

open Topology

namespace FactorizationHomology

variable {n : ℕ} {M : Type u} [TopologicalSpace M]

/-- A space that embeds in a finitary manifold as an open and closed subset is a finitary
manifold: pull the cover back; a non-empty finite intersection of members of the cover that
meets the image is connected, so it lies in the image, and its preimage is a copy of it. -/
theorem IsFinitaryManifold.of_isOpenEmbedding (h : IsFinitaryManifold n M) {N : Type v}
    [TopologicalSpace N] {g : N → M} (hg : IsOpenEmbedding g) (hcl : IsClosed (Set.range g)) :
    IsFinitaryManifold n N := by
  obtain ⟨hT, m, U, hU, hint⟩ := h
  refine ⟨hg.isEmbedding.t2Space, m, fun i => (U i).comap ⟨g, hg.continuous⟩, ?_,
    fun s hs hne => ?_⟩
  · ext a
    have ha : g a ∈ (⨆ i, U i : TopologicalSpace.Opens M) := hU ▸ TopologicalSpace.Opens.mem_top _
    simpa [TopologicalSpace.Opens.mem_iSup] using ha
  · have hset : (⋂ i ∈ s, (((U i).comap ⟨g, hg.continuous⟩ : TopologicalSpace.Opens N) : Set N)) =
        g ⁻¹' (⋂ i ∈ s, (U i : Set M)) := by
      ext a
      simp
    obtain ⟨a, ha⟩ := hne
    rw [hset] at ha
    obtain ⟨φ⟩ := hint s hs ⟨g a, ha⟩
    have : ConnectedSpace (⋂ i ∈ s, (U i : Set M) : Set M) :=
      φ.symm.surjective.connectedSpace φ.symm.continuous
    have hsub : (⋂ i ∈ s, (U i : Set M)) ⊆ Set.range g :=
      (isPreconnected_iff_preconnectedSpace.2 inferInstance).subset_isClopen
        ⟨hcl, hg.isOpen_range⟩ ⟨g a, ha, a, rfl⟩
    have himg : g '' (g ⁻¹' (⋂ i ∈ s, (U i : Set M))) = ⋂ i ∈ s, (U i : Set M) := by
      rw [Set.image_preimage_eq_inter_range, Set.inter_eq_left.2 hsub]
    exact ⟨(Homeomorph.setCongr hset).trans
      ((hg.isEmbedding.homeomorphImage _).trans ((Homeomorph.setCongr himg).trans φ))⟩

/-- A subset of a finitary manifold that is both open and closed is a finitary manifold. -/
theorem IsFinitaryManifold.of_isClopen (h : IsFinitaryManifold n M) {A : Set M}
    (hA : IsClopen A) : IsFinitaryManifold n A :=
  h.of_isOpenEmbedding hA.2.isOpenEmbedding_subtypeVal (by simpa using hA.1)

/-- If the union of two disjoint open subsets of a space is a finitary manifold, then so is the
first of them. -/
theorem IsFinitaryManifold.of_union_left {A B : Set M}
    (h : IsFinitaryManifold n (A ∪ B : Set M)) (hA : IsOpen A) (hB : IsOpen B)
    (hd : Disjoint A B) : IsFinitaryManifold n A := by
  have hrange : Set.range (Set.inclusion (Set.subset_union_left : A ⊆ A ∪ B)) =
      (Subtype.val ⁻¹' B : Set (A ∪ B : Set M))ᶜ := by
    ext x
    rw [Set.range_inclusion]
    exact ⟨fun hx hx' => Set.disjoint_left.1 hd hx hx', fun hx => x.2.resolve_right hx⟩
  refine h.of_isOpenEmbedding (g := Set.inclusion Set.subset_union_left)
    ⟨IsEmbedding.inclusion Set.subset_union_left, ?_⟩ ?_
  · rw [Set.range_inclusion]
    exact hA.preimage continuous_subtype_val
  · rw [hrange]
    exact (hB.preimage continuous_subtype_val).isClosed_compl

/-- The union of two disjoint open subsets of a space is homeomorphic to their disjoint
union. -/
theorem nonempty_homeomorph_union_sum {A B : Set M} (hA : IsOpen A) (hB : IsOpen B)
    (hd : Disjoint A B) : Nonempty ((A ∪ B : Set M) ≃ₜ A ⊕ B) := by
  classical
  have hc : Continuous (Equiv.Set.union hd).symm :=
    continuous_sum_dom.2 ⟨continuous_inclusion Set.subset_union_left,
      continuous_inclusion Set.subset_union_right⟩
  have ho : IsOpenMap (Equiv.Set.union hd).symm :=
    isOpenMap_sum.2 ⟨hA.isOpenMap_inclusion Set.subset_union_left,
      hB.isOpenMap_inclusion Set.subset_union_right⟩
  exact ⟨((Equiv.Set.union hd).symm.toHomeomorphOfContinuousOpen hc ho).symm⟩

end FactorizationHomology
