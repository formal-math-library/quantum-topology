/-
A connected open set without a closed set that cuts off pieces with connected rests.
-/
import Mathlib.Topology.Connected.Basic

/-!
# Connected sets without a closed set

Where a closed set meets a connected open set, let disjoint open pieces cover it, each of which
stays connected without it.  Then the whole set stays connected without it.

## Main results

* `FloerAnalysis.Link.isPreconnected_diff_of_pieces`: removing a closed set which is cut off in
  pieces with connected rests.
-/

open Set Function

namespace FloerAnalysis.Link

variable {S : Type*} [TopologicalSpace S]

/-- Removing a closed set leaves a connected open set connected, if where it meets the set it is
covered by disjoint open pieces of the set with connected rests. -/
theorem isPreconnected_diff_of_pieces {ι : Type*} {Y K : Set S} {N : ι → Set S} (hYo : IsOpen Y)
    (hY : IsPreconnected Y) (hK : IsClosed K) (hNo : ∀ i, IsOpen (N i)) (hNY : ∀ i, N i ⊆ Y)
    (hcov : Y ∩ K ⊆ ⋃ i, N i) (hN : ∀ i, IsPreconnected (N i \ K))
    (hd : Pairwise fun i j => Disjoint (N i) (N j)) : IsPreconnected (Y \ K) := by
  classical
  intro u v hu hv huv hnu hnv
  by_contra hempty
  have hYK : IsOpen (Y \ K) := hYo.sdiff hK
  set u' := (u ∩ (Y \ K)) with hu'
  set v' := (v ∩ (Y \ K)) with hv'
  have hdis : Disjoint u' v' := disjoint_left.2 fun x hx hx' => hempty ⟨x, hx.2, hx.1, hx'.1⟩
  have hside : ∀ i, N i \ K ⊆ u' ∨ N i \ K ⊆ v' := fun i =>
    (hN i).subset_or_subset (hu.inter hYK) (hv.inter hYK) hdis fun x hx =>
      (huv ⟨hNY i hx.1, hx.2⟩).imp (fun h => ⟨h, hNY i hx.1, hx.2⟩) fun h => ⟨h, hNY i hx.1, hx.2⟩
  set u'' := u' ∪ ⋃ i ∈ {i | N i \ K ⊆ u'}, N i with hu''
  set v'' := v' ∪ ⋃ i ∈ {i | ¬N i \ K ⊆ u'}, N i with hv''
  obtain ⟨x, hxY, hxu, hxv⟩ := hY u'' v'' ((hu.inter hYK).union (isOpen_biUnion fun i _ => hNo i))
    ((hv.inter hYK).union (isOpen_biUnion fun i _ => hNo i)) (fun y hy => by
      by_cases hyK : y ∈ K
      · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ⟨hy, hyK⟩)
        by_cases hiu : N i \ K ⊆ u'
        · exact .inl (.inr (mem_biUnion (x := i) hiu hi))
        · exact .inr (.inr (mem_biUnion (x := i) hiu hi))
      · exact (huv ⟨hy, hyK⟩).imp (fun h => .inl ⟨h, hy, hyK⟩) fun h => .inl ⟨h, hy, hyK⟩)
    (by obtain ⟨y, hy, hyu⟩ := hnu; exact ⟨y, hy.1, .inl ⟨hyu, hy⟩⟩)
    (by obtain ⟨y, hy, hyv⟩ := hnv; exact ⟨y, hy.1, .inl ⟨hyv, hy⟩⟩)
  simp only [hu'', hv'', mem_union, mem_iUnion, mem_ofPred_eq, exists_prop] at hxu hxv
  rcases hxu with hxu | ⟨i, hi, hxi⟩ <;> rcases hxv with hxv | ⟨j, hj, hxj⟩
  · exact disjoint_left.1 hdis hxu hxv
  · exact disjoint_left.1 hdis hxu ((hside j).resolve_left hj ⟨hxj, hxu.2.2⟩)
  · exact disjoint_left.1 hdis (hi ⟨hxi, hxv.2.2⟩) hxv
  · exact disjoint_left.1 (hd fun (e : i = j) => hj (by rw [← e]; exact hi)) hxi hxj

end FloerAnalysis.Link

