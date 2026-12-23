/-
The components of a finite union of closed connected sets.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Value

/-!
# The components of a finite union of closed connected sets

Two of finitely many closed connected sets lie in the same component of their union exactly when
they are joined by a chain of such sets, each of which meets the next one.

## Main results

* `ComparisonTheorems.WehrliEmbedded.surjective_of_iUnion`: every component contains one of the sets.
* `ComparisonTheorems.WehrliEmbedded.eq_iff_eqvGen_of_iUnion`: the chains.
-/

open Set FurtherNotions

namespace ComparisonTheorems.WehrliEmbedded

variable {E ι : Type*} [TopologicalSpace E] {A : ι → Set E} {S : Set E} {f : ι → pieces S}

/-- Components that meet are equal. -/
theorem eq_of_mem_pieces {K L : pieces S} {x : E} (hK : x ∈ (K : Set E)) (hL : x ∈ (L : Set E)) :
    K = L := by
  obtain ⟨a, -, ha⟩ := K.2
  obtain ⟨b, -, hb⟩ := L.2
  rw [← ha] at hK
  rw [← hb] at hL
  exact Subtype.ext (ha.symm.trans
    ((connectedComponentIn_eq hK).trans ((connectedComponentIn_eq hL).symm.trans hb)))

/-- Every component of a union of sets contains one of them. -/
theorem surjective_of_iUnion (hS : S ⊆ ⋃ i, A i) (hf : ∀ i, A i ⊆ f i) : Function.Surjective f := by
  intro K
  obtain ⟨x, hx⟩ := nonempty_of_mem_pieces K.2
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hS (subset_of_mem_pieces K.2 hx))
  exact ⟨i, eq_of_mem_pieces (hf i hi) hx⟩

/-- **Chains of closed connected sets.**  Two of finitely many closed connected sets lie in the same
component of their union exactly when a chain of such sets that meet joins them. -/
theorem eq_iff_eqvGen_of_iUnion [Finite ι] (hc : ∀ i, IsClosed (A i)) (hn : ∀ i, (A i).Nonempty)
    (hS : S ⊆ ⋃ i, A i) (hf : ∀ i, A i ⊆ f i) (i j : ι) :
    f i = f j ↔ Relation.EqvGen (fun i j => (A i ∩ A j).Nonempty) i j := by
  set r := Relation.EqvGen fun i j => (A i ∩ A j).Nonempty
  constructor
  · intro h
    obtain ⟨x, hx⟩ := hn i
    obtain ⟨y, hy⟩ := hn j
    have hU : IsClosed (⋃ i' ∈ {i' | r i i'}, A i') :=
      (toFinite _).isClosed_biUnion fun i' _ => hc i'
    have hV : IsClosed (⋃ i' ∈ {i' | ¬ r i i'}, A i') :=
      (toFinite _).isClosed_biUnion fun i' _ => hc i'
    have hpre : IsPreconnected (f i : Set E) := by
      obtain ⟨a, -, ha⟩ := (f i).2
      exact ha ▸ isPreconnected_connectedComponentIn
    have hsub := (isPreconnected_iff_subset_of_disjoint_closed.1 hpre _ _ hU hV (fun z hz => ?_)
      ?_).resolve_right fun h1 => ?_
    · obtain ⟨i', hi', hy'⟩ := mem_iUnion₂.1 (hsub (h ▸ hf j hy))
      exact .trans _ _ _ hi' (.rel _ _ ⟨y, hy', hy⟩)
    · obtain ⟨i', hi'⟩ := mem_iUnion.1 (hS (subset_of_mem_pieces (f i).2 hz))
      by_cases h1 : r i i'
      exacts [Or.inl (mem_iUnion₂.2 ⟨i', h1, hi'⟩), Or.inr (mem_iUnion₂.2 ⟨i', h1, hi'⟩)]
    · refine eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 hz.2.1
      obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.1 hz.2.2
      exact hb (.trans _ _ _ ha (.rel _ _ ⟨z, hza, hzb⟩))
    · obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 (h1 (hf i hx))
      exact hb (.rel _ _ ⟨x, hx, hxb⟩)
  · intro h
    induction h with
    | rel i j h =>
      obtain ⟨x, hi, hj⟩ := h
      exact eq_of_mem_pieces (hf i hi) (hf j hj)
    | refl i => rfl
    | symm i j _ ih => exact ih.symm
    | trans i j l _ _ h₁ h₂ => exact h₁.trans h₂

end ComparisonTheorems.WehrliEmbedded
