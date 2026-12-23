import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Components
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The components of a surface and families joined by common members

The Euler characteristic of a surface is the sum of those of its components.  If a family of
finite sets links all of a set, their cardinalities less one add up to at least its cardinality
less one.

* `Canon.TriangleSurface.IsSurface.eulerChar_eq_sum_components`
* `Canon.TriangleSurface.card_sub_one_le_sum`
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [DecidableEq α] {S : Finset (Finset α)} {s s' u : Finset α}

/-- The component of a triangle of a component is that component. -/
theorem component_eq_of_mem (h : u ∈ component S s) : component S u = component S s := by
  have hsu := (mem_component.1 h).2
  have hus : Relation.ReflTransGen (Adj S fun _ => True) u s := Relation.ReflTransGen.mono
    (fun _ _ ⟨ha, hb, e, he, hP, hea, heb⟩ => ⟨hb, ha, e, he, hP, heb, hea⟩) _ _
    (Relation.reflTransGen_swap.2 hsu)
  ext t
  simp only [mem_component]
  exact ⟨fun ht => ⟨ht.1, hsu.trans ht.2⟩, fun ht => ⟨ht.1, hus.trans ht.2⟩⟩

/-- A triangle lies in its component. -/
theorem mem_component_self (hs : s ∈ S) : s ∈ component S s :=
  mem_component.2 ⟨hs, .refl⟩

/-- Two components of a surface with a common vertex agree. -/
theorem IsSurface.component_eq_of_vertex (hS : IsSurface S) {x : α}
    (hx : x ∈ vertices (component S s)) (hx' : x ∈ vertices (component S s')) :
    component S s = component S s' := by
  obtain ⟨a, ha, hxa⟩ := mem_vertices.1 hx
  rw [← component_eq_of_mem ha, component_eq_of_mem
    ((hS.isSaturated_component s').2 a (mem_component.1 ha).1 x hxa hx')]

/-- The Euler characteristic of a surface is the sum over its components. -/
theorem IsSurface.eulerChar_eq_sum_components (hS : IsSurface S) :
    eulerChar S = ∑ C ∈ S.image (component S), eulerChar C := by
  classical
  have hcomp : ∀ {C}, C ∈ S.image (component S) → ∃ s ∈ S, component S s = C := fun hC =>
    mem_image.1 hC
  have hdisj : ∀ C ∈ S.image (component S), ∀ D ∈ S.image (component S),
      (∃ x, x ∈ vertices C ∧ x ∈ vertices D) → C = D := by
    intro C hC D hD ⟨x, hxC, hxD⟩
    obtain ⟨a, -, rfl⟩ := hcomp hC
    obtain ⟨b, -, rfl⟩ := hcomp hD
    exact hS.component_eq_of_vertex hxC hxD
  have hT : S.card = ∑ C ∈ S.image (component S), C.card := by
    rw [card_eq_sum_card_image (component S) S]
    refine sum_congr rfl fun C hC => congrArg card (Finset.ext fun t => ?_)
    obtain ⟨a, -, rfl⟩ := hcomp hC
    rw [mem_filter]
    exact ⟨fun ht => ht.2 ▸ mem_component_self ht.1,
      fun ht => ⟨(mem_component.1 ht).1, component_eq_of_mem ht⟩⟩
  have hV : (vertices S).card = ∑ C ∈ S.image (component S), (vertices C).card := by
    rw [← card_biUnion fun C hC D hD hne => Finset.disjoint_left.2 fun x hx hx' =>
      hne (hdisj C hC D hD ⟨x, hx, hx'⟩)]
    refine congrArg card (Finset.ext fun x => ?_)
    simp only [mem_biUnion, mem_vertices, mem_image]
    exact ⟨fun ⟨t, ht, hxt⟩ => ⟨_, ⟨t, ht, rfl⟩, t, mem_component_self ht, hxt⟩,
      fun ⟨_, ⟨_, _, hC⟩, t, ht, hxt⟩ => ⟨t, (mem_component.1 (hC ▸ ht)).1, hxt⟩⟩
  have hE : (edges S).card = ∑ C ∈ S.image (component S), (edges C).card := by
    rw [← card_biUnion fun C hC D hD hne => Finset.disjoint_left.2 fun e he he' => by
      obtain ⟨x, hx⟩ := card_pos.1 (show 0 < e.card by rw [(mem_edges.1 he).1]; omega)
      exact hne (hdisj C hC D hD ⟨x, vertices_edges_subset (mem_vertices.2 ⟨e, he, hx⟩),
        vertices_edges_subset (mem_vertices.2 ⟨e, he', hx⟩)⟩)]
    refine congrArg card (Finset.ext fun e => ?_)
    simp only [mem_biUnion, mem_edges, mem_image]
    exact ⟨fun ⟨hc, t, ht, het⟩ => ⟨_, ⟨t, ht, rfl⟩, hc, t, mem_component_self ht, het⟩,
      fun ⟨_, ⟨_, _, hC⟩, hc, t, ht, het⟩ => ⟨hc, t, (mem_component.1 (hC ▸ ht)).1, het⟩⟩
  simp only [eulerChar]
  rw [sum_add_distrib, sum_sub_distrib, hT, hV, hE]
  push_cast
  rfl

/-- Sets which link all of a set have cardinalities less one adding up to at least its own less
one. -/
theorem card_sub_one_le_sum {ι γ : Type*} [DecidableEq ι] {J : Finset ι} {𝒞 : Finset γ}
    {idx : γ → Finset ι} (hJ : J.Nonempty) (hne : ∀ C ∈ 𝒞, (idx C).Nonempty)
    (hlink : ∀ i ∈ J, ∀ j ∈ J, Relation.ReflTransGen
      (fun a b => ∃ C ∈ 𝒞, a ∈ idx C ∧ b ∈ idx C) i j)
    (hsub : ∀ C ∈ 𝒞, idx C ⊆ J) :
    (J.card : ℤ) - 1 ≤ ∑ C ∈ 𝒞, (((idx C).card : ℤ) - 1) := by
  classical
  have hr' : ∀ C, ∃ r, C ∈ 𝒞 → r ∈ idx C := fun C => by
    by_cases hC : C ∈ 𝒞
    · exact ⟨_, fun _ => (hne C hC).choose_spec⟩
    · exact ⟨hJ.choose, fun h => absurd h hC⟩
  choose r hr using hr'
  let G : SimpleGraph J :=
    SimpleGraph.fromRel fun a b => ∃ C ∈ 𝒞, a.1 = r C ∧ b.1 ∈ idx C
  have hstar : ∀ C, ∀ hC : C ∈ 𝒞, ∀ a : J, a.1 ∈ idx C → G.Reachable ⟨r C, hsub C hC (hr C hC)⟩ a := by
    intro C hC a ha
    by_cases h : (⟨r C, hsub C hC (hr C hC)⟩ : J) = a
    · rw [h]
    · exact SimpleGraph.Adj.reachable ⟨h, Or.inl ⟨C, hC, rfl, ha⟩⟩
  have hconn : G.Connected := by
    have : Nonempty J := hJ.to_subtype
    refine ⟨fun a b => ?_⟩
    have key : ∀ j, Relation.ReflTransGen (fun a b => ∃ C ∈ 𝒞, a ∈ idx C ∧ b ∈ idx C) a.1 j →
        ∀ hj : j ∈ J, G.Reachable a ⟨j, hj⟩ := by
      intro j hj
      induction hj with
      | refl => exact fun _ => SimpleGraph.Reachable.refl _
      | @tail x y _ hxy ih =>
        intro hy
        obtain ⟨C, hC, hx, hy'⟩ := hxy
        exact (ih (hsub C hC hx)).trans
          ((hstar C hC ⟨x, hsub C hC hx⟩ hx).symm.trans (hstar C hC ⟨y, hy⟩ hy'))
    exact key b.1 (hlink a.1 a.2 b.1 b.2) b.2
  have hle := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hle
  have hedges : Nat.card G.edgeSet ≤
      (𝒞.biUnion fun C => ((idx C).erase (r C)).image fun j => s(r C, j)).card := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective (fun z => ⟨Sym2.map Subtype.val z.1, ?_⟩) ?_
    · obtain ⟨z, hz⟩ := z
      induction z using Sym2.ind with
      | _ a b =>
        obtain ⟨hab, h | h⟩ := (G.mem_edgeSet.1 hz : G.Adj a b) <;> obtain ⟨C, hC, ha, hb⟩ := h
        · exact mem_biUnion.2 ⟨C, hC, mem_image.2 ⟨b.1,
            mem_erase.2 ⟨fun h => hab (Subtype.ext (ha.trans h.symm)), hb⟩, by simp [ha]⟩⟩
        · exact mem_biUnion.2 ⟨C, hC, mem_image.2 ⟨a.1,
            mem_erase.2 ⟨fun h => hab (Subtype.ext (h.trans ha.symm)), hb⟩,
            by simp [ha, Sym2.eq_swap]⟩⟩
    · intro z z' h
      exact Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
  have hsum : (𝒞.biUnion fun C => ((idx C).erase (r C)).image fun j => s(r C, j)).card ≤
      ∑ C ∈ 𝒞, ((idx C).card - 1) := card_biUnion_le.trans <| sum_le_sum fun C hC =>
    card_image_le.trans (card_erase_of_mem (hr C hC)).le
  have hcast : ((∑ C ∈ 𝒞, ((idx C).card - 1) : ℕ) : ℤ) = ∑ C ∈ 𝒞, (((idx C).card : ℤ) - 1) := by
    rw [Nat.cast_sum]
    exact sum_congr rfl fun C hC => by
      have := (hne C hC).card_pos
      omega
  omega

end Canon.TriangleSurface
