/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarAlgebra
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarLocal

/-!
# The places at the halves of a cut edge and into the cut triangles

## Main definitions

* `DefectTQFT.spokeFlags`, `DefectTQFT.halfFlags`: the new places.

## Main results

* `DefectTQFT.starredSlots_eq`, `DefectTQFT.starredSlots_eq_of_line`: these are all;
* `DefectTQFT.indexSum_biUnion_prod`: sums of products over disjoint families of slots.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex GraphChoices

section Sum

variable {ι κ R : Type*} [DecidableEq ι] [CommSemiring R]

/-- One slot. -/
theorem indexSum_singleton {r : ι → ℕ} {F : (ι → ℕ) → R} {β : ι → ℕ} (i : ι) :
    indexSum {i} r F β = ∑ v ∈ range (r i), F (Function.update β i v) := by
  rw [show ({i} : Finset ι) = insert i ∅ from rfl, indexSum_insert (notMem_empty i)]
  simp

/-- A product over disjoint families of slots, each factor ignoring the other families, has as
its sum the product of the sums. -/
theorem indexSum_biUnion_prod {r : ι → ℕ} {β : ι → ℕ} (I : Finset κ) (S : κ → Finset ι)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (S i) (S j)) (f : κ → (ι → ℕ) → R) (g : κ → R)
    (hf : ∀ i ∈ I, ∀ γ γ' : ι → ℕ, (∀ l, (∀ j ∈ I, j ≠ i → l ∉ S j) → γ l = γ' l) →
      f i γ = f i γ')
    (hg : ∀ i ∈ I, ∀ β' : ι → ℕ, (∀ l, (∀ j ∈ I, l ∉ S j) → β' l = β l) →
      indexSum (S i) r (f i) β' = g i) :
    indexSum (I.biUnion S) r (fun γ => ∏ i ∈ I, f i γ) β = ∏ i ∈ I, g i := by
  classical
  suffices H : ∀ J ⊆ I, ∀ β' : ι → ℕ, (∀ l, (∀ j ∈ I, l ∉ S j) → β' l = β l) →
      indexSum (J.biUnion S) r (fun γ => ∏ i ∈ J, f i γ) β' = ∏ i ∈ J, g i from
    H I Subset.rfl β fun _ _ => rfl
  intro J
  induction J using Finset.induction with
  | empty => simp
  | @insert a J ha ih =>
    intro hJ β' hβ'
    obtain ⟨haI, hJI⟩ := insert_subset_iff.1 hJ
    have hda : Disjoint (S a) (J.biUnion S) := (disjoint_biUnion_right ..).2 fun j hj =>
      hd a haI j (hJI hj) fun h => ha (h ▸ hj)
    rw [biUnion_insert, indexSum_union hda]
    calc indexSum (S a) r
          (fun γ => indexSum (J.biUnion S) r (fun δ => ∏ i ∈ insert a J, f i δ) γ) β'
        = indexSum (S a) r (fun γ => (∏ i ∈ J, g i) * f a γ) β' := by
          refine indexSum_congr fun γ _ hγ => ?_
          rw [indexSum_congr (F' := fun δ => f a δ * ∏ i ∈ J, f i δ)
              fun δ _ _ => prod_insert ha,
            indexSum_mul (fun δ hδ => hf a haI δ γ fun l hl => hδ l fun hlJ => by
              obtain ⟨j, hj, hlj⟩ := mem_biUnion.1 hlJ
              exact hl j (hJI hj) (fun h => ha (h ▸ hj)) hlj),
            ih hJI γ (fun l hl => (hγ l (hl a haI)).trans (hβ' l hl)), mul_comm]
      _ = (∏ i ∈ J, g i) * indexSum (S a) r (f a) β' := indexSum_mul fun _ _ => rfl
      _ = _ := by rw [hg a haI β' hβ', prod_insert ha, mul_comm]

end Sum

variable {k : Type u} [Field k] (A : StratifiedComplex (trivialRTLabel k) 0) (p q w : ℕ)

/-- The places at the edges from the new vertex into the cut triangles. -/
def spokeFlags : Finset Slot :=
  (edgeTriangles A {p, q}).biUnion fun T =>
    {.inl (insert w (T.erase q), insert w (T \ {p, q})),
      .inl (insert w (T.erase p), insert w (T \ {p, q}))}

/-- The places at the halves of the cut edge. -/
def halfFlags : Finset Slot :=
  (edgeTriangles A {p, q}).biUnion fun T =>
    {.inl (insert w (T.erase q), {p, w}), .inl (insert w (T.erase p), {q, w})}

variable {A p q w} {E E' : NetEnds k} (hpq : p ≠ q) (hw : w ∉ A.vertices)
  (he : {p, q} ∈ A.faces) (hE : NetEnds.IsStarred A p q w E E')

include hpq hw he

/-- The places at an edge with the new vertex. -/
theorem mem_starredSlots_inl {s f : Finset ℕ} :
    .inl (s, f) ∈ starredSlots A p q w E' ↔
      .inl (s, f) ∈ halfFlags A p q w ∪ spokeFlags A p q w := by
  classical
  have hpw := ne_new_left hw he
  have hqw := ne_new_right hw he
  simp only [halfFlags, spokeFlags, mem_union, mem_biUnion, mem_insert, mem_singleton,
    Sum.inl.injEq, Prod.mk.injEq]
  constructor
  · intro hmem
    obtain ⟨hmem, hcut⟩ := mem_filter.1 hmem
    obtain ⟨hf, hs⟩ := mem_netSlots_inl.1 hmem
    have hwf : w ∈ f := by
      rcases (show f = {p, q} ∨ w ∈ f from hcut) with rfl | hwf
      · obtain ⟨hsub, -, σ, hσ⟩ := mem_edgeTriangles.1 hs
        exact absurd hsub (mem_faces_starEdge.1 (mem_faces.2 (by rw [hσ]; rfl))).1
      · exact hwf
    obtain ⟨T, hT, hfs, hs'⟩ := (mem_edgeTriangles_new hw hpq hwf).1 hs
    obtain ⟨hsub, hc, -⟩ := mem_edgeTriangles.1 hT
    obtain ⟨a, ha⟩ := card_eq_one.1 (show (f.erase w).card = 1 by
      rw [card_erase_of_mem hwf, hf])
    have hfa : f = {a, w} := by rw [← insert_erase hwf, ha, pair_comm]
    have haw : a ≠ w := fun h => by simpa [h] using (ha.ge (mem_singleton_self a) :)
    have hspoke : a ∈ T → a ≠ p → a ≠ q → f = insert w (T \ {p, q}) := fun h1 h2 h3 => by
      have h4 : T \ {p, q} = {a} := by
        refine (eq_of_subset_of_card_le (by simp [h1, h2, h3]) ?_).symm
        rw [card_sdiff_of_subset hsub, card_pair hpq, hc, card_singleton]
      rw [h4, hfa, pair_comm]
    have has : a ∈ s := hfs (by simp [hfa])
    rcases hs' with rfl | rfl <;>
      simp only [mem_insert, mem_erase, haw, false_or] at has
    · by_cases hap : a = p
      · exact .inl ⟨T, hT, .inl ⟨rfl, hap ▸ hfa⟩⟩
      · exact .inr ⟨T, hT, .inl ⟨rfl, hspoke has.2 hap has.1⟩⟩
    · by_cases haq : a = q
      · exact .inl ⟨T, hT, .inr ⟨rfl, haq ▸ hfa⟩⟩
      · exact .inr ⟨T, hT, .inr ⟨rfl, hspoke has.2 has.1 haq⟩⟩
  · have key : ∀ T ∈ edgeTriangles A {p, q}, ∀ {a b : ℕ}, ({a, b} : Finset ℕ) = {p, q} →
        ∀ g : Finset ℕ, g.card = 2 → w ∈ g → g ⊆ insert w (T.erase b) →
          .inl (insert w (T.erase b), g) ∈ starredSlots A p q w E' := fun T hT _ _ hab g h1 h2 h3 =>
      mem_filter.2 ⟨mem_netSlots_inl.2 ⟨h1, child_mem_edgeTriangles hw hT hab h3⟩, Or.inr h2⟩
    rintro (⟨T, hT, h⟩ | ⟨T, hT, h⟩) <;> obtain ⟨hsub, hc, -⟩ := mem_edgeTriangles.1 hT <;>
      rw [insert_subset_iff, singleton_subset_iff] at hsub <;>
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
    · exact key T hT rfl _ (card_pair hpw) (by simp) (by simp [insert_subset_iff, hpq, hsub.1])
    · exact key T hT (pair_comm q p) _ (card_pair hqw) (by simp)
        (by simp [insert_subset_iff, hpq.symm, hsub.2])
    all_goals
      have hwT : w ∉ T := notMem_of_mem_edgeTriangles hw hT
      have hcard : (insert w (T \ {p, q})).card = 2 := by
        rw [card_insert_of_notMem fun h => hwT (mem_sdiff.1 h).1,
          card_sdiff_of_subset (by simp [insert_subset_iff, hsub.1, hsub.2]), card_pair hpq, hc]
    · exact key T hT rfl _ hcard (mem_insert_self _ _) (insert_subset_insert _ fun a ha => by
        simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at ha
        exact mem_erase.2 ⟨ha.2.2, ha.1⟩)
    · exact key T hT (pair_comm q p) _ hcard (mem_insert_self _ _)
        (insert_subset_insert _ fun a ha => by
          simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at ha
          exact mem_erase.2 ⟨ha.2.1, ha.1⟩)

/-- The places at the new vertex: one, if it is inside a line and off the ends. -/
theorem mem_starredSlots_inr {r : Finset ℕ} {v : ℕ} :
    .inr (r, v) ∈ starredSlots A p q w E' ↔
      r = ∅ ∧ v = w ∧ (∃ x, A.label {p, q} = some ⟨1, x⟩) ∧ {w} ∉ E'.faces := by
  classical
  have hlw : (A.starEdge p q w).label {w} = A.label {p, q} := by
    rw [label_starEdge_eq (not_pair_subset_singleton hpq w), starParent,
      if_pos (mem_singleton_self w)]
    simp
  have hwV : w ∈ (A.starEdge p q w).vertexFinset := by
    rw [vertexFinset_starEdge hpq hw he]
    exact mem_insert_self _ _
  simp only [starredSlots, mem_filter, IsCutSlot, netSlots, mem_union, mem_image, Sum.inr.injEq,
    Prod.mk.injEq, reduceCtorEq, and_false, exists_false, false_or, mem_biUnion]
  constructor
  · rintro ⟨⟨a, ⟨-, ⟨x, hx⟩, hE'⟩, rfl, rfl⟩ | ⟨a, -, hm⟩, rfl⟩
    · exact ⟨rfl, rfl, ⟨x, hlw.symm.trans hx⟩, hE'⟩
    · split at hm
      · rename_i x hx
        obtain ⟨_, -, h⟩ := mem_image.1 hm
        have hav : a = v := congrArg Prod.snd (Sum.inr_injective h)
        rw [hav, hlw] at hx
        have := A.card_le hx
        simp [card_pair hpq] at this
      · simp at hm
  · rintro ⟨rfl, rfl, ⟨x, hx⟩, hE'⟩
    exact ⟨.inl ⟨_, ⟨hwV, ⟨x, hlw.trans hx⟩, hE'⟩, rfl, rfl⟩, rfl⟩

/-- Off lines the new places are at edges only. -/
theorem starredSlots_eq (hline : ∀ x, A.label {p, q} ≠ some ⟨1, x⟩) :
    starredSlots A p q w E' = halfFlags A p q w ∪ spokeFlags A p q w := by
  ext (⟨s, f⟩ | ⟨r, v⟩)
  · exact mem_starredSlots_inl hpq hw he
  · rw [mem_starredSlots_inr hpq hw he]
    simp [hline, halfFlags, spokeFlags]

include hE

/-- In a line there is one more, at the new vertex. -/
theorem starredSlots_eq_of_line {x : LineMultimodule k} (hx : A.label {p, q} = some ⟨1, x⟩)
    (hend : {p, q} ∉ E.faces) :
    starredSlots A p q w E' =
      insert (.inr (∅, w)) (halfFlags A p q w ∪ spokeFlags A p q w) := by
  have hwE : {w} ∉ E'.faces := fun h => hend (by
    simpa [starParent] using ((hE.mem_faces _).1 h).2)
  ext (⟨s, f⟩ | ⟨r, v⟩)
  · rw [mem_starredSlots_inl hpq hw he]
    simp
  · rw [mem_starredSlots_inr hpq hw he]
    simp [hx, hwE, halfFlags, spokeFlags]
    exact fun _ _ => ⟨_, rfl⟩

omit hE

omit hpq he in
/-- A piece of a cut triangle knows the triangle. -/
theorem eq_of_piece_eq {T T' : Finset ℕ} (hT : T ∈ edgeTriangles A {p, q})
    (hT' : T' ∈ edgeTriangles A {p, q}) {b b' : ℕ} (hb : b = p ∨ b = q) (hb' : b' = p ∨ b' = q)
    (h : insert w (T.erase b) = insert w (T'.erase b')) : T = T' := by
  have hwT := notMem_of_mem_edgeTriangles hw hT
  have hwT' := notMem_of_mem_edgeTriangles hw hT'
  obtain ⟨hsub, -⟩ := mem_edgeTriangles.1 hT
  obtain ⟨hsub', -⟩ := mem_edgeTriangles.1 hT'
  rw [insert_subset_iff, singleton_subset_iff] at hsub hsub'
  ext a
  have ha := congrArg (a ∈ ·) h
  simp only [mem_insert, mem_erase, eq_iff_iff] at ha
  grind

omit hpq he in
/-- The edges into different cut triangles have different places. -/
theorem disjoint_spokes {T T' : Finset ℕ} (hT : T ∈ edgeTriangles A {p, q})
    (hT' : T' ∈ edgeTriangles A {p, q}) (hne : T ≠ T') (f f' g g' : Finset ℕ) :
    Disjoint ({.inl (insert w (T.erase q), f), .inl (insert w (T.erase p), g)} : Finset Slot)
      {.inl (insert w (T'.erase q), f'), .inl (insert w (T'.erase p), g')} := by
  simp only [disjoint_left, mem_insert, mem_singleton]
  rintro a (rfl | rfl) (h | h) <;> simp only [Sum.inl.injEq, Prod.mk.injEq] at h <;>
    exact hne (eq_of_piece_eq hw hT hT' (by simp) (by simp) h.1)

end DefectTQFT
