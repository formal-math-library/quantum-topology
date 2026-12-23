/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarOutside

/-!
# The value along the starring of an edge as a local contraction

The two values are sums over the same indices away from the cut edge, with the same factors
there.  They agree if the contractions of the factors at the cut edge do.

## Main definitions

* `DefectTQFT.cutFlags`, `DefectTQFT.GraphChoices.cutFactor`: those on the complex;
* `DefectTQFT.starredSlots`, `DefectTQFT.GraphChoices.starredFactor`: those on the starred one.

## Main results

* `DefectTQFT.GraphChoices.IsStarred.netValue_eq_of_local`: the reduction.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex GraphChoices

variable {k : Type u} [Field k]

/-- The places at the cut edge. -/
def cutFlags (A : StratifiedComplex (trivialRTLabel k) 0) (p q : ℕ) : Finset Slot :=
  (edgeTriangles A {p, q}).image fun T => .inl (T, {p, q})

/-- Equal ranks give equal sums. -/
theorem indexSum_congr_rank {ι R : Type*} [DecidableEq ι] [CommSemiring R] {S : Finset ι}
    {r r' : ι → ℕ} {F : (ι → ℕ) → R} {β : ι → ℕ} (h : ∀ i ∈ S, r i = r' i) :
    indexSum S r F β = indexSum S r' F β := by
  refine sum_congr ?_ fun _ _ => rfl
  ext a
  simp only [Finset.mem_pi, mem_range]
  exact ⟨fun ha i hi => (h i hi) ▸ ha i hi, fun ha i hi => (h i hi).symm ▸ ha i hi⟩

variable (A : StratifiedComplex (trivialRTLabel k) 0) (p q w : ℕ) (E' : NetEnds k)

open Classical in
/-- The places at the new vertex and at the edges there. -/
def starredSlots : Finset Slot :=
  (netSlots (A.starEdge p q w) E').filter (IsCutSlot p q w)

namespace GraphChoices

variable {A} (c : GraphChoices A) (E : NetEnds k) (α : Slot → ℕ)

open Classical in
/-- The factors at the cut edge, the regions aside. -/
def cutFactor : k :=
  (∏ T ∈ edgeTriangles A {p, q}, c.triangleAt E α T) * edgeAt A E α {p, q} *
    ∏ᶠ e : LineCell A, if e.cell = {p, q} then c.lineAt E α e else 1

variable {p q w} (c' : GraphChoices (A.starEdge p q w))

/-- The factors at the new vertex, the regions aside. -/
def starredFactor : k :=
  (∏ T ∈ edgeTriangles A {p, q}, c'.triangleAt E' α (insert w (T.erase q)) *
      c'.triangleAt E' α (insert w (T.erase p)) *
      edgeAt (A.starEdge p q w) E' α (insert w (T \ {p, q}))) *
    edgeAt (A.starEdge p q w) E' α {p, w} * edgeAt (A.starEdge p q w) E' α {q, w} *
      ∏ᶠ e : LineCell (A.starEdge p q w), if w ∈ e.cell then c'.lineAt E' α e else 1

end GraphChoices

variable {A p q w E'} {E : NetEnds k} (hpq : p ≠ q)
  (hw : w ∉ A.vertices) (he : {p, q} ∈ A.faces) (hE : NetEnds.IsStarred A p q w E E')

theorem mem_netSlots_inl {K : StratifiedComplex (trivialRTLabel k) 0} {F : NetEnds k}
    {s f : Finset ℕ} :
    .inl (s, f) ∈ netSlots K F ↔ f.card = 2 ∧ s ∈ edgeTriangles K f := by
  classical
  simp only [netSlots, mem_union, mem_image, mem_filter, mem_product, Sum.inl.injEq, reduceCtorEq,
    and_false, exists_false, or_false, mem_biUnion]
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · rcases h with ⟨⟨s', f'⟩, ⟨-, h1, h2⟩, rfl, rfl⟩ | ⟨v, -, h⟩
    · exact ⟨h1, h2⟩
    · split at h <;> simp at h
  · obtain ⟨hfs, -, σ, hσ⟩ := mem_edgeTriangles.1 h2
    have hs : s ∈ K.faces := mem_faces.2 (by rw [hσ]; rfl)
    exact .inl ⟨(s, f), ⟨⟨mem_faceFinset.2 hs, mem_faceFinset.2 (K.isSome_of_subset hs hfs
      (show f.Nonempty from card_pos.1 (by omega)))⟩, h1, h2⟩, rfl⟩

include hw hpq he hE

/-- Away from the new vertex the places at vertices are the same. -/
theorem mem_netSlots_inr {r : Finset ℕ} {v : ℕ} (hv : v ≠ w) :
    .inr (r, v) ∈ netSlots (A.starEdge p q w) E' ↔ .inr (r, v) ∈ netSlots A E := by
  classical
  have hl := label_starEdge_singleton hpq (A := A) hv
  have hends : ({v} ∈ A.faces) → ({v} ∈ E'.faces ↔ {v} ∈ E.faces) := fun hf => by
    rw [hE.mem_faces, starParent_of_notMem (by simpa using hv.symm), and_iff_right]
    rwa [mem_faces, hl]
  have hV : v ∈ (A.starEdge p q w).vertexFinset ↔ v ∈ A.vertexFinset := by
    rw [vertexFinset_starEdge hpq hw he]
    simp [hv]
  simp only [netSlots, mem_union, mem_image, mem_filter, Sum.inr.injEq, Prod.mk.injEq,
    reduceCtorEq, and_false, exists_false, false_or, mem_biUnion]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨a, ⟨h1, ⟨x, hx⟩, h2⟩, hr, rfl⟩
    rw [hl] at hx
    exact ⟨a, ⟨hV.1 h1, ⟨x, hx⟩, mt (hends (mem_faces.2 (by rw [hx]; rfl))).2 h2⟩, hr, rfl⟩
  · rintro ⟨a, ⟨h1, ⟨x, hx⟩, h2⟩, hr, rfl⟩
    exact ⟨a, ⟨hV.2 h1, ⟨x, hl.trans hx⟩,
      mt (hends (mem_faces.2 (by rw [hx]; rfl))).1 h2⟩, hr, rfl⟩
  all_goals
    rintro ⟨a, ha, hm⟩
    obtain rfl : a = v := by
      split at hm
      · obtain ⟨_, -, h⟩ := mem_image.1 hm
        exact congrArg Prod.snd (Sum.inr_injective h)
      · simp at hm
  · exact ⟨a, hV.1 ha, by rwa [hl] at hm⟩
  · exact ⟨a, hV.2 ha, by rwa [hl]⟩

/-- The places on the complex are those at the cut edge and, moved, those on the starred one away
from the new vertex. -/
theorem image_starSlot_netSlots [DecidablePred (IsCutSlot p q w)] :
    (netSlots A E).image (starSlot p q w) =
      (netSlots (A.starEdge p q w) E').filter (¬ IsCutSlot p q w ·) ∪ cutFlags A p q := by
  have hold : ∀ i ∈ netSlots A E, ∀ r v, i = .inr (r, v) → v ≠ w := by
    classical
    rintro i hi r v rfl rfl
    simp only [netSlots, mem_union, mem_image, mem_filter, reduceCtorEq, and_false, exists_false,
      false_or, mem_biUnion, Sum.inr.injEq, Prod.mk.injEq] at hi
    rcases hi with ⟨a, ⟨ha, -⟩, -, rfl⟩ | ⟨a, ha, hm⟩
    · exact hw (mem_vertexFinset.1 ha)
    · split at hm
      · obtain ⟨_, -, h⟩ := mem_image.1 hm
        have hav : a = v := congrArg Prod.snd (Sum.inr_injective h)
        exact hw (hav ▸ mem_vertexFinset.1 ha)
      · simp at hm
  ext (⟨s, f⟩ | ⟨r, v⟩)
  · rw [mem_image]
    constructor
    · rintro ⟨⟨T, f'⟩ | i, hi, h⟩
      swap
      · simp [starSlot_inr] at h
      obtain ⟨hf, hT⟩ := mem_netSlots_inl.1 hi
      simp only [starSlot_inl, Sum.inl.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hfT, -, σ, hσ⟩ := mem_edgeTriangles.1 hT
      rcases eq_or_ne f' {p, q} with rfl | hne
      · refine mem_union_right _ (mem_image.2 ⟨T, hT, ?_⟩)
        simp [flagMove, card_pair hpq]
      · have hwf : w ∉ f' := fun h => notMem_of_mem_edgeTriangles hw hT (hfT h)
        refine mem_union_left _ (mem_filter.2 ⟨mem_netSlots_inl.2 ⟨hf, ?_⟩, ?_⟩)
        · rw [edgeTriangles_starEdge hw he hpq hf hwf hne]
          exact mem_image_of_mem _ hT
        · simp [IsCutSlot, hne, hwf]
    · intro h
      rcases mem_union.1 h with h | h
      · obtain ⟨h, hcut⟩ := mem_filter.1 h
        obtain ⟨hf, hs⟩ := mem_netSlots_inl.1 h
        simp only [IsCutSlot, not_or] at hcut
        rw [edgeTriangles_starEdge hw he hpq hf hcut.2 hcut.1] at hs
        obtain ⟨T, hT, rfl⟩ := mem_image.1 hs
        exact ⟨.inl (T, f), mem_netSlots_inl.2 ⟨hf, hT⟩, rfl⟩
      · obtain ⟨T, hT, h⟩ := mem_image.1 h
        simp only [Sum.inl.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨.inl (T, {p, q}), mem_netSlots_inl.2 ⟨card_pair hpq, hT⟩, by
          simp [starSlot_inl, flagMove, card_pair hpq]⟩
  · rw [mem_image]
    constructor
    · rintro ⟨⟨T, f⟩ | i, hi, h⟩
      · simp [starSlot_inl] at h
      rw [starSlot_inr] at h
      rw [h] at hi
      have hv := hold _ hi r v rfl
      exact mem_union_left _
        (mem_filter.2 ⟨(mem_netSlots_inr hpq hw he hE hv).2 hi, by simpa [IsCutSlot]⟩)
    · intro h
      rcases mem_union.1 h with h | h
      · obtain ⟨h, hcut⟩ := mem_filter.1 h
        exact ⟨_, (mem_netSlots_inr hpq hw he hE (by simpa [IsCutSlot] using hcut)).1 h, rfl⟩
      · simp [cutFlags] at h

omit he hE in
/-- A place away from the new vertex keeps its rank. -/
theorem netRank_starSlot {i : Slot} (hi : i ∈ netSlots A E) (hcut : ¬ IsCutSlot p q w i) :
    netRank (A.starEdge p q w) (starSlot p q w i) = netRank A i := by
  rcases i with ⟨T, f⟩ | ⟨r, v⟩
  · obtain ⟨hf, hT⟩ := mem_netSlots_inl.1 hi
    obtain ⟨hfT, hc, σ, hσ⟩ := mem_edgeTriangles.1 hT
    simp only [IsCutSlot, not_or] at hcut
    simp only [starSlot_inl, netRank, slotRank, Sum.elim_inl,
      label_flagMove hpq hw (mem_faces.2 (by rw [hσ]; rfl)) hfT hc hf hcut.1]
  · simp only [IsCutSlot] at hcut
    simp only [starSlot_inr, netRank, label_starEdge_singleton hpq (A := A) hcut]

omit hpq he hE in
/-- The simplices away from the new vertex are those that are not cut. -/
theorem filter_faceFinset_starEdge :
    ((faceFinset (A.starEdge p q w)).filter (w ∉ ·)) =
      (faceFinset A).filter (¬ {p, q} ⊆ ·) := by
  ext s
  simp only [mem_filter, mem_faceFinset, mem_faces_starEdge]
  refine ⟨fun ⟨⟨h1, h2⟩, hws⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · rw [starParent_of_notMem hws] at h2
    exact ⟨h2, h1⟩
  · have hws := notMem_of_mem_faces hw h1
    exact ⟨⟨h2, by rwa [starParent_of_notMem hws]⟩, hws⟩

variable {c : GraphChoices A} {c' : GraphChoices (A.starEdge p q w)}

omit hE hw in
/-- The factors at the simplices through the cut edge. -/
theorem prod_faceAt_filter (α : Slot → ℕ) :
    ∏ F ∈ (faceFinset A).filter ({p, q} ⊆ ·), c.faceAt E α F =
      (∏ T ∈ edgeTriangles A {p, q}, c.triangleAt E α T) * edgeAt A E α {p, q} *
        ∏ F ∈ (faceFinset A).filter ({p, q} ⊆ ·), regionAt A E F := by
  classical
  simp only [faceAt, prod_mul_distrib]
  refine congrArg (· * _) (congrArg₂ (· * ·) (prod_subset (fun T hT => ?_) fun F hF hT => ?_).symm
    (prod_eq_single _ (fun F hF hne => ?_) fun h => ?_))
  · obtain ⟨hsub, -, σ, hσ⟩ := mem_edgeTriangles.1 hT
    exact mem_filter.2 ⟨mem_faceFinset.2 (mem_faces.2 (by rw [hσ]; rfl)), hsub⟩
  · unfold triangleAt
    by_cases hc3 : F.card = 3
    · rw [dif_pos hc3]
      exact surfaceAt_of_ne (fun σ hσ => hT (mem_edgeTriangles.2
        ⟨(mem_filter.1 hF).2, hc3, σ, hσ⟩)) _
    · rw [dif_neg hc3]
  · exact if_neg fun h => hne (eq_of_subset_of_card_le (mem_filter.1 hF).2
      (by rw [h, card_pair hpq])).symm
  · exact absurd (mem_filter.2 ⟨mem_faceFinset.2 he, Subset.refl _⟩) h

/-- The factors at the simplices with the new vertex. -/
theorem prod_faceAt_filter_new (α : Slot → ℕ) :
    ∏ s ∈ (faceFinset (A.starEdge p q w)).filter (w ∈ ·), c'.faceAt E' α s =
      (∏ T ∈ edgeTriangles A {p, q}, c'.triangleAt E' α (insert w (T.erase q)) *
          c'.triangleAt E' α (insert w (T.erase p)) *
          edgeAt (A.starEdge p q w) E' α (insert w (T \ {p, q}))) *
        edgeAt (A.starEdge p q w) E' α {p, w} * edgeAt (A.starEdge p q w) E' α {q, w} *
          ∏ F ∈ (faceFinset A).filter ({p, q} ⊆ ·), regionAt A E F := by
  classical
  have hpw := ne_new_left hw he
  have hqw := ne_new_right hw he
  simp only [faceAt, prod_mul_distrib, prod_regionAt_starEdge hpq hw he hE]
  refine congrArg (· * _) ?_
  set Tri := edgeTriangles A {p, q}
  have hT : ∀ T ∈ Tri, p ∈ T ∧ q ∈ T ∧ w ∉ T ∧ T.card = 3 := fun T hT => by
    obtain ⟨hsub, hc, -⟩ := mem_edgeTriangles.1 hT
    rw [insert_subset_iff, singleton_subset_iff] at hsub
    exact ⟨hsub.1, hsub.2, notMem_of_mem_edgeTriangles hw hT, hc⟩
  have hinj : ∀ {a b : ℕ}, ({a, b} : Finset ℕ) = {p, q} →
      Set.InjOn (fun T => insert w (T.erase a)) (Tri : Set (Finset ℕ)) := by
    intro a b hab T hTm T' hTm' h
    obtain ⟨h1, h2, h3, -⟩ := hT T hTm
    obtain ⟨h1', h2', h3', -⟩ := hT T' hTm'
    have := congrArg (fun s => insert a (s.erase w)) h
    simp only [erase_insert (show w ∉ T.erase a from fun h => h3 (mem_of_mem_erase h)),
      erase_insert (show w ∉ T'.erase a from fun h => h3' (mem_of_mem_erase h))] at this
    rcases (show a = p ∨ a = q by simpa using (hab ▸ mem_insert_self a {b} :)) with rfl | rfl
    · rwa [insert_erase h1, insert_erase h1'] at this
    · rwa [insert_erase h2, insert_erase h2'] at this
  have hinjS : Set.InjOn (fun T => insert w (T \ {p, q})) (Tri : Set (Finset ℕ)) := by
    intro T hTm T' hTm' h
    obtain ⟨h1, h2, h3, -⟩ := hT T hTm
    obtain ⟨h1', h2', h3', -⟩ := hT T' hTm'
    have := congrArg (fun s => s.erase w ∪ {p, q}) h
    simp only [erase_insert (show w ∉ T \ {p, q} from fun h => h3 (mem_sdiff.1 h).1),
      erase_insert (show w ∉ T' \ {p, q} from fun h => h3' (mem_sdiff.1 h).1)] at this
    rwa [sdiff_union_of_subset (by simp [insert_subset_iff, h1, h2]),
      sdiff_union_of_subset (by simp [insert_subset_iff, h1', h2'])] at this
  have hcard : ∀ T ∈ Tri, (insert w (T \ {p, q})).card = 2 := fun T hTm => by
    obtain ⟨h1, h2, h3, h4⟩ := hT T hTm
    rw [card_insert_of_notMem fun h => h3 (mem_sdiff.1 h).1,
      card_sdiff_of_subset (by simp [insert_subset_iff, h1, h2]), card_pair hpq, h4]
  have hface : ∀ {x : ℕ}, x = p ∨ x = q → ({x, w} : Finset ℕ) ∈ (A.starEdge p q w).faces :=
    fun {x} hx => by
    rw [mem_faces_starEdge]
    rcases hx with rfl | rfl
    · refine ⟨by simp [insert_subset_iff, hpq.symm, hqw], ?_⟩
      convert he using 1
      simp [starParent, erase_insert_of_ne hpw]
    · refine ⟨by simp [insert_subset_iff, hpq, hpw], ?_⟩
      convert he using 1
      simp [starParent, erase_insert_of_ne hqw, pair_comm]
  have hchild : ∀ T ∈ Tri, ∀ a b : ℕ, ({a, b} : Finset ℕ) = {p, q} →
      insert w (T.erase b) ∈ (faceFinset (A.starEdge p q w)).filter (w ∈ ·) := by
    intro T hTm a b hab
    obtain ⟨-, -, σ, hσ⟩ := mem_edgeTriangles.1
      (child_mem_edgeTriangles hw hTm hab (f := {w}) (by simp))
    exact mem_filter.2 ⟨mem_faceFinset.2 (mem_faces.2 (by rw [hσ]; rfl)), mem_insert_self _ _⟩
  have htri : ∏ s ∈ (faceFinset (A.starEdge p q w)).filter (w ∈ ·), c'.triangleAt E' α s =
      ∏ T ∈ Tri, c'.triangleAt E' α (insert w (T.erase q)) *
        c'.triangleAt E' α (insert w (T.erase p)) := by
    rw [prod_mul_distrib, ← prod_image (hinj (pair_comm q p)), ← prod_image (hinj (b := q) rfl),
      ← prod_union]
    · refine (prod_subset (fun s hs => ?_) fun s hs hs' => ?_).symm
      · rcases mem_union.1 hs with h | h <;> obtain ⟨T, hTm, rfl⟩ := mem_image.1 h
        exacts [hchild T hTm p q rfl, hchild T hTm q p (pair_comm q p)]
      · unfold triangleAt
        by_cases hc3 : s.card = 3
        · rw [dif_pos hc3]
          refine surfaceAt_of_ne (fun σ hσ => hs' ?_) _
          obtain ⟨T, hTm, -, h⟩ := (mem_edgeTriangles_new (p := p) (q := q) hw hpq
            (f := {w}) (mem_singleton_self w)).1 (mem_edgeTriangles.2
              ⟨singleton_subset_iff.2 (mem_filter.1 hs).2, hc3, σ, hσ⟩)
          rcases h with rfl | rfl
          exacts [mem_union_left _ (mem_image_of_mem _ hTm),
            mem_union_right _ (mem_image_of_mem _ hTm)]
        · rw [dif_neg hc3]
    · refine disjoint_left.2 fun s hs hs' => ?_
      obtain ⟨T, hTm, rfl⟩ := mem_image.1 hs
      obtain ⟨T', hTm', h⟩ := mem_image.1 hs'
      have hp : p ∈ insert w (T.erase q) := by simp [hpq, (hT T hTm).1]
      rw [← h] at hp
      simp [hpw] at hp
  have hedge : ∏ s ∈ (faceFinset (A.starEdge p q w)).filter (w ∈ ·),
      edgeAt (A.starEdge p q w) E' α s =
      (∏ T ∈ Tri, edgeAt (A.starEdge p q w) E' α (insert w (T \ {p, q}))) *
        edgeAt (A.starEdge p q w) E' α {p, w} * edgeAt (A.starEdge p q w) E' α {q, w} := by
    rw [mul_assoc, ← prod_image hinjS, ← prod_pair (a := ({p, w} : Finset ℕ)) (fun h => by
      simpa [hpq, hpw] using (h.le (mem_insert_self p {w}) :)), ← prod_union]
    · refine (prod_subset (fun s hs => ?_) fun s hs hs' => ?_).symm
      · rcases mem_union.1 hs with h | h
        · obtain ⟨T, hTm, rfl⟩ := mem_image.1 h
          refine mem_filter.2 ⟨mem_faceFinset.2 ?_, mem_insert_self _ _⟩
          refine (A.starEdge p q w).isSome_of_subset
            (mem_faceFinset.1 (mem_filter.1 (hchild T hTm p q rfl)).1)
            (insert_subset_insert w fun a ha => ?_) (insert_nonempty _ _)
          simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at ha
          exact mem_erase.2 ⟨ha.2.2, ha.1⟩
        · simp only [mem_insert, mem_singleton] at h
          rcases h with rfl | rfl
          exacts [mem_filter.2 ⟨mem_faceFinset.2 (hface (.inl rfl)), by simp⟩,
            mem_filter.2 ⟨mem_faceFinset.2 (hface (.inr rfl)), by simp⟩]
      · unfold edgeAt
        by_cases hc2 : s.card = 2
        · rw [if_pos hc2]
          refine surfaceAt_of_ne (fun σ hσ => hs' ?_) _
          obtain ⟨hsf, hws⟩ := mem_filter.1 hs
          obtain ⟨hns, hF⟩ := mem_faces_starEdge.1 (mem_faceFinset.1 hsf)
          obtain ⟨a, ha⟩ := card_eq_one.1 (show (s.erase w).card = 1 by
            rw [card_erase_of_mem hws, hc2])
          have hs2 : s = {a, w} := by rw [← insert_erase hws, ha, pair_comm]
          have haw : a ≠ w := fun h => by simpa [h] using (ha.ge (mem_singleton_self a) :)
          by_cases hap : a = p ∨ a = q
          · rcases hap with rfl | rfl <;> simp [hs2]
          · rw [not_or] at hap
            rw [label_starEdge_eq hns] at hσ
            have hpar : starParent p q w s = insert a {p, q} := by
              rw [starParent, if_pos hws, ha, ← insert_eq]
            rw [hpar] at hσ
            have hc : (insert a {p, q} : Finset ℕ).card = 3 := by
              rw [card_insert_of_notMem (by simp [hap.1, hap.2]), card_pair hpq]
            refine mem_union_left _ (mem_image.2 ⟨_, mem_edgeTriangles.2
              ⟨subset_insert _ _, hc, σ, hσ⟩, ?_⟩)
            rw [insert_sdiff_of_notMem _ (by simp [hap.1, hap.2]), sdiff_self, hs2, pair_comm]
            rfl
        · rw [if_neg hc2]
    · refine disjoint_left.2 fun s hs hs' => ?_
      obtain ⟨T, hTm, rfl⟩ := mem_image.1 hs
      simp only [mem_insert, mem_singleton] at hs'
      rcases hs' with h | h
      · have := h.ge (mem_insert_self p {w})
        simp [hpw] at this
      · have := h.ge (mem_insert_self q {w})
        simp [hqw] at this
  rw [htri, hedge]
  simp only [prod_mul_distrib]
  ac_rfl

variable (hc : c.IsFitting E) (hc' : c'.IsFitting E') (h : c.IsStarred c')
include hc hc' h

/-- **The values agree if the contractions at the cut edge do.** -/
theorem GraphChoices.IsStarred.netValue_eq_of_local
    (hloc : ∀ α : Slot → ℕ,
      indexSum (cutFlags A p q) (netRank A) (fun γ => c.cutFactor p q E (γ ∘ starSlot p q w)) α =
        indexSum (starredSlots A p q w E') (netRank (A.starEdge p q w))
          (c'.starredFactor E') α) :
    c'.netValue E' = c.netValue E := by
  classical
  set C := (netSlots (A.starEdge p q w) E').filter (¬ IsCutSlot p q w ·)
  set L := cutFlags A p q
  have hLcut : ∀ i ∈ L, IsCutSlot p q w i := fun i hi => by
    obtain ⟨T, -, rfl⟩ := mem_image.1 hi
    exact Or.inl rfl
  have hdL : Disjoint C L :=
    disjoint_left.2 fun i hi hi' => (mem_filter.1 hi).2 (hLcut i hi')
  have hdL' : Disjoint C (starredSlots A p q w E') :=
    disjoint_left.2 fun i hi hi' => (mem_filter.1 hi).2 (mem_filter.1 hi').2
  let r : Slot → ℕ := fun i => if i ∈ L then netRank A i else netRank (A.starEdge p q w) i
  have hrC : ∀ i ∈ C, r i = netRank (A.starEdge p q w) i := fun i hi =>
    if_neg (disjoint_left.1 hdL hi)
  have hsets : netSlots (A.starEdge p q w) E' = C ∪ starredSlots A p q w E' := by
    ext i
    simp only [C, starredSlots, mem_union, mem_filter]
    tauto
  have hold : c.netValue E =
      indexSum (C ∪ L) r (fun γ => c.netSummand E (γ ∘ starSlot p q w)) fun _ => 0 := by
    rw [← image_starSlot_netSlots hpq hw he hE]
    refine (indexSum_map (starSlot_involutive p q w).injective.injOn (fun i hi => ?_)
      fun α α' _ hα0 hα' hα'0 => congrArg (c.netSummand E) (funext fun i => ?_)).symm
    · have hcut : IsCutSlot p q w (starSlot p q w i) ↔ IsCutSlot p q w i := by
        rcases i with ⟨T, f⟩ | i <;> rfl
      by_cases hi' : IsCutSlot p q w i
      · have hmem := image_starSlot_netSlots hpq hw he hE ▸ mem_image_of_mem (starSlot p q w) hi
        rcases mem_union.1 hmem with hC | hL
        · exact absurd (hcut.2 hi') (mem_filter.1 hC).2
        · obtain ⟨T, hT, hT'⟩ := mem_image.1 hL
          have hfix : starSlot p q w i = i := by
            conv_rhs => rw [← starSlot_involutive p q w i, ← hT']
            rw [← hT', starSlot_inl]
            simp [flagMove, card_pair hpq]
          rw [show r (starSlot p q w i) = netRank A (starSlot p q w i) from if_pos hL, hfix]
      · have hnL : starSlot p q w i ∉ L := fun hh => hi' (hcut.1 (hLcut _ hh))
        simp only [r, if_neg hnL, netRank_starSlot hpq hw hi hi']
    · by_cases hi : i ∈ netSlots A E
      · exact hα' i hi
      · rw [Function.comp_apply, hα0 i hi, hα'0]
        rintro hh
        obtain ⟨j, hj, hji⟩ := mem_image.1 hh
        exact hi ((starSlot_involutive p q w).injective hji ▸ hj)
  rw [hold, netValue, hsets]
  rw [indexSum_congr_rank (r' := r) fun i hi => ?_]
  swap
  · rcases mem_union.1 hi with hi | hi
    · exact (hrC i hi).symm
    · refine (if_neg fun hL => ?_).symm
      obtain ⟨T, hT, rfl⟩ := mem_image.1 hL
      obtain ⟨-, hs⟩ := mem_netSlots_inl.1 (mem_filter.1 hi).1
      obtain ⟨hsub, -, σ, hσ⟩ := mem_edgeTriangles.1 hs
      exact (mem_faces_starEdge.1 (mem_faces.2 (by rw [hσ]; rfl))).1 hsub
  let G : (Slot → ℕ) → k := fun γ =>
    (∏ F ∈ (faceFinset A).filter (¬ {p, q} ⊆ ·), c.faceAt E (γ ∘ starSlot p q w) F) *
      (∏ F ∈ (faceFinset A).filter ({p, q} ⊆ ·), regionAt A E F) *
      (∏ᶠ e : LineCell A,
        if e.cell = {p, q} then 1 else c.lineAt E (γ ∘ starSlot p q w) e) *
      ∏ᶠ z : PointVertex A, pointAt (γ ∘ starSlot p q w) z
  have hG : ∀ γ γ' : Slot → ℕ, (∀ i, ¬ IsCutSlot p q w i → γ i = γ' i) → G γ = G γ' := by
    intro γ γ' hγ
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg (· * _) (prod_congr rfl fun F hF => ?_))
      (finprod_congr fun e => ?_)) (finprod_congr fun z => ?_)
    · exact c.faceAt_congr_cut hw (mem_faceFinset.1 (mem_filter.1 hF).1)
        (mem_filter.1 hF).2 hγ
    · split_ifs with hce
      · rfl
      · exact c.lineAt_congr_cut hw e hce hγ
    · exact pointAt_congr_cut hw z hγ
  refine (indexSum_eq_of_local (G := G)
    (H := fun γ => c.cutFactor p q E (γ ∘ starSlot p q w)) (H' := c'.starredFactor E')
    hdL hdL' (fun γ => ?_) (fun γ => ?_) (fun γ γ' hγ => hG γ γ' fun i hi => hγ i fun hL =>
      hi (hLcut i hL)) (fun γ γ' hγ => hG γ γ' fun i hi => hγ i fun hL =>
      hi (mem_filter.1 hL).2) fun γ _ _ => ?_).symm
  · have := Fintype.ofFinite (LineCell A)
    simp only [G, netSummand, cutFactor]
    rw [← prod_filter_mul_prod_filter_not (faceFinset A) ({p, q} ⊆ ·),
      prod_faceAt_filter hpq he,
      show (∏ᶠ e : LineCell A, c.lineAt E (γ ∘ starSlot p q w) e) =
        (∏ᶠ e : LineCell A, if e.cell = {p, q} then c.lineAt E (γ ∘ starSlot p q w) e else 1) *
          ∏ᶠ e : LineCell A, if e.cell = {p, q} then 1 else c.lineAt E (γ ∘ starSlot p q w) e by
        rw [← finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)]
        exact finprod_congr fun e => by split_ifs <;> simp]
    ac_rfl
  · simp only [G, netSummand, starredFactor]
    rw [← prod_filter_mul_prod_filter_not (faceFinset (A.starEdge p q w)) (w ∈ ·),
      prod_faceAt_filter_new hpq hw he hE, filter_faceFinset_starEdge hw,
      prod_congr rfl fun F hF => h.faceAt_eq hpq hw he hE hc' γ
        (mem_faceFinset.1 (mem_filter.1 hF).1) (mem_filter.1 hF).2,
      show (∏ᶠ e : LineCell (A.starEdge p q w), c'.lineAt E' γ e) =
        (∏ᶠ e : LineCell (A.starEdge p q w), if w ∈ e.cell then c'.lineAt E' γ e else 1) *
          ∏ᶠ e : LineCell (A.starEdge p q w), if w ∈ e.cell then 1 else c'.lineAt E' γ e by
        rw [← finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)]
        exact finprod_congr fun e => by split_ifs <;> simp,
      h.finprod_lineAt_eq hpq hw he hE hc hc', finprod_pointAt_eq hpq hw]
    ac_rfl
  · rw [indexSum_congr_rank (r' := netRank A) fun i hi => if_pos hi,
      indexSum_congr_rank (r' := netRank (A.starEdge p q w)) fun i hi => if_neg fun hL => ?_]
    · exact hloc γ
    · obtain ⟨T, hT, rfl⟩ := mem_image.1 hL
      obtain ⟨-, hs⟩ := mem_netSlots_inl.1 (mem_filter.1 hi).1
      obtain ⟨hsub, -, σ, hσ⟩ := mem_edgeTriangles.1 hs
      exact (mem_faces_starEdge.1 (mem_faces.2 (by rw [hσ]; rfl))).1 hsub

end DefectTQFT
