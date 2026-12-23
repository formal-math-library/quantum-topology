/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarFactors

/-!
# Where the starring of an edge changes nothing

## Main results

* `DefectTQFT.GraphChoices.IsStarred.sum_netExponent`: the exponents of the pieces of a triangle;
* `DefectTQFT.GraphChoices.IsStarred.faceAt_eq`: away from the cut edge the factors agree;
* `DefectTQFT.prod_regionAt_starEdge`: the factors of regions agree.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex GraphChoices

variable {k : Type u} [Field k] {A : StratifiedComplex (trivialRTLabel k) 0} {p q w : ℕ}
  {E E' : NetEnds k} (hpq : p ≠ q) (hw : w ∉ A.vertices) (he : {p, q} ∈ A.faces)
  (hE : NetEnds.IsStarred A p q w E E')

include hE in
theorem NetEnds.IsStarred.weight_eq {s : Finset ℕ} (hs : s ∈ (A.starEdge p q w).faces) :
    E'.weight s = E.weight (starParent p q w s) :=
  if_congr ((hE.mem_faces s).trans (and_iff_right hs)) rfl rfl

variable {c : GraphChoices A} {c' : GraphChoices (A.starEdge p q w)} (hc' : c'.IsFitting E')
  (h : c.IsStarred c')

include hpq hw hE hc' h

omit hc' in
open Classical in
/-- **The exponents of the pieces of a simplex**, the anchor of the new vertex aside. -/
theorem GraphChoices.IsStarred.sum_netExponent (S : Finset (Finset ℕ)) (F : Finset ℕ)
    (hS : ∀ t : SurfaceCell (A.starEdge p q w), starParent p q w t.cell = F ↔ t.cell ∈ S) :
    ∑ s ∈ S, (c'.netExponent E' s - 2) = c.netExponent E F - 2 +
      ∑ᶠ z : SurfaceVertex (A.starEdge p q w),
        if z.1.1 = w ∧ (c'.anchor z).cell ∈ S then E'.weight {w} else 0 := by
  have := Fintype.ofFinite (SurfaceVertex A)
  have := Fintype.ofFinite (SurfaceVertex (A.starEdge p q w))
  have hvw : ∀ z : SurfaceVertex A, z.1.1 ≠ w := fun z hz =>
    hw (hz ▸ mem_faces.2 (by rw [z.2]; rfl))
  simp only [netExponent, add_sub_cancel_left, finsum_eq_sum_of_fintype]
  rw [sum_comm]
  simp only [sum_ite_eq]
  rw [← sum_filter_add_sum_filter_not univ (fun z : SurfaceVertex (A.starEdge p q w) => z.1.1 = w),
    add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine (sum_bij (fun z _ => (⟨z.1, (label_starEdge_singleton hpq (hvw z)).trans z.2⟩ :
      SurfaceVertex (A.starEdge p q w))) (fun z _ => by simpa using hvw z)
      (fun z _ z' _ hzz => Subtype.ext (congrArg Subtype.val hzz :))
      (fun z hz => ⟨⟨z.1, (label_starEdge_singleton hpq (by simpa using hz)).symm.trans z.2⟩,
        mem_univ _, rfl⟩) fun z _ => ?_).symm
    set z' : SurfaceVertex (A.starEdge p q w) :=
      ⟨z.1, (label_starEdge_singleton hpq (hvw z)).trans z.2⟩
    have hweight : E'.weight {z.1.1} = E.weight {z.1.1} := by
      rw [hE.weight_eq (mem_faces.2 (by rw [z'.2]; rfl)),
        starParent_of_notMem (by simpa using (hvw z).symm)]
    show (if (c.anchor z).cell = F then E.weight {z.1.1} else 0) =
      if (c'.anchor z').cell ∈ S then E'.weight {z.1.1} else 0
    rw [hweight, h.anchor_eq z z' rfl (hvw z)]
    exact if_congr (hS _) rfl rfl
  · rw [sum_filter]
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : z.1.1 = w
    · simp [hz]
    · simp [hz]

/-- A triangle that is not cut keeps its exponent. -/
theorem GraphChoices.IsStarred.netExponent_eq {F : Finset ℕ} (hF : ¬ {p, q} ⊆ F) (hwF : w ∉ F) :
    c'.netExponent E' F = c.netExponent E F := by
  classical
  have key := h.sum_netExponent hpq hw hE {F} F fun t => by
    rw [mem_singleton]
    refine ⟨fun ht => ?_, fun ht => by rw [ht, starParent_of_notMem hwF]⟩
    by_cases hwt : w ∈ t.cell
    · exact absurd (ht ▸ (show {p, q} ⊆ starParent p q w t.cell by simp [starParent, hwt])) hF
    · rwa [starParent_of_notMem hwt] at ht
  rw [sum_singleton, finsum_eq_zero_of_forall_eq_zero fun z => if_neg fun hz => hwF ?_,
    add_zero] at key
  · linarith
  · have := (hc'.anchor_mem z).1
    rw [hz.1, mem_singleton.1 hz.2] at this
    exact this

include he in
/-- **Away from the cut edge the factors agree.** -/
theorem GraphChoices.IsStarred.faceAt_eq (α : Slot → ℕ) {F : Finset ℕ} (hFA : F ∈ A.faces)
    (hF : ¬ {p, q} ⊆ F) :
    c'.faceAt E' α F = c.faceAt E (α ∘ starSlot p q w) F := by
  classical
  have hwF : w ∉ F := fun hh => hw (mem_vertices_of_mem hFA hh)
  have hlab : (A.starEdge p q w).label F = A.label F := by
    rw [label_starEdge_eq hF, starParent_of_notMem hwF]
  have hF' : F ∈ (A.starEdge p q w).faces := by rw [mem_faces, hlab]; exact hFA
  have hweight : E'.weight F = E.weight F := by
    rw [hE.weight_eq hF', starParent_of_notMem hwF]
  have hends : F ∈ E'.faces ↔ F ∈ E.faces := by
    rw [hE.mem_faces, and_iff_right hF', starParent_of_notMem hwF]
  unfold faceAt
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · unfold triangleAt
    by_cases hc3 : F.card = 3
    swap
    · simp [hc3]
    simp only [dif_pos hc3]
    by_cases hs : ∃ σ, A.label F = some ⟨2, σ⟩
    swap
    · rw [not_exists] at hs
      rw [surfaceAt_of_ne (by simpa [hlab] using hs), surfaceAt_of_ne hs]
    obtain ⟨σ, hσ⟩ := hs
    rw [surfaceAt_of_label (hlab.trans hσ), surfaceAt_of_label hσ,
      h.netExponent_eq hpq hw hE hc' hF hwF,
      orient_starEdge_of_notMem ⟨_, hlab.trans hσ, by simp [hc3]⟩ hwF]
    simp only [Function.comp_apply, starSlot_inl, flagMove_of_not_subset hwF hF]
  · unfold edgeAt
    by_cases hc2 : F.card = 2
    swap
    · simp [hc2]
    simp only [if_pos hc2]
    by_cases hs : ∃ σ, A.label F = some ⟨2, σ⟩
    swap
    · rw [not_exists] at hs
      rw [surfaceAt_of_ne (by simpa [hlab] using hs), surfaceAt_of_ne hs]
    obtain ⟨σ, hσ⟩ := hs
    have hne : F ≠ {p, q} := fun hh => hF hh.ge
    rw [surfaceAt_of_label (hlab.trans hσ), surfaceAt_of_label hσ, hweight,
      edgeTriangles_starEdge hw he hpq hc2 hwF hne]
    have hcard : ∀ T ∈ edgeTriangles A F, F ⊆ T ∧ T.card = 3 := fun T hT =>
      ⟨(mem_edgeTriangles.1 hT).1, (mem_edgeTriangles.1 hT).2.1⟩
    have hinj : Set.InjOn (flagMove p q w F) (edgeTriangles A F : Set (Finset ℕ)) :=
      (flagMove p q w F).injective.injOn
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [prod_filter, prod_product, prod_image hinj]
      simp only [prod_image hinj]
      rw [← prod_product', ← prod_filter]
      simp only [Function.comp_apply, starSlot_inl]
      refine prod_pairs_eq (g := fun a b => σ.coord (α (.inl (flagMove p q w F b, F)))
        (eulerPow σ (-E.weight F) * σ.copairingVec (α (.inl (flagMove p q w F a, F)))))
        (f := fun T => (flagMove p q w F T \ F).sum id)
        (f' := fun T => (T \ F).sum id) (fun a _ b _ =>
        σ.toSurfaceAlgebra.coord_mul_copairingVec_comm (SameStrata.eulerPow_comm σ _) _ _) ?_
        (injOn_sum_sdiff (by omega) hcard)
      intro a ha b hb hab
      refine hinj ha hb (injOn_sum_sdiff (S := (edgeTriangles A F).image (flagMove p q w F))
        (e := F) (n := 3) (by omega) (fun s hs => ?_) (mem_image_of_mem _ ha)
        (mem_image_of_mem _ hb) hab)
      rw [← edgeTriangles_starEdge hw he hpq hc2 hwF hne] at hs
      exact ⟨(mem_edgeTriangles.1 hs).1, (mem_edgeTriangles.1 hs).2.1⟩
    · by_cases hFE : F ∈ E.faces
      · rw [if_pos hFE, if_pos (hends.2 hFE), prod_image hinj,
          hE.letter_eq σ F (hends.2 hFE) hwF]
        simp only [Function.comp_apply, starSlot_inl]
      · rw [if_neg hFE, if_neg (mt hends.1 hFE)]
  · simp only [regionAt, hlab, hweight]

omit hc' h

include he in
/-- **The factors of regions agree.** -/
theorem prod_regionAt_starEdge :
    ∏ s ∈ (faceFinset (A.starEdge p q w)).filter (w ∈ ·), regionAt (A.starEdge p q w) E' s =
      ∏ F ∈ (faceFinset A).filter ({p, q} ⊆ ·), regionAt A E F := by
  classical
  have hpw := ne_new_left hw he
  have hqw := ne_new_right hw he
  rw [← prod_fiberwise_of_maps_to (t := (faceFinset A).filter ({p, q} ⊆ ·))
    (g := starParent p q w) fun s hs => by
      obtain ⟨hs, hws⟩ := mem_filter.1 hs
      exact mem_filter.2 ⟨mem_faceFinset.2 (mem_faces_starEdge.1 (mem_faceFinset.1 hs)).2,
        by simp [starParent, hws]⟩]
  refine prod_congr rfl fun F hF => ?_
  obtain ⟨hF, hsub⟩ := mem_filter.1 hF
  rw [mem_faceFinset] at hF
  have hwF : w ∉ F := fun hh => hw (mem_vertices_of_mem hF hh)
  rw [insert_subset_iff, singleton_subset_iff] at hsub
  set R := F \ {p, q}
  have hfib : ∀ s ∈ ({insert w R, insert w (F.erase q), insert w (F.erase p)} :
      Finset (Finset ℕ)), w ∈ s ∧ ¬ {p, q} ⊆ s ∧ starParent p q w s = F := by
    intro s hs
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> refine ⟨mem_insert_self _ _, ?_, ?_⟩
    all_goals first
      | (simp [R, insert_subset_iff, hpw, hqw, hpq, hpq.symm]; done)
      | (rw [starParent, if_pos (mem_insert_self _ _)]; ext a
         simp only [R, mem_union, mem_erase, mem_insert, mem_singleton, mem_sdiff]; grind)
  have hset : ((faceFinset (A.starEdge p q w)).filter (w ∈ ·)).filter
      (fun s => starParent p q w s = F) =
      {insert w R, insert w (F.erase q), insert w (F.erase p)} := by
    ext s
    simp only [mem_filter, mem_faceFinset]
    refine ⟨fun ⟨⟨hs, hws⟩, hp⟩ => ?_, fun hs => ?_⟩
    · simpa [R] using eq_of_starParent_eq hws (mem_faces_starEdge.1 hs).1 hwF hp
    · obtain ⟨h1, h2, h3⟩ := hfib s hs
      exact ⟨⟨mem_faces_starEdge.2 ⟨h2, h3.symm ▸ hF⟩, h1⟩, h3⟩
  have hcard : ∀ x ∈ F, (insert w (F.erase x)).card = F.card := fun x hx => by
    rw [card_insert_of_notMem fun hh => hwF (mem_of_mem_erase hh), card_erase_add_one hx]
  have hR : (insert w R).card + 1 = F.card := by
    have h2 : ({p, q} : Finset ℕ) ⊆ F := by simp [insert_subset_iff, hsub.1, hsub.2]
    rw [card_insert_of_notMem fun hh => hwF (mem_sdiff.1 hh).1, card_sdiff_of_subset h2,
      card_pair hpq]
    have := card_le_card h2
    rw [card_pair hpq] at this
    omega
  rw [hset, prod_insert (by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun hh => by have := congrArg card hh; rw [hcard q hsub.2] at this; omega,
      fun hh => by have := congrArg card hh; rw [hcard p hsub.1] at this; omega⟩), prod_pair ?_]
  swap
  · intro hh
    have hp : p ∈ insert w (F.erase p) := hh ▸ by simp [hpq, hsub.1]
    simp [hpw] at hp
  unfold regionAt
  have hlab : ∀ s ∈ ({insert w R, insert w (F.erase q), insert w (F.erase p)} :
      Finset (Finset ℕ)), (A.starEdge p q w).label s = A.label F ∧ E'.weight s = E.weight F :=
    fun s hs => by
      obtain ⟨-, h2, h3⟩ := hfib s hs
      exact ⟨by rw [label_starEdge_eq h2, h3],
        by rw [hE.weight_eq (mem_faces_starEdge.2 ⟨h2, h3.symm ▸ hF⟩), h3]⟩
  obtain ⟨l1, w1⟩ := hlab _ (mem_insert_self _ _)
  obtain ⟨l2, w2⟩ := hlab (insert w (F.erase q)) (by simp)
  obtain ⟨l3, w3⟩ := hlab (insert w (F.erase p)) (by simp)
  simp only [l1, l2, l3, w1, w2, w3, hcard p hsub.1, hcard q hsub.2, ← hR]
  split
  · rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, pow_succ]
    congr 2
    ring
  · simp

end DefectTQFT
