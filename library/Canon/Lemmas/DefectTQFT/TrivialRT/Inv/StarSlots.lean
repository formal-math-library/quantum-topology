/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarFacets
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.Starred

/-!
# The places of indices along the starring of an edge

A place at a flag of a surface moves to the flag of the piece with the same edge.  Apart from the
flags at the edge that is cut, and those at the edges with the new vertex, the places of the two
complexes correspond.

## Main definitions

* `DefectTQFT.starSlot p q w`: the correspondence, an involution of all places.

## Main results

* `DefectTQFT.edgeTriangles_starEdge`: the triangles at an old edge;
* `DefectTQFT.mem_edgeTriangles_new`: those at the edges with the new vertex.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex

/-- The triangle at the edge `f` that stands in for a cut one, and back. -/
def flagMove (p q w : ℕ) (f : Finset ℕ) : Equiv.Perm (Finset ℕ) :=
  if (f ∩ {p, q}).card = 1 ∧ w ∉ f then Equiv.swap (f ∪ {p, q}) (insert w f) else 1

/-- The place on the starred complex of a place on the complex, and back. -/
def starSlot (p q w : ℕ) : Slot → Slot :=
  Sum.map (fun x => (flagMove p q w x.2 x.1, x.2)) id

theorem starSlot_involutive (p q w : ℕ) : Function.Involutive (starSlot p q w) := by
  have h : ∀ f s, flagMove p q w f (flagMove p q w f s) = s := fun f s => by
    unfold flagMove
    split_ifs <;> simp
  rintro (⟨s, f⟩ | i) <;> simp [starSlot, h]

theorem starSlot_inr (p q w : ℕ) (i : Finset ℕ × ℕ) : starSlot p q w (.inr i) = .inr i := rfl

theorem starSlot_inl (p q w : ℕ) (s f : Finset ℕ) :
    starSlot p q w (.inl (s, f)) = .inl (flagMove p q w f s, f) := rfl

variable {p q w : ℕ}

/-- At an edge away from the cut one the piece of a cut triangle is the edge with the new
vertex. -/
theorem flagMove_of_subset {f T : Finset ℕ} (hfT : f ⊆ T) (hwT : w ∉ T) (hf : f.card = 2)
    (hT : T.card = 3) (hsub : {p, q} ⊆ T) (hpq : p ≠ q) (hne : f ≠ {p, q}) :
    flagMove p q w f T = insert w f := by
  have hu : f ∪ {p, q} = T := by
    refine eq_of_subset_of_card_le (union_subset hfT hsub) ?_
    by_contra h
    have hle : (f ∪ {p, q}).card ≤ 2 := by omega
    have h1 : f = f ∪ {p, q} := eq_of_subset_of_card_le subset_union_left (by omega)
    have h2 : ({p, q} : Finset ℕ) = f ∪ {p, q} :=
      eq_of_subset_of_card_le subset_union_right (by rw [card_pair hpq]; omega)
    exact hne (h1.trans h2.symm)
  have hc : (f ∩ {p, q}).card = 1 := by
    have := card_union_add_card_inter f {p, q}
    rw [hu, hT, hf, card_pair hpq] at this
    omega
  rw [flagMove, if_pos ⟨hc, fun h => hwT (hfT h)⟩]
  conv_lhs => rw [← hu]
  exact Equiv.swap_apply_left _ _

/-- A triangle that is not cut stays. -/
theorem flagMove_of_not_subset {f T : Finset ℕ} (hwT : w ∉ T) (hsub : ¬ {p, q} ⊆ T) :
    flagMove p q w f T = T := by
  unfold flagMove
  split_ifs
  · exact Equiv.swap_apply_of_ne_of_ne (fun h => hsub (h ▸ subset_union_right))
      fun h => hwT (h ▸ mem_insert_self w f)
  · rfl

/-- The piece at the end `x` of a simplex with the edge `{x, y}`. -/
theorem starParent_insert_erase {T : Finset ℕ} {x y : ℕ} (hxy : ({x, y} : Finset ℕ) = {p, q})
    (hwT : w ∉ T) (hsub : {p, q} ⊆ T) : starParent p q w (insert w (T.erase y)) = T := by
  rw [starParent, if_pos (mem_insert_self _ _),
    erase_insert fun h => hwT (mem_of_mem_erase h), ← hxy]
  rw [← hxy, insert_subset_iff, singleton_subset_iff] at hsub
  ext a
  simp only [mem_union, mem_erase, mem_insert, mem_singleton]
  grind

/-- A simplex with the new vertex lies over the inner one or one of the two pieces. -/
theorem eq_of_starParent_eq {s F : Finset ℕ} (hws : w ∈ s) (hs : ¬ {p, q} ⊆ s) (hwF : w ∉ F)
    (h : starParent p q w s = F) :
    s = insert w (F \ {p, q}) ∨ s = insert w (F.erase q) ∨ s = insert w (F.erase p) := by
  rw [starParent, if_pos hws] at h
  subst h
  rw [insert_subset_iff, singleton_subset_iff, not_and_or] at hs
  simp only [mem_union, mem_insert, mem_singleton, not_or] at hwF
  by_cases hp : p ∈ s
  · refine .inr (.inl ?_)
    ext a
    simp only [mem_insert, mem_erase, mem_union, mem_singleton]
    grind
  · by_cases hq : q ∈ s
    · refine .inr (.inr ?_)
      ext a
      simp only [mem_insert, mem_erase, mem_union, mem_singleton]
      grind
    · refine .inl ?_
      ext a
      simp only [mem_insert, mem_sdiff, mem_erase, mem_union, mem_singleton]
      grind

variable {k : Type u} [Field k] {A : StratifiedComplex (trivialRTLabel k) 0}

theorem mem_edgeTriangles {s f : Finset ℕ} :
    s ∈ edgeTriangles A f ↔ f ⊆ s ∧ s.card = 3 ∧ ∃ σ, A.label s = some ⟨2, σ⟩ := by
  simp only [edgeTriangles, mem_filter, mem_faceFinset, and_iff_right_iff_imp]
  exact fun ⟨_, _, σ, h⟩ => mem_faces.2 (by rw [h]; rfl)

variable (hw : w ∉ A.vertices)
include hw

theorem notMem_of_mem_edgeTriangles {s f : Finset ℕ} (hs : s ∈ edgeTriangles A f) : w ∉ s :=
  fun h => by
    obtain ⟨-, -, σ, hσ⟩ := mem_edgeTriangles.1 hs
    exact hw (mem_vertices_of_mem (mem_faces.2 (by rw [hσ]; rfl)) h)

variable (he : {p, q} ∈ A.faces) (hpq : p ≠ q)
include he hpq

/-- The triangles at an old edge of the starred complex. -/
theorem edgeTriangles_starEdge {f : Finset ℕ} (hf : f.card = 2) (hwf : w ∉ f) (hne : f ≠ {p, q}) :
    edgeTriangles (A.starEdge p q w) f = (edgeTriangles A f).image (flagMove p q w f) := by
  have hfpq : ¬ {p, q} ⊆ f := fun h =>
    hne (eq_of_subset_of_card_le h (by rw [hf, card_pair hpq])).symm
  have hfw : ∀ h : {p, q} ⊆ insert w f, False := fun h => by
    refine hfpq fun a ha => (mem_insert.1 (h ha)).resolve_left fun haw => ?_
    exact hw (haw ▸ mem_vertices_of_mem he ha)
  ext s
  rw [mem_image]
  constructor
  · intro hs
    obtain ⟨hfs, hc, σ, hσ⟩ := mem_edgeTriangles.1 hs
    obtain ⟨hns, hF⟩ := mem_faces_starEdge.1 (mem_faces.2 (by rw [hσ]; rfl) :
      s ∈ (A.starEdge p q w).faces)
    rw [label_starEdge_eq hns] at hσ
    have hle : (starParent p q w s).card ≤ 3 := by
      simpa using A.card_le hσ
    have hge := card_le_card_starParent (p := p) (q := q) (w := w) hns
    have hfp : f ⊆ starParent p q w s := starParent_of_notMem (p := p) (q := q) hwf ▸
      starParent_mono hfs
    refine ⟨starParent p q w s, mem_edgeTriangles.2 ⟨hfp, by omega, σ, hσ⟩, ?_⟩
    have hwP : w ∉ starParent p q w s := notMem_of_mem_faces hw hF
    by_cases hws : w ∈ s
    · have hsub : {p, q} ⊆ starParent p q w s := by simp [starParent, hws]
      rw [flagMove_of_subset hfp hwP hf (by omega) hsub hpq hne]
      exact eq_of_subset_of_card_le (insert_subset hws hfs)
        (by rw [card_insert_of_notMem hwf]; omega)
    · rw [starParent_of_notMem hws] at hwP ⊢
      exact flagMove_of_not_subset hwP hns
  · rintro ⟨T, hT, rfl⟩
    have hwT := notMem_of_mem_edgeTriangles hw hT
    obtain ⟨hfT, hc, σ, hσ⟩ := mem_edgeTriangles.1 hT
    rw [mem_edgeTriangles]
    by_cases hsub : {p, q} ⊆ T
    · rw [flagMove_of_subset hfT hwT hf hc hsub hpq hne]
      refine ⟨subset_insert _ _, by rw [card_insert_of_notMem hwf, hf], σ, ?_⟩
      rw [label_starEdge_eq hfw, ← hσ]
      congr 1
      rw [starParent, if_pos (mem_insert_self _ _), erase_insert hwf]
      refine eq_of_subset_of_card_le (union_subset hfT hsub) ?_
      have h1 : f.card < (f ∪ {p, q}).card :=
        card_lt_card ⟨subset_union_left, fun h' => hfpq (subset_union_right.trans h')⟩
      omega
    · rw [flagMove_of_not_subset hwT hsub]
      exact ⟨hfT, hc, σ, by rw [label_starEdge_eq hsub, starParent_of_notMem hwT, hσ]⟩

omit hpq he in
/-- The pieces of a cut triangle are triangles of its surface. -/
theorem child_mem_edgeTriangles {T : Finset ℕ} (hT : T ∈ edgeTriangles A {p, q}) {x y : ℕ}
    (hxy : ({x, y} : Finset ℕ) = {p, q}) {f : Finset ℕ} (hf : f ⊆ insert w (T.erase y)) :
    insert w (T.erase y) ∈ edgeTriangles (A.starEdge p q w) f := by
  have hwT := notMem_of_mem_edgeTriangles hw hT
  obtain ⟨hsub, hc, σ, hσ⟩ := mem_edgeTriangles.1 hT
  have hy : y ∈ T := hsub (hxy ▸ by simp)
  have hyw : y ≠ w := fun h => hwT (h ▸ hy)
  refine mem_edgeTriangles.2 ⟨hf, ?_, σ, ?_⟩
  · rw [card_insert_of_notMem fun h => hwT (mem_of_mem_erase h), card_erase_add_one hy, hc]
  · have hn : ¬ {p, q} ⊆ insert w (T.erase y) := fun h => by
      simpa [hyw] using h (hxy ▸ by simp : y ∈ ({p, q} : Finset ℕ))
    rw [label_starEdge_eq hn, starParent_insert_erase hxy hwT hsub, hσ]

omit he in
/-- A triangle at an edge with the new vertex is a piece of a triangle at the cut edge. -/
theorem mem_edgeTriangles_new {s f : Finset ℕ} (hwf : w ∈ f) :
    s ∈ edgeTriangles (A.starEdge p q w) f ↔ ∃ T ∈ edgeTriangles A {p, q},
      f ⊆ s ∧ (s = insert w (T.erase q) ∨ s = insert w (T.erase p)) := by
  constructor
  · intro hs
    obtain ⟨hfs, hc, σ, hσ⟩ := mem_edgeTriangles.1 hs
    obtain ⟨hns, hF⟩ := mem_faces_starEdge.1 (mem_faces.2 (by rw [hσ]; rfl) :
      s ∈ (A.starEdge p q w).faces)
    rw [label_starEdge_eq hns] at hσ
    have hws := hfs hwf
    have hle : (starParent p q w s).card ≤ 3 := by
      simpa using A.card_le hσ
    have hge := card_le_card_starParent (p := p) (q := q) (w := w) hns
    have hsub : {p, q} ⊆ starParent p q w s := by simp [starParent, hws]
    refine ⟨_, mem_edgeTriangles.2 ⟨hsub, by omega, σ, hσ⟩, hfs,
      (eq_of_starParent_eq hws hns (notMem_of_mem_faces hw hF) rfl).resolve_left fun h => ?_⟩
    have := card_insert_le w (starParent p q w s \ {p, q})
    rw [← h, card_sdiff_of_subset hsub, card_pair hpq, hc] at this
    omega
  · rintro ⟨T, hT, hfs, rfl | rfl⟩
    · exact child_mem_edgeTriangles hw hT rfl hfs
    · exact child_mem_edgeTriangles hw hT (pair_comm q p) hfs

end DefectTQFT
