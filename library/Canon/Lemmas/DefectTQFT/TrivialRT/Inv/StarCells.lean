/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Congr
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarFacets

/-!
# Cells of lines and surfaces along the starring of an edge

A simplex of a line or a surface of a starred complex is cut off from one with as many vertices.
The triangles at an edge of a line correspond to those at the edge from which it is cut off, and
being joined within a surface at an old vertex agrees.

## Main definitions

* `DefectTQFT.LineCell.starParentCell`, `DefectTQFT.SurfaceCell.starParentCell`: the cells from
  which cells are cut off;
* `DefectTQFT.LineCell.starSheetsEquiv`: the triangles at an edge of a line.

## Main results

* `DefectTQFT.SurfaceJoined.starParentCell`, `DefectTQFT.surfaceJoined_of_starParentCell`.
-/

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex

namespace StratifiedComplex

universe v

variable {n : ℕ} {L : Fin (n + 1) → Type v} {A : StratifiedComplex L 0} {p q w : ℕ}

theorem exists_mem_pair_notMem {s : Finset ℕ} (hs : s ∈ (A.starEdge p q w).faces) :
    ∃ y ∈ ({p, q} : Finset ℕ), y ∉ s :=
  not_subset.1 (mem_faces_starEdge.1 hs).1

variable (hw : w ∉ A.vertices) (he : {p, q} ∈ A.faces)
include hw he

/-- The simplex from which `s` is cut off arises by a renaming of the new vertex. -/
theorem image_update_eq_starParent {s : Finset ℕ} {y : ℕ} (hy : y ∈ ({p, q} : Finset ℕ))
    (hys : y ∉ s) (hz : w ∈ s → ∀ z ∈ ({p, q} : Finset ℕ), z ≠ y → z ∈ s) :
    s.image (Function.update id w y) = starParent p q w s := by
  have hpw := ne_new_left hw he
  have hqw := ne_new_right hw he
  ext a
  simp only [mem_image, Function.update_apply, id_eq, starParent]
  by_cases hws : w ∈ s
  · simp only [if_pos hws, mem_union, mem_erase]
    constructor
    · rintro ⟨b, hb, rfl⟩
      split_ifs with h
      exacts [Or.inr hy, Or.inl ⟨h, hb⟩]
    · rintro (⟨h1, h2⟩ | h)
      · exact ⟨a, h2, if_neg h1⟩
      · rcases eq_or_ne a y with rfl | hay
        · exact ⟨w, hws, if_pos rfl⟩
        · refine ⟨a, hz hws a h hay, if_neg ?_⟩
          rcases mem_insert.1 h with rfl | h
          exacts [hpw, (mem_singleton.1 h) ▸ hqw]
  · simp only [if_neg hws]
    exact ⟨fun ⟨b, hb, hba⟩ => by
      rw [if_neg fun h : b = w => hws (h ▸ hb)] at hba; exact hba ▸ hb,
      fun ha => ⟨a, ha, if_neg fun h : a = w => hws (h ▸ ha)⟩⟩

variable (hpq : p ≠ q)
include hpq

omit hw he hpq in
/-- A piece with the new vertex lacks one end of the edge and contains the other. -/
theorem forall_mem_of_card_eq {s : Finset ℕ}
    (hc : (starParent p q w s).card = s.card) {y : ℕ} (hy : y ∈ ({p, q} : Finset ℕ))
    (hys : y ∉ s) (hws : w ∈ s) : ∀ z ∈ ({p, q} : Finset ℕ), z ≠ y → z ∈ s := by
  intro z hz hzy
  by_contra hzs
  have hpair : ({y, z} : Finset ℕ) ⊆ starParent p q w s := by
    rw [starParent, if_pos hws]
    exact (insert_subset hy (singleton_subset_iff.2 hz)).trans subset_union_right
  have hsub : s.erase w ∪ {y, z} ⊆ starParent p q w s :=
    union_subset (by rw [starParent, if_pos hws]; exact subset_union_left) hpair
  have := card_le_card hsub
  rw [card_union_of_disjoint (by simp [disjoint_insert_right, hys, hzs]), card_pair hzy.symm,
    hc] at this
  have := card_erase_add_one hws
  omega

omit he hpq in
/-- A piece with as many vertices is given by the missing end. -/
theorem eq_insert_erase_of_card_eq {s : Finset ℕ} (hs : s ∈ (A.starEdge p q w).faces)
    (hc : (starParent p q w s).card = s.card) (hws : w ∈ s) :
    ∃ y ∈ ({p, q} : Finset ℕ), y ∉ s ∧ s = insert w ((starParent p q w s).erase y) := by
  obtain ⟨y, hy, hys⟩ := exists_mem_pair_notMem hs
  refine ⟨y, hy, hys, eq_of_subset_of_card_le (fun a ha => ?_) ?_⟩
  · rcases eq_or_ne a w with rfl | haw
    · exact mem_insert_self _ _
    · refine mem_insert_of_mem (mem_erase.2 ⟨fun h => hys (h ▸ ha), ?_⟩)
      rw [starParent, if_pos hws]
      exact mem_union_left _ (mem_erase.2 ⟨haw, ha⟩)
  · have hyP : y ∈ starParent p q w s := by
      rw [starParent, if_pos hws]
      exact mem_union_right _ hy
    refine (card_insert_le _ _).trans ?_
    rw [card_erase_add_one hyP, hc]

/-- Two pieces of one simplex with as many vertices are equal or lack different ends. -/
theorem eq_or_avoid {s s' : Finset ℕ} (hs : s ∈ (A.starEdge p q w).faces)
    (hs' : s' ∈ (A.starEdge p q w).faces) (hP : starParent p q w s = starParent p q w s')
    (hc : (starParent p q w s).card = s.card) (hc' : (starParent p q w s').card = s'.card) :
    s = s' ∨ w ∈ s ∧ w ∈ s' ∧ ∀ a ∈ s, a ∈ s' → a ≠ p ∧ a ≠ q := by
  have hback : ∀ {s s' : Finset ℕ}, s' ∈ (A.starEdge p q w).faces →
      starParent p q w s = starParent p q w s' → w ∈ s → w ∈ s' := fun {s s'} hs' hP hws => by
    by_contra hws'
    refine (mem_faces_starEdge.1 hs').1 ?_
    rw [← starParent_of_notMem (p := p) (q := q) hws', ← hP, starParent, if_pos hws]
    exact subset_union_right
  by_cases hws : w ∈ s
  · have hws' := hback hs' hP hws
    obtain ⟨y, hy, hys, h1⟩ := eq_insert_erase_of_card_eq hw hs hc hws
    obtain ⟨y', hy', hys', h2⟩ := eq_insert_erase_of_card_eq hw hs' hc' hws'
    rcases eq_or_ne y y' with rfl | hne
    · exact .inl (h1.trans (hP ▸ h2.symm))
    · refine .inr ⟨hws, hws', fun a ha ha' => ?_⟩
      simp only [mem_insert, mem_singleton] at hy hy'
      constructor <;> intro h <;> subst h <;> grind
  · have hws' : w ∉ s' := fun h => hws (hback hs hP.symm h)
    rw [starParent_of_notMem hws, starParent_of_notMem hws'] at hP
    exact .inl hP

/-- Two pieces of one simplex around a piece of a face of codimension less than two are one. -/
theorem eq_of_subset_both {f s s' : Finset ℕ} (hs : s ∈ (A.starEdge p q w).faces)
    (hs' : s' ∈ (A.starEdge p q w).faces) (hP : starParent p q w s = starParent p q w s')
    (hc : (starParent p q w s).card = s.card) (hc' : (starParent p q w s').card = s'.card)
    (hf : f ∈ (A.starEdge p q w).faces) (hfc : (starParent p q w f).card = f.card)
    (hlt : s.card < f.card + 2) (hfs : f ⊆ s) (hfs' : f ⊆ s') : s = s' := by
  refine (eq_or_avoid hw he hpq hs hs' hP hc hc').resolve_right fun ⟨hws, _, hav⟩ => ?_
  by_cases hwf : w ∈ f
  · obtain ⟨y, hy, hyf⟩ := exists_mem_pair_notMem hf
    obtain ⟨z, hz, hzy⟩ : ∃ z ∈ ({p, q} : Finset ℕ), z ≠ y := by
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      exacts [⟨q, by simp, hpq.symm⟩, ⟨p, by simp, hpq⟩]
    have hzf := forall_mem_of_card_eq hfc hy hyf hwf z hz hzy
    have := hav z (hfs hzf) (hfs' hzf)
    simp only [mem_insert, mem_singleton] at hz
    tauto
  · have hsub : f ∪ {p, q} ⊆ starParent p q w s := by
      refine union_subset ?_ (by rw [starParent, if_pos hws]; exact subset_union_right)
      rw [← starParent_of_notMem (p := p) (q := q) hwf]
      exact starParent_mono hfs
    have := card_le_card hsub
    rw [card_union_of_disjoint (disjoint_left.2 fun a ha ha' => ?_), card_pair hpq, hc] at this
    · omega
    · have := hav a (hfs ha) (hfs' ha)
      simp only [mem_insert, mem_singleton] at ha'
      tauto

omit he hpq in
/-- A simplex has a piece with as many vertices around a given piece of a face. -/
theorem exists_child {f t : Finset ℕ} (hf : f ∈ (A.starEdge p q w).faces) (ht : t ∈ A.faces)
    (hsub : starParent p q w f ⊆ t) :
    ∃ t', f ⊆ t' ∧ starParent p q w t' = t ∧ t' ∈ (A.starEdge p q w).faces ∧
      t'.card = t.card := by
  have hwt : w ∉ t := fun h => hw (mem_vertices_of_mem ht h)
  by_cases h : {p, q} ⊆ t
  · obtain ⟨y, hy, hyf⟩ := exists_mem_pair_notMem hf
    have hyw : y ≠ w := fun h' => hwt (h' ▸ h hy)
    have hpar : starParent p q w (insert w (t.erase y)) = t := by
      rw [starParent, if_pos (mem_insert_self _ _),
        erase_insert fun h' => hwt (mem_of_mem_erase h')]
      refine subset_antisymm (union_subset (erase_subset _ _) h) fun a ha => ?_
      rcases eq_or_ne a y with rfl | hay
      exacts [mem_union_right _ hy, mem_union_left _ (mem_erase.2 ⟨hay, ha⟩)]
    refine ⟨insert w (t.erase y), fun a ha => ?_, hpar,
      mem_faces_starEdge.2 ⟨fun h' => ?_, hpar.symm ▸ ht⟩, ?_⟩
    · rcases eq_or_ne a w with rfl | haw
      · exact mem_insert_self _ _
      · refine mem_insert_of_mem (mem_erase.2 ⟨fun h' => hyf (h' ▸ ha), hsub ?_⟩)
        unfold starParent
        split_ifs
        exacts [mem_union_left _ (mem_erase.2 ⟨haw, ha⟩), ha]
    · rcases mem_insert.1 (h' hy) with h' | h'
      exacts [hyw h', notMem_erase y t h']
    · rw [card_insert_of_notMem fun h' => hwt (mem_of_mem_erase h'),
        card_erase_add_one (h hy)]
  · have hwf : w ∉ f := fun h' => h (le_trans (by
      rw [starParent, if_pos h']; exact subset_union_right) hsub)
    rw [starParent_of_notMem hwf] at hsub
    exact ⟨t, hsub, starParent_of_notMem hwt,
      mem_faces_starEdge.2 ⟨h, (starParent_of_notMem hwt).symm ▸ ht⟩, rfl⟩

omit he in
theorem singleton_mem_faces_starEdge {v : ℕ} (hv : v ∈ A.vertices) :
    {v} ∈ (A.starEdge p q w).faces ∧ starParent p q w {v} = {v} := by
  have hvw : v ≠ w := fun h => hw (h ▸ hv)
  refine ⟨?_, starParent_of_notMem (by simpa using hvw.symm)⟩
  rw [mem_faces, label_starEdge_singleton hpq hvw]
  exact hv

end StratifiedComplex

universe u

variable {k : Type u} [Field k]
  {A : StratifiedComplex (trivialRTLabel k) 0} {p q w : ℕ}

/-- The edge of a line from which an edge of the starred complex is cut off. -/
def LineCell.starParentCell (e : LineCell (A.starEdge p q w)) : LineCell A :=
  LineCell.mk (starParent p q w e.cell) e.label
    (by
      rw [← label_starEdge_eq (mem_faces_starEdge.1 e.mem_faces).1]
      exact e.label_eq)
    (by
      have h := (mem_faces_starEdge.1 e.mem_faces).1
      have h1 := card_le_card_starParent (w := w) h
      have h2 := A.card_le (((label_starEdge_eq h).symm.trans e.label_eq))
      have h3 := e.card_eq
      simp only [Fin.isValue, Fin.val_one] at h2
      omega)

/-- The triangle from which a triangle of a surface of the starred complex is cut off. -/
def SurfaceCell.starParentCell (t : SurfaceCell (A.starEdge p q w)) : SurfaceCell A :=
  SurfaceCell.mk (starParent p q w t.cell) t.label
    (by
      rw [← label_starEdge_eq (mem_faces_starEdge.1 t.mem_faces).1]
      exact t.label_eq)
    (by
      have h := (mem_faces_starEdge.1 t.mem_faces).1
      have h1 := card_le_card_starParent (w := w) h
      have h2 := A.card_le (((label_starEdge_eq h).symm.trans t.label_eq))
      have h3 := t.card_eq
      simp only [Fin.isValue, Fin.val_two] at h2
      omega)

theorem mem_starParent_of_mem {s : Finset ℕ} {v : ℕ} (hv : v ∈ s) (hvw : v ≠ w) :
    v ∈ starParent p q w s := by
  unfold starParent
  split_ifs
  exacts [mem_union_left _ (mem_erase.2 ⟨hvw, hv⟩), hv]

theorem LineCell.card_starParent (e : LineCell (A.starEdge p q w)) :
    (starParent p q w e.cell).card = e.cell.card := by
  have := e.starParentCell.card_eq
  have := e.card_eq
  simp only [LineCell.starParentCell, LineCell.cell_mk] at *
  omega

theorem SurfaceCell.card_starParent (t : SurfaceCell (A.starEdge p q w)) :
    (starParent p q w t.cell).card = t.cell.card := by
  have := t.starParentCell.card_eq
  have := t.card_eq
  simp only [SurfaceCell.starParentCell, SurfaceCell.cell_mk] at *
  omega

variable (hw : w ∉ A.vertices) (he : {p, q} ∈ A.faces) (hpq : p ≠ q)
include hw he hpq

omit hw he in
/-- An edge of a line with the new vertex is a half of the edge. -/
theorem LineCell.starParent_eq_pair {e : LineCell (A.starEdge p q w)} (hwe : w ∈ e.cell) :
    starParent p q w e.cell = {p, q} := by
  refine (eq_of_subset_of_card_le ?_ ?_).symm
  · rw [starParent, if_pos hwe]
    exact subset_union_right
  · rw [e.card_starParent, card_pair hpq]
    have := e.card_eq
    omega

omit he in
/-- An edge of a line has a piece at each of its ends. -/
theorem LineCell.exists_child (e : LineCell A) {v : ℕ} (hv : v ∈ e.cell) :
    ∃ e' : LineCell (A.starEdge p q w), v ∈ e'.cell ∧ e'.starParentCell = e := by
  obtain ⟨hvf, hvp⟩ := singleton_mem_faces_starEdge hw hpq (mem_vertices_of_mem e.mem_faces hv)
  obtain ⟨s, hvs, hs, hsf, hsc⟩ :=
    StratifiedComplex.exists_child hw hvf e.mem_faces (hvp.le.trans (singleton_subset_iff.2 hv))
  exact ⟨LineCell.mk s e.label
    (by rw [label_starEdge_eq (mem_faces_starEdge.1 hsf).1, hs, e.label_eq])
    (by rw [hsc]; exact e.card_eq), singleton_subset_iff.1 hvs, LineCell.ext_cell hs⟩

omit he hpq in
/-- A triangle of a surface has a piece around a piece of one of its faces. -/
theorem SurfaceCell.exists_child (t : SurfaceCell A) {f : Finset ℕ}
    (hf : f ∈ (A.starEdge p q w).faces) (hsub : starParent p q w f ⊆ t.cell) :
    ∃ t' : SurfaceCell (A.starEdge p q w), f ⊆ t'.cell ∧ t'.starParentCell = t := by
  obtain ⟨s, hfs, hs, hsf, hsc⟩ := StratifiedComplex.exists_child hw hf t.mem_faces hsub
  exact ⟨SurfaceCell.mk s t.label
    (by rw [label_starEdge_eq (mem_faces_starEdge.1 hsf).1, hs, t.label_eq])
    (by rw [hsc]; exact t.card_eq), hfs, SurfaceCell.ext_cell hs⟩

/-- Two pieces of an edge of a line with a common old vertex are one. -/
theorem LineCell.eq_of_starParentCell {e e' : LineCell (A.starEdge p q w)}
    (h : e.starParentCell = e'.starParentCell) {v : ℕ} (hv : v ∈ e.cell) (hv' : v ∈ e'.cell)
    (hvw : v ≠ w) : e = e' := by
  refine LineCell.ext_cell ((eq_or_avoid hw he hpq e.mem_faces e'.mem_faces
    (congrArg LineCell.cell h) e.card_starParent e'.card_starParent).resolve_right ?_)
  rintro ⟨hwe, -, hav⟩
  have hvP : v ∈ starParent p q w e.cell := by
    rw [starParent, if_pos hwe]
    exact mem_union_left _ (mem_erase.2 ⟨hvw, hv⟩)
  rw [LineCell.starParent_eq_pair hpq hwe, mem_insert, mem_singleton] at hvP
  have := hav v hv hv'
  tauto

/-- The triangles at an edge of a line are those at the edge from which it is cut off. -/
def LineCell.starSheetsEquiv (e : LineCell (A.starEdge p q w)) :
    {t : SurfaceCell (A.starEdge p q w) // e.cell ⊆ t.cell} ≃
      {t : SurfaceCell A // e.starParentCell.cell ⊆ t.cell} :=
  Equiv.ofBijective (fun t => ⟨t.1.starParentCell, starParent_mono t.2⟩) <| by
    refine ⟨fun t t' h => Subtype.ext (SurfaceCell.ext_cell ?_), fun t => ?_⟩
    · exact eq_of_subset_both hw he hpq t.1.mem_faces t'.1.mem_faces
        (congrArg (fun x => x.1.cell) h) t.1.card_starParent t'.1.card_starParent e.mem_faces
        e.card_starParent (by have := t.1.card_eq; have := e.card_eq; omega) t.2 t'.2
    · obtain ⟨t', hsub, ht'⟩ := t.1.exists_child hw e.mem_faces t.2
      exact ⟨⟨t', hsub⟩, Subtype.ext ht'⟩

omit hw he hpq in
/-- Being joined within a surface passes to the triangles from which triangles are cut off. -/
theorem SurfaceJoined.starParentCell {v : Finset ℕ} {t t' : SurfaceCell (A.starEdge p q w)}
    (h : SurfaceJoined (A.starEdge p q w) v t t') :
    SurfaceJoined A (starParent p q w v) t.starParentCell t'.starParentCell := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ hxy ih =>
    obtain ⟨f, σ, hvf, hfx, hfy, hfc, hfl⟩ := hxy
    have hn := (mem_faces_starEdge.1 (StratifiedComplex.mem_faces.2
      (show ((A.starEdge p q w).label f).isSome by rw [hfl]; rfl))).1
    rw [label_starEdge_eq hn] at hfl
    have hsub : starParent p q w f ⊆ x.starParentCell.cell := starParent_mono hfx
    have hsub' : starParent p q w f ⊆ y.starParentCell.cell := starParent_mono hfy
    have h1 := card_le_card_starParent (w := w) hn
    rcases Nat.lt_or_ge (starParent p q w f).card 3 with h3 | h3
    · exact ih.tail ⟨_, σ, starParent_mono hvf, hsub, hsub', by omega, hfl⟩
    · have hx := x.starParentCell.card_eq
      have hy := y.starParentCell.card_eq
      rw [SurfaceCell.ext_cell ((eq_of_subset_of_card_le hsub' (by omega)).symm.trans
        (eq_of_subset_of_card_le hsub (by omega)) : y.starParentCell.cell = x.starParentCell.cell)]
      exact ih

/-- Two pieces of a triangle at an old vertex are joined there, and at the new vertex if both
contain it. -/
theorem surfaceJoined_of_eq_starParentCell {v : ℕ} (hvw : v ≠ w) {r : Finset ℕ}
    (hr : r ⊆ {v, w}) {t t' : SurfaceCell (A.starEdge p q w)}
    (h : t.starParentCell = t'.starParentCell) (hv : v ∈ t.cell) (hv' : v ∈ t'.cell) :
    SurfaceJoined (A.starEdge p q w) r t t' := by
  rcases eq_or_avoid hw he hpq t.mem_faces t'.mem_faces (congrArg SurfaceCell.cell h)
    t.card_starParent t'.card_starParent with h' | ⟨hwt, hwt', hav⟩
  · rw [SurfaceCell.ext_cell h']
    exact Relation.ReflTransGen.refl
  obtain ⟨hvp, hvq⟩ := hav v hv hv'
  have hsub : insert v {w} ⊆ t.cell ∩ t'.cell := by
    simp [insert_subset_iff, hv, hv', hwt, hwt']
  have hnot : ¬ {p, q} ⊆ ({v, w} : Finset ℕ) := fun h' => by
    rcases mem_insert.1 (h' (show p ∈ ({p, q} : Finset ℕ) by simp)) with h'' | h''
    exacts [hvp h''.symm, ne_new_left hw he (mem_singleton.1 h'')]
  have hpar : starParent p q w {v, w} = starParent p q w t.cell := by
    refine eq_of_subset_of_card_le (starParent_mono (hsub.trans inter_subset_left)) ?_
    have := t.card_eq
    rw [t.card_starParent, starParent, if_pos (by simp), card_union_of_disjoint
      (by simp [disjoint_insert_right, hvp.symm, hvq.symm, ne_new_left hw he,
        ne_new_right hw he]), card_pair hpq, card_erase_of_mem (by simp), card_pair hvw]
    omega
  refine Relation.ReflTransGen.single ⟨{v, w}, t.label, hr, hsub.trans inter_subset_left,
    hsub.trans inter_subset_right, by rw [card_pair hvw], ?_⟩
  rw [label_starEdge_eq hnot, hpar]
  exact t.starParentCell.label_eq

/-- Triangles are joined at an old vertex if those from which they are cut off are. -/
theorem surfaceJoined_of_starParentCell {v : ℕ} (hvw : v ≠ w) (hvV : v ∈ A.vertices)
    {t₁ t₂ : SurfaceCell A} (h : SurfaceJoined A {v} t₁ t₂) :
    ∀ t t' : SurfaceCell (A.starEdge p q w), v ∈ t.cell → v ∈ t'.cell → t.starParentCell = t₁ →
      t'.starParentCell = t₂ → SurfaceJoined (A.starEdge p q w) {v} t t' := by
  induction h with
  | refl =>
    exact fun t t' hv hv' h h' =>
      surfaceJoined_of_eq_starParentCell hw he hpq hvw (by simp) (h.trans h'.symm) hv hv'
  | @tail x y _ hxy ih =>
    intro t t' hv hv' ht ht'
    obtain ⟨f, σ, hvf, hfx, hfy, hfc, hfl⟩ := hxy
    obtain ⟨hvF, hvP⟩ := singleton_mem_faces_starEdge hw hpq hvV
    obtain ⟨f', hvf', hf', hff, hfc'⟩ := StratifiedComplex.exists_child hw hvF
      (StratifiedComplex.mem_faces.2 (show (A.label f).isSome by rw [hfl]; rfl))
      (hvP.symm ▸ hvf)
    obtain ⟨a, hfa, ha⟩ := x.exists_child hw hff (hf'.symm ▸ hfx)
    obtain ⟨b, hfb, hb⟩ := y.exists_child hw hff (hf'.symm ▸ hfy)
    have hva := hfa (singleton_subset_iff.1 hvf')
    have hvb := hfb (singleton_subset_iff.1 hvf')
    refine ((ih t a hv hva ht ha).tail ⟨f', σ, hvf', hfa, hfb, by omega, ?_⟩).trans
      (surfaceJoined_of_eq_starParentCell hw he hpq hvw (by simp) (hb.trans ht'.symm) hvb hv')
    rw [label_starEdge_eq (mem_faces_starEdge.1 hff).1, hf', hfl]

end DefectTQFT
