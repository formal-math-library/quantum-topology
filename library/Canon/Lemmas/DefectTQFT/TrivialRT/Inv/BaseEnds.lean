/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Sites
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.Facets
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.Net

/-!
# The data that marked and coloured ends give to a bordism

An edge of an incoming end carries the basis vector of its colour and one of an outgoing end the
copairing vector; a point carries the index of its colour and the numbering of its marking.  The
choices that fit with these data are the decorations of the bordism.

## Main definitions

* `DefectTQFT.bordismEnds W μ ν a b`: the data.

## Main results

* `DefectTQFT.isFitting_bordismEnds`: a decoration fits with them;
* `DefectTQFT.exists_decoration_of_isFitting`: choices that fit with them form a decoration.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex

variable {k : Type u} [Field k] {M N : DefectObj (trivialRTData k)} (W : Prebordism M N)
  (μ : ObjectMarking M.complex) (ν : ObjectMarking N.complex)

open Classical in
/-- The data that coloured and marked ends give to the simplices in them. -/
def bordismEnds (a : ObjectColouring M.complex) (b : ObjectColouring N.complex) : NetEnds k where
  faces := (faceFinset W.complex).filter fun s =>
    s ∈ (·.image W.inMap) '' M.complex.faces ∪ (·.image W.outMap) '' N.complex.faces
  letter σ s :=
    if h : ∃ p : SurfaceCell M.complex, p.cell.image W.inMap = s ∧ p.label = σ then
      σ.vec (a.1 h.choose)
    else if h : ∃ p : SurfaceCell N.complex, p.cell.image W.outMap = s ∧ p.label = σ then
      σ.copairingVec (b.1 h.choose)
    else 1
  point v :=
    if h : ∃ p : LineCell M.complex, p.cell.image W.inMap = {v} then a.2 h.choose
    else if h : ∃ p : LineCell N.complex, p.cell.image W.outMap = {v} then b.2 h.choose
    else 0
  number v s :=
    if h : ∃ q : (Σ p : LineCell M.complex, {t : SurfaceCell M.complex // p.cell ⊆ t.cell}),
        q.1.cell.image W.inMap = {v} ∧ q.2.1.cell.image W.inMap = s then
      (μ h.choose.1).number h.choose.2
    else if h : ∃ q : (Σ p : LineCell N.complex, {t : SurfaceCell N.complex // p.cell ⊆ t.cell}),
        q.1.cell.image W.outMap = {v} ∧ q.2.1.cell.image W.outMap = s then
      (ν h.choose.1).number h.choose.2
    else 0

/-- Faces with one image under a map that is injective on the vertices are equal. -/
theorem eq_of_image_eq_of_injOn {c : ℕ} {O : StratifiedComplex (trivialRTLabel k) c} {f : ℕ → ℕ}
    (hf : Set.InjOn f O.vertices) {s t : Finset ℕ} (hs : s ∈ O.faces) (ht : t ∈ O.faces)
    (h : s.image f = t.image f) : s = t := by
  have key : ∀ {s t : Finset ℕ}, s ∈ O.faces → t ∈ O.faces → s.image f = t.image f → s ⊆ t := by
    intro s t hs ht h x hx
    obtain ⟨y, hy, hyx⟩ := mem_image.1 (h ▸ mem_image_of_mem f hx)
    exact hf (mem_vertices_of_mem ht hy) (mem_vertices_of_mem hs hx) hyx ▸ hy
  exact (key hs ht h).antisymm (key ht hs h.symm)

variable {W μ ν} {a : ObjectColouring M.complex} {b : ObjectColouring N.complex}

/-- A simplex is not in both ends. -/
theorem image_inMap_ne_image_outMap (hW : W.IsDecorated) {s t : Finset ℕ}
    (hs : s ∈ M.complex.faces) (ht : t ∈ N.complex.faces) :
    s.image W.inMap ≠ t.image W.outMap := fun h => by
  obtain ⟨x, hx⟩ := nonempty_of_mem_faces hs
  obtain ⟨y, hy, hyx⟩ := mem_image.1 (h ▸ mem_image_of_mem W.inMap hx)
  exact Set.disjoint_left.1 hW.disjoint_ends ⟨x, mem_vertices_of_mem hs hx, rfl⟩
    ⟨y, mem_vertices_of_mem ht hy, hyx⟩

section

variable (μ ν) (hW : W.IsDecorated)
include hW

/-- The element on an edge of the incoming end. -/
theorem bordismEnds_letter_in (p : SurfaceCell M.complex) :
    (bordismEnds W μ ν a b).letter p.label (p.cell.image W.inMap) = p.label.vec (a.1 p) := by
  have h : ∃ q : SurfaceCell M.complex,
      q.cell.image W.inMap = p.cell.image W.inMap ∧ q.label = p.label := ⟨p, rfl, rfl⟩
  have he : h.choose = p := SurfaceCell.ext_cell (eq_of_image_eq_of_injOn hW.injOn_in
    (SurfaceCell.mem_faces _) (SurfaceCell.mem_faces _) h.choose_spec.1)
  simp only [bordismEnds]
  rw [dif_pos h]
  generalize h.choose = q at he
  subst he
  rfl

/-- The element on an edge of the outgoing end. -/
theorem bordismEnds_letter_out (p : SurfaceCell N.complex) :
    (bordismEnds W μ ν a b).letter p.label (p.cell.image W.outMap) =
      p.label.copairingVec (b.1 p) := by
  have h : ∃ q : SurfaceCell N.complex,
      q.cell.image W.outMap = p.cell.image W.outMap ∧ q.label = p.label := ⟨p, rfl, rfl⟩
  have hn : ¬ ∃ q : SurfaceCell M.complex,
      q.cell.image W.inMap = p.cell.image W.outMap ∧ q.label = p.label := fun ⟨q, hq, _⟩ =>
    image_inMap_ne_image_outMap hW q.mem_faces p.mem_faces hq
  have he : h.choose = p := SurfaceCell.ext_cell (eq_of_image_eq_of_injOn hW.injOn_out
    (SurfaceCell.mem_faces _) (SurfaceCell.mem_faces _) h.choose_spec.1)
  simp only [bordismEnds]
  rw [dif_neg hn, dif_pos h]
  generalize h.choose = q at he
  subst he
  rfl

/-- The index at a point of the incoming end. -/
theorem bordismEnds_point_in (p : LineCell M.complex) {v : ℕ}
    (hp : p.cell.image W.inMap = {v}) : (bordismEnds W μ ν a b).point v = a.2 p := by
  have h : ∃ q : LineCell M.complex, q.cell.image W.inMap = {v} := ⟨p, hp⟩
  have he : h.choose = p := LineCell.ext_cell (eq_of_image_eq_of_injOn hW.injOn_in
    (LineCell.mem_faces _) (LineCell.mem_faces _) (h.choose_spec.trans hp.symm))
  simp only [bordismEnds]
  rw [dif_pos h]
  generalize h.choose = q at he
  subst he
  rfl

/-- The index at a point of the outgoing end. -/
theorem bordismEnds_point_out (p : LineCell N.complex) {v : ℕ}
    (hp : p.cell.image W.outMap = {v}) : (bordismEnds W μ ν a b).point v = b.2 p := by
  have h : ∃ q : LineCell N.complex, q.cell.image W.outMap = {v} := ⟨p, hp⟩
  have hn : ¬ ∃ q : LineCell M.complex, q.cell.image W.inMap = {v} := fun ⟨q, hq⟩ =>
    image_inMap_ne_image_outMap hW q.mem_faces p.mem_faces (hq.trans hp.symm)
  have he : h.choose = p := LineCell.ext_cell (eq_of_image_eq_of_injOn hW.injOn_out
    (LineCell.mem_faces _) (LineCell.mem_faces _) (h.choose_spec.trans hp.symm))
  simp only [bordismEnds]
  rw [dif_neg hn, dif_pos h]
  generalize h.choose = q at he
  subst he
  rfl

/-- The number of a segment at a point of the incoming end. -/
theorem bordismEnds_number_in (p : LineCell M.complex)
    (t : {t : SurfaceCell M.complex // p.cell ⊆ t.cell}) {v : ℕ}
    (hp : p.cell.image W.inMap = {v}) :
    (bordismEnds W μ ν a b).number v (t.1.cell.image W.inMap) = (μ p).number t := by
  have h : ∃ q : (Σ p : LineCell M.complex, {t : SurfaceCell M.complex // p.cell ⊆ t.cell}),
      q.1.cell.image W.inMap = {v} ∧ q.2.1.cell.image W.inMap = t.1.cell.image W.inMap :=
    ⟨⟨p, t⟩, hp, rfl⟩
  have he : h.choose.1 = p := LineCell.ext_cell (eq_of_image_eq_of_injOn hW.injOn_in
    (LineCell.mem_faces _) (LineCell.mem_faces _) (h.choose_spec.1.trans hp.symm))
  have ht : h.choose.2.1 = t.1 := SurfaceCell.ext_cell (eq_of_image_eq_of_injOn hW.injOn_in
    (SurfaceCell.mem_faces _) (SurfaceCell.mem_faces _) h.choose_spec.2)
  simp only [bordismEnds]
  rw [dif_pos h]
  generalize h.choose = q at he ht
  obtain ⟨p', t'⟩ := q
  subst he
  obtain rfl := Subtype.ext ht
  rfl

/-- The number of a segment at a point of the outgoing end. -/
theorem bordismEnds_number_out (p : LineCell N.complex)
    (t : {t : SurfaceCell N.complex // p.cell ⊆ t.cell}) {v : ℕ}
    (hp : p.cell.image W.outMap = {v}) :
    (bordismEnds W μ ν a b).number v (t.1.cell.image W.outMap) = (ν p).number t := by
  have h : ∃ q : (Σ p : LineCell N.complex, {t : SurfaceCell N.complex // p.cell ⊆ t.cell}),
      q.1.cell.image W.outMap = {v} ∧ q.2.1.cell.image W.outMap = t.1.cell.image W.outMap :=
    ⟨⟨p, t⟩, hp, rfl⟩
  have hn : ¬ ∃ q : (Σ p : LineCell M.complex, {t : SurfaceCell M.complex // p.cell ⊆ t.cell}),
      q.1.cell.image W.inMap = {v} ∧ q.2.1.cell.image W.inMap = t.1.cell.image W.outMap :=
    fun ⟨q, hq, _⟩ => image_inMap_ne_image_outMap hW q.1.mem_faces p.mem_faces (hq.trans hp.symm)
  have he : h.choose.1 = p := LineCell.ext_cell (eq_of_image_eq_of_injOn hW.injOn_out
    (LineCell.mem_faces _) (LineCell.mem_faces _) (h.choose_spec.1.trans hp.symm))
  have ht : h.choose.2.1 = t.1 := SurfaceCell.ext_cell (eq_of_image_eq_of_injOn hW.injOn_out
    (SurfaceCell.mem_faces _) (SurfaceCell.mem_faces _) h.choose_spec.2)
  simp only [bordismEnds]
  rw [dif_neg hn, dif_pos h]
  generalize h.choose = q at he ht
  obtain ⟨p', t'⟩ := q
  subst he
  obtain rfl := Subtype.ext ht
  rfl

end

variable (hW : W.IsDecorated)
  (hfac : W.complex.HasFacets
    ((·.image W.inMap) '' M.complex.faces ∪ (·.image W.outMap) '' N.complex.faces))

include hfac in
/-- The simplices at the ends. -/
theorem mem_bordismEnds_faces {s : Finset ℕ} :
    s ∈ (bordismEnds W μ ν a b).faces ↔
      s ∈ (·.image W.inMap) '' M.complex.faces ∪ (·.image W.outMap) '' N.complex.faces := by
  simp only [bordismEnds, mem_filter]
  exact and_iff_right_of_imp fun h => mem_faceFinset.2 (hfac.subset h)

include hW in
/-- A segment of an end in a triangle at an end of an edge of a line is an edge of the end at a
point of a line. -/
theorem exists_cells_of_end {O : DefectObj (trivialRTData k)} {f : ℕ → ℕ}
    (hf : Set.InjOn f O.complex.vertices)
    (hlab : ∀ s ∈ O.complex.faces, W.complex.label (s.image f) = O.complex.label s)
    (e : LineCell W.complex) {v a : ℕ} (hv : v ∈ e.cell) (ha : a ∈ O.complex.vertices)
    (hav : f a = v) {s₀ : Finset ℕ} (hs₀ : s₀ ∈ O.complex.faces) (hc : (s₀.image f).card = 2)
    (hvs : v ∈ s₀.image f) (t₁ : SurfaceCell W.complex) (ht₁ : s₀.image f ⊆ t₁.cell) :
    ∃ (p : LineCell O.complex) (t₀ : {t : SurfaceCell O.complex // p.cell ⊆ t.cell}),
      p.cell.image f = {v} ∧ t₀.1.cell = s₀ := by
  obtain ⟨p, hp⟩ := Prebordism.IsDecorated.exists_lineCell_of_end hW hlab e hv ha hav
  obtain ⟨y, hy⟩ : ∃ y, O.complex.label s₀ = some y := Option.isSome_iff_exists.1 hs₀
  have hc₀ : s₀.card = 2 := by
    rwa [card_image_of_injOn fun x hx y hy => hf (mem_vertices_of_mem hs₀ hx)
      (mem_vertices_of_mem hs₀ hy)] at hc
  have h2 : 2 ≤ (y.1 : ℕ) := by
    have := O.complex.card_le hy
    omega
  have hy' : O.complex.label s₀ = some ⟨2, t₁.label⟩ := by
    rcases hW.frontier t₁.label_eq ht₁ ((hlab s₀ hs₀).trans hy) with h | h
    · rw [hy, h]
      rfl
    · exact absurd (Fin.lt_def.1 h) (by simp only [Fin.isValue, Fin.val_two]; omega)
  refine ⟨p, ⟨SurfaceCell.mk s₀ _ hy' (by rw [hc₀]), ?_⟩, by rw [hp, image_singleton, hav], rfl⟩
  obtain ⟨x, hx, hxv⟩ := mem_image.1 hvs
  change p.cell ⊆ s₀
  rw [hp, singleton_subset_iff, hf ha (mem_vertices_of_mem hs₀ hx) (hav.trans hxv.symm)]
  exact hx

include hW hfac

/-- A decoration fits with the ends. -/
theorem isFitting_bordismEnds (d : Decoration W.complex W.inMap W.outMap μ ν) :
    GraphChoices.IsFitting d.1 (bordismEnds W μ ν a b) where
  isSymmetry := d.turn_isSymmetry
  anchor_mem := d.anchor_mem
  turn_line v x hx hv e e' t t' he he' hj :=
    d.turn_line hx (fun h => hv ((mem_bordismEnds_faces hfac).2 (.inl h)))
      (fun h => hv ((mem_bordismEnds_faces hfac).2 (.inr h))) e e' t t' he he' hj
  turn_end e v t t₁ s hv hvE hj hsE hc hvs hs := by
    rcases (mem_bordismEnds_faces hfac).1 hvE with hi | ho
    · obtain ⟨x, hx, hxv⟩ := singleton_mem_image_faces_iff.1 hi
      rcases (mem_bordismEnds_faces hfac).1 hsE with ⟨s₀, hs₀, rfl⟩ | ⟨s₀, hs₀, rfl⟩
      · obtain ⟨p, t₀, hp, ht₀⟩ :=
          exists_cells_of_end hW hW.injOn_in hW.label_in e hv hx hxv hs₀ hc hvs t₁ hs
        simp only [← ht₀]
        rw [bordismEnds_number_in μ ν hW p t₀ hp]
        exact d.turn_in e p t t₀ t₁ hp hv hj (ht₀ ▸ hs)
      · obtain ⟨y, hy, hyv⟩ := mem_image.1 hvs
        exact absurd ⟨y, mem_vertices_of_mem hs₀ hy, hyv⟩
          (Set.disjoint_left.1 hW.disjoint_ends ⟨x, hx, hxv⟩)
    · obtain ⟨x, hx, hxv⟩ := singleton_mem_image_faces_iff.1 ho
      rcases (mem_bordismEnds_faces hfac).1 hsE with ⟨s₀, hs₀, rfl⟩ | ⟨s₀, hs₀, rfl⟩
      · obtain ⟨y, hy, hyv⟩ := mem_image.1 hvs
        exact absurd ⟨x, hx, hxv⟩
          (Set.disjoint_left.1 hW.disjoint_ends ⟨y, mem_vertices_of_mem hs₀ hy, hyv⟩)
      · obtain ⟨p, t₀, hp, ht₀⟩ :=
          exists_cells_of_end hW hW.injOn_out hW.label_out e hv hx hxv hs₀ hc hvs t₁ hs
        simp only [← ht₀]
        rw [bordismEnds_number_out μ ν hW p t₀ hp]
        exact d.turn_out e p t t₀ t₁ hp hv hj (ht₀ ▸ hs)
  turn_point := d.2.2.2.2.2.2

/-- Choices that fit with the ends form a decoration. -/
theorem exists_decoration_of_isFitting {c : GraphChoices W.complex}
    (hc : c.IsFitting (bordismEnds W μ ν a b)) :
    ∃ d : Decoration W.complex W.inMap W.outMap μ ν, d.1 = c := by
  refine ⟨⟨c, hc.isSymmetry, hc.anchor_mem, fun v x hx hi ho e e' t t' he he' hj =>
    hc.turn_line v x hx (fun h => ((mem_bordismEnds_faces hfac).1 h).elim hi ho)
      e e' t t' he he' hj, fun e p v t t₀ t₁ hp he hj ht₀ => ?_,
    fun e p v t t₀ t₁ hp he hj ht₀ => ?_, hc.turn_point⟩, rfl⟩
  · have hmem := fun s hs => (mem_bordismEnds_faces (μ := μ) (ν := ν) (a := a) (b := b) hfac).2
      (.inl ⟨s, hs, rfl⟩)
    rw [← bordismEnds_number_in (a := a) (b := b) μ ν hW p t₀ hp]
    refine hc.turn_end e v t t₁ _ he (hp ▸ hmem _ p.mem_faces) hj (hmem _ t₀.1.mem_faces) ?_
      (image_subset_image t₀.2 (hp ▸ mem_singleton_self v)) ht₀
    rw [card_image_of_injOn fun x hx y hy => hW.injOn_in
      (mem_vertices_of_mem t₀.1.mem_faces hx) (mem_vertices_of_mem t₀.1.mem_faces hy)]
    simpa using t₀.1.card_eq
  · have hmem := fun s hs => (mem_bordismEnds_faces (μ := μ) (ν := ν) (a := a) (b := b) hfac).2
      (.inr ⟨s, hs, rfl⟩)
    rw [← bordismEnds_number_out (a := a) (b := b) μ ν hW p t₀ hp]
    refine hc.turn_end e v t t₁ _ he (hp ▸ hmem _ p.mem_faces) hj (hmem _ t₀.1.mem_faces) ?_
      (image_subset_image t₀.2 (hp ▸ mem_singleton_self v)) ht₀
    rw [card_image_of_injOn fun x hx y hy => hW.injOn_out
      (mem_vertices_of_mem t₀.1.mem_faces hx) (mem_vertices_of_mem t₀.1.mem_faces hy)]
    simpa using t₀.1.card_eq

end DefectTQFT

end
