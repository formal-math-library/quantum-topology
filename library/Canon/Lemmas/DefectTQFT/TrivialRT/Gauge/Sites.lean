/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.TrivialRT.DefectData
import Canon.Lemmas.DefectTQFT.Bord.Frontier
import Canon.Lemmas.DefectTQFT.Bord.Validity
import Canon.Lemmas.DefectTQFT.TrivialRT.Congr
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Expansion

/-!
# Where the ends of edges of lines lie

In a decorated bordism an end of an edge of a line is a vertex inside a line, a point, or a
point of one of the two ends, and at a point the identification of the link sends the edge to
one point of the sphere.

## Main results

* `DefectTQFT.Prebordism.IsDecorated.frontier`: decorated bordisms satisfy the frontier condition;
* `DefectTQFT.existsUnique_mapsTo`: an edge at a point goes to one point of the sphere;
* `DefectTQFT.Prebordism.IsDecorated.isContractedOnce`: each end of an edge is contracted once.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex

namespace Prebordism

variable {n : ℕ} {D : DefectData.{u} n} {M N : DefectObj D} {W : Prebordism M N}

/-- The bordism with the data and properties of a decorated one. -/
def IsDecorated.bordism (hW : W.IsDecorated) : DefectBordism M N where
  complex := W.complex
  inMap := W.inMap
  outMap := W.outMap
  injOn_in := hW.injOn_in
  injOn_out := hW.injOn_out
  label_in := hW.label_in
  label_out := hW.label_out
  disjoint_ends := hW.disjoint_ends
  isModelled := hW.isModelled
  cone_in := hW.cone_in
  cone_out := hW.cone_out

/-- Decorated bordisms satisfy the frontier condition. -/
theorem IsDecorated.frontier (hW : W.IsDecorated) : W.complex.Frontier :=
  hW.bordism.frontier

end Prebordism

variable {k : Type u} [Field k]

/-- The labels of the sphere that is the link of a point. -/
theorem PointLabel.label_linkModel (x : PointLabel k) (ε : ℤˣ) (s : Finset ℕ) :
    (x.linkModel ε).label s =
      (x.sphere.label s).map fun y => ⟨y.1, higherLabel y.1 y.2⟩ := by
  unfold PointLabel.linkModel
  split_ifs <;> rfl

/-- An edge of a line at a point goes to exactly one point of the sphere of its label. -/
theorem existsUnique_mapsTo {K : StratifiedComplex (trivialRTLabel k) 0} (z : PointVertex K)
    (Φ : (K.link z.1.1).Iso (z.1.2.linkModel (K.orient {z.1.1}))) (e : LineCell K)
    (he : z.1.1 ∈ e.cell) :
    ∃! p : LineCell z.1.2.sphere, Φ.MapsTo (e.cell.erase z.1.1) p.cell := by
  obtain ⟨u, hu⟩ : ∃ u, e.cell.erase z.1.1 = {u} :=
    card_eq_one.1 (by have := e.card_eq; rw [card_erase_of_mem he]; omega)
  have hlab : (K.link z.1.1).label {u} = some ⟨1, e.label⟩ := by
    rw [← hu]
    change (if z.1.1 ∈ e.cell.erase z.1.1 ∨ e.cell.erase z.1.1 = ∅ then none
      else K.label (insert z.1.1 (e.cell.erase z.1.1))) = _
    rw [if_neg (not_or.2 ⟨notMem_erase _ _, hu ▸ singleton_ne_empty u⟩), insert_erase he,
      e.label_eq]
  obtain ⟨a, ha⟩ := exists_support_eq (P := K.link z.1.1) (s := {u})
    (mem_faces.2 (by rw [hlab]; rfl))
  have himg : (z.1.2.linkModel (K.orient {z.1.1})).label
      ((z.1.2.linkModel (K.orient {z.1.1})).support (Φ.toHomeomorph a).1) = some ⟨1, e.label⟩ :=
    (Φ.labelAt_eq a).trans ((congrArg (K.link z.1.1).label ha).trans hlab)
  rw [PointLabel.label_linkModel, Option.map_eq_some_iff] at himg
  obtain ⟨⟨i, y⟩, hy, hiy⟩ := himg
  obtain rfl : i = 1 := (Sigma.ext_iff.1 hiy).1
  have hcard := z.1.2.sphere.card_le hy
  have hne := nonempty_of_mem_faces (P := z.1.2.sphere) (mem_faces.2 (by rw [hy]; rfl))
  have hp : ((z.1.2.linkModel (K.orient {z.1.1})).support (Φ.toHomeomorph a).1).card + 1 = 2 := by
    have := hne.card_pos
    simp only [Fin.isValue, Fin.val_one] at hcard
    omega
  refine ⟨LineCell.mk _ y hy hp, fun b hb => ?_, fun q hq => LineCell.ext_cell ?_⟩
  · rw [hu] at hb
    obtain rfl : b = a := Subtype.ext
      ((eq_single_of_support_subset_singleton b hb.le).trans
        (eq_single_of_support_subset_singleton a ha.le).symm)
    rfl
  · rw [hu] at hq
    exact (hq a ha).symm

/-- A vertex is the image of a simplex iff it is that of a vertex. -/
theorem singleton_mem_image_faces_iff {O : StratifiedComplex (trivialRTLabel k) 1} {f : ℕ → ℕ}
    {v : ℕ} :
    {v} ∈ (·.image f) '' O.faces ↔ ∃ a ∈ O.vertices, f a = v := by
  refine ⟨fun ⟨s, hs, hsv⟩ => ?_, fun ⟨a, ha, hav⟩ => ⟨{a}, ha, hav ▸ image_singleton f a⟩⟩
  obtain ⟨a, ha⟩ := nonempty_of_mem_faces hs
  exact ⟨a, mem_vertices_of_mem hs ha,
    mem_singleton.1 ((hsv : s.image f = {v}) ▸ mem_image_of_mem f ha)⟩

namespace Prebordism.IsDecorated

variable {M N : DefectObj (trivialRTData k)} {W : Prebordism M N}

/-- A vertex of an end on an edge of a line is a point of the end. -/
theorem exists_lineCell_of_end {O : StratifiedComplex (trivialRTLabel k) 1} {f : ℕ → ℕ}
    (hW : W.IsDecorated) (hlab : ∀ s ∈ O.faces, W.complex.label (s.image f) = O.label s)
    (e : LineCell W.complex) {v a : ℕ} (hv : v ∈ e.cell) (ha : a ∈ O.vertices) (hav : f a = v) :
    ∃ p : LineCell O, p.cell = {a} := by
  obtain ⟨y, hy⟩ : ∃ y, O.label {a} = some y := Option.isSome_iff_exists.1 ha
  have hyK : W.complex.label {v} = some y := by
    rw [← hav, ← image_singleton f a, hlab {a} ha, hy]
  have hi : y.1 = 1 := by
    have h1 := O.card_le hy
    rw [card_singleton] at h1
    rcases hW.frontier e.label_eq (singleton_subset_iff.2 hv) hyK with h | h
    · rw [h]
    · exact absurd (Fin.lt_def.1 h) (by simp only [Fin.isValue, Fin.val_one]; omega)
  obtain ⟨i, y⟩ := y
  obtain rfl : i = 1 := hi
  exact ⟨LineCell.mk {a} y hy (by rw [card_singleton]), rfl⟩

/-- In a decorated bordism each end of an edge of a line is contracted at exactly one place. -/
theorem isContractedOnce (hW : W.IsDecorated) (c : GraphChoices W.complex) :
    c.IsContractedOnce W.inMap W.outMap M.complex N.complex := by
  have noEnd : ∀ {v : ℕ} {x : PointLabel k}, W.complex.label {v} = some ⟨0, x⟩ →
      ∀ (O : StratifiedComplex (trivialRTLabel k) 1) (f : ℕ → ℕ),
        (∀ s ∈ O.faces, W.complex.label (s.image f) = O.label s) →
        ∀ p : LineCell O, p.cell.image f ≠ {v} := by
    intro v x hx O f hlab p hp
    have h := hlab p.cell p.mem_faces
    rw [hp, hx, p.label_eq] at h
    exact absurd (Sigma.ext_iff.1 (Option.some.inj h)).1 (by simp)
  have inj : ∀ {O : StratifiedComplex (trivialRTLabel k) 1} {f : ℕ → ℕ},
      Set.InjOn f O.vertices → ∀ {p q : LineCell O}, p.cell.image f = q.cell.image f → p = q := by
    intro O f hf p q h
    obtain ⟨a, ha⟩ := card_eq_one.1 (by simpa using p.card_eq)
    obtain ⟨b, hb⟩ := card_eq_one.1 (by simpa using q.card_eq)
    rw [ha, hb, image_singleton, image_singleton, singleton_inj] at h
    refine LineCell.ext_cell (ha.trans ((congrArg _ (hf ?_ ?_ h)).trans hb.symm))
    · exact mem_vertices_of_mem p.mem_faces (by simp [ha])
    · exact mem_vertices_of_mem q.mem_faces (by simp [hb])
  have disj : ∀ (p : LineCell M.complex) (q : LineCell N.complex),
      p.cell.image W.inMap ≠ q.cell.image W.outMap := by
    intro p q h
    obtain ⟨a, ha⟩ := card_eq_one.1 (by simpa using p.card_eq)
    obtain ⟨b, hb⟩ := card_eq_one.1 (by simpa using q.card_eq)
    rw [ha, hb, image_singleton, image_singleton, singleton_inj] at h
    exact Set.disjoint_left.1 hW.disjoint_ends
      ⟨a, mem_vertices_of_mem p.mem_faces (by simp [ha]), h⟩
      ⟨b, mem_vertices_of_mem q.mem_faces (by simp [hb]), rfl⟩
  refine ⟨fun p p' h => ?_, fun ⟨e, v, hv⟩ => ?_⟩
  · have hv := congrArg (fun i : Incidence W.complex => i.2.1) h
    have he := congrArg Sigma.fst h
    rcases p with ⟨z, q, hq⟩ | ⟨z, q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ <;>
      rcases p' with ⟨z', q', hq'⟩ | ⟨z', q', hq'⟩ | ⟨q', hq'⟩ | ⟨q', hq'⟩ <;>
      simp only [GraphChoices.siteIncidence] at hv he h
    · obtain rfl : z = z' := Subtype.ext (Prod.ext hv (by
        have := z.2.1
        rw [hv, z'.2.1] at this
        exact (eq_of_heq (Sigma.ext_iff.1 (Option.some.inj this)).2).symm))
      subst he
      rfl
    · exact absurd (Sigma.ext_iff.1 (Option.some.inj
        ((hv ▸ z.2.1).symm.trans z'.2))).1 (by simp)
    · exact absurd ⟨q'.1.cell, q'.1.mem_faces, hq'.trans (congrArg _ hv.symm)⟩ z.2.2.1
    · exact absurd ⟨q'.1.cell, q'.1.mem_faces, hq'.trans (congrArg _ hv.symm)⟩ z.2.2.2
    · exact absurd (Sigma.ext_iff.1 (Option.some.inj
        ((hv ▸ z.2).symm.trans z'.2.1))).1 (by simp)
    · obtain rfl : z = z' := Subtype.ext (Prod.ext hv (by
        have := z.2
        rw [hv, z'.2] at this
        exact (eq_of_heq (Sigma.ext_iff.1 (Option.some.inj this)).2).symm))
      obtain ⟨e, p⟩ := q
      obtain ⟨e', p'⟩ := q'
      obtain rfl : e = e' := he
      obtain rfl := (existsUnique_mapsTo z (c.pointIso z) e hq.1).unique hq.2 hq'.2
      rfl
    · exact absurd hq' (hv ▸ noEnd z.2 _ _ hW.label_in q'.1)
    · exact absurd hq' (hv ▸ noEnd z.2 _ _ hW.label_out q'.1)
    · exact absurd ⟨q.1.cell, q.1.mem_faces, hq.trans (congrArg _ hv)⟩ z'.2.2.1
    · exact absurd hq (hv.symm ▸ noEnd z'.2 _ _ hW.label_in q.1)
    · obtain ⟨p, i⟩ := q
      obtain ⟨p', i'⟩ := q'
      obtain rfl : i = i' := h
      obtain rfl := inj hW.injOn_in (hq.trans hq'.symm)
      rfl
    · exact absurd (hq.trans ((congrArg _ hv).trans hq'.symm)) (disj q.1 q'.1)
    · exact absurd ⟨q.1.cell, q.1.mem_faces, hq.trans (congrArg _ hv)⟩ z'.2.2.2
    · exact absurd hq (hv.symm ▸ noEnd z'.2 _ _ hW.label_out q.1)
    · exact absurd (hq'.trans ((congrArg _ hv.symm).trans hq.symm)) (disj q'.1 q.1)
    · obtain ⟨p, i⟩ := q
      obtain ⟨p', i'⟩ := q'
      obtain rfl : i = i' := h
      obtain rfl := inj hW.injOn_out (hq.trans hq'.symm)
      rfl
  · by_cases hi : {v} ∈ (·.image W.inMap) '' M.complex.faces
    · obtain ⟨a, ha, hav⟩ := singleton_mem_image_faces_iff.1 hi
      obtain ⟨p, hp⟩ := exists_lineCell_of_end hW hW.label_in e hv ha hav
      exact ⟨.inr (.inr (.inl ⟨(p, ⟨e, v, hv⟩), by rw [hp, image_singleton, hav]⟩)), rfl⟩
    by_cases ho : {v} ∈ (·.image W.outMap) '' N.complex.faces
    · obtain ⟨a, ha, hav⟩ := singleton_mem_image_faces_iff.1 ho
      obtain ⟨p, hp⟩ := exists_lineCell_of_end hW hW.label_out e hv ha hav
      exact ⟨.inr (.inr (.inr ⟨(p, ⟨e, v, hv⟩), by rw [hp, image_singleton, hav]⟩)), rfl⟩
    obtain ⟨⟨i, y⟩, hy⟩ : ∃ y, W.complex.label {v} = some y := Option.isSome_iff_exists.1
      (mem_vertices_of_mem e.mem_faces hv)
    rcases hW.frontier e.label_eq (singleton_subset_iff.2 hv) hy with h | h
    · obtain rfl : i = 1 := (Sigma.ext_iff.1 h).1
      exact ⟨.inl ⟨⟨(v, y), hy, hi, ho⟩, e, hv⟩, rfl⟩
    · have h' : (i : ℕ) < 1 := Fin.lt_def.1 h
      obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 h')
      obtain ⟨p, hp, -⟩ := existsUnique_mapsTo ⟨(v, y), hy⟩ (c.pointIso ⟨(v, y), hy⟩) e hv
      exact ⟨.inr (.inl ⟨⟨(v, y), hy⟩, (e, p), hv, hp⟩), rfl⟩

end Prebordism.IsDecorated

end DefectTQFT
