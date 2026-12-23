/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.EndCollar
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.Split

/-!
# The lines at the ends of decorated bordisms

At a point of an end a line of a decorated bordism has an edge, with the label of the point, and
its sheets are those at the point: a decoration numbers them as the marking of the end does.

## Main results

* `DefectTQFT.label_eq_of_end`: the edges at a point of an end carry its label;
* `DefectTQFT.exists_lineCell_of_lineEnd`: such an edge exists;
* `DefectTQFT.eq_of_joined_of_end`: joined triangles at a point belong to one sheet of the end.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex

variable {k : Type u} [Field k] {K : StratifiedComplex (trivialRTLabel k) 0}
  {M : StratifiedComplex (trivialRTLabel k) 1} {f : ℕ → ℕ} {κ : ℤˣ}
  (hcone : ∀ v ∈ M.vertices, EquivalentRel (M.link v).faces
    (K.link (f v), f) (M.endCone v κ, (· + 1)))
  {a : ℕ} {x : LineMultimodule k}

include hcone in
/-- The edges of lines at a point of an end have the label of the point. -/
theorem label_eq_of_end (ha : M.label {a} = some ⟨1, x⟩) (e : LineCell K) (hae : f a ∈ e.cell) :
    e.label = x := by
  have haV : a ∈ M.vertices := mem_faces.2 (by rw [ha]; rfl)
  obtain ⟨(Φ : (K.link (f a)).Iso (M.endCone a κ)), -⟩ := hcone a haV
  obtain ⟨u, hu⟩ : ∃ u, e.cell.erase (f a) = {u} :=
    card_eq_one.1 (by rw [card_erase_of_mem hae, show e.cell.card = 2 from e.card_eq])
  have hins : insert (f a) {u} = e.cell := by rw [← hu, insert_erase hae]
  have huf : ({u} : Finset ℕ) ∈ (K.link (f a)).faces := mem_faces_link.2
    ⟨hu ▸ notMem_erase _ _, singleton_nonempty u, hins ▸ e.mem_faces⟩
  have hul : (K.link (f a)).label {u} = some ⟨1, e.label⟩ := by
    rw [label_link_of_mem huf, hins]; exact e.label_eq
  obtain ⟨t, ht⟩ := Φ.exists_label_eq hul
  have htf : t ∈ (M.endCone a κ).faces := mem_faces.2 (by rw [ht]; rfl)
  obtain ⟨-, hnot, -⟩ := mem_faces_endCone.1 htf
  rw [label_endCone htf] at ht
  have hc := M.card_le ht
  rw [card_insert_of_notMem hnot] at hc
  rw [card_eq_zero.1 (show ((t.erase 0).image (· - 1)).card = 0 by
    simp only [Fin.isValue, Fin.val_one] at hc; omega), insert_empty_eq, ha, Option.some_inj] at ht
  exact (eq_of_heq (Sigma.ext_iff.1 ht).2).symm

include hcone in
/-- A point of an end is the end of an edge of its line. -/
theorem exists_lineCell_of_lineEnd (ha : M.label {a} = some ⟨1, x⟩) :
    ∃ e : LineCell K, f a ∈ e.cell := by
  have haV : a ∈ M.vertices := mem_faces.2 (by rw [ha]; rfl)
  obtain ⟨(Φ : (K.link (f a)).Iso (M.endCone a κ)), -⟩ := hcone a haV
  have h0 : (M.endCone a κ).label {0} = some ⟨1, x⟩ := by
    rw [label_endCone (mem_faces_endCone.2 ⟨singleton_nonempty 0, by simp,
      by rw [erase_singleton, image_empty, insert_empty_eq]; exact haV⟩)]
    simp [ha]
  obtain ⟨t, ht⟩ := Φ.symm.exists_label_eq h0
  have htf : t ∈ (K.link (f a)).faces := mem_faces.2 (by rw [ht]; rfl)
  obtain ⟨hat, hne, -⟩ := mem_faces_link.1 htf
  have hc := (K.link (f a)).card_le ht
  rw [label_link_of_mem htf] at ht
  refine ⟨LineCell.mk (insert (f a) t) x ht ?_, mem_insert_self _ _⟩
  rw [card_insert_of_notMem hat]
  have := hne.card_pos
  simp only [Fin.isValue, Fin.val_one] at hc
  omega

variable (hM : ∀ (a : ℕ) (σ : SurfaceLabel k), M.label {a} = some ⟨2, σ⟩ →
      ∃ w, w ≠ a ∧ M.label {a, w} = some ⟨2, σ⟩)
  {ν : ObjectMarking M} (c : GraphChoices K)
  (hturn : ∀ (e : LineCell K) (p : LineCell M) (v : ℕ)
      (t : {t : SurfaceCell K // e.cell ⊆ t.cell})
      (t₀ : {t : SurfaceCell M // p.cell ⊆ t.cell}) (t₁ : SurfaceCell K),
        p.cell.image f = {v} → v ∈ e.cell → SurfaceJoined K {v} t.1 t₁ →
        t₀.1.cell.image f ⊆ t₁.cell →
        (((finRotate _ ^ c.turn e v) ((c.marking e).number t)) : ℕ) = (ν p).number t₀)

include hcone hM hturn in
/-- At a point of an end the decoration numbers a sheet by the one of the end that it reaches. -/
theorem exists_turn_eq_of_end {p : LineCell M} (hp : p.cell = {a}) (e : LineCell K)
    (hae : f a ∈ e.cell) (t : {t : SurfaceCell K // e.cell ⊆ t.cell}) :
    ∃ (t₀ : {t : SurfaceCell M // p.cell ⊆ t.cell}) (t₁ : SurfaceCell K),
      SurfaceJoined K {f a} t.1 t₁ ∧ t₀.1.cell.image f ⊆ t₁.cell ∧
      (((finRotate _ ^ c.turn e (f a)) ((c.marking e).number t)) : ℕ) = (ν p).number t₀ := by
  obtain ⟨s, t₁, has, hj, hs⟩ := exists_surfaceJoined_of_end hcone hM
    (mem_vertices_of_mem p.mem_faces (hp ▸ mem_singleton_self a)) t.1 (t.2 hae)
  exact ⟨⟨s, hp ▸ singleton_subset_iff.2 has⟩, t₁, hj, hs,
    hturn e p _ t _ t₁ (by rw [hp, image_singleton]) hae hj hs⟩

include hcone hM hturn in
/-- Joined triangles at a point of an end reach one sheet of the end. -/
theorem eq_of_joined_of_end {p : LineCell M} (hp : p.cell = {a})
    {s s' : {t : SurfaceCell M // p.cell ⊆ t.cell}} {t₁ t₁' : SurfaceCell K}
    (hs : s.1.cell.image f ⊆ t₁.cell) (hs' : s'.1.cell.image f ⊆ t₁'.cell)
    (hj : SurfaceJoined K {f a} t₁ t₁') : s = s' := by
  have hpl : M.label {a} = some ⟨1, p.label⟩ := hp ▸ p.label_eq
  obtain ⟨e, hae⟩ := exists_lineCell_of_lineEnd hcone hpl
  have hsize : e.label.size = p.label.size := by rw [label_eq_of_end hcone hpl e hae]
  -- the sheet at the edge that is numbered as `s`
  set t := (c.marking e).number.symm ((finRotate _ ^ c.turn e (f a)).symm
    (Fin.cast hsize.symm ((ν p).number s))) with ht
  obtain ⟨s₀, t₀, hj₀, hs₀, hval⟩ := exists_turn_eq_of_end hcone hM c hturn hp e hae t
  have hts : (((finRotate _ ^ c.turn e (f a)) ((c.marking e).number t)) : ℕ) = (ν p).number s := by
    rw [ht, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  obtain rfl : s₀ = s := (ν p).number.injective (Fin.ext (hval.symm.trans hts))
  obtain rfl : t₀ = t₁ := (existsUnique_surfaceCell_of_end hcone s₀.1).unique hs₀ hs
  exact (ν p).number.injective (Fin.ext (hts.symm.trans
    (hturn e p _ t s' t₁' (by rw [hp, image_singleton]) hae (hj₀.trans hj) hs')))

end DefectTQFT

end
