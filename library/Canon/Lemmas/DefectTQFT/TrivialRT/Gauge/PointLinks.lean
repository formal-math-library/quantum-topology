/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.EdgePath
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Germs
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.SphereSymmetry

/-!
# Edges and sheets at a point

An identification of the link of a point with the sphere of its label carries the edges of lines
at the point to the points of the sphere, arriving edges to points where the line arrives, and
the sheets at such an edge to the arcs at the point.

## Main definitions

* `DefectTQFT.PointVertex.edgeEquiv`: the edges at a point and the points of the sphere.

## Main results

* `DefectTQFT.PointVertex.isHead_iff`: the direction of the edge;
* `DefectTQFT.PointVertex.exists_sheet`, `DefectTQFT.PointVertex.exists_sheet_of_arc`: the sheets.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex GraphChoices

variable {k : Type u} [Field k] {K : StratifiedComplex (trivialRTLabel k) 0}

namespace PointVertex

variable (z : PointVertex K) (Φ : (K.link z.1.1).Iso (z.1.2.linkModel (K.orient {z.1.1})))

/-- The far end of an edge at a point, with its label and sign in the link. -/
theorem exists_far_end {e : LineCell K} (he : z.1.1 ∈ e.cell) :
    ∃ u, u ≠ z.1.1 ∧ e.cell = {z.1.1, u} ∧ e.cell.erase z.1.1 = {u} ∧
      (K.link z.1.1).label {u} = some ⟨1, e.label⟩ ∧
      (K.link z.1.1).orient {u} = K.orient e.cell * shuffleSign {u} {z.1.1} := by
  obtain ⟨u, hu⟩ : ∃ u, e.cell.erase z.1.1 = {u} :=
    card_eq_one.1 (by have := e.card_eq; rw [card_erase_of_mem he]; omega)
  have huz : u ≠ z.1.1 := fun h =>
    notMem_erase z.1.1 e.cell (by rw [hu, h]; exact mem_singleton_self _)
  have hcell : e.cell = {z.1.1, u} := by rw [← insert_erase he, hu]
  have hlab : (K.link z.1.1).label {u} = some ⟨1, e.label⟩ := by
    change (if z.1.1 ∈ ({u} : Finset ℕ) ∨ ({u} : Finset ℕ) = ∅ then none
      else K.label (insert z.1.1 {u})) = _
    rw [if_neg (not_or.2 ⟨by simpa using huz.symm, singleton_ne_empty u⟩), ← hcell, e.label_eq]
  refine ⟨u, huz, hcell, hu, hlab, ?_⟩
  rw [hcell]
  exact if_pos ⟨_, hlab, by simp⟩

/-- An edge at a point goes to a point of the sphere with the same label, in the same sense. -/
theorem exists_point {e : LineCell K} {u : ℕ} (hu : (K.link z.1.1).label {u} = some ⟨1, e.label⟩) :
    ∃ (p : LineCell z.1.2.sphere) (u' : ℕ), p.cell = {u'} ∧ p.label = e.label ∧
      Φ.MapsTo {u} p.cell ∧
      (K.link z.1.1).orient {u} = -K.orient {z.1.1} * z.1.2.sphere.orient p.cell := by
  obtain ⟨a, ha⟩ := exists_support_eq (P := K.link z.1.1) (s := {u})
    (mem_faces.2 (by rw [hu]; rfl))
  obtain ⟨v, u', hv, hu', hlv, hlu', ho⟩ := Φ.exists_top_vertex a
    (show (K.link z.1.1).labelAt a = some ⟨1, e.label⟩ by rw [labelAt, ha, hu]) rfl
  obtain rfl : v = u := by
    have h := congrFun (hv.symm.trans (eq_single_of_support_subset_singleton a ha.subset)) v
    by_contra hne
    simp [hne] at h
  have hp := z.1.2.label_eq_of_linkModel (K.orient {z.1.1}) (i := 1) (y := e.label) hlu'
  refine ⟨LineCell.mk {u'} e.label hp (by rw [card_singleton]), u', rfl, rfl, fun b hb => ?_, ?_⟩
  · obtain rfl : b = a := Subtype.ext
      ((eq_single_of_support_subset_singleton b hb.subset).trans
        (eq_single_of_support_subset_singleton a ha.subset).symm)
    have hu'v : u' ∈ (z.1.2.linkModel (K.orient {z.1.1})).vertexFinset :=
      subset_vertexFinset (s := {u'}) (mem_faces.2 (by rw [hlu']; rfl)) (mem_singleton_self u')
    ext w
    rw [mem_support, hu']
    refine ⟨fun h => mem_singleton.2 (by_contra fun hne => h.2 (Pi.single_eq_of_ne hne 1)),
      fun h => ?_⟩
    obtain rfl := mem_singleton.1 h
    exact ⟨hu'v, by simp⟩
  · rw [ho]
    exact z.1.2.orient_linkModel _ ⟨_, hp, by simp⟩

/-- The edges at a point go onto the points of the sphere. -/
theorem exists_edge (p : LineCell z.1.2.sphere) :
    ∃ e : LineCell K, z.1.1 ∈ e.cell ∧ Φ.MapsTo (e.cell.erase z.1.1) p.cell := by
  obtain ⟨u', hu'⟩ := card_eq_one.1 (show p.cell.card = 1 by have := p.card_eq; omega)
  have hlab : (z.1.2.linkModel (K.orient {z.1.1})).label {u'} = some ⟨1, p.label⟩ := by
    rw [PointLabel.label_linkModel, ← hu', p.label_eq]
    rfl
  obtain ⟨a, ha⟩ := exists_support_eq (P := z.1.2.linkModel (K.orient {z.1.1})) (s := {u'})
    (mem_faces.2 (by rw [hlab]; rfl))
  obtain ⟨v, u, hv, hu, -, hlu, -⟩ := Φ.symm.exists_top_vertex a
    (show (z.1.2.linkModel (K.orient {z.1.1})).labelAt a = some ⟨1, p.label⟩ by
      rw [labelAt, ha, hlab]) rfl
  change (if z.1.1 ∈ ({u} : Finset ℕ) ∨ ({u} : Finset ℕ) = ∅ then none
      else K.label (insert z.1.1 {u})) = _ at hlu
  split_ifs at hlu with h
  rw [not_or, mem_singleton] at h
  refine ⟨LineCell.mk _ p.label hlu (by rw [card_insert_of_notMem (by simpa using h.1)]; rfl),
    mem_insert_self _ _, fun b hb => ?_⟩
  rw [LineCell.cell_mk, erase_insert (by simpa using h.1)] at hb
  obtain rfl : b = Φ.symm.toHomeomorph a := Subtype.ext
    ((eq_single_of_support_subset_singleton b hb.subset).trans hu.symm)
  change (z.1.2.linkModel _).support (Φ.toHomeomorph (Φ.toHomeomorph.symm a)).1 = _
  rw [Homeomorph.apply_symm_apply, ha, hu']

/-- Two edges at a point do not go to one point of the sphere. -/
theorem edge_eq_of_mapsTo {e e' : LineCell K} (he : z.1.1 ∈ e.cell) (he' : z.1.1 ∈ e'.cell)
    {p : LineCell z.1.2.sphere} (h : Φ.MapsTo (e.cell.erase z.1.1) p.cell)
    (h' : Φ.MapsTo (e'.cell.erase z.1.1) p.cell) : e = e' := by
  obtain ⟨u, -, hcell, hu, hlab, -⟩ := z.exists_far_end he
  obtain ⟨u₂, -, hcell₂, hu₂, hlab₂, -⟩ := z.exists_far_end he'
  obtain ⟨v, hv⟩ := card_eq_one.1 (show p.cell.card = 1 by have := p.card_eq; omega)
  rw [hu, hv] at h
  rw [hu₂, hv] at h'
  obtain ⟨b, hb⟩ := exists_support_eq (P := K.link z.1.1) (s := {u₂})
    (mem_faces.2 (by rw [hlab₂]; rfl))
  obtain ⟨a, ha⟩ := exists_support_eq (P := K.link z.1.1) (s := {u})
    (mem_faces.2 (by rw [hlab]; rfl))
  have hab : a = b := Φ.toHomeomorph.injective
    (Subtype.ext ((h.apply_eq ha).trans (h'.apply_eq hb).symm))
  refine LineCell.ext_cell (hcell.trans ?_)
  subst hab
  rw [hcell₂, singleton_inj.1 (ha.symm.trans hb)]

/-- The edges of lines at a point as the points of the sphere. -/
def edgeEquiv : LineCell z.1.2.sphere ≃ {e : LineCell K // z.1.1 ∈ e.cell} :=
  (Equiv.ofBijective
    (fun e : {e : LineCell K // z.1.1 ∈ e.cell} =>
      (existsUnique_mapsTo z Φ e.1 e.2).exists.choose)
    ⟨fun e e' h => Subtype.ext (z.edge_eq_of_mapsTo Φ e.2 e'.2
      (existsUnique_mapsTo z Φ e.1 e.2).exists.choose_spec
      ((congrArg (fun p => Φ.MapsTo (e'.1.cell.erase z.1.1) p.cell) h).mpr
        (existsUnique_mapsTo z Φ e'.1 e'.2).exists.choose_spec)),
    fun p => by
      obtain ⟨e, he, hp⟩ := z.exists_edge Φ p
      exact ⟨⟨e, he⟩, (existsUnique_mapsTo z Φ e he).unique
        (existsUnique_mapsTo z Φ e he).exists.choose_spec hp⟩⟩).symm

/-- The edge of a point of the sphere goes to it. -/
theorem mapsTo_edgeEquiv (p : LineCell z.1.2.sphere) :
    Φ.MapsTo ((z.edgeEquiv Φ p).1.cell.erase z.1.1) p.cell := by
  have h := (existsUnique_mapsTo z Φ (z.edgeEquiv Φ p).1 (z.edgeEquiv Φ p).2).exists.choose_spec
  have hp := (z.edgeEquiv Φ).symm_apply_apply p
  change (existsUnique_mapsTo z Φ (z.edgeEquiv Φ p).1 (z.edgeEquiv Φ p).2).exists.choose = p at hp
  rwa [hp] at h

/-- The edge of a point of the sphere, its far end and the images of its germs. -/
theorem edgeEquiv_spec (p : LineCell z.1.2.sphere) :
    ∃ u u', (z.edgeEquiv Φ p).1.cell = {z.1.1, u} ∧ u ≠ z.1.1 ∧ p.cell = {u'} ∧
      (K.link z.1.1).label {u} = some ⟨1, p.label⟩ ∧
      Φ.MapsTo {u} {u'} ∧ (z.edgeEquiv Φ p).1.label = p.label ∧
      K.orient (z.edgeEquiv Φ p).1.cell * shuffleSign {u} {z.1.1} =
        -K.orient {z.1.1} * z.1.2.sphere.orient p.cell := by
  obtain ⟨u, huz, hcell, hu, hlab, ho⟩ := z.exists_far_end (z.edgeEquiv Φ p).2
  obtain ⟨q, u', hq, hql, hmap, ho'⟩ := z.exists_point Φ hlab
  obtain rfl : q = p := (existsUnique_mapsTo z Φ _ (z.edgeEquiv Φ p).2).unique
    (by rw [hu]; exact hmap) (z.mapsTo_edgeEquiv Φ p)
  exact ⟨u, u', hcell, huz, hq, by rw [hql]; exact hlab, hq ▸ hmap, hql.symm, ho.symm.trans ho'⟩

/-- An edge arrives at a point iff its line does not leave the sphere there. -/
theorem isHead_iff (p : LineCell z.1.2.sphere) :
    IsHead (z.edgeEquiv Φ p).1 z.1.1 ↔ ¬ IsEmitting (K.orient {z.1.1}) p := by
  obtain ⟨u, u', hcell, huz, -, -, -, -, ho⟩ := z.edgeEquiv_spec Φ p
  have hmax : (∀ w ∈ (z.edgeEquiv Φ p).1.cell, w ≤ z.1.1) ↔ u < z.1.1 := by
    rw [hcell]
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, le_refl, true_and]
    exact ⟨fun h => lt_of_le_of_ne h huz, le_of_lt⟩
  have hsign : shuffleSign {u} {z.1.1} = if u < z.1.1 then 1 else -1 := by
    rcases lt_or_gt_of_ne huz with h | h
    · rw [if_pos h]
      simp [shuffleSign, filter_singleton, Finset.product_eq_biUnion, h.not_gt]
    · rw [if_neg h.not_gt]
      simp [shuffleSign, filter_singleton, Finset.product_eq_biUnion, h]
  rw [hsign] at ho
  rw [IsHead, hmax, IsEmitting]
  simp only [(z.edgeEquiv Φ p).2, true_and]
  by_cases h : u < z.1.1 <;> simp only [h, if_true, if_false, mul_one, mul_neg_one] at ho <;>
    simp only [h, true_iff, false_iff] <;>
    rcases Int.units_eq_one_or (K.orient (z.edgeEquiv Φ p).1.cell) with h₁ | h₁ <;>
    rcases Int.units_eq_one_or (K.orient {z.1.1}) with h₂ | h₂ <;>
    rcases Int.units_eq_one_or (z.1.2.sphere.orient p.cell) with h₃ | h₃ <;>
    simp_all

/-- A sheet at an edge goes to an arc at the point of the edge. -/
theorem exists_sheet (p : LineCell z.1.2.sphere)
    (t : {t : SurfaceCell K // (z.edgeEquiv Φ p).1.cell ⊆ t.cell}) :
    ∃ (t₀ : {t : SurfaceCell z.1.2.sphere // p.cell ⊆ t.cell}) (u : ℕ),
      (z.edgeEquiv Φ p).1.cell = {z.1.1, u} ∧ Φ.MapsTo {u} p.cell ∧
      Φ.GermMapsTo u (t.1.cell.erase z.1.1) t₀.1.cell := by
  obtain ⟨u, u', hcell, huz, hp, -, hmap, -, -⟩ := z.edgeEquiv_spec Φ p
  have hzt : z.1.1 ∈ t.1.cell := t.2 (z.edgeEquiv Φ p).2
  have hut : u ∈ t.1.cell.erase z.1.1 := mem_erase.2 ⟨huz, t.2 (by simp [hcell])⟩
  have hlab : (K.link z.1.1).label (t.1.cell.erase z.1.1) = some ⟨2, t.1.label⟩ := by
    change (if z.1.1 ∈ t.1.cell.erase z.1.1 ∨ t.1.cell.erase z.1.1 = ∅ then none
      else K.label (insert z.1.1 (t.1.cell.erase z.1.1))) = _
    rw [if_neg (not_or.2 ⟨notMem_erase _ _, ne_empty_of_mem hut⟩), insert_erase hzt, t.1.label_eq]
  have hcard : (t.1.cell.erase z.1.1).card = 2 := by
    have := t.1.card_eq; rw [card_erase_of_mem hzt]; omega
  obtain ⟨s, hs, hu's, hls⟩ :=
    Φ.exists_germMapsTo hmap (mem_faces.2 (by rw [hlab]; rfl)) hcard hut
  have hS := z.1.2.label_eq_of_linkModel (K.orient {z.1.1}) (i := 2) (y := t.1.label)
    (hls.trans hlab)
  have hne : s ≠ {u'} := fun h => by
    rw [h, ← hp, p.label_eq] at hS
    exact absurd (Sigma.ext_iff.1 (Option.some.inj hS)).1 (by simp)
  have hsc : s.card + 1 = 3 := by
    have h₁ := z.1.2.sphere.card_le hS
    have h₂ : 1 < s.card := by
      by_contra h
      exact hne (eq_singleton_iff_unique_mem.2
        ⟨hu's, fun w hw => card_le_one.1 (not_lt.1 h) w hw u' hu's⟩)
    simp only [Fin.isValue, Fin.val_two] at h₁
    omega
  refine ⟨⟨SurfaceCell.mk s _ hS hsc, ?_⟩, u, hcell, hp ▸ hmap, hs⟩
  rw [SurfaceCell.cell_mk, hp, singleton_subset_iff]
  exact hu's

/-- Every arc at a point of the sphere comes from a sheet at the edge of the point. -/
theorem exists_sheet_of_arc (p : LineCell z.1.2.sphere)
    (t₀ : {t : SurfaceCell z.1.2.sphere // p.cell ⊆ t.cell}) :
    ∃ (t : {t : SurfaceCell K // (z.edgeEquiv Φ p).1.cell ⊆ t.cell}) (u : ℕ),
      (z.edgeEquiv Φ p).1.cell = {z.1.1, u} ∧ Φ.MapsTo {u} p.cell ∧
      Φ.GermMapsTo u (t.1.cell.erase z.1.1) t₀.1.cell := by
  obtain ⟨u, u', hcell, huz, hp, hlu, hmap, -, -⟩ := z.edgeEquiv_spec Φ p
  have huV : u ∈ (K.link z.1.1).vertices := mem_faces.2 (by rw [hlu]; rfl)
  have hu't : u' ∈ t₀.1.cell := t₀.2 (by rw [hp]; exact mem_singleton_self u')
  have hlab : (z.1.2.linkModel (K.orient {z.1.1})).label t₀.1.cell = some ⟨2, t₀.1.label⟩ := by
    rw [PointLabel.label_linkModel, t₀.1.label_eq]
    rfl
  have hcard : t₀.1.cell.card = 2 := by have := t₀.1.card_eq; omega
  obtain ⟨s, hs, hus, hls⟩ := Φ.symm.exists_germMapsTo (hmap.symm huV)
    (mem_faces.2 (by rw [hlab]; rfl)) hcard hu't
  have hls' : (K.link z.1.1).label s = some ⟨2, t₀.1.label⟩ := hls.trans hlab
  have hsc : s.card = 2 := by
    have h₁ := (K.link z.1.1).card_le hls'
    have h₂ : 1 < s.card := by
      by_contra h
      have hsu : s = {u} := eq_singleton_iff_unique_mem.2
        ⟨hus, fun w hw => card_le_one.1 (not_lt.1 h) w hw u hus⟩
      rw [hsu, hlu] at hls'
      exact absurd (Sigma.ext_iff.1 (Option.some.inj hls')).1 (by simp)
    simp only [Fin.isValue, Fin.val_two] at h₁
    omega
  change (if z.1.1 ∈ s ∨ s = ∅ then none else K.label (insert z.1.1 s)) = _ at hls'
  split_ifs at hls' with h
  rw [not_or] at h
  have hback := hs.symm (hmap.symm huV) (mem_faces.2 (by rw [hlab]; rfl)) hcard hu't hsc hus
  refine ⟨⟨SurfaceCell.mk (insert z.1.1 s) _ hls' (by rw [card_insert_of_notMem h.1, hsc]), ?_⟩,
    u, hcell, hp ▸ hmap, ?_⟩
  · rw [hcell, SurfaceCell.cell_mk]
    exact insert_subset_insert _ (singleton_subset_iff.2 hus)
  · rw [SurfaceCell.cell_mk, erase_insert h.1]
    exact hback

end PointVertex

end DefectTQFT
