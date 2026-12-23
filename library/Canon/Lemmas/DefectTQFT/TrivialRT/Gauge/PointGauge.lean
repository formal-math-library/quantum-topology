/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.PointLinks
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Vertices

/-!
# Two decorations at a point

Two decorations with one numbering of the sheets along the edges have the same contraction at
every point: their identifications with the sphere differ by a symmetry and their rotations by
the ones with which it moves the sheets, and the label is invariant.

## Main results

* `DefectTQFT.Decoration.pointWeight_eq`: the contraction at a point.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex

/-- Powers of the rotation at equal numbers agree, whatever name the size has. -/
theorem finRotate_pow_val_congr {n m : ℕ} (h : n = m) {a : ℕ} {i : Fin n} {j : Fin m}
    (hij : (i : ℕ) = j) : ((finRotate n ^ a) i : ℕ) = (finRotate m ^ a) j := by
  subst h
  rw [Fin.ext hij]

variable {k : Type u} [Field k] {K : StratifiedComplex (trivialRTLabel k) 0}
  {M N : StratifiedComplex (trivialRTLabel k) 1} {fi fo : ℕ → ℕ} {μ : ObjectMarking M}
  {ν : ObjectMarking N}

open Classical in
/-- The invariance of a label, as a finite sum. -/
theorem PointLabel.element_eq_sum (x : PointLabel k) (ε : ℤˣ) [Fintype (LineCell x.sphere)]
    [DecidableEq (LineCell x.sphere)] (Φ : x.sphere.Iso x.sphere)
    (π : LineCell x.sphere ≃ LineCell x.sphere) (r : LineCell x.sphere → ℕ)
    (hπ : ∀ p : LineCell x.sphere, Φ.MapsTo p.cell (π p).cell)
    (hr : ∀ p : LineCell x.sphere, p.label.IsSymmetry (r p))
    (hgerm : ∀ (p : LineCell x.sphere) (t : {t : SurfaceCell x.sphere // p.cell ⊆ t.cell})
      (t' : {t : SurfaceCell x.sphere // (π p).cell ⊆ t.cell}),
      (∃ u, p.cell = {u} ∧ Φ.GermMapsTo u t.1.cell t'.1.cell) →
        ((x.marking (π p)).number t' : ℕ) = ((finRotate _ ^ r p) ((x.marking p).number t) : ℕ))
    (y : PointColouring x.sphere) :
    x.element ε y = ∑ y₀ : PointColouring x.sphere, x.element ε y₀ * ∏ p,
      if IsEmitting ε p then p.label.rotationEntry (r p) (y (π p)) (y₀ p)
      else p.label.rotationEntry ((p.label.size - 1) * r p) (y₀ p) (y (π p)) := by
  rw [x.isInvariant ε Φ π r hπ hr hgerm y, finsum_eq_sum_of_fintype]
  exact sum_congr rfl fun y₀ _ => by rw [finprod_eq_prod_of_fintype]

namespace Decoration

/-- Two decorations with the same numberings along the edges have the same contraction at every
point. -/
theorem pointWeight_eq (d d' : Decoration K fi fo μ ν) (hm : d'.marking = d.marking)
    (x : ∀ i : Incidence K, Fin i.1.label.rank) (z : PointVertex K) :
    d'.1.pointWeight x z = d.1.pointWeight x z := by
  classical
  have := Fintype.ofFinite (LineCell z.1.2.sphere)
  set Φ := d.pointIso z
  set Φ' := d'.pointIso z
  set E := z.edgeEquiv Φ
  set E' := z.edgeEquiv Φ'
  rw [d.1.pointWeight_eq_sum x z E (z.mapsTo_edgeEquiv Φ) fun e he p q hp hq =>
      (existsUnique_mapsTo z Φ e he).unique hp hq,
    d'.1.pointWeight_eq_sum x z E' (z.mapsTo_edgeEquiv Φ') fun e he p q hp hq =>
      (existsUnique_mapsTo z Φ' e he).unique hp hq]
  let π := E.trans E'.symm
  have hEπ : ∀ p, E' (π p) = E p := fun p => E'.apply_symm_apply _
  have hlab : ∀ p, (E p).1.label = p.label := fun p => by
    obtain ⟨-, -, -, -, -, -, -, h, -⟩ := z.edgeEquiv_spec Φ p
    exact h
  have hlab' : ∀ p, (E' p).1.label = p.label := fun p => by
    obtain ⟨-, -, -, -, -, -, -, h, -⟩ := z.edgeEquiv_spec Φ' p
    exact h
  have hs : ∀ p : LineCell z.1.2.sphere, p.label.IsSymmetry (d.turn (E p).1 z.1.1) := fun p => by
    have h := d.turn_isSymmetry _ _ (E p).2
    rwa [hlab p] at h
  have hs' : ∀ p : LineCell z.1.2.sphere, p.label.IsSymmetry (d'.turn (E p).1 z.1.1) := fun p => by
    have h := d'.turn_isSymmetry _ _ (E p).2
    rwa [hlab p] at h
  let r : LineCell z.1.2.sphere → ℕ := fun p =>
    d'.turn (E p).1 z.1.1 + (p.label.size - 1) * d.turn (E p).1 z.1.1
  have hr : ∀ p : LineCell z.1.2.sphere, p.label.IsSymmetry (r p) :=
    fun p => (hs' p).add ((hs p).mul_left _)
  refine GraphChoices.pointWeight_eq_of_symmetry d.1 x d'.1 z E E' π hEπ r
    (z.1.2.element_eq_sum _ (z.1.2.sphereIso (Φ.symm.trans Φ')) π r (fun p => ?_) hr
      fun p t t' => ?_) hlab hlab' (z.isHead_iff Φ) hr hs hs' fun p => ?_
  · obtain ⟨u, u', hcell, huz, hp, hlu, hmap, -, -⟩ := z.edgeEquiv_spec Φ p
    have huV : u ∈ (K.link z.1.1).vertices := mem_faces.2 (by rw [hlu]; rfl)
    have h' := z.mapsTo_edgeEquiv Φ' (π p)
    rw [show z.edgeEquiv Φ' (π p) = E p from hEπ p, hcell,
      erase_insert (by simpa using huz.symm)] at h'
    refine z.1.2.mapsTo_sphereIso ?_
    rw [hp]
    exact (hmap.symm huV).trans h'
  · rintro ⟨v, hv, hgerm⟩
    rw [z.1.2.germMapsTo_sphereIso_iff] at hgerm
    obtain ⟨s, u, hcell, hmap, hsg⟩ := z.exists_sheet_of_arc Φ p t
    obtain ⟨s', u₂, hcell', hmap', hsg'⟩ := z.exists_sheet Φ' (π p)
      ⟨s.1, by rw [show z.edgeEquiv Φ' (π p) = E p from hEπ p]; exact s.2⟩
    rw [show z.edgeEquiv Φ' (π p) = E p from hEπ p] at hcell'
    obtain rfl : u₂ = u := by
      obtain ⟨w, hwz, hw, hwe, -, -⟩ := z.exists_far_end (E p).2
      have h₁ : ∀ a, (E p).1.cell = {z.1.1, a} → a = w := fun a ha => by
        have hm' : w ∈ ({z.1.1, a} : Finset ℕ) := ha ▸ hw.symm ▸ by simp
        simpa [hwz, eq_comm] using hm'
      rw [h₁ u₂ hcell', h₁ u hcell]
    have huV : u₂ ∈ (K.link z.1.1).vertices := by
      refine mem_faces_link.2 ⟨fun h => ?_, singleton_nonempty _, ?_⟩
      · have := (E p).1.card_eq
        rw [hcell, mem_singleton.1 h, insert_eq_of_mem (mem_singleton_self u₂),
          card_singleton] at this
        omega
      · rw [← hcell]
        exact (E p).1.mem_faces
    have hus : u₂ ∈ s.1.cell.erase z.1.1 := by
      refine mem_erase.2 ⟨fun h => ?_, s.2 (by rw [hcell]; simp)⟩
      have := (E p).1.card_eq
      rw [hcell, h, insert_eq_of_mem (mem_singleton_self _), card_singleton] at this
      omega
    have hzs : z.1.1 ∈ s.1.cell := s.2 (E p).2
    have hsF : s.1.cell.erase z.1.1 ∈ (K.link z.1.1).faces := by
      refine mem_faces_link.2 ⟨notMem_erase _ _, ⟨u₂, hus⟩, ?_⟩
      rw [insert_erase hzs]
      exact s.1.mem_faces
    have hsc : (s.1.cell.erase z.1.1).card = 2 := by
      have := s.1.card_eq; rw [card_erase_of_mem hzs]; omega
    have htc : t.1.cell.card = 2 := by have := t.1.card_eq; omega
    rw [hv] at hmap
    have hvt : v ∈ t.1.cell := t.2 (by rw [hv]; exact mem_singleton_self v)
    have hback := hsg.symm hmap hsF hsc hus htc hvt
    have hvV : v ∈ (z.1.2.linkModel (K.orient {z.1.1})).vertices := by
      obtain ⟨a, ha⟩ := exists_support_eq (P := K.link z.1.1) (s := {u₂}) huV
      have h := (Φ.toHomeomorph a).2.2.2.1
      rwa [hmap a ha] at h
    have htF : t.1.cell ∈ (z.1.2.linkModel (K.orient {z.1.1})).faces := by
      rw [PointLabel.faces_linkModel, mem_faces, t.1.label_eq]
      rfl
    have hcomp := hback.trans hvV (hmap.symm huV) hsg'
    obtain rfl : s' = t' := Subtype.ext (SurfaceCell.ext_cell
      (Iso.GermMapsTo.unique htF htc hvt hcomp hgerm))
    have h₁ := d.turn_point z (E p).1 p s t hcell (hv ▸ hmap) hsg
    have h₂ := d'.turn_point z (E p).1 (π p) s s' hcell hmap' hsg'
    rw [← h₂, hm]
    have hsize : p.label.size = (E p).1.label.size := by rw [hlab p]
    rw [finRotate_pow_val_congr hsize h₁.symm, ← Equiv.Perm.mul_apply]
    simp only [r, hsize, pow_add, finRotate_pow_pred_mul, inv_mul_cancel_right]
  · simp only [r, pow_add, finRotate_pow_pred_mul, inv_mul_cancel_right]

end Decoration

end DefectTQFT
