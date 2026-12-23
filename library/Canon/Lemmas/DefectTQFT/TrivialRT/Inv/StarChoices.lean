/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.PointLinks
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.Starred
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarLinks
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarSheets

/-!
# Choices along the starring of an edge

Choices that fit together pass to the starred complex and back.  The pieces of an edge of a line
take its numbering, with no rotation at the new vertex; downwards an edge takes the numbering of
one piece, and the rotations at the new vertex compare it with the other.

## Main results

* `DefectTQFT.GraphChoices.IsFitting.exists_starEdge`;
* `DefectTQFT.GraphChoices.IsFitting.exists_of_starEdge`.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex

theorem val_finRotate_pow_congr {n n' : ℕ} (h : n' = n) {i' : Fin n'} {i : Fin n}
    (hi : (i' : ℕ) = i) (r : ℕ) :
    (((finRotate n' ^ r) i') : ℕ) = (finRotate n ^ r) i := by
  subst h
  rw [Fin.ext hi]

/-- If two rotations lead to one number, one number is a rotation of the other. -/
theorem val_eq_of_finRotate_pow_eq {n n' : ℕ} (h : n' = n) {i' : Fin n'} {i : Fin n} {a b : ℕ}
    (hab : (((finRotate n' ^ a) i') : ℕ) = (finRotate n ^ b) i) :
    (i' : ℕ) = (finRotate n ^ ((n - 1) * a + b)) i := by
  subst h
  rw [pow_add, Equiv.Perm.mul_apply, ← Fin.ext hab, finRotate_pow_pred_mul, Equiv.Perm.inv_def,
    Equiv.symm_apply_apply]

theorem exists_erase_eq_singleton {s : Finset ℕ} {v : ℕ} (hv : v ∈ s) (hs : s.card = 2) :
    ∃ a, a ≠ v ∧ s = {v, a} ∧ s.erase v = {a} := by
  obtain ⟨a, ha⟩ := card_eq_one.1 (show (s.erase v).card = 1 by rw [card_erase_of_mem hv, hs])
  exact ⟨a, ne_of_mem_erase (ha.symm ▸ mem_singleton_self a), by rw [← insert_erase hv, ha], ha⟩

variable {k : Type u} [Field k]

/-- A composite into the sphere of a point, whose sign is only equal. -/
theorem PointLabel.exists_comp_iso {P P' : StratifiedComplex (trivialRTLabel k) 1}
    {x : PointLabel k} {ε ε' : ℤˣ} (h : ε = ε') (Ψ : P'.Iso P) (Φ : P.Iso (x.linkModel ε)) :
    ∃ Φ' : P'.Iso (x.linkModel ε'),
      ∀ y, (Φ'.toHomeomorph y).1 = (Φ.toHomeomorph (Ψ.toHomeomorph y)).1 := by
  subst h
  exact ⟨Ψ.trans Φ, fun _ => rfl⟩

namespace GraphChoices

section SiteKey

variable {K : StratifiedComplex (trivialRTLabel k) 0} (c : GraphChoices K)

theorem siteKey_eq_of_mapsTo (z : PointVertex K) {e : LineCell K} (he : z.1.1 ∈ e.cell)
    (r : LineCell z.1.2.sphere) (hr : (c.pointIso z).MapsTo (e.cell.erase z.1.1) r.cell) :
    c.siteKey e z.1.1 = r.cell := by
  rw [siteKey, dif_pos ⟨⟨z, r⟩, rfl, hr⟩]
  generalize_proofs h
  have hs := h.choose_spec
  revert hs
  generalize h.choose = q
  obtain ⟨z₂, r₂⟩ := q
  rintro ⟨h1, h2⟩
  obtain rfl : z₂ = z := by
    refine Subtype.ext (Prod.ext h1 ?_)
    have h3 := z₂.2
    rw [h1, z.2, Option.some_inj] at h3
    exact eq_of_heq (Sigma.ext_iff.1 h3.symm).2
  exact congrArg LineCell.cell ((existsUnique_mapsTo z₂ _ e he).unique h2 hr)

theorem siteKey_eq_empty {v : ℕ} (h : ∀ z : PointVertex K, z.1.1 ≠ v) (e : LineCell K) :
    c.siteKey e v = ∅ :=
  dif_neg fun ⟨q, hq, _⟩ => h q.1 hq

end SiteKey

variable {A : StratifiedComplex (trivialRTLabel k) 0} {p q w : ℕ}

/-- The identifications at points of the starred complex are those of the complex after the
isomorphisms of the links. -/
def PointsFollow (c : GraphChoices A) (c' : GraphChoices (A.starEdge p q w)) : Prop :=
  ∀ (x : ℕ × PointLabel k) (hz : A.label {x.1} = some ⟨0, x.2⟩)
    (hz' : (A.starEdge p q w).label {x.1} = some ⟨0, x.2⟩),
    ∃ Ψ : ((A.starEdge p q w).link x.1).Iso (A.link x.1),
      (∀ y, (A.link x.1).support (Ψ.toHomeomorph y).1 =
        (starParent p q w (insert x.1 (((A.starEdge p q w).link x.1).support y.1))).erase x.1) ∧
      ∀ y, ((c'.pointIso ⟨x, hz'⟩).toHomeomorph y).1 =
        ((c.pointIso ⟨x, hz⟩).toHomeomorph (Ψ.toHomeomorph y)).1

section Lemmas

variable (hw : w ∉ A.vertices) (he : {p, q} ∈ A.faces) (hpq : p ≠ q)
include hw he hpq

omit hw he in
theorem label_starEdge_new : (A.starEdge p q w).label {w} = A.label {p, q} := by
  rw [label_starEdge_eq (not_pair_subset_singleton hpq w), starParent,
    if_pos (mem_singleton_self w),
    erase_singleton, Finset.empty_union]

omit hw he in
/-- A point of the starred complex is an old vertex. -/
theorem ne_new_of_pointVertex (z : PointVertex (A.starEdge p q w)) :
    z.1.1 ≠ w ∧ A.label {z.1.1} = some ⟨0, z.1.2⟩ := by
  have hne : z.1.1 ≠ w := fun h => by
    have h1 : A.label {p, q} = some ⟨0, z.1.2⟩ := ((label_starEdge_new hpq).symm.trans
      (congrArg (fun b => (A.starEdge p q w).label {b}) h.symm)).trans z.2
    have h2 := A.card_le h1
    rw [card_pair hpq] at h2
    simp at h2
  exact ⟨hne, (label_starEdge_singleton hpq hne).symm.trans z.2⟩

omit he in
theorem orient_starEdge_point {x : ℕ × PointLabel k} (hz : A.label {x.1} = some ⟨0, x.2⟩) :
    (A.starEdge p q w).orient {x.1} = A.orient {x.1} := by
  have hne : x.1 ≠ w := fun h => hw (h ▸ StratifiedComplex.mem_faces.2 (by rw [hz]; rfl))
  exact orient_starEdge_of_notMem ⟨_, (label_starEdge_singleton hpq hne).trans hz, by simp⟩
    (by simpa using hne.symm)

variable {c : GraphChoices A} {c' : GraphChoices (A.starEdge p q w)}

omit hw he hpq in
/-- An edge and a sheet at a point go where those go from which they are cut off. -/
theorem PointsFollow.mapsTo_germ_iff (h : PointsFollow c c') {x : ℕ × PointLabel k}
    {hz : A.label {x.1} = some ⟨0, x.2⟩}
    {hz' : (A.starEdge p q w).label {x.1} = some ⟨0, x.2⟩} {e : LineCell (A.starEdge p q w)}
    {a a' : ℕ} (hcell : e.cell = {x.1, a'}) (hpar : e.starParentCell.cell = {x.1, a}) :
    (∀ r, (c.pointIso ⟨x, hz⟩).MapsTo {a} r ↔ (c'.pointIso ⟨x, hz'⟩).MapsTo {a'} r) ∧
      ∀ {r : ℕ}, (c.pointIso ⟨x, hz⟩).MapsTo {a} {r} →
        ∀ t : {t : SurfaceCell (A.starEdge p q w) // e.cell ⊆ t.cell}, ∀ t₀,
          (c.pointIso ⟨x, hz⟩).GermMapsTo a (t.1.starParentCell.cell.erase x.1) t₀ ↔
            (c'.pointIso ⟨x, hz'⟩).GermMapsTo a' (t.1.cell.erase x.1) t₀ := by
  obtain ⟨Ψ, hΨ, hΦ⟩ := h x hz hz'
  have hne : ∀ {s : Finset ℕ} {b : ℕ}, s = {x.1, b} → s.card = 2 → b ≠ x.1 := fun hs hc hb => by
    subst hs hb
    simp at hc
  have ha' := hne hcell e.card_eq
  have ha := hne hpar e.starParentCell.card_eq
  have hmap : ∀ {s s' : Finset ℕ}, x.1 ∉ s' → s = (starParent p q w (insert x.1 s')).erase x.1 →
      Ψ.MapsTo s' s := fun {s s'} _ hs y hy => by rw [hΨ, hy, hs]
  have hΨu : Ψ.MapsTo {a'} {a} := hmap (by simpa using ha'.symm) (by
    rw [← hcell, show starParent p q w e.cell = {x.1, a} from hpar,
      erase_insert (by simpa using ha.symm)])
  have hu' : a' ∈ ((A.starEdge p q w).link x.1).vertices :=
    mem_faces_link.2 ⟨by simpa using ha'.symm, singleton_nonempty _, hcell ▸ e.mem_faces⟩
  obtain ⟨h1, h2⟩ := mapsTo_germ_iff_of_comp (Φ := c.pointIso ⟨x, hz⟩) (Φ' := c'.pointIso ⟨x, hz'⟩)
    (fun y => by rw [PointLabel.support_linkModel, PointLabel.support_linkModel]) hΦ hu' hΨu
  refine ⟨h1, fun {r} hr t t₀ => h2 hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ t₀⟩
  all_goals
    have hxt : x.1 ∈ t.1.cell := t.2 (hcell ▸ mem_insert_self _ _)
    have hxp : x.1 ∈ t.1.starParentCell.cell :=
      starParent_mono t.2 (hpar.symm ▸ mem_insert_self _ _ : x.1 ∈ e.starParentCell.cell)
  · refine mem_faces_link.2 ⟨notMem_erase _ _, card_pos.1 ?_, ?_⟩
    · rw [card_erase_of_mem hxp]; have := t.1.starParentCell.card_eq; omega
    · rw [insert_erase hxp]; exact t.1.starParentCell.mem_faces
  · rw [card_erase_of_mem hxp]; have := t.1.starParentCell.card_eq; omega
  · exact mem_erase.2 ⟨ha, starParent_mono t.2
      (show a ∈ e.starParentCell.cell by simp [hpar])⟩
  · refine mem_faces_link.2 ⟨notMem_erase _ _, card_pos.1 ?_, ?_⟩
    · rw [card_erase_of_mem hxt]; have := t.1.card_eq; omega
    · rw [insert_erase hxt]; exact t.1.mem_faces
  · rw [card_erase_of_mem hxt]; have := t.1.card_eq; omega
  · exact mem_erase.2 ⟨ha', t.2 (by simp [hcell])⟩
  · exact hmap (notMem_erase _ _) (by rw [insert_erase hxt]; rfl)

omit hw he in
/-- An edge of a line meets an old point as the edge from which it is cut off. -/
theorem PointsFollow.siteKey_eq (h : PointsFollow c c') {e : LineCell (A.starEdge p q w)} {v : ℕ}
    (hv : v ∈ e.cell) (hvw : v ≠ w) : c'.siteKey e v = c.siteKey e.starParentCell v := by
  by_cases hz : ∃ z : PointVertex A, z.1.1 = v
  · obtain ⟨z, rfl⟩ := hz
    have hz' : (A.starEdge p q w).label {z.1.1} = some ⟨0, z.1.2⟩ :=
      (label_starEdge_singleton hpq hvw).trans z.2
    have hvp : z.1.1 ∈ e.starParentCell.cell := mem_starParent_of_mem hv hvw
    obtain ⟨r, hr, -⟩ := existsUnique_mapsTo z (c.pointIso z) e.starParentCell hvp
    obtain ⟨a, -, hpar, hpar'⟩ :=
      exists_erase_eq_singleton hvp e.starParentCell.card_eq
    obtain ⟨a', -, hcell, hcell'⟩ := exists_erase_eq_singleton hv e.card_eq
    have h1 := ((h.mapsTo_germ_iff (hz := z.2) (hz' := hz') hcell hpar).1 r.cell).1
      (by rw [← hpar']; exact hr)
    rw [c.siteKey_eq_of_mapsTo z hvp r hr,
      c'.siteKey_eq_of_mapsTo ⟨z.1, hz'⟩ hv r (by rw [hcell']; exact h1)]
  · rw [c.siteKey_eq_empty (fun z hz' => hz ⟨z, hz'⟩),
      c'.siteKey_eq_empty fun z hz' => hz ⟨⟨z.1, (ne_new_of_pointVertex hpq z).2⟩, hz'⟩]

omit hw he hpq in
/-- Numberings that differ by a rotation which the rotations at `v` undo lead to one numbering
there. -/
theorem number_turn_eq {e : LineCell (A.starEdge p q w)} {v r : ℕ}
    (hr : ∀ (t : {t : SurfaceCell A // e.starParentCell.cell ⊆ t.cell})
      (t' : {t : SurfaceCell (A.starEdge p q w) // e.cell ⊆ t.cell}),
        t.1.cell = starParent p q w t'.1.cell →
          ((c'.marking e).number t' : ℕ) =
            ((finRotate _ ^ r) ((c.marking e.starParentCell).number t)))
    (hv : finRotate e.starParentCell.label.size ^ (c'.turn e v + r) =
      finRotate e.starParentCell.label.size ^ c.turn e.starParentCell v)
    (t : {t : SurfaceCell (A.starEdge p q w) // e.cell ⊆ t.cell}) :
    (((finRotate _ ^ c'.turn e v) ((c'.marking e).number t)) : ℕ) =
      (finRotate _ ^ c.turn e.starParentCell v)
        ((c.marking e.starParentCell).number ⟨t.1.starParentCell, starParent_mono t.2⟩) := by
  rw [← hv, pow_add, Equiv.Perm.mul_apply]
  exact val_finRotate_pow_congr rfl (hr ⟨t.1.starParentCell, starParent_mono t.2⟩ t rfl) _

variable {E E' : NetEnds k} (hE : NetEnds.IsStarred A p q w E E')
include hE

omit he in
theorem singleton_mem_starred_iff {v : ℕ} (hv : v ∈ A.vertices) :
    {v} ∈ E'.faces ↔ {v} ∈ E.faces := by
  obtain ⟨hf, hpar⟩ := singleton_mem_faces_starEdge hw hpq hv
  rw [hE.mem_faces, hpar]
  exact and_iff_right hf

omit he hE in
/-- Triangles at the vertices inside surfaces pass to the starred complex. -/
theorem exists_anchor_starEdge (hA : A.HasFacets ↑E.faces) {a : SurfaceVertex A → SurfaceCell A}
    (ha : ∀ z, z.1.1 ∈ (a z).cell ∧ (a z).label = z.1.2) :
    ∃ a' : SurfaceVertex (A.starEdge p q w) → SurfaceCell (A.starEdge p q w),
      (∀ z, z.1.1 ∈ (a' z).cell ∧ (a' z).label = z.1.2) ∧
      ∀ (z : SurfaceVertex A) (z' : SurfaceVertex (A.starEdge p q w)), z'.1 = z.1 →
        (a z).cell = starParent p q w (a' z').cell := by
  suffices ∀ z' : SurfaceVertex (A.starEdge p q w), ∃ s : SurfaceCell (A.starEdge p q w),
      (z'.1.1 ∈ s.cell ∧ s.label = z'.1.2) ∧
      ∀ z : SurfaceVertex A, z'.1 = z.1 → (a z).cell = starParent p q w s.cell by
    choose a' h1 h2 using this
    exact ⟨a', h1, fun z z' h => h2 z' z h⟩
  intro z'
  have hf : {z'.1.1} ∈ (A.starEdge p q w).faces :=
    StratifiedComplex.mem_faces.2 (by rw [z'.2]; rfl)
  by_cases hvw : z'.1.1 = w
  · have hlab : A.label {p, q} = some ⟨2, z'.1.2⟩ := ((label_starEdge_new hpq).symm.trans
      (congrArg (fun b => (A.starEdge p q w).label {b}) hvw.symm)).trans z'.2
    obtain ⟨b, hb⟩ : ∃ b, A.IsCoface {p, q} b := by
      by_cases hin : {p, q} ∈ E.faces
      · obtain ⟨b, hb⟩ := hA.exists_one _ hin _ hlab (card_pair hpq)
        exact ⟨b, (hb b).2 rfl⟩
      · obtain ⟨b, _, -, hb, -⟩ := hA.exists_two _ hin _ hlab (card_pair hpq)
        exact ⟨b, (hb b).2 (.inl rfl)⟩
    obtain ⟨s, hs, hst⟩ := (SurfaceCell.mk (insert b {p, q}) z'.1.2 (hb.2.trans hlab)
      (by rw [card_insert_of_notMem hb.1, card_pair hpq])).exists_child hw hf (by
        rw [hvw, starParent, if_pos (mem_singleton_self w), erase_singleton, Finset.empty_union,
          SurfaceCell.cell_mk]
        exact subset_insert _ _)
    refine ⟨s, ⟨singleton_subset_iff.1 hs, congrArg SurfaceCell.label hst⟩, fun z hz => ?_⟩
    exact absurd (StratifiedComplex.mem_faces.2 (by rw [z.2]; rfl) : z.1.1 ∈ A.vertices)
      (by rw [← hz, hvw]; exact hw)
  · have hlab := (label_starEdge_singleton hpq hvw).symm.trans z'.2
    obtain ⟨s, hs, hst⟩ := (a ⟨z'.1, hlab⟩).exists_child hw hf (by
      rw [starParent_of_notMem (by simpa using Ne.symm hvw)]
      exact singleton_subset_iff.2 (ha _).1)
    refine ⟨s, ⟨singleton_subset_iff.1 hs, ?_⟩, fun z hz => ?_⟩
    · exact (congrArg SurfaceCell.label hst).trans (ha ⟨z'.1, hlab⟩).2
    · obtain rfl : z = ⟨z'.1, hlab⟩ := Subtype.ext hz.symm
      exact (congrArg SurfaceCell.cell hst).symm

omit he hE in
/-- Triangles at the vertices inside surfaces come from the starred complex. -/
theorem exists_anchor_of_starEdge
    {a' : SurfaceVertex (A.starEdge p q w) → SurfaceCell (A.starEdge p q w)}
    (ha' : ∀ z, z.1.1 ∈ (a' z).cell ∧ (a' z).label = z.1.2) :
    ∃ a : SurfaceVertex A → SurfaceCell A, (∀ z, z.1.1 ∈ (a z).cell ∧ (a z).label = z.1.2) ∧
      ∀ (z : SurfaceVertex A) (z' : SurfaceVertex (A.starEdge p q w)), z'.1 = z.1 →
        (a z).cell = starParent p q w (a' z').cell := by
  have hne : ∀ z : SurfaceVertex A, z.1.1 ≠ w := fun z h =>
    hw (h ▸ StratifiedComplex.mem_faces.2 (by rw [z.2]; rfl))
  have hlab : ∀ z : SurfaceVertex A, (A.starEdge p q w).label {z.1.1} = some ⟨2, z.1.2⟩ :=
    fun z => (label_starEdge_singleton hpq (hne z)).trans z.2
  refine ⟨fun z => (a' ⟨z.1, hlab z⟩).starParentCell, fun z => ⟨?_, (ha' ⟨z.1, hlab z⟩).2⟩,
    fun z z' h => ?_⟩
  · exact mem_starParent_of_mem (ha' ⟨z.1, hlab z⟩).1 (hne z)
  · obtain rfl : z' = ⟨z.1, hlab z⟩ := Subtype.ext h
    rfl

omit hw he hpq in
/-- A segment of the ends on a triangle of a surface is cut off from a segment. -/
theorem card_starParent_of_mem_ends (hA : A.HasFacets ↑E.faces) {s : Finset ℕ}
    (hs : s ∈ E'.faces) (hc : s.card = 2) {t : SurfaceCell (A.starEdge p q w)}
    (hst : s ⊆ t.cell) : (starParent p q w s).card = 2 := by
  obtain ⟨hsf, hsE⟩ := (hE.mem_faces s).1 hs
  obtain ⟨hn, hsA⟩ := mem_faces_starEdge.1 hsf
  have h1 := card_le_card_starParent (w := w) hn
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (StratifiedComplex.mem_faces.1 hsA)
  have h2 := hA.card_le _ hsE x hx
  rcases hA.frontier t.starParentCell.label_eq (starParent_mono hst) hx with h | h
  · rw [h] at h2
    simp only [Fin.isValue, Fin.val_two] at h2
    omega
  · have := Fin.lt_def.1 h
    simp only [Fin.isValue, Fin.val_two] at this
    omega

end Lemmas

variable {E E' : NetEnds k}

/-- Choices that fit together go to the starred complex. -/
theorem IsFitting.exists_starEdge (hA : A.HasFacets ↑E.faces) (hpq : p ≠ q) (hw : w ∉ A.vertices)
    (he : {p, q} ∈ A.faces) (hE : NetEnds.IsStarred A p q w E E') {c : GraphChoices A}
    (hc : c.IsFitting E) :
    ∃ c' : GraphChoices (A.starEdge p q w), c'.IsFitting E' ∧
      ∀ a' : SurfaceVertex (A.starEdge p q w) → SurfaceCell (A.starEdge p q w),
        (∀ z, z.1.1 ∈ (a' z).cell ∧ (a' z).label = z.1.2) →
        ∃ a : SurfaceVertex A → SurfaceCell A,
          (∀ z, z.1.1 ∈ (a z).cell ∧ (a z).label = z.1.2) ∧
          GraphChoices.IsStarred (c.1, c.2.1, a, c.2.2.2)
            (c'.1, c'.2.1, a', c'.2.2.2) := by
  choose m hm using fun e : LineCell (A.starEdge p q w) =>
    Marking.exists_starEdge hw he hpq e (c.marking e.starParentCell)
  obtain ⟨a₀, ha₀, -⟩ := exists_anchor_starEdge hw hpq hA (a := c.anchor) hc.anchor_mem
  have hpt : ∀ z : PointVertex (A.starEdge p q w),
      ∃ (Φ' : ((A.starEdge p q w).link z.1.1).Iso
          (z.1.2.linkModel ((A.starEdge p q w).orient {z.1.1})))
        (Ψ : ((A.starEdge p q w).link z.1.1).Iso (A.link z.1.1)),
        (∀ y, (A.link z.1.1).support (Ψ.toHomeomorph y).1 = (starParent p q w
          (insert z.1.1 (((A.starEdge p q w).link z.1.1).support y.1))).erase z.1.1) ∧
        ∀ y, (Φ'.toHomeomorph y).1 = ((c.pointIso ⟨z.1, (ne_new_of_pointVertex hpq z).2⟩
          ).toHomeomorph (Ψ.toHomeomorph y)).1 := fun z => by
    obtain ⟨hne, hlab⟩ := ne_new_of_pointVertex hpq z
    obtain ⟨Ψ, hΨ⟩ := exists_linkIso_starEdge (A := A) hpq hw he hne
    obtain ⟨Φ', hΦ'⟩ := PointLabel.exists_comp_iso (orient_starEdge_point hw hpq hlab).symm Ψ
      (c.pointIso ⟨z.1, hlab⟩)
    exact ⟨Φ', Ψ, hΨ, hΦ'⟩
  choose Φ' Ψ hΨ hΦ' using hpt
  let c' : GraphChoices (A.starEdge p q w) :=
    (m, fun e v => if v = w then 0 else c.turn e.starParentCell v, a₀, Φ')
  have hfollow : PointsFollow c c' := fun x _ hz' =>
    ⟨Ψ ⟨x, hz'⟩, hΨ ⟨x, hz'⟩, hΦ' ⟨x, hz'⟩⟩
  have hnum : ∀ (e : LineCell (A.starEdge p q w))
      (t : {t : SurfaceCell A // e.starParentCell.cell ⊆ t.cell})
      (t' : {t : SurfaceCell (A.starEdge p q w) // e.cell ⊆ t.cell}),
      t.1.cell = starParent p q w t'.1.cell → ((c'.marking e).number t' : ℕ) =
        ((finRotate _ ^ 0) ((c.marking e.starParentCell).number t)) := fun e t t' h => by
    obtain rfl : t = e.starSheetsEquiv hw he hpq t' := Subtype.ext (SurfaceCell.ext_cell h)
    rw [pow_zero, Equiv.Perm.one_apply]
    exact congrArg Fin.val (hm e t')
  have hturn : ∀ (e : LineCell (A.starEdge p q w)) {v}, v ≠ w →
      c'.turn e v + 0 = c.turn e.starParentCell v := fun e v hv => if_neg hv
  have hkey : ∀ (e : LineCell (A.starEdge p q w)) {v}, v ≠ w → ∀ t,
      (((finRotate _ ^ c'.turn e v) ((c'.marking e).number t)) : ℕ) =
        (finRotate _ ^ c.turn e.starParentCell v) ((c.marking e.starParentCell).number
          ⟨t.1.starParentCell, starParent_mono t.2⟩) :=
    fun e v hv t => number_turn_eq (hnum e) (by rw [hturn e hv]) t
  refine ⟨c', ⟨fun e v hv => ?_, ha₀, ?_, ?_, ?_⟩, fun a' ha' => ?_⟩
  · change e.label.IsSymmetry (if v = w then 0 else c.turn e.starParentCell v)
    split_ifs with hvw
    · exact fun i => by rw [pow_zero, Equiv.Perm.one_apply]
    · exact hc.isSymmetry e.starParentCell v (mem_starParent_of_mem hv hvw)
  · intro v x hlab hvE e e' t t' hve hve' hj
    by_cases hvw : v = w
    · subst hvw
      have hl : A.label {p, q} = some ⟨1, x⟩ := (label_starEdge_new hpq).symm.trans hlab
      have hpe : ∀ {e : LineCell (A.starEdge p q v)}, v ∈ e.cell →
          e.starParentCell = LineCell.mk {p, q} x hl (by rw [card_pair hpq]) := fun h =>
        LineCell.ext_cell (LineCell.starParent_eq_pair hpq h)
      have hee : e.starParentCell = e'.starParentCell := (hpe hve).trans (hpe hve').symm
      have htt : t.1.starParentCell = t'.1.starParentCell := by
        have h := hj.starParentCell
        rw [starParent, if_pos (mem_singleton_self v), erase_singleton, Finset.empty_union] at h
        rcases Relation.ReflTransGen.cases_head h with h | ⟨b, ⟨f, σ, hpf, -, -, hfc, hfl⟩, -⟩
        · exact h
        · have hfe : ({p, q} : Finset ℕ) = f :=
            eq_of_subset_of_card_le hpf (by rw [card_pair hpq]; omega)
          rw [← hfe, hl, Option.some_inj] at hfl
          exact absurd (congrArg Sigma.fst hfl) (by simp)
      have h0 : ∀ e : LineCell (A.starEdge p q v), c'.turn e v = 0 := fun e => if_pos rfl
      rw [h0, h0, pow_zero, pow_zero, Equiv.Perm.one_apply, Equiv.Perm.one_apply]
      refine (congrArg Fin.val (hm e t)).trans (Eq.trans ?_ (congrArg Fin.val (hm e' t')).symm)
      have key : ∀ (e₁ e₂ : LineCell A), e₁ = e₂ → ∀ (s : {t : SurfaceCell A // e₁.cell ⊆ t.cell})
          (s' : {t : SurfaceCell A // e₂.cell ⊆ t.cell}), s.1 = s'.1 →
          ((c.marking e₁).number s : ℕ) = (c.marking e₂).number s' := by
        rintro e₁ _ rfl s s' h
        rw [Subtype.ext h]
      exact key _ _ hee _ _ htt
    · rw [hkey e hvw, hkey e' hvw]
      have hvA : v ∈ A.vertices := StratifiedComplex.mem_faces.2 (by
        rw [← label_starEdge_singleton (A := A) hpq hvw, hlab]; rfl)
      refine hc.turn_line v x ((label_starEdge_singleton hpq hvw).symm.trans hlab)
        (fun h => hvE ((singleton_mem_starred_iff hw hpq hE hvA).2 h)) _ _ _ _
        (mem_starParent_of_mem hve hvw) (mem_starParent_of_mem hve' hvw) ?_
      have h := hj.starParentCell
      rwa [starParent_of_notMem (by simpa using Ne.symm hvw)] at h
  · intro e v t t₁ s hve hvE hj hsE hsc hvs hst
    have hvw : v ≠ w := by
      rintro rfl
      obtain ⟨-, hpqE⟩ := (hE.mem_faces {v}).1 hvE
      rw [starParent, if_pos (mem_singleton_self v), erase_singleton, Finset.empty_union] at hpqE
      have := hA.card_le _ hpqE _ (by
        rw [← LineCell.starParent_eq_pair hpq hve]; exact e.starParentCell.label_eq)
      rw [card_pair hpq] at this
      simp at this
    rw [hkey e hvw, hE.number_eq]
    have h := hj.starParentCell
    rw [starParent_of_notMem (by simpa using Ne.symm hvw)] at h
    refine hc.turn_end _ v _ t₁.starParentCell _ (mem_starParent_of_mem hve hvw) ?_ h
      ((hE.mem_faces s).1 hsE).2 (card_starParent_of_mem_ends hE hA hsE hsc hst)
      (mem_starParent_of_mem hvs hvw) (starParent_mono hst)
    simpa [starParent, Ne.symm hvw] using ((hE.mem_faces {v}).1 hvE).2
  · intro z e r t t₀ a' hcell hmap hgerm
    obtain ⟨hne, hlab⟩ := ne_new_of_pointVertex hpq z
    have hve : z.1.1 ∈ e.cell := hcell ▸ mem_insert_self _ _
    obtain ⟨a, -, hpar, -⟩ := exists_erase_eq_singleton (mem_starParent_of_mem hve hne)
      e.starParentCell.card_eq
    obtain ⟨h1, h2⟩ := hfollow.mapsTo_germ_iff (hz := hlab) (hz' := z.2) hcell hpar
    obtain ⟨b, hb⟩ := card_eq_one.1 (show r.cell.card = 1 by have := r.card_eq; omega)
    rw [hkey e hne]
    exact hc.turn_point ⟨z.1, hlab⟩ _ r _ t₀ a hpar ((h1 _).2 hmap)
      ((h2 (hb ▸ (h1 r.cell).2 hmap) t t₀.1.cell).2 hgerm)
  · obtain ⟨a, ha, heq⟩ := exists_anchor_of_starEdge hw hpq ha'
    refine ⟨a, ha, ⟨fun z z' h _ => heq z z' h, fun e e' hpar => ?_, fun e e' hpar v hv hvw => ?_⟩⟩
    · obtain rfl : e = e'.starParentCell := LineCell.ext_cell hpar
      exact ⟨0, fun i => by rw [pow_zero, Equiv.Perm.one_apply], hnum e',
        fun v _ hvw => congrArg _ (hturn e' hvw)⟩
    · obtain rfl : e = e'.starParentCell := LineCell.ext_cell hpar
      exact hfollow.siteKey_eq hpq hv hvw

/-- Choices that fit together come from the starred complex. -/
theorem IsFitting.exists_of_starEdge (hA : A.HasFacets ↑E.faces) (hpq : p ≠ q)
    (hw : w ∉ A.vertices) (he : {p, q} ∈ A.faces) (hE : NetEnds.IsStarred A p q w E E')
    {c' : GraphChoices (A.starEdge p q w)} (hc : c'.IsFitting E') :
    ∃ c : GraphChoices A, c.IsFitting E ∧
      ∀ a : SurfaceVertex A → SurfaceCell A, (∀ z, z.1.1 ∈ (a z).cell ∧ (a z).label = z.1.2) →
        ∃ a' : SurfaceVertex (A.starEdge p q w) → SurfaceCell (A.starEdge p q w),
          (∀ z, z.1.1 ∈ (a' z).cell ∧ (a' z).label = z.1.2) ∧
          GraphChoices.IsStarred (c.1, c.2.1, a, c.2.2.2)
            (c'.1, c'.2.1, a', c'.2.2.2) := by
  have hmark : ∀ e : LineCell A, ∃ m : Marking e, ∀ e' : LineCell (A.starEdge p q w),
      e'.starParentCell = e → ∃ r, e.label.IsSymmetry r ∧
        ∀ (t : {t : SurfaceCell A // e.cell ⊆ t.cell})
          (t' : {t : SurfaceCell (A.starEdge p q w) // e'.cell ⊆ t.cell}),
          t.1.cell = starParent p q w t'.1.cell →
            ((c'.marking e').number t' : ℕ) = ((finRotate _ ^ r) (m.number t)) := by
    intro e
    obtain ⟨v, hv⟩ := card_pos.1 (show 0 < e.cell.card by have := e.card_eq; omega)
    obtain ⟨e₀, -, rfl⟩ := e.exists_child hw hpq hv
    obtain ⟨m, hm⟩ := Marking.exists_of_starEdge hw he hpq e₀ (c'.marking e₀)
    refine ⟨m, fun e₁ h₁ => ?_⟩
    by_cases heq : e₁ = e₀
    · subst heq
      refine ⟨0, fun i => by rw [pow_zero, Equiv.Perm.one_apply], fun t t' h => ?_⟩
      obtain rfl : t = e₁.starSheetsEquiv hw he hpq t' := Subtype.ext (SurfaceCell.ext_cell h)
      rw [pow_zero, Equiv.Perm.one_apply, hm]
    obtain ⟨hw₁, hw₀, -⟩ := (eq_or_avoid hw he hpq e₁.mem_faces e₀.mem_faces
      (congrArg LineCell.cell h₁) e₁.card_starParent e₀.card_starParent).resolve_left
        fun h => heq (LineCell.ext_cell h)
    have hlab : e₁.label = e₀.label :=
      (congrArg LineCell.label h₁ : e₁.starParentCell.label = e₀.starParentCell.label)
    have hsym₀ := hc.isSymmetry e₀ w hw₀
    have hsym₁ := hc.isSymmetry e₁ w hw₁
    rw [hlab] at hsym₁
    refine ⟨(e₀.label.size - 1) * c'.turn e₁ w + c'.turn e₀ w,
      (hsym₁.mul_left _).add hsym₀, fun t t' h => ?_⟩
    have hpair := LineCell.starParent_eq_pair hpq hw₀
    have hlw : (A.starEdge p q w).label {w} = some ⟨1, e₀.label⟩ := by
      rw [label_starEdge_new hpq, ← hpair]
      exact e₀.starParentCell.label_eq
    have hwE : {w} ∉ E'.faces := fun hin => by
      obtain ⟨-, hin⟩ := (hE.mem_faces {w}).1 hin
      rw [starParent, if_pos (mem_singleton_self w), erase_singleton, Finset.empty_union] at hin
      have := hA.card_le _ hin _ (by rw [← hpair]; exact e₀.starParentCell.label_eq)
      rw [card_pair hpq] at this
      simp at this
    obtain ⟨t'', rfl⟩ := (e₀.starSheetsEquiv hw he hpq).surjective t
    rw [hm]
    have hpar : t'.1.starParentCell = t''.1.starParentCell := SurfaceCell.ext_cell h.symm
    obtain ⟨d, hd⟩ : (t'.1.starParentCell.cell \ {p, q}).Nonempty := card_pos.1 (by
      have := le_card_sdiff {p, q} t'.1.starParentCell.cell
      rw [card_pair hpq] at this
      have := t'.1.starParentCell.card_eq
      omega)
    rw [mem_sdiff, mem_insert, mem_singleton] at hd
    have hdw : d ≠ w := fun h => hw (h ▸ mem_vertices_of_mem t'.1.starParentCell.mem_faces hd.1)
    have hdt : ∀ s : SurfaceCell (A.starEdge p q w), d ∈ s.starParentCell.cell → d ∈ s.cell := by
      intro s hs
      simp only [SurfaceCell.starParentCell, SurfaceCell.cell_mk, starParent] at hs
      split_ifs at hs
      · rcases mem_union.1 hs with hs | hs
        exacts [mem_of_mem_erase hs, absurd (by simpa using hs) hd.2]
      · exact hs
    exact val_eq_of_finRotate_pow_eq (congrArg LineMultimodule.size hlab)
      (hc.turn_line w e₀.label hlw hwE e₁ e₀ t' t'' hw₁ hw₀
        (surfaceJoined_of_eq_starParentCell hw he hpq hdw (by simp) hpar (hdt _ hd.1)
          (hdt _ (hpar ▸ hd.1))))
  choose m hm using hmark
  choose r hrsym hrnum using fun e' : LineCell (A.starEdge p q w) => hm e'.starParentCell e' rfl
  have hturn : ∀ (e : LineCell A) (v : ℕ), ∃ T, v ∈ e.cell → e.label.IsSymmetry T ∧
      ∀ e' : LineCell (A.starEdge p q w), e'.starParentCell = e → v ∈ e'.cell →
        c'.turn e' v + r e' = T := by
    intro e v
    by_cases hv : v ∈ e.cell
    swap
    · exact ⟨0, fun h => absurd h hv⟩
    obtain ⟨e₀, hv₀, rfl⟩ := e.exists_child hw hpq hv
    have hvw : v ≠ w := fun h => hw (h ▸ mem_vertices_of_mem e₀.starParentCell.mem_faces hv)
    refine ⟨c'.turn e₀ v + r e₀, fun _ => ⟨?_, fun e₁ h₁ hv₁ => ?_⟩⟩
    · exact LineMultimodule.IsSymmetry.add (hc.isSymmetry e₀ v hv₀) (hrsym e₀)
    · rw [LineCell.eq_of_starParentCell hw he hpq h₁ hv₁ hv₀ hvw]
  choose turn hturn using hturn
  have hpt : ∀ z : PointVertex A, ∃ (hz' : (A.starEdge p q w).label {z.1.1} = some ⟨0, z.1.2⟩)
      (Φ : (A.link z.1.1).Iso (z.1.2.linkModel (A.orient {z.1.1})))
      (Ψ : ((A.starEdge p q w).link z.1.1).Iso (A.link z.1.1)),
      (∀ y, (A.link z.1.1).support (Ψ.toHomeomorph y).1 = (starParent p q w
        (insert z.1.1 (((A.starEdge p q w).link z.1.1).support y.1))).erase z.1.1) ∧
      ∀ y, ((c'.pointIso ⟨z.1, hz'⟩).toHomeomorph y).1 =
        (Φ.toHomeomorph (Ψ.toHomeomorph y)).1 := fun z => by
    have hne : z.1.1 ≠ w := fun h => hw (h ▸ StratifiedComplex.mem_faces.2 (by rw [z.2]; rfl))
    have hz' : (A.starEdge p q w).label {z.1.1} = some ⟨0, z.1.2⟩ :=
      (label_starEdge_singleton hpq hne).trans z.2
    obtain ⟨Ψ, hΨ⟩ := exists_linkIso_starEdge (A := A) hpq hw he hne
    obtain ⟨Φ, hΦ⟩ := PointLabel.exists_comp_iso (orient_starEdge_point hw hpq z.2) Ψ.symm
      (c'.pointIso ⟨z.1, hz'⟩)
    refine ⟨hz', Φ, Ψ, hΨ, fun y => ?_⟩
    rw [hΦ]
    change _ = ((c'.pointIso ⟨z.1, hz'⟩).toHomeomorph
      (Ψ.toHomeomorph.symm (Ψ.toHomeomorph y))).1
    rw [Homeomorph.symm_apply_apply]
  choose hz Φ Ψ hΨ hΦ using hpt
  obtain ⟨a₀, ha₀, -⟩ := exists_anchor_of_starEdge hw hpq hc.anchor_mem
  let c : GraphChoices A := (m, turn, a₀, Φ)
  have hfollow : PointsFollow c c' := fun x hz₁ _ => ⟨Ψ ⟨x, hz₁⟩, hΨ ⟨x, hz₁⟩, hΦ ⟨x, hz₁⟩⟩
  have hkey : ∀ (e : LineCell (A.starEdge p q w)) {v}, v ∈ e.cell → v ≠ w → ∀ t,
      (((finRotate _ ^ c'.turn e v) ((c'.marking e).number t)) : ℕ) =
        (finRotate _ ^ c.turn e.starParentCell v) ((c.marking e.starParentCell).number
          ⟨t.1.starParentCell, starParent_mono t.2⟩) := fun e v hv hvw t =>
    number_turn_eq (hrnum e)
      (congrArg _ ((hturn e.starParentCell v (mem_starParent_of_mem hv hvw)).2 e rfl hv)) t
  have hsheet : ∀ (e : LineCell (A.starEdge p q w))
      (t : {t : SurfaceCell A // e.starParentCell.cell ⊆ t.cell}),
      ∃ t' : {t : SurfaceCell (A.starEdge p q w) // e.cell ⊆ t.cell},
        t = ⟨t'.1.starParentCell, starParent_mono t'.2⟩ := fun e t =>
    ((e.starSheetsEquiv hw he hpq).surjective t).imp fun t' h => h.symm
  refine ⟨c, ⟨fun e v hv => (hturn e v hv).1, ha₀, ?_, ?_, ?_⟩, fun a ha => ?_⟩
  · intro v x hlab hvE e₁ e₂ t₁ t₂ hv₁ hv₂ hj
    have hvA : v ∈ A.vertices := StratifiedComplex.mem_faces.2 (by rw [hlab]; rfl)
    have hvw : v ≠ w := fun h => hw (h ▸ hvA)
    obtain ⟨e₁, hv₁', rfl⟩ := e₁.exists_child hw hpq hv₁
    obtain ⟨e₂, hv₂', rfl⟩ := e₂.exists_child hw hpq hv₂
    obtain ⟨t₁, rfl⟩ := hsheet e₁ t₁
    obtain ⟨t₂, rfl⟩ := hsheet e₂ t₂
    rw [← hkey e₁ hv₁' hvw, ← hkey e₂ hv₂' hvw]
    exact hc.turn_line v x ((label_starEdge_singleton hpq hvw).trans hlab)
      (fun h => hvE ((singleton_mem_starred_iff hw hpq hE hvA).1 h)) _ _ _ _ hv₁' hv₂'
      (surfaceJoined_of_starParentCell hw he hpq hvw hvA hj _ _ (t₁.2 hv₁') (t₂.2 hv₂') rfl rfl)
  · intro e v t t₁ s hv hvE hj hsE hsc hvs hst
    have hvA : v ∈ A.vertices := mem_vertices_of_mem e.mem_faces hv
    have hvw : v ≠ w := fun h => hw (h ▸ hvA)
    obtain ⟨e, hv', rfl⟩ := e.exists_child hw hpq hv
    obtain ⟨t, rfl⟩ := hsheet e t
    obtain ⟨hvF, hvP⟩ := singleton_mem_faces_starEdge hw hpq hvA
    obtain ⟨s', hvs', hs', hsf, hsc'⟩ := StratifiedComplex.exists_child hw hvF
      (hA.subset hsE) (hvP.le.trans (singleton_subset_iff.2 hvs))
    obtain ⟨t₁', hst', ht₁'⟩ := t₁.exists_child hw hsf (hs'.le.trans hst)
    rw [← hkey e hv' hvw, ← hs', ← hE.number_eq]
    exact hc.turn_end e v t t₁' s' hv' ((singleton_mem_starred_iff hw hpq hE hvA).2 hvE)
      (surfaceJoined_of_starParentCell hw he hpq hvw hvA hj _ _ (t.2 hv')
        (hst' (singleton_subset_iff.1 hvs')) rfl ht₁')
      ((hE.mem_faces s').2 ⟨hsf, hs'.symm ▸ hsE⟩) (hsc'.trans hsc)
      (singleton_subset_iff.1 hvs') hst'
  · intro z e r t t₀ a hpar hmap hgerm
    have hne : z.1.1 ≠ w := fun h => hw (h ▸ StratifiedComplex.mem_faces.2 (by rw [z.2]; rfl))
    have hv : z.1.1 ∈ e.cell := hpar ▸ mem_insert_self _ _
    obtain ⟨e, hv', rfl⟩ := e.exists_child hw hpq hv
    obtain ⟨t, rfl⟩ := hsheet e t
    obtain ⟨a', -, hcell, -⟩ := exists_erase_eq_singleton hv' e.card_eq
    obtain ⟨h1, h2⟩ := hfollow.mapsTo_germ_iff (hz := z.2) (hz' := hz z) hcell hpar
    obtain ⟨b, hb⟩ := card_eq_one.1 (show r.cell.card = 1 by have := r.card_eq; omega)
    rw [← hkey e hv' hne]
    exact hc.turn_point ⟨z.1, hz z⟩ e r t t₀ a' hcell ((h1 _).1 hmap)
      ((h2 (hb ▸ hmap) t t₀.1.cell).1 hgerm)
  · obtain ⟨a', ha', heq⟩ := exists_anchor_starEdge hw hpq hA ha
    refine ⟨a', ha', ⟨fun z z' h _ => heq z z' h, fun e e' hpar => ?_,
      fun e e' hpar v hv hvw => ?_⟩⟩
    · obtain rfl : e = e'.starParentCell := LineCell.ext_cell hpar
      exact ⟨r e', hrsym e', hrnum e', fun v hv hvw =>
        congrArg _ ((hturn e'.starParentCell v (mem_starParent_of_mem hv hvw)).2 e' rfl hv)⟩
    · obtain rfl : e = e'.starParentCell := LineCell.ext_cell hpar
      exact hfollow.siteKey_eq hpq hv hvw

end GraphChoices

end DefectTQFT
