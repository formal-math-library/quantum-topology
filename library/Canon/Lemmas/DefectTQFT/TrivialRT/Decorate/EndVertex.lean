/-
Markings at a point of an end that continue those of the end.
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.Poles
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.EndCollar

/-!
# An edge at a point of an end

The link of a point of an end is the cone on the link in the end, with the chart of that point at
its apex.  So a marking of the point gives one of every edge there, which numbers a triangle as
the sheet of the end that it reaches.

## Main results

* `DefectTQFT.exists_marking_endVertex`: the marking of an edge at a point of an end.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

variable {k : Type u} [Field k]

/-- The chart at the apex of the model of an end is the chart at the point, with vertices moved by
one. -/
theorem exists_iso_lineChart_endCone {M : StratifiedComplex (trivialRTLabel k) 1} {a : ℕ}
    (κ : ℤˣ) {z : LineMultimodule k} (ha : M.label {a} = some ⟨1, z⟩) :
    ∃ E : Iso ((M.endCone a κ).lineChart 0) (M.lineChart a),
      ∀ q b, VertexMapsTo E q (Pi.single b 1) → q = b + 1 := by
  have hinj : Set.InjOn (fun c : ℕ => c + 1) (M.lineChart a).vertices :=
    fun c _ d _ h => by simpa using h
  rw [lineChart_endCone M κ ha]
  obtain ⟨e, he⟩ := exists_iso_map (M.lineChart a) hinj
  refine ⟨e.symm, fun q b ⟨z, hz, hz'⟩ => ?_⟩
  have h := he (e.toHomeomorph.symm z)
  rw [Homeomorph.apply_symm_apply, hz] at h
  change (e.toHomeomorph.symm z).1 = _ at hz'
  rw [hz'] at h
  by_contra hne
  have h' := congrFun h q
  rw [Pi.single_eq_same, markPoint,
    sum_eq_zero fun c hc => Pi.single_eq_of_ne
      (fun hcb : c = b => hne ((mem_filter.1 hc).2.symm.trans (by rw [hcb]))) 1] at h'
  exact one_ne_zero h'

variable {K : StratifiedComplex (trivialRTLabel k) 0} {M : StratifiedComplex (trivialRTLabel k) 1}
  {f : ℕ → ℕ} {κ : ℤˣ}

/-- An edge at a point of an end has a chart there and a marking that numbers each triangle as
the sheet of the end which it reaches. -/
theorem exists_marking_endVertex
    (hcone : ∀ v ∈ M.vertices, EquivalentRel (M.link v).faces
      (K.link (f v), f) (M.endCone v κ, (· + 1)))
    {a : ℕ} (p : LineCell M) (hp : p.cell = {a})
    (hchart : Equivalent (M.lineChart a)
      (LineMultimodule.lineSphere (P := PointLabel k) p.label))
    (μ : Marking p) (e : LineCell K) (hv : f a ∈ e.cell) :
    (∀ u, e.cell.erase (f a) = {u} → Equivalent ((K.link (f a)).lineChart u)
      (LineMultimodule.lineSphere (P := PointLabel k) e.label)) ∧
    ∃ m : Marking e, ∀ (t : {t : SurfaceCell K // e.cell ⊆ t.cell})
      (t₀ : {t : SurfaceCell M // p.cell ⊆ t.cell}) (t₁ : SurfaceCell K),
        SurfaceJoined K {f a} t.1 t₁ → t₀.1.cell.image f ⊆ t₁.cell →
          (m.number t : ℕ) = μ.number t₀ := by
  classical
  have hpl : M.label {a} = some ⟨1, p.label⟩ := hp ▸ p.label_eq
  have haV : a ∈ M.vertices := mem_faces.2 (by rw [hpl]; rfl)
  obtain ⟨(Φ : (K.link (f a)).Iso (M.endCone a κ)),
    (hΦ : Φ.Fixes (M.link a).faces f (· + 1))⟩ := hcone a haV
  -- the other end of a sheet of the end
  have hother : ∀ t₀ : {t : SurfaceCell M // p.cell ⊆ t.cell},
      ∃ w, w ≠ a ∧ t₀.1.cell = {a, w} := fun t₀ => by
    have hat : a ∈ t₀.1.cell := t₀.2 (hp ▸ mem_singleton_self a)
    obtain ⟨w, hw⟩ := card_eq_one.1 (show (t₀.1.cell.erase a).card = 1 by
      rw [card_erase_of_mem hat]; have := t₀.1.card_eq; omega)
    exact ⟨w, ne_of_mem_erase (hw ▸ mem_singleton_self w), by rw [← hw, insert_erase hat]⟩
  choose w hwa hw using hother
  have hB : ∀ (y : (M.endCone a κ).Space) (σ : SurfaceLabel k),
      (M.endCone a κ).labelAt y = some ⟨2, σ⟩ → ∃! t₀, 0 < y.1 (w t₀ + 1) := by
    intro y σ hy
    by_cases h : ∃ q ∈ (M.endCone a κ).support y.1, q ≠ 0
    · obtain ⟨q, hq, hq0⟩ := h
      obtain ⟨c, rfl⟩ : ∃ c, q = c + 1 := ⟨q - 1, by omega⟩
      obtain ⟨hsub, hcl, hca⟩ := eq_of_mem_endCone hy hq
      let t₀ : {t : SurfaceCell M // p.cell ⊆ t.cell} :=
        ⟨SurfaceCell.mk {a, c} σ hcl (by simp [hca.symm]), by simp [hp]⟩
      have hwc : ∀ s : {t : SurfaceCell M // p.cell ⊆ t.cell}, w s = c ↔ s = t₀ := by
        intro s
        refine ⟨fun h => Subtype.ext (SurfaceCell.ext_cell (by rw [hw s, h]; rfl)), fun h => ?_⟩
        have h' : ({a, w t₀} : Finset ℕ) = {a, c} := (hw t₀).symm
        have : w t₀ ∈ ({a, c} : Finset ℕ) := h' ▸ mem_insert_of_mem (mem_singleton_self _)
        simpa [h, hwa t₀] using this
      refine ⟨t₀, ?_, fun s hs => (hwc s).1 ?_⟩
      · show 0 < y.1 (w t₀ + 1)
        rw [(hwc t₀).2 rfl]
        exact lt_of_le_of_ne (y.2.1 _) (Ne.symm ((ne_zero_iff_mem_support y _).2 hq))
      · have := hsub ((ne_zero_iff_mem_support y _).1 (ne_of_gt hs))
        simpa using this
    · simp only [not_exists, not_and, not_not] at h
      have he0 : ((M.endCone a κ).support y.1).erase 0 = ∅ :=
        eq_empty_of_forall_notMem fun q hq => (mem_erase.1 hq).1 (h q (mem_erase.1 hq).2)
      rw [labelAt, label_endCone y.2.2.2.1, he0, image_empty, insert_empty_eq, hpl] at hy
      exact absurd (congrArg Sigma.fst (Option.some_inj.1 hy)) (by simp)
  obtain ⟨idx, hidx, hidx2, hidx3⟩ := exists_sheetIndex Φ (fun t₀ => w t₀ + 1) hB
  -- the edge goes to the apex
  obtain ⟨u, hu, -⟩ := e.exists_cell_linkCell hv
  obtain ⟨x, hx⟩ := exists_support_eq (P := K.link (f a)) (s := (e.linkCell hv).cell)
    (mem_faces.2 (by rw [(e.linkCell hv).label_eq]; rfl))
  obtain ⟨u', b, -, hb, -, hlb, -⟩ := Φ.exists_top_vertex x
    (show (K.link (f a)).labelAt x = some ⟨1, e.label⟩ from
      (congrArg (K.link (f a)).label hx).trans (e.linkCell hv).label_eq) rfl
  obtain rfl : b = 0 := by
    by_contra hb0
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have hbf : ({c + 1} : Finset ℕ) ∈ (M.endCone a κ).faces := mem_faces.2 (by rw [hlb]; rfl)
    obtain ⟨-, hnot, -⟩ := mem_faces_endCone.1 hbf
    have h := hlb
    rw [label_endCone hbf] at h
    have hc := M.card_le h
    rw [card_insert_of_notMem hnot, erase_eq_of_notMem (by simp), image_singleton] at hc
    simp at hc
  have hlp : p.label = e.label := by
    have h := hlb
    rw [label_endCone (mem_faces.2 (by rw [hlb]; rfl)), erase_singleton, image_empty,
      insert_empty_eq, hpl] at h
    exact eq_of_heq (Sigma.ext_iff.1 (Option.some_inj.1 h)).2
  let q : LineCell (M.endCone a κ) := LineCell.mk {0} e.label hlb (by simp)
  obtain ⟨E, hE⟩ := exists_iso_lineChart_endCone κ hpl
  obtain ⟨g, hg, hgpull⟩ := q.exists_pullback_chart p rfl hp hlp.symm E hchart
  have hq : Equivalent ((M.endCone a κ).lineChart 0)
      (LineMultimodule.lineSphere (P := PointLabel k) q.label) := by
    obtain ⟨eM⟩ := hchart
    change Equivalent _ (LineMultimodule.lineSphere (P := PointLabel k) e.label)
    rw [← hlp]
    exact ⟨E.trans eM⟩
  have hmaps : Φ.MapsTo (e.linkCell hv).cell q.cell := fun z hz => by
    obtain rfl : z = x := Subtype.ext
      ((eq_single_of_support_subset_singleton z (hu ▸ hz).subset).trans
        (eq_single_of_support_subset_singleton x (hu ▸ hx).subset).symm)
    ext c
    rw [← (M.endCone a κ).ne_zero_iff_mem_support, hb]
    simp [q, Pi.single_apply]
  obtain ⟨hch, -, -, h, hh, hhpull⟩ := (e.linkCell hv).exists_pullback Φ q hu rfl hmaps hq
  refine ⟨fun u₁ hu₁ => ?_, ?_⟩
  · obtain rfl : u₁ = u := singleton_injective (hu₁.symm.trans hu)
    exact hch
  obtain ⟨μ₁, hμ₁⟩ := hgpull μ
  obtain ⟨μ₂, hμ₂⟩ := hhpull μ₁
  refine ⟨μ₂.ofLink, fun t t₀ t₁ hj ht₀ => ?_⟩
  rw [Marking.number_ofLink]
  refine (hμ₂ _).trans ((hμ₁ _).trans (congrArg Fin.val (congrArg μ.number ?_)))
  set s := e.sheetsEquiv hv t with hs
  -- the sheet over which the germ lies
  obtain ⟨q', b', hq', hb', hm, -⟩ := hg (h s)
  have hgs : idx (t.1.linkCell (t.2 hv)) = g (h s) := by
    refine hidx3 _ u _ _ (s.2 (hu ▸ mem_singleton_self u)) (hh s) ?_
    rw [hq', hE q' b' hm]
    have hwb : w (g (h s)) = b' := by
      have := (hw (g (h s))).symm.trans hb'
      have h' : w (g (h s)) ∈ ({a, b'} : Finset ℕ) :=
        this ▸ mem_insert_of_mem (mem_singleton_self _)
      simpa [hwa] using h'
    simp [hwb]
  -- the sheet that the triangle reaches
  have ht1 : f a ∈ t₁.cell := ht₀ (mem_image_of_mem f (t₀.2 (hp ▸ mem_singleton_self a)))
  rw [← hgs, hidx _ _ ((surfaceJoined_linkCell (t.2 hv) ht1).1 hj)]
  have hwl : ({w t₀} : Finset ℕ) ∈ (M.link a).faces :=
    mem_faces_link.2 ⟨by simpa using (hwa t₀).symm, singleton_nonempty _, mem_faces.2 (by
      rw [← hw t₀, t₀.1.label_eq]; rfl)⟩
  obtain ⟨hfwV, hmw⟩ := hΦ.mapsTo_singleton hwl
  obtain ⟨y, hy⟩ := exists_support_eq (P := K.link (f a)) (s := {f (w t₀)}) hfwV
  have hyw := hmw.apply_eq hy
  have hne : f (w t₀) ≠ f a := fun h' => (mem_faces_link.1 hfwV).1 (by simp [h'])
  have hfw : f (w t₀) ∈ t₁.cell := ht₀ (mem_image_of_mem f (by rw [hw t₀]; simp))
  refine hidx2 (t₁.linkCell ht1) y t₀.1.label t₀ ?_ ?_ (by simp [hyw])
  · rw [hy, singleton_subset_iff]
    exact mem_erase.2 ⟨hne, hfw⟩
  · rw [← Φ.labelAt_eq, labelAt_of_single hyw]
    have hcl : M.label {a, w t₀} = some ⟨2, t₀.1.label⟩ := hw t₀ ▸ t₀.1.label_eq
    exact (label_endCone_edge (hwa t₀) hcl).2

end DefectTQFT
