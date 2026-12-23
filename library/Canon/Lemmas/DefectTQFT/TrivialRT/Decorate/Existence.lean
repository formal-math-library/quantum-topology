/-
Every object can be marked and every decorated bordism decorated.
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.EndVertex
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.PointMarking

/-!
# Decorations exist

At every vertex of an edge of a line of a decorated bordism the link gives a chart of the edge.
So the edge has markings, any two of which differ by a rotation, and at each end one of them
continues the numbering that is given there: that of the line, of the end or of the point.  The
rotations to these make a decoration.

## Main results

* `DefectTQFT.nonempty_objectMarking`: every object has a marking;
* `DefectTQFT.Prebordism.IsDecorated.exists_isNextSheet`: every sheet has a next one;
* `DefectTQFT.Prebordism.IsDecorated.exists_surfaceJoined_line`: the partner of a sheet across a
  vertex inside a line;
* `DefectTQFT.nonempty_decoration`: every decorated bordism has a decoration with given ends.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

variable {k : Type u} [Field k]

/-- A point of a line of an object has the circle of its label as chart. -/
theorem DefectObj.equivalent_lineChart (M : DefectObj (trivialRTData k))
    (p : LineCell M.complex) {a : ℕ} (hp : p.cell = {a}) :
    Equivalent (StratifiedComplex.lineChart (L := trivialRTLabel k) M.complex a)
      (LineMultimodule.lineSphere (P := PointLabel k) p.label) := by
  have hl : M.complex.label {a} = some ⟨1, p.label⟩ := hp ▸ p.label_eq
  exact equivalent_lineChart_of_isModelledAt
    (M.isModelled a (mem_faces.2 (by rw [hl]; rfl))) hl

/-- Every object has a marking. -/
theorem nonempty_objectMarking (M : DefectObj (trivialRTData k)) :
    Nonempty (ObjectMarking M.complex) := by
  have h : ∀ p : LineCell M.complex, Nonempty (Marking p) := fun p => by
    obtain ⟨a, ha⟩ := card_eq_one.1 (show p.cell.card = 1 by have := p.card_eq; omega)
    exact p.nonempty_marking ha (M.equivalent_lineChart p ha)
  exact ⟨fun p => (h p).some⟩

/-- A stratum that contains an edge of the model gives an edge in the source. -/
theorem exists_edge_of_iso {n c : ℕ} {L : Fin (n + 1) → Type u}
    {A B : StratifiedComplex L c} (Φ : A.Iso B) {a b : ℕ} (hab : a ≠ b) {σ : Σ i, L i}
    (h : B.label {a, b} = some σ) : ∃ t, A.label t = some σ ∧ 2 ≤ t.card := by
  have hf : ({a, b} : Finset ℕ) ∈ B.faces := mem_faces.2 (by rw [h]; rfl)
  by_contra hno
  simp only [not_exists, not_and, not_le] at hno
  let γ : ℝ → ℕ → ℝ := fun r => (Φ.toHomeomorph.symm (edgePoint hab hf r)).1
  have hmaps : Set.MapsTo γ (Set.Ioo 0 1)
      ((fun q => (Pi.single q 1 : ℕ → ℝ)) '' A.vertexFinset) := by
    intro r hr
    set x := Φ.toHomeomorph.symm (edgePoint hab hf r) with hx
    have hl : A.label (A.support x.1) = some σ := by
      have h' := Φ.labelAt_eq x
      rw [hx, Homeomorph.apply_symm_apply, labelAt, support_edgePoint hr.1 hr.2, h] at h'
      exact h'.symm
    obtain ⟨q, hq⟩ := card_eq_one.1 (show (A.support x.1).card = 1 by
      have := hno _ hl
      have := card_pos.2 (nonempty_of_mem_faces x.2.2.2.1)
      omega)
    exact ⟨q, subset_vertexFinset x.2.2.2.1 (hq ▸ mem_singleton_self q),
      (eq_single_of_support_subset_singleton x hq.subset).symm⟩
  exact (Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)) (Set.Finite.of_injOn hmaps
    (fun r hr r' hr' he => injOn_edgePoint (Set.Ioo_subset_Icc_self hr)
      (Set.Ioo_subset_Icc_self hr') (Φ.toHomeomorph.symm.injective (Subtype.ext he)))
    (A.vertexFinset.finite_toSet.image _))

namespace Prebordism.IsDecorated

variable {M N : DefectObj (trivialRTData k)} {W : Prebordism M N} (hW : W.IsDecorated)
include hW

/-- A vertex outside of the images of the ends is modelled on the theory. -/
theorem isModelledAt_of_notMem {v : ℕ} {y : Σ i, trivialRTLabel k i}
    (hv : W.complex.label {v} = some y)
    (hi : {v} ∉ (·.image W.inMap) '' M.complex.faces)
    (ho : {v} ∉ (·.image W.outMap) '' N.complex.faces) :
    IsModelledAt (trivialRTLabelAdjacency k) W.complex v :=
  hW.isModelled v (mem_faces.2 (by rw [hv]; rfl))
    (fun ⟨a, ha, hav⟩ => hi (singleton_mem_image_faces_iff.2 ⟨a, ha, hav⟩))
    (fun ⟨a, ha, hav⟩ => ho (singleton_mem_image_faces_iff.2 ⟨a, ha, hav⟩))

/-- The four places of an end of an edge of a line. -/
theorem vertex_cases (e : LineCell W.complex) {v : ℕ} (hv : v ∈ e.cell) :
    (∃ (a : ℕ) (p : LineCell M.complex), p.cell = {a} ∧ W.inMap a = v) ∨
      (∃ (a : ℕ) (p : LineCell N.complex), p.cell = {a} ∧ W.outMap a = v) ∨
      ((∃ x : LineMultimodule k, W.complex.label {v} = some ⟨1, x⟩) ∧
        {v} ∉ (·.image W.inMap) '' M.complex.faces ∧
        {v} ∉ (·.image W.outMap) '' N.complex.faces) ∨
      ∃ z : PointVertex W.complex, z.1.1 = v := by
  by_cases hi : {v} ∈ (·.image W.inMap) '' M.complex.faces
  · obtain ⟨a, ha, hav⟩ := singleton_mem_image_faces_iff.1 hi
    obtain ⟨p, hp⟩ := hW.exists_lineCell_of_end hW.label_in e hv ha hav
    exact Or.inl ⟨a, p, hp, hav⟩
  by_cases ho : {v} ∈ (·.image W.outMap) '' N.complex.faces
  · obtain ⟨a, ha, hav⟩ := singleton_mem_image_faces_iff.1 ho
    obtain ⟨p, hp⟩ := hW.exists_lineCell_of_end hW.label_out e hv ha hav
    exact Or.inr (Or.inl ⟨a, p, hp, hav⟩)
  obtain ⟨⟨i, y⟩, hy⟩ := Option.isSome_iff_exists.1
    (W.complex.isSome_of_subset (s := e.cell) (t := {v}) (by rw [e.label_eq]; rfl)
      (singleton_subset_iff.2 hv) (singleton_nonempty v))
  rcases hW.frontier e.label_eq (singleton_subset_iff.2 hv) hy with h | h
  · obtain rfl : i = 1 := congrArg Sigma.fst h
    exact Or.inr (Or.inr (Or.inl ⟨⟨y, hy⟩, hi, ho⟩))
  · obtain rfl : i = 0 := Fin.ext (by
      have := Fin.lt_def.1 h
      simp only [Fin.isValue, Fin.val_one] at this
      simp only [Fin.isValue, Fin.val_zero]
      omega)
    exact Or.inr (Or.inr (Or.inr ⟨⟨(v, y), hy⟩, rfl⟩))

/-- The link of a point is the sphere of its label. -/
theorem nonempty_pointIso (z : PointVertex W.complex) :
    Nonempty ((W.complex.link z.1.1).Iso (z.1.2.linkModel (W.complex.orient {z.1.1}))) := by
  have hne : ∀ (O : DefectObj (trivialRTData k)) (f : ℕ → ℕ),
      (∀ s ∈ O.complex.faces, W.complex.label (s.image f) = O.complex.label s) →
      {z.1.1} ∉ (·.image f) '' O.complex.faces := by
    intro O f hlab hmem
    obtain ⟨a, ha, hav⟩ := singleton_mem_image_faces_iff.1 hmem
    have h := hlab {a} ha
    rw [image_singleton, hav, z.2] at h
    have hc := O.complex.card_le h.symm
    simp at hc
  exact equivalent_link_linkModel
    (hW.isModelledAt_of_notMem z.2 (hne M _ hW.label_in) (hne N _ hW.label_out)) z.2

/-- An edge of a line has a chart in the link of each of its ends. -/
theorem equivalent_edge_lineChart (e : LineCell W.complex) {v u : ℕ} (hv : v ∈ e.cell)
    (hu : e.cell.erase v = {u}) :
    Equivalent ((W.complex.link v).lineChart u)
      (LineMultimodule.lineSphere (P := PointLabel k) e.label) := by
  rcases hW.vertex_cases e hv with ⟨a, p, hp, rfl⟩ | ⟨a, p, hp, rfl⟩ | ⟨⟨x, hx⟩, hi, ho⟩ |
    ⟨z, rfl⟩
  · obtain ⟨μ⟩ := p.nonempty_marking hp (M.equivalent_lineChart p hp)
    exact (exists_marking_endVertex hW.cone_in p hp (M.equivalent_lineChart p hp) μ e hv).1 u hu
  · obtain ⟨ν⟩ := p.nonempty_marking hp (N.equivalent_lineChart p hp)
    exact (exists_marking_endVertex hW.cone_out p hp (N.equivalent_lineChart p hp) ν e hv).1 u hu
  · obtain ⟨m, hm, -⟩ := exists_markings_lineVertex (hW.isModelledAt_of_notMem hx hi ho) hx
    exact hm e hv u hu
  · obtain ⟨Φ⟩ := hW.nonempty_pointIso z
    exact (exists_marking_pointVertex z Φ e hv).1 u hu

/-- Every edge of a line has a marking. -/
theorem nonempty_marking (e : LineCell W.complex) : Nonempty (Marking e) := by
  obtain ⟨v, hv⟩ := card_pos.1 (show 0 < e.cell.card by have := e.card_eq; omega)
  obtain ⟨u, hu, -⟩ := e.exists_cell_linkCell hv
  obtain ⟨m⟩ := (e.linkCell hv).nonempty_marking hu (hW.equivalent_edge_lineChart e hv hu)
  exact ⟨m.ofLink⟩

/-- Every sheet at an edge of a line has a next one. -/
theorem exists_isNextSheet (e : LineCell W.complex) (t : SurfaceCell W.complex)
    (ht : e.cell ⊆ t.cell) : ∃ t', IsNextSheet e t t' := by
  obtain ⟨v, hv⟩ := card_pos.1 (show 0 < e.cell.card by have := e.card_eq; omega)
  obtain ⟨u, hu, -⟩ := e.exists_cell_linkCell hv
  obtain ⟨s, hs⟩ := (e.linkCell hv).exists_isNextSheet hu
    (hW.equivalent_edge_lineChart e hv hu) (t.linkCell (ht hv)) (erase_subset_erase v ht)
  obtain ⟨s', hs'⟩ := (e.sheetsEquiv hv).surjective ⟨s, hs.2.1⟩
  refine ⟨s'.1, (isNextSheet_linkCell e hv t s'.1 ht s'.2).1 ?_⟩
  rw [show s'.1.linkCell (s'.2 hv) = s from congrArg Subtype.val hs']
  exact hs

/-- Two markings of an edge differ by a rotation that keeps the list of the line. -/
theorem exists_eq_rotate (e : LineCell W.complex) (m m' : Marking e) :
    ∃ r : ℕ, e.label.IsSymmetry r ∧ ∀ t, m'.number t = (finRotate _ ^ r) (m.number t) :=
  Marking.exists_eq_rotate (fun t ht => hW.exists_isNextSheet e t ht) m m'

/-- Across a vertex inside a line every sheet is joined to one of the other edge. -/
theorem exists_surfaceJoined_line {v : ℕ} {x : LineMultimodule k}
    (hv : W.complex.label {v} = some ⟨1, x⟩)
    (hi : {v} ∉ (·.image W.inMap) '' M.complex.faces)
    (ho : {v} ∉ (·.image W.outMap) '' N.complex.faces)
    (e e' : LineCell W.complex) (he : v ∈ e.cell) (he' : v ∈ e'.cell)
    (t : {t : SurfaceCell W.complex // e.cell ⊆ t.cell}) :
    ∃ t' : {t : SurfaceCell W.complex // e'.cell ⊆ t.cell},
      SurfaceJoined W.complex {v} t.1 t'.1 := by
  obtain ⟨m, -, -, hm⟩ := exists_markings_lineVertex (hW.isModelledAt_of_notMem hv hi ho) hv
  exact hm e e' he he' t

/-- At every vertex inside a surface there is a triangle of the surface. -/
theorem exists_anchor (z : SurfaceVertex W.complex) :
    ∃ t : SurfaceCell W.complex, z.1.1 ∈ t.cell ∧ t.label = z.1.2 := by
  obtain ⟨⟨v, σ⟩, hz⟩ := z
  change ∃ t : SurfaceCell W.complex, v ∈ t.cell ∧ t.label = σ
  have hend : ∀ {O : DefectObj (trivialRTData k)} {f : ℕ → ℕ} {κ : ℤˣ},
      (∀ s ∈ O.complex.faces, W.complex.label (s.image f) = O.complex.label s) →
      (∀ a ∈ O.complex.vertices, EquivalentRel (O.complex.link a).faces
        (W.complex.link (f a), f) (O.complex.endCone a κ, (· + 1))) →
      {v} ∈ (·.image f) '' O.complex.faces →
      ∃ t : SurfaceCell W.complex, v ∈ t.cell ∧ t.label = σ := by
    intro O f κ hlab hcone hmem
    obtain ⟨a, ha, hav⟩ := singleton_mem_image_faces_iff.1 hmem
    have hal : O.complex.label {a} = some ⟨2, σ⟩ := by
      rw [← hlab {a} ha, image_singleton, hav]
      exact hz
    obtain ⟨w, hwa, hw⟩ := exists_edge_of_surface_vertex hal
    let s : SurfaceCell (k := k) (P := PointLabel k) O.complex :=
      SurfaceCell.mk {a, w} σ hw (by simp [hwa.symm])
    obtain ⟨t, ht, -⟩ := existsUnique_surfaceCell_of_end hcone s
    refine ⟨t, hav ▸ ht (mem_image_of_mem f (show a ∈ ({a, w} : Finset ℕ) by simp)), ?_⟩
    have hl : W.complex.label (s.cell.image f) = some ⟨2, σ⟩ :=
      (hlab _ (mem_faces.2 (by rw [show O.complex.label s.cell = _ from hw]; rfl))).trans hw
    rcases hW.frontier t.label_eq ht hl with h | h
    · exact (eq_of_heq (Sigma.ext_iff.1 h).2).symm
    · exact absurd h (lt_irrefl _)
  by_cases hi : {v} ∈ (·.image W.inMap) '' M.complex.faces
  · exact hend hW.label_in hW.cone_in hi
  by_cases ho : {v} ∈ (·.image W.outMap) '' N.complex.faces
  · exact hend hW.label_out hW.cone_out ho
  obtain ⟨x, o, hx, -, hcase⟩ := hW.isModelledAt_of_notMem hz hi ho
  have key : ∀ (y : Σ i, trivialRTLabel k i), y = ⟨2, σ⟩ → ∀ S,
      Equivalent (W.complex.link v) (joinSphere 1 y o S) →
      ∃ t : SurfaceCell W.complex, v ∈ t.cell ∧ t.label = σ := by
    rintro y rfl S ⟨Φ⟩
    have hlab : (joinSphere 1 (⟨2, σ⟩ : Σ i, trivialRTLabel k i) o S).label {0, 2} =
        some ⟨2, σ⟩ := by
      refine (label_joinSphere_one _ o S _).trans ((if_neg ?_).trans (if_pos ?_))
      · rw [not_or, not_not,
          show evenPart ({0, 2} : Finset ℕ) = {0, 1} by ext m; simp [mem_evenPart]]
        exact ⟨insert_ne_empty _ _, Finset.ssubset_iff_subset_ne.2
          ⟨by intro m hm; simp at hm ⊢; omega,
            fun h => by have := congrArg Finset.card h; simp at this⟩⟩
      · ext m
        simp [mem_oddPart]
    obtain ⟨r, hr, hr2⟩ := exists_edge_of_iso Φ (show (0 : ℕ) ≠ 2 by omega) hlab
    obtain ⟨hvr, hne, -⟩ := mem_faces_link.1
      (mem_faces.2 (by rw [hr]; rfl) : r ∈ (W.complex.link v).faces)
    have hc : r.card + 1 ≤ 2 + 1 := (W.complex.link v).card_le hr
    rw [label_link_of_mem (mem_faces.2 (by rw [hr]; rfl))] at hr
    exact ⟨SurfaceCell.mk (insert v r) σ hr (by rw [card_insert_of_notMem hvr]; omega),
      mem_insert_self _ _, rfl⟩
  rcases hcase with ⟨-, -, he⟩ | ⟨i, y, ε, S, hxy, -, -, -, -, he⟩
  · exact key x (Option.some.inj (hx.symm.trans hz)) _ he
  · exact key ⟨i.castSucc, y⟩ (hxy ▸ Option.some.inj (hx.symm.trans hz)) S he

end Prebordism.IsDecorated

variable {M N : DefectObj (trivialRTData k)} {W : Prebordism M N}

/-- Every decorated bordism can be decorated, with given markings of the ends. -/
theorem nonempty_decoration (hW : W.IsDecorated) (μ : ObjectMarking M.complex)
    (ν : ObjectMarking N.complex) :
    Nonempty (Decoration W.complex W.inMap W.outMap μ ν) := by
  classical
  choose Φ _ using fun z : PointVertex W.complex =>
    (⟨(hW.nonempty_pointIso z).some, trivial⟩ : ∃ _Φ : (W.complex.link z.1.1).Iso
      (z.1.2.linkModel (W.complex.orient {z.1.1})), True)
  let Interior : ℕ → Prop := fun v => (∃ x : LineMultimodule k,
      W.complex.label {v} = some ⟨1, x⟩) ∧
    {v} ∉ (·.image W.inMap) '' M.complex.faces ∧ {v} ∉ (·.image W.outMap) '' N.complex.faces
  have hline : ∀ v, Interior v → ∃ m : ∀ e : LineCell W.complex, v ∈ e.cell → Marking e,
      ∀ (e e' : LineCell W.complex) (he : v ∈ e.cell) (he' : v ∈ e'.cell)
        (t : {t : SurfaceCell W.complex // e.cell ⊆ t.cell})
        (t' : {t : SurfaceCell W.complex // e'.cell ⊆ t.cell}),
        SurfaceJoined W.complex {v} t.1 t'.1 →
          ((m e he).number t : ℕ) = (m e' he').number t' := by
    rintro v ⟨⟨x, hx⟩, hi, ho⟩
    obtain ⟨m, -, hm, -⟩ := exists_markings_lineVertex (hW.isModelledAt_of_notMem hx hi ho) hx
    exact ⟨m, hm⟩
  choose line hline using hline
  choose num _ using fun e : LineCell W.complex =>
    (⟨(hW.nonempty_marking e).some, trivial⟩ : ∃ _m : Marking e, True)
  have htarget : ∀ (e : LineCell W.complex) (v : ℕ) (hv : v ∈ e.cell), ∃ m : Marking e,
      (∀ h : Interior v, m = line v h e hv) ∧
      (∀ (p : LineCell M.complex) (t : {t : SurfaceCell W.complex // e.cell ⊆ t.cell})
        (t₀ : {t : SurfaceCell M.complex // p.cell ⊆ t.cell}) (t₁ : SurfaceCell W.complex),
          p.cell.image W.inMap = {v} → SurfaceJoined W.complex {v} t.1 t₁ →
          t₀.1.cell.image W.inMap ⊆ t₁.cell → (m.number t : ℕ) = (μ p).number t₀) ∧
      (∀ (p : LineCell N.complex) (t : {t : SurfaceCell W.complex // e.cell ⊆ t.cell})
        (t₀ : {t : SurfaceCell N.complex // p.cell ⊆ t.cell}) (t₁ : SurfaceCell W.complex),
          p.cell.image W.outMap = {v} → SurfaceJoined W.complex {v} t.1 t₁ →
          t₀.1.cell.image W.outMap ⊆ t₁.cell → (m.number t : ℕ) = (ν p).number t₀) ∧
      ∀ (z : PointVertex W.complex) (p : LineCell z.1.2.sphere)
        (t : {t : SurfaceCell W.complex // e.cell ⊆ t.cell})
        (t₀ : {t : SurfaceCell z.1.2.sphere // p.cell ⊆ t.cell}) (u : ℕ),
          z.1.1 = v → e.cell = {z.1.1, u} → (Φ z).MapsTo {u} p.cell →
          (Φ z).GermMapsTo u (t.1.cell.erase z.1.1) t₀.1.cell →
          (m.number t : ℕ) = (z.1.2.marking p).number t₀ := by
    intro e v hv
    have hin : ∀ (p : LineCell M.complex), p.cell.image W.inMap = {v} →
        {v} ∈ (·.image W.inMap) '' M.complex.faces ∧
          W.complex.label {v} = some ⟨1, p.label⟩ := fun p hp =>
      ⟨⟨p.cell, mem_faces.2 (by rw [p.label_eq]; rfl), hp⟩,
        hp ▸ (hW.label_in _ (mem_faces.2 (by rw [p.label_eq]; rfl))).trans p.label_eq⟩
    have hout : ∀ (p : LineCell N.complex), p.cell.image W.outMap = {v} →
        {v} ∈ (·.image W.outMap) '' N.complex.faces ∧
          W.complex.label {v} = some ⟨1, p.label⟩ := fun p hp =>
      ⟨⟨p.cell, mem_faces.2 (by rw [p.label_eq]; rfl), hp⟩,
        hp ▸ (hW.label_out _ (mem_faces.2 (by rw [p.label_eq]; rfl))).trans p.label_eq⟩
    have hpt : ∀ z : PointVertex W.complex, z.1.1 = v → ∀ x,
        W.complex.label {v} ≠ some ⟨1, x⟩ := fun z hz x h => by
      rw [← hz, z.2] at h
      exact absurd (congrArg Sigma.fst (Option.some_inj.1 h)) (by simp)
    rcases hW.vertex_cases e hv with ⟨a, p, hp, hav⟩ | ⟨a, p, hp, hav⟩ | hint | ⟨z, hz⟩
    · subst hav
      obtain ⟨m, hm⟩ :=
        (exists_marking_endVertex hW.cone_in p hp (M.equivalent_lineChart p hp) (μ p) e hv).2
      have hpv : p.cell.image W.inMap = {W.inMap a} := by rw [hp, image_singleton]
      refine ⟨m, fun h => absurd (hin p hpv).1 h.2.1, ?_, ?_, ?_⟩
      · intro p' t t₀ t₁ hp' hj ht₀
        obtain ⟨a', ha'⟩ := card_eq_one.1 (show p'.cell.card = 1 by have := p'.card_eq; omega)
        rw [ha', image_singleton] at hp'
        obtain rfl : p' = p := LineCell.ext_cell (by
          rw [hp, ha', hW.injOn_in (mem_vertices_of_mem (mem_faces.2 (by rw [p'.label_eq]; rfl))
            (ha' ▸ mem_singleton_self a')) (mem_vertices_of_mem (mem_faces.2 (by
              rw [p.label_eq]; rfl)) (hp ▸ mem_singleton_self a)) (singleton_injective hp')])
        exact hm t t₀ t₁ hj ht₀
      · intro p' _ _ _ hp' _ _
        obtain ⟨b, hb, hbv⟩ := singleton_mem_image_faces_iff.1 (hout p' hp').1
        exact absurd ⟨b, hb, hbv⟩ (Set.disjoint_left.1 hW.disjoint_ends ⟨a,
          mem_vertices_of_mem (mem_faces.2 (by rw [p.label_eq]; rfl)) (hp ▸ mem_singleton_self a),
          rfl⟩)
      · intro z _ _ _ _ hz _ _ _
        exact absurd (hin p hpv).2 (hpt z hz _)
    · subst hav
      obtain ⟨m, hm⟩ :=
        (exists_marking_endVertex hW.cone_out p hp (N.equivalent_lineChart p hp) (ν p) e hv).2
      have hpv : p.cell.image W.outMap = {W.outMap a} := by rw [hp, image_singleton]
      refine ⟨m, fun h => absurd (hout p hpv).1 h.2.2, ?_, ?_, ?_⟩
      · intro p' _ _ _ hp' _ _
        obtain ⟨b, hb, hbv⟩ := singleton_mem_image_faces_iff.1 (hin p' hp').1
        refine absurd ?_ (Set.disjoint_left.1 hW.disjoint_ends ⟨b, hb, hbv⟩)
        exact ⟨a, mem_vertices_of_mem (mem_faces.2 (by rw [p.label_eq]; rfl))
          (hp ▸ mem_singleton_self a), rfl⟩
      · intro p' t t₀ t₁ hp' hj ht₀
        obtain ⟨a', ha'⟩ := card_eq_one.1 (show p'.cell.card = 1 by have := p'.card_eq; omega)
        rw [ha', image_singleton] at hp'
        obtain rfl : p' = p := LineCell.ext_cell (by
          rw [hp, ha', hW.injOn_out (mem_vertices_of_mem (mem_faces.2 (by rw [p'.label_eq]; rfl))
            (ha' ▸ mem_singleton_self a')) (mem_vertices_of_mem (mem_faces.2 (by
              rw [p.label_eq]; rfl)) (hp ▸ mem_singleton_self a)) (singleton_injective hp')])
        exact hm t t₀ t₁ hj ht₀
      · intro z _ _ _ _ hz _ _ _
        exact absurd (hout p hpv).2 (hpt z hz _)
    · refine ⟨line v hint e hv, fun h => rfl, ?_, ?_, ?_⟩
      · intro p _ _ _ hp _ _
        exact absurd (hin p hp).1 hint.2.1
      · intro p _ _ _ hp _ _
        exact absurd (hout p hp).1 hint.2.2
      · intro z _ _ _ _ hz _ _ _
        obtain ⟨x, hx⟩ := hint.1
        exact absurd hx (hpt z hz x)
    · subst hz
      obtain ⟨m, hm⟩ := (exists_marking_pointVertex z (Φ z) e hv).2
      refine ⟨m, ?_, ?_, ?_, ?_⟩
      · rintro ⟨⟨x, hx⟩, -, -⟩
        exact absurd hx (hpt z rfl x)
      · intro p _ _ _ hp _ _
        exact absurd (hin p hp).2 (hpt z rfl _)
      · intro p _ _ _ hp _ _
        exact absurd (hout p hp).2 (hpt z rfl _)
      · intro z' p t t₀ u hz' hcell hmap hgerm
        obtain rfl : z' = z := by
          obtain ⟨⟨v', y'⟩, hy'⟩ := z'
          obtain ⟨⟨v, y⟩, hy⟩ := z
          obtain rfl : v' = v := hz'
          obtain rfl : y' = y :=
            eq_of_heq (Sigma.ext_iff.1 (Option.some_inj.1 (hy'.symm.trans hy))).2
          rfl
        exact hm p t t₀ u hcell hmap hgerm
  choose target ht₁ ht₂ ht₃ ht₄ using htarget
  choose rot hrs hrot using fun (e : LineCell W.complex) (v : ℕ) (hv : v ∈ e.cell) =>
    hW.exists_eq_rotate e (num e) (target e v hv)
  choose anchor hanchor using hW.exists_anchor
  let turn : LineCell W.complex → ℕ → ℕ := fun e v =>
    if hv : v ∈ e.cell then rot e v hv else 0
  have hturn : ∀ e v (hv : v ∈ e.cell) t, ((finRotate _ ^ turn e v) ((num e).number t) : ℕ) =
      (target e v hv).number t := fun e v hv t => by
    simp only [turn, dif_pos hv, hrot e v hv t]
  refine ⟨⟨(num, turn, anchor, Φ), fun e v hv => ?_, hanchor, ?_, ?_, ?_, ?_⟩⟩
  · simp only [turn, dif_pos hv]
    exact hrs e v hv
  · intro v x hx hi ho e e' t t' he he' hj
    have hint : Interior v := ⟨⟨x, hx⟩, hi, ho⟩
    rw [hturn e v he, hturn e' v he', ht₁ e v he hint, ht₁ e' v he' hint]
    exact hline v hint e e' he he' t t' hj
  · intro e p v t t₀ t₁ hp he hj ht₀
    rw [hturn e v he]
    exact ht₂ e v he p t t₀ t₁ hp hj ht₀
  · intro e p v t t₀ t₁ hp he hj ht₀
    rw [hturn e v he]
    exact ht₃ e v he p t t₀ t₁ hp hj ht₀
  · intro z e p t t₀ u hcell hmap hgerm
    have he : z.1.1 ∈ e.cell := hcell ▸ mem_insert_self _ _
    rw [hturn e z.1.1 he]
    exact ht₄ e z.1.1 he z p t t₀ u rfl hcell hmap hgerm

end DefectTQFT
