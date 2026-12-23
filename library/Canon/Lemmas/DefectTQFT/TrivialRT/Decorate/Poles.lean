/-
Markings at a vertex inside a line that agree along the sheets.
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.EdgeLink
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.GermTransport
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.Models
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.SheetIndex
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.EndCollar

/-!
# A vertex inside a line

The link of a vertex inside a line is a suspension of the circle of the line.  The edges of the
line at the vertex go to the poles, and numbering both poles by the walls of the circle gives
markings of the edges under which joined triangles have one number.

## Main results

* `DefectTQFT.LineCell.exists_marking_of_chart_eq`: markings from one chart of several points;
* `DefectTQFT.exists_markings_lineVertex`: the markings at a vertex inside a line.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

variable {k : Type u} [Field k] {P : Type (u + 1)}

/-- A point with a chart in which the walls are numbered has a marking by these numbers. -/
theorem LineCell.exists_marking_of_chart_eq {J : StratifiedComplex (trivialRTLabels k P) 1}
    (p : LineCell J) {w : ℕ} (hp : p.cell = {w}) {C : StratifiedComplex (trivialRTLabels k P) 2}
    (hC : J.lineChart w = C) (e₀ : Iso C (LineMultimodule.lineSphere (P := P) p.label))
    (v : Fin p.label.size → ℕ) (hv : ∀ i, VertexMapsTo e₀ (v i) (Pi.single (3 * (i : ℕ)) 1)) :
    Equivalent (J.lineChart w) (LineMultimodule.lineSphere (P := P) p.label) ∧
      ∃ μ : Marking p, ∀ t, t.1.cell = {w, v (μ.number t)} := by
  subst hC
  obtain ⟨v', sheet, hc, hm, hsheet, hnext⟩ := p.exists_sheets hp e₀
  have hvv : ∀ i, v' i = v i := fun i => vertexMapsTo_inj e₀ (hm i) (hv i)
  refine ⟨⟨e₀⟩, ⟨sheet.symm, fun t => ?_, fun t t' h => ?_⟩, fun t => ?_⟩
  · simpa using hsheet (sheet.symm t)
  · obtain ⟨i, rfl⟩ := sheet.surjective t
    rw [Subtype.ext ((hnext i t'.1).1 h) (a2 := sheet (finRotate _ i))]
    simp
  · obtain ⟨i, rfl⟩ := sheet.surjective t
    change (sheet i).1.cell = {w, v (sheet.symm (sheet i))}
    rw [Equiv.symm_apply_apply, hc, hvv]

/-- Edges of surfaces whose simplices are linked within a stratum are joined. -/
theorem surfaceJoined_of_steps {A : StratifiedComplex (trivialRTLabels k P) 1}
    {t t' : SurfaceCell A} {σ : SurfaceLabel k}
    (h : Relation.ReflTransGen (IsStratumStep A ⟨2, σ⟩) t.cell t'.cell) :
    SurfaceJoined A ∅ t t' := by
  have key : ∀ p, Relation.ReflTransGen (IsStratumStep A ⟨2, σ⟩) t.cell p →
      (p = t.cell ∨ A.label p = some ⟨2, σ⟩) ∧
        ∃ t₁, SurfaceJoined A ∅ t t₁ ∧ p ⊆ t₁.cell := by
    intro p hp
    induction hp with
    | refl => exact ⟨Or.inl rfl, t, Relation.ReflTransGen.refl, subset_rfl⟩
    | @tail p q _ hpq ih =>
      obtain ⟨hp, t₁, ht₁, hpt⟩ := ih
      obtain ⟨hql, hpq⟩ := hpq
      refine ⟨Or.inr hql, ?_⟩
      rcases hpq with hpq | hqp
      · rcases eq_or_ssubset_of_subset hpq with rfl | hlt
        · exact ⟨t₁, ht₁, hpt⟩
        have h1 := card_lt_card hlt
        have h2 : q.card + 1 ≤ 2 + 1 := A.card_le hql
        have hpc : p.card = 1 := by
          rcases hp with hp | hp
          · have := t.card_eq
            rw [← hp] at this
            omega
          · have := card_pos.2 (nonempty_of_mem_faces (P := A) (s := p)
              (mem_faces.2 (by rw [hp]; rfl)))
            omega
        rcases hp with hp | hp
        · have := t.card_eq
          rw [← hp] at this
          omega
        exact ⟨SurfaceCell.mk q σ hql (by omega),
          ht₁.tail ⟨p, σ, empty_subset _, hpt, hpq, by omega, hp⟩, subset_rfl⟩
      · exact ⟨t₁, ht₁, hqp.trans hpt⟩
  obtain ⟨-, t₁, ht₁, hsub⟩ := key _ h
  obtain rfl : t' = t₁ := SurfaceCell.ext_cell (eq_of_subset_of_card_le hsub
    (by have := t₁.card_eq; have := t'.card_eq; omega))
  exact ht₁

/-- The far end of an edge of a line, as a point of a line in the link of the vertex. -/
theorem LineCell.exists_cell_linkCell {K : StratifiedComplex (trivialRTLabels k P) 0} {v : ℕ}
    (e : LineCell K) (hv : v ∈ e.cell) :
    ∃ u, (e.linkCell hv).cell = {u} ∧ e.cell = {v, u} := by
  obtain ⟨u, hu⟩ := card_eq_one.1
    (show (e.cell.erase v).card = 1 by rw [card_erase_of_mem hv]; have := e.card_eq; omega)
  exact ⟨u, hu, by rw [← insert_erase hv, hu]⟩

variable {K : StratifiedComplex (trivialRTLabel k) 0} {v : ℕ} {x : LineMultimodule k}

/-- The edges at a vertex inside a line have charts at it and markings that number joined
triangles alike. -/
theorem exists_markings_lineVertex (hmod : IsModelledAt (trivialRTLabelAdjacency k) K v)
    (hx : K.label {v} = some ⟨1, x⟩) :
    ∃ m : ∀ e : LineCell K, v ∈ e.cell → Marking e,
      (∀ e : LineCell K, v ∈ e.cell → ∀ u : ℕ, e.cell.erase v = {u} →
        Equivalent ((K.link v).lineChart u)
          (LineMultimodule.lineSphere (P := PointLabel k) e.label)) ∧
      (∀ (e e' : LineCell K) (he : v ∈ e.cell) (he' : v ∈ e'.cell)
        (t : {t : SurfaceCell K // e.cell ⊆ t.cell})
        (t' : {t : SurfaceCell K // e'.cell ⊆ t.cell}),
        SurfaceJoined K {v} t.1 t'.1 →
          ((m e he).number t : ℕ) = (m e' he').number t') ∧
      ∀ e e' : LineCell K, v ∈ e.cell → v ∈ e'.cell →
        ∀ t : {t : SurfaceCell K // e.cell ⊆ t.cell},
          ∃ t' : {t : SurfaceCell K // e'.cell ⊆ t.cell}, SurfaceJoined K {v} t.1 t'.1 := by
  classical
  obtain ⟨o, S, ⟨eS⟩, ⟨Φ⟩⟩ := exists_link_suspension hmod hx
  set J := joinSphere 1 (⟨1, x⟩ : Σ i, trivialRTLabel k i) o S with hJ
  have hinjS : Set.InjOn (fun a : ℕ => 2 * a + 1) S.reverse.vertices := fun a _ b _ h => by
    simpa using h
  obtain ⟨a', -⟩ := exists_iso_map S.reverse hinjS
  let e₀ : Iso (S.reverse.map (2 * · + 1)) (LineMultimodule.lineSphere (P := PointLabel k) x) :=
    a'.symm.trans eS
  obtain ⟨w, hwinj, hw, hwall, -, -⟩ := exists_circleOrder e₀
  have hodd : ∀ i, ∃ a, w i = 2 * a + 1 := fun i => by
    obtain ⟨s, -, hs⟩ := exists_of_mem_faces_map (P := S.reverse) (f := (2 * · + 1)) (t := {w i})
      (mem_faces.2 (by rw [(hw i).1]; rfl))
    obtain ⟨a, -, ha⟩ := mem_image.1 (hs.symm ▸ mem_singleton_self (w i) : w i ∈ _)
    exact ⟨a, ha.symm⟩
  have hB : ∀ (y : J.Space) (σ : SurfaceLabel k), J.labelAt y = some ⟨2, σ⟩ →
      ∃! i, 0 < y.1 (w i) := by
    intro y σ hy
    have hy' : (joinSphere 1 (⟨1, x⟩ : Σ i, trivialRTLabel k i) o S).label
        (J.support y.1) = some ⟨2, σ⟩ := hy
    rw [label_joinSphere_one] at hy'
    split_ifs at hy' with h1 h2
    · exact absurd (congrArg Sigma.fst (Option.some_inj.1 hy')) (by simp)
    obtain ⟨b, hb⟩ := card_eq_one.1 (show (oddPart (J.support y.1)).card = 1 by
      have h3 : (oddPart (J.support y.1)).card + 2 ≤ 2 + 1 := S.card_le hy'
      have := card_pos.2 (nonempty_iff_ne_empty.2 h2)
      omega)
    rw [hb] at hy'
    replace hy' : S.reverse.label {b} = some ⟨2, σ⟩ := hy'
    have hbw : IsWallVertex (S.reverse.map (2 * · + 1)) (2 * b + 1) :=
      ⟨⟨2, σ⟩, by
        rw [← image_singleton (2 * · + 1) b, label_map_image hinjS
          (subset_vertexFinset (mem_faces.2 (by rw [hy']; rfl)))]
        exact hy', rfl⟩
    obtain ⟨i, hi⟩ := hwall _ hbw
    refine ⟨i, ?_, fun j hj => hwinj ?_⟩
    · show 0 < y.1 (w i)
      rw [hi]
      exact lt_of_le_of_ne (y.2.1 _) (Ne.symm ((ne_zero_iff_mem_support y _).2
        (mem_oddPart.1 (hb ▸ mem_singleton_self b))))
    · obtain ⟨a, ha⟩ := hodd j
      replace hj : 0 < y.1 (w j) := hj
      rw [ha] at hj ⊢
      have hab : a ∈ oddPart (J.support y.1) :=
        mem_oddPart.2 ((ne_zero_iff_mem_support y _).1 (ne_of_gt hj))
      rw [hb, mem_singleton] at hab
      rw [hi, hab]
  obtain ⟨f, hf, -, hfg⟩ := exists_sheetIndex Φ w hB
  have hedge : ∀ (e : LineCell K) (hv : v ∈ e.cell),
      (∀ u, e.cell.erase v = {u} → Equivalent ((K.link v).lineChart u)
        (LineMultimodule.lineSphere (P := PointLabel k) e.label)) ∧
      ∃ m : Marking e, e.label.size = x.size ∧ ∀ t, ((m.number t : ℕ)) = f (t.1.linkCell (t.2 hv)) ∧
        ∃ p < 2, ∃ u, u ∈ (t.1.linkCell (t.2 hv)).cell ∧
          Φ.GermMapsTo u (t.1.linkCell (t.2 hv)).cell {2 * p, w (f (t.1.linkCell (t.2 hv)))} := by
    intro e hv
    obtain ⟨u, hu, -⟩ := e.exists_cell_linkCell hv
    obtain ⟨a, ha⟩ := exists_support_eq (P := K.link v) (s := (e.linkCell hv).cell)
      (mem_faces.2 (by rw [(e.linkCell hv).label_eq]; rfl))
    obtain ⟨u', b, hu', hb, -, hlb, -⟩ := Φ.exists_top_vertex a
      (show (K.link v).labelAt a = some ⟨1, e.label⟩ from
        (congrArg (K.link v).label ha).trans (e.linkCell hv).label_eq) rfl
    obtain ⟨p, hp, hbp⟩ := exists_pole x o S hlb (card_singleton b)
    have hlx : x = e.label := by
      have h := hlb
      rw [hbp] at h
      exact eq_of_heq (Sigma.ext_iff.1
        (Option.some_inj.1 ((label_joinSphere_pole x o S hp).symm.trans h))).2
    obtain rfl := singleton_injective hbp
    let q : LineCell J :=
      LineCell.mk {2 * p} x (label_joinSphere_pole x o S hp) (by simp)
    obtain ⟨hq, μ, hμ⟩ := q.exists_marking_of_chart_eq rfl
      (lineChart_joinSphere_pole x o S hp) e₀ w fun i => (hw i).2.2
    have hmaps : Φ.MapsTo (e.linkCell hv).cell q.cell := fun z hz => by
      obtain rfl : z = a := Subtype.ext
        ((eq_single_of_support_subset_singleton z (hu ▸ hz).subset).trans
          (eq_single_of_support_subset_singleton a (hu ▸ ha).subset).symm)
      ext c
      rw [← J.ne_zero_iff_mem_support, hb]
      simp [q, Pi.single_apply]
    obtain ⟨hchart, -, -, g, hg, hpull⟩ :=
      (e.linkCell hv).exists_pullback Φ q hu rfl hmaps hq
    refine ⟨fun u₁ hu₁ => ?_, ?_⟩
    · obtain rfl : u₁ = u := singleton_injective (hu₁.symm.trans hu)
      exact hchart
    · obtain ⟨μ', hμ'⟩ := hpull μ
      refine ⟨μ'.ofLink, by rw [← hlx], fun t => ?_⟩
      have hut : u ∈ (t.1.linkCell (t.2 hv)).cell :=
        (e.sheetsEquiv hv t).2 (hu ▸ mem_singleton_self u)
      have hgt := hg (e.sheetsEquiv hv t)
      rw [hμ (g (e.sheetsEquiv hv t))] at hgt
      have hft : f (t.1.linkCell (t.2 hv)) = μ.number (g (e.sheetsEquiv hv t)) :=
        hfg _ u _ _ hut hgt (mem_insert_of_mem (mem_singleton_self _))
      exact ⟨(hμ' _).trans (congrArg Fin.val hft.symm), p, hp, u, hut, hft ▸ hgt⟩
  choose hch m hsize hm using hedge
  refine ⟨m, hch, fun e e' he he' t t' h => ?_, fun e e' he he' t => ?_⟩
  · rw [(hm e he t).1, (hm e' he' t').1,
      hf _ _ ((surfaceJoined_linkCell (t.2 he) (t'.2 he')).1 h)]
  obtain ⟨t', ht'⟩ := (m e' he').number.surjective
    (Fin.cast (hsize e' he').symm (f (t.1.linkCell (t.2 he))))
  have hij : f (t'.1.linkCell (t'.2 he')) = f (t.1.linkCell (t.2 he)) := Fin.ext (by
    rw [← (hm e' he' t').1, ht']
    rfl)
  refine ⟨t', (surfaceJoined_linkCell (t.2 he) (t'.2 he')).2 ?_⟩
  -- both are linked to the preimage of the wall
  generalize hs : f (t.1.linkCell (t.2 he)) = i at hij
  obtain ⟨b, hb⟩ := hodd i
  have hSb : S.label {b} = some ⟨2, (x.sheet i).surface⟩ := by
    have h := (hw i).1
    rw [hb, ← image_singleton (2 * · + 1) b] at h
    rw [← h]
    refine (label_map_image hinjS (singleton_subset_iff.2 ?_)).symm
    obtain ⟨s, hsS, hsi⟩ := exists_of_mem_faces_map (P := S.reverse) (f := (2 * · + 1))
      (t := ({b} : Finset ℕ).image (2 * · + 1)) (mem_faces.2 (by rw [h]; rfl))
    obtain ⟨c, hc, hcb⟩ := mem_image.1 (hsi.symm ▸ mem_image_of_mem _ (mem_singleton_self b) :
      2 * b + 1 ∈ s.image (2 * · + 1))
    obtain rfl : c = b := by omega
    exact subset_vertexFinset hsS hc
  have hJl : ∀ p < 2, J.label {2 * p, w i} = some ⟨2, (x.sheet i).surface⟩ := fun p hp => by
    rw [hJ, label_joinSphere_one, hb]
    have h1 : evenPart ({2 * p, 2 * b + 1} : Finset ℕ) = {p} := by
      ext c; simp [mem_evenPart]; omega
    have h2 : oddPart ({2 * p, 2 * b + 1} : Finset ℕ) = {b} := by
      ext c; simp [mem_oddPart]; omega
    rw [h1, h2, if_neg, if_neg (singleton_ne_empty b)]
    · exact hSb
    rw [not_or, not_not]
    refine ⟨insert_ne_empty _ _, Finset.ssubset_iff_subset_ne.2
      ⟨singleton_subset_iff.2 (mem_range.2 hp), fun h => ?_⟩⟩
    have := congrArg Finset.card h
    simp at this
  have hJv : J.label {w i} = some ⟨2, (x.sheet i).surface⟩ := by
    rw [hJ, label_joinSphere_one, hb]
    have h1 : evenPart ({2 * b + 1} : Finset ℕ) = ∅ := by
      ext c; simp [mem_evenPart]; omega
    have h2 : oddPart ({2 * b + 1} : Finset ℕ) = {b} := by
      ext c; simp [mem_oddPart]
    rw [h1, h2, if_neg, if_neg (singleton_ne_empty b)]
    · exact hSb
    rw [not_or, not_not]
    exact ⟨singleton_ne_empty _, empty_ssubset.2 ⟨0, by simp⟩⟩
  -- the path from the image of a point of a sheet to the wall
  have path : ∀ (t : SurfaceCell (K.link v)) (p u : ℕ), p < 2 → u ∈ t.cell →
      Φ.GermMapsTo u t.cell {2 * p, w i} → ∃ (a : (K.link v).Space) (C : Set J.Space),
        (K.link v).support a.1 = t.cell ∧ IsPreconnected C ∧ Φ.toHomeomorph a ∈ C ∧
        (∃ z ∈ C, z.1 = Pi.single (w i) 1) ∧
        ∀ y ∈ C, J.labelAt y = some ⟨2, (x.sheet i).surface⟩ := by
    intro t p u hp hu ⟨δ, hδ, hg⟩
    obtain ⟨a, ha, hau⟩ := exists_support_eq_near (P := K.link v)
      (mem_faces.2 (by rw [t.label_eq]; rfl))
      (show t.cell.card = 2 by have := t.card_eq; omega) hu hδ
    have hne : 2 * p ≠ w i := by omega
    have hf' : ({2 * p, w i} : Finset ℕ) ∈ J.faces := mem_faces.2 (by rw [hJl p hp]; rfl)
    have hsa := hg a ha hau
    set τ := (Φ.toHomeomorph a).1 (w i) with hτ
    have hτ0 : 0 < τ := lt_of_le_of_ne ((Φ.toHomeomorph a).2.1 _) (Ne.symm
      ((ne_zero_iff_mem_support _ _).2 (by rw [hsa]; simp)))
    have hτ1 : τ ≤ 1 := by
      have := sum_eq_one J (Φ.toHomeomorph a) (subset_vertexFinset hf') hsa.subset
      rw [sum_pair hne] at this
      linarith [(Φ.toHomeomorph a).2.1 (2 * p)]
    refine ⟨a, edgePoint hne hf' '' Set.Icc τ 1, ha,
      isPreconnected_Icc.image _ continuous_edgePoint.continuousOn,
      ⟨τ, ⟨le_rfl, hτ1⟩, (eq_edgePoint _ hsa.subset).symm⟩,
      ⟨_, ⟨1, ⟨hτ1, le_rfl⟩, rfl⟩, edgePoint_one⟩, ?_⟩
    rintro _ ⟨r, ⟨hr, hr1⟩, rfl⟩
    rcases eq_or_lt_of_le hr1 with rfl | hr1
    · rw [labelAt_of_single edgePoint_one, hJv]
    · rw [labelAt, support_edgePoint (hτ0.trans_le hr) hr1, hJl p hp]
  obtain ⟨p₁, hp₁, u₁, hu₁, hg₁⟩ := (hm e he t).2
  obtain ⟨p₂, hp₂, u₂, hu₂, hg₂⟩ := (hm e' he' t').2
  rw [hs] at hg₁
  rw [hij] at hg₂
  obtain ⟨a₁, C₁, ha₁, hC₁, haC₁, ⟨z₁, hz₁, hz₁'⟩, hl₁⟩ := path _ p₁ u₁ hp₁ hu₁ hg₁
  obtain ⟨a₂, C₂, ha₂, hC₂, haC₂, ⟨z₂, hz₂, hz₂'⟩, hl₂⟩ := path _ p₂ u₂ hp₂ hu₂ hg₂
  obtain rfl : z₁ = z₂ := Subtype.ext (hz₁'.trans hz₂'.symm)
  refine surfaceJoined_of_steps (σ := (x.sheet i).surface) ?_
  rw [← ha₁, ← ha₂]
  refine reflTransGen_support ((IsPreconnected.union z₁ hz₁ hz₂ hC₁ hC₂).image _
    Φ.toHomeomorph.symm.continuous.continuousOn) ?_
    ⟨_, Or.inl haC₁, Φ.toHomeomorph.symm_apply_apply a₁⟩
    ⟨_, Or.inr haC₂, Φ.toHomeomorph.symm_apply_apply a₂⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [← Φ.labelAt_eq, Homeomorph.apply_symm_apply]
  exact hy.elim (hl₁ y) (hl₂ y)

end DefectTQFT
