/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Bord.StarEdge
import Canon.Lemmas.DefectTQFT.Bord.IsoComp
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Germs
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarFacets

/-!
# The link of an old vertex along the starring of an edge

The link of an old vertex of the starred complex is isomorphic to its link in the complex, by an
isomorphism that carries every simplex to the one from which it is cut off.

## Main results

* `DefectTQFT.StratifiedComplex.exists_linkIso_starEdge`;
* `DefectTQFT.StratifiedComplex.mapsTo_germ_iff_of_comp`: the images of a vertex and of its germs
  under composites with such an isomorphism.
-/

open Finset

noncomputable section

namespace DefectTQFT.StratifiedComplex

universe u

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {K A : StratifiedComplex L c} {p q w : ℕ}

/-- A complex without the edge is its own starring. -/
theorem starEdge_eq_self (hw : w ∉ K.vertices) (he : {p, q} ∉ K.faces) :
    K.starEdge p q w = K := by
  have hnone : ∀ s, {p, q} ⊆ s → K.label s = none := fun s h => by
    by_contra h'
    exact he (mem_faces.2 (K.isSome_of_subset (Option.isSome_iff_ne_none.2 h') h
      (insert_nonempty _ _)))
  have hl : ∀ s, (K.starEdge p q w).label s = K.label s := fun s => by
    rw [label_starEdge, starLabel]
    split_ifs with h
    · exact (hnone s h).symm
    · by_cases hws : w ∈ s
      · rw [hnone (starParent p q w s) (by rw [starParent, if_pos hws]; exact subset_union_right)]
        by_contra h'
        exact hw (mem_vertices_of_mem (mem_faces.2 (Option.isSome_iff_ne_none.2 (Ne.symm h'))) hws)
      · rw [starParent_of_notMem hws]
  refine ext_of_isTop hl fun s hs => orient_starEdge_of_notMem hs fun hws => ?_
  obtain ⟨x, hx, -⟩ := hs
  exact hw (mem_vertices_of_mem (mem_faces.2 (show (K.label s).isSome by
    rw [← hl, hx]; rfl)) hws)

/-- The starred complex is isomorphic to the complex, each simplex going into the one from which
it is cut off, also if the edge is not in it. -/
theorem exists_starEdge_iso (hpq : p ≠ q) (hw : w ∉ K.vertices) :
    ∃ Ψ : (K.starEdge p q w).Iso K, ∀ y, K.support (Ψ.toHomeomorph y).1 =
      starParent p q w ((K.starEdge p q w).support y.1) := by
  by_cases he : {p, q} ∈ K.faces
  · refine ⟨(isoStarEdge hpq hw he).symm, fun y => Finset.ext fun v => ?_⟩
    obtain ⟨x, rfl⟩ := (isoStarEdge hpq hw he).toHomeomorph.surjective y
    change v ∈ K.support ((isoStarEdge hpq hw he).toHomeomorph.symm _).1 ↔ _
    rw [Homeomorph.symm_apply_apply, ← ne_zero_evalAt_starPosition_iff hpq hw he,
      evalAt_isoStarEdge hpq hw he x, ne_zero_iff_mem_support x]
  · have key : ∀ K' : StratifiedComplex L c, K' = K → ∃ Ψ : K'.Iso K, ∀ y,
        K.support (Ψ.toHomeomorph y).1 = starParent p q w (K'.support y.1) := by
      rintro _ rfl
      refine ⟨Iso.refl _, fun y => (starParent_of_notMem fun h => hw ?_).symm⟩
      exact mem_vertices_of_mem y.2.2.2.1 h
    exact key _ (starEdge_eq_self hw he)

/-- At an end of the edge the link is renamed. -/
theorem exists_linkIso_starEdge_left (hpq : p ≠ q) (hw : w ∉ A.vertices)
    (he : {p, q} ∈ A.faces) :
    ∃ Ψ : ((A.starEdge p q w).link p).Iso (A.link p), ∀ y,
      (A.link p).support (Ψ.toHomeomorph y).1 =
        (starParent p q w (insert p (((A.starEdge p q w).link p).support y.1))).erase p := by
  have hpw : p ≠ w := fun h => hw (h ▸ mem_vertices_of_mem he (by simp))
  set g := Function.update id q w with hg
  have hgq : ∀ a, a ≠ q → g a = a := fun a ha => Function.update_of_ne ha _ _
  have hf : Set.InjOn g (A.link p).vertices := by
    intro a ha b hb h
    have hne : ∀ x ∈ (A.link p).vertices, x ≠ w := fun x hx hxw =>
      hw (hxw ▸ vertices_link_subset hx)
    rcases eq_or_ne a q with haq | haq <;> rcases eq_or_ne b q with hbq | hbq
    · exact haq.trans hbq.symm
    · rw [haq, hg, Function.update_self, ← hg, hgq b hbq] at h
      exact absurd h.symm (hne b hb)
    · rw [hbq, hg, Function.update_self, ← hg, hgq a haq] at h
      exact absurd h (hne a ha)
    · rwa [hgq a haq, hgq b hbq] at h
  obtain ⟨e, hE⟩ := exists_iso_map (A.link p) hf
  have key : ∀ K' : StratifiedComplex L (c + 1), K' = (A.link p).map g →
      ∃ Ψ : K'.Iso (A.link p), ∀ y, (A.link p).support (Ψ.toHomeomorph y).1 =
        (starParent p q w (insert p (K'.support y.1))).erase p := by
    rintro _ rfl
    refine ⟨e.symm, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := e.toHomeomorph.surjective y
    change (A.link p).support (e.toHomeomorph.symm _).1 = _
    rw [Homeomorph.symm_apply_apply, hE, support_markPoint hf]
    obtain ⟨hps, -, hins⟩ := mem_faces_link.1 x.2.2.2.1
    set S := (A.link p).support x.1
    have hwS : w ∉ S := fun h => hw (mem_vertices_of_mem hins (mem_insert_of_mem h))
    have hmem : ∀ a, a ∈ S.image g ↔ (a = w ∧ q ∈ S) ∨ (a ≠ q ∧ a ∈ S) := by
      intro a
      rw [mem_image]
      constructor
      · rintro ⟨b, hb, rfl⟩
        rcases eq_or_ne b q with rfl | hbq
        · exact Or.inl ⟨Function.update_self _ _ _, hb⟩
        · rw [hgq b hbq]
          exact Or.inr ⟨hbq, hb⟩
      · rintro (⟨rfl, h⟩ | ⟨ha, haS⟩)
        · exact ⟨q, h, Function.update_self _ _ _⟩
        · exact ⟨a, haS, hgq a ha⟩
    ext a
    simp only [starParent, mem_erase, mem_insert, hmem]
    grind
  exact key _ (link_starEdge_left hpq hw he)

/-- **The link of an old vertex of a starred complex**: it is isomorphic to the link in the
complex, each simplex going into the one from which it is cut off. -/
theorem exists_linkIso_starEdge (hpq : p ≠ q) (hw : w ∉ A.vertices) (he : {p, q} ∈ A.faces)
    {v : ℕ} (hv : v ≠ w) :
    ∃ Ψ : ((A.starEdge p q w).link v).Iso (A.link v), ∀ y,
      (A.link v).support (Ψ.toHomeomorph y).1 =
        (starParent p q w (insert v (((A.starEdge p q w).link v).support y.1))).erase v := by
  rcases eq_or_ne v p with rfl | hvp
  · exact exists_linkIso_starEdge_left hpq hw he
  rcases eq_or_ne v q with rfl | hvq
  · have key : ∀ K' : StratifiedComplex L c, K' = A.starEdge v p w →
        ∃ Ψ : (K'.link v).Iso (A.link v), ∀ y, (A.link v).support (Ψ.toHomeomorph y).1 =
          (starParent p v w (insert v ((K'.link v).support y.1))).erase v := by
      rintro _ rfl
      obtain ⟨Ψ, hΨ⟩ := exists_linkIso_starEdge_left hpq.symm hw (by rwa [pair_comm])
      exact ⟨Ψ, fun y => (hΨ y).trans (by rw [starParent, starParent, pair_comm v p])⟩
    exact key _ (starEdge_comm hpq)
  · have key : ∀ K' : StratifiedComplex L (c + 1), K' = (A.link v).starEdge p q w →
        ∃ Ψ : K'.Iso (A.link v), ∀ y, (A.link v).support (Ψ.toHomeomorph y).1 =
          (starParent p q w (insert v (K'.support y.1))).erase v := by
      rintro _ rfl
      obtain ⟨Ψ, hΨ⟩ := exists_starEdge_iso hpq
        (fun h => hw (vertices_link_subset h) : w ∉ (A.link v).vertices)
      refine ⟨Ψ, fun y => ?_⟩
      have hvS : v ∉ starParent p q w (((A.link v).starEdge p q w).support y.1) :=
        (mem_faces_link.1 (mem_faces_starEdge.1 y.2.2.2.1).2).1
      rw [hΨ]
      set S := ((A.link v).starEdge p q w).support y.1
      have hwI : w ∈ insert v S ↔ w ∈ S := by simp [hv.symm]
      conv_lhs => rw [← erase_insert hvS]
      congr 1
      simp only [starParent, hwI]
      split_ifs
      · rw [erase_insert_of_ne hv, insert_union]
      · rfl
    exact key _ (link_starEdge hpq hvp hvq hv)

variable {P P' Q Q' : StratifiedComplex L c} {Ψ : P'.Iso P} {Φ : P.Iso Q} {Φ' : P'.Iso Q'}

/-- A composite with an isomorphism that carries the vertex `u'` to `u` and the edge `s'` into
`s` maps them as the second isomorphism does. -/
theorem mapsTo_germ_iff_of_comp (hQ : ∀ y, Q'.support y = Q.support y)
    (h : ∀ y, (Φ'.toHomeomorph y).1 = (Φ.toHomeomorph (Ψ.toHomeomorph y)).1) {u u' : ℕ}
    (hu' : u' ∈ P'.vertices) (hΨ : Ψ.MapsTo {u'} {u}) :
    (∀ r, Φ.MapsTo {u} r ↔ Φ'.MapsTo {u'} r) ∧
      ∀ {r : ℕ}, Φ.MapsTo {u} {r} → ∀ {s s' : Finset ℕ}, s ∈ P.faces → s.card = 2 → u ∈ s →
        s' ∈ P'.faces → s'.card = 2 → u' ∈ s' → Ψ.MapsTo s' s →
          ∀ t, Φ.GermMapsTo u s t ↔ Φ'.GermMapsTo u' s' t := by
  have hback : ∀ y, (Φ.toHomeomorph y).1 = (Φ'.toHomeomorph (Ψ.toHomeomorph.symm y)).1 :=
    fun y => by rw [h, Homeomorph.apply_symm_apply]
  have hmap : ∀ r, Φ.MapsTo {u} r ↔ Φ'.MapsTo {u'} r := by
    intro r
    refine ⟨fun hr y hy => ?_, fun hr y hy => ?_⟩
    · rw [hQ, h]
      exact hr _ (hΨ y hy)
    · rw [← hQ, hback]
      exact hr _ ((hΨ.symm hu') y hy)
  refine ⟨hmap, fun {r} hr {s s'} hs hsc hus hs' hsc' hus' hss t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · obtain ⟨δ, hδ, hδ'⟩ :=
      Iso.GermMapsTo.trans (mem_vertices_of_mem hs' hus') hΨ ⟨1, one_pos, fun y hy _ => hss y hy⟩
        ht
    exact ⟨δ, hδ, fun y hy hyu => by rw [hQ, h]; exact hδ' y hy hyu⟩
  · have hgerm : Ψ.GermMapsTo u' s' s := ⟨1, one_pos, fun y hy _ => hss y hy⟩
    obtain ⟨δ, hδ, hδ'⟩ := Iso.GermMapsTo.trans (mem_vertices_of_mem hs hus) (hΨ.symm hu')
      (hgerm.symm hΨ hs' hsc' hus' hsc hus) ht
    exact ⟨δ, hδ, fun y hy hyu => by rw [← hQ, hback]; exact hδ' y hy hyu⟩

end DefectTQFT.StratifiedComplex
