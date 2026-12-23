/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Congr
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.Split
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.Net
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.RenamedComplex

/-!
# Choices on a complex under a renaming of its vertices

A renaming that is injective on the vertices carries the turns around lines, the order of the
sheets, the joining of triangles within surfaces and the links of points along, so choices on a
complex give choices on the renamed one, which fit together if the given ones do.

## Main results

* `DefectTQFT.GraphChoices.exists_renamed`: the choices on the renamed complex;
* `DefectTQFT.GraphChoices.IsFitting.renamed`: they fit together.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

/-- The product of the signs of a listing and of a longer one in terms of sorted listings. -/
theorem natSign_mul_natSign_append (σ : Finset ℕ → ℤˣ) {l m : List ℕ} (hl : l.Nodup)
    (hm : m.Nodup) :
    natSign σ l * natSign σ (l ++ m) = σ l.toFinset * σ (l.toFinset ∪ m.toFinset) *
      shuffleSign l.toFinset m.toFinset * (-1) ^ inversions m := by
  rw [natSign, natSign, List.toFinset_append, inversions_append hl hm, pow_add, pow_add,
    shuffleSign]
  calc σ l.toFinset * (-1) ^ inversions l *
        (σ (l.toFinset ∪ m.toFinset) * ((-1) ^ inversions l * (-1) ^ inversions m *
          (-1) ^ ((l.toFinset ×ˢ m.toFinset).filter fun p => p.2 < p.1).card))
      = σ l.toFinset * σ (l.toFinset ∪ m.toFinset) *
          (-1) ^ ((l.toFinset ×ˢ m.toFinset).filter fun p => p.2 < p.1).card *
          (-1) ^ inversions m * ((-1) ^ inversions l * (-1) ^ inversions l) := by ac_rfl
    _ = _ := by rw [Int.units_mul_self, mul_one]

theorem neg_one_pow_inversions_pair {a b : ℕ} (hab : a ≠ b) :
    (-1 : ℤˣ) ^ inversions [a, b] = if a < b then 1 else -1 := by
  rcases lt_or_gt_of_ne hab with h | h <;> simp [inversions, h, h.not_gt]

variable {k : Type u} [Field k] {K : StratifiedComplex (trivialRTLabel k) 0} {f : ℕ → ℕ}

open StratifiedComplex

/-- A renaming keeps the strata of dimension at most two. -/
theorem strata_map (hf : Set.InjOn f K.vertices) : SameStrata K (K.map f) f where
  injOn := hf
  label_image s i x _ hs := by
    rw [label_map_of_mem hf (mem_faces.2 (by rw [hs]; rfl)), hs]
  exists_preimage s' i x _ hs' := by
    obtain ⟨s, hs, rfl⟩ :=
      exists_of_mem_faces_map (P := K) (f := f) (t := s') (by rw [mem_faces, hs']; rfl)
    exact ⟨s, (label_map_of_mem hf hs).symm.trans hs', rfl⟩
  orient_image s i x _ hs hc := (orient_map_image hf ⟨⟨i, x⟩, hs, hc⟩).2

variable (hf : Set.InjOn f K.vertices)
include hf

/-- The factor at a line of a longer listing is carried along. -/
theorem orient_mul_orient_map (e : LineCell K) {m : List ℕ} (hm : m.Nodup)
    (hdis : ∀ a ∈ m, a ∉ e.cell) (htop : K.IsTop (e.cell ∪ m.toFinset)) :
    (K.map f).orient (e.cell.image f) * (K.map f).orient ((e.cell ∪ m.toFinset).image f) *
        shuffleSign (e.cell.image f) (m.toFinset.image f) * (-1) ^ inversions (m.map f) =
      K.orient e.cell * K.orient (e.cell ∪ m.toFinset) * shuffleSign e.cell m.toFinset *
        (-1) ^ inversions m := by
  set l := e.cell.sort (· ≤ ·) with hl
  have hlm : (l ++ m).Nodup :=
    (sort_nodup _ _).append hm fun a ha ha' => hdis a ha' ((mem_sort _).1 ha)
  have hV : ∀ a ∈ l ++ m, a ∈ K.vertices := fun a ha => by
    refine mem_vertices_of_mem htop.mem_faces ?_
    simpa [hl] using ha
  have hinj : ∀ {r : List ℕ}, (∀ a ∈ r, a ∈ l ++ m) → r.Nodup → (r.map f).Nodup :=
    fun hr hn => hn.map_on fun a ha b hb h => hf (hV a (hr a ha)) (hV b (hr b hb)) h
  have h1 := natSign_mul_natSign_append (K.map f).orient
    (hinj (fun a ha => List.mem_append_left m ha) (sort_nodup _ _))
    (hinj (fun a ha => List.mem_append_right l ha) hm)
  have h2 := natSign_mul_natSign_append K.orient (sort_nodup e.cell (· ≤ ·)) hm
  rw [← List.map_append, natSign_orient_map hf (sort_nodup _ _)
      (by rw [sort_toFinset]; exact ⟨_, e.label_eq, e.card_eq⟩),
    natSign_orient_map hf hlm (by rwa [List.toFinset_append, hl, sort_toFinset]), h2] at h1
  have himg : ∀ r : List ℕ, (r.map f).toFinset = r.toFinset.image f := fun r => by
    ext a; simp
  simp only [himg, hl, sort_toFinset, ← image_union] at h1
  exact h1.symm

/-- A renaming keeps the signs of sheets. -/
theorem sheetSign_surfaceMap (e : LineCell K) (t : SurfaceCell K) (ht : e.cell ⊆ t.cell) :
    sheetSign ((strata_map hf).lineMap e) ((strata_map hf).surfaceMap t) = sheetSign e t := by
  obtain ⟨q, hq⟩ : ∃ q, t.cell \ e.cell = {q} := card_eq_one.1 (by
    rw [card_sdiff_of_subset ht]; have := e.card_eq; have := t.card_eq; omega)
  have hun : e.cell ∪ ([q] : List ℕ).toFinset = t.cell := by
    rw [List.toFinset_cons, List.toFinset_nil, insert_empty, ← hq, union_sdiff_of_subset ht]
  have hd : t.cell.image f \ e.cell.image f = ({q} : Finset ℕ).image f := by
    rw [← hq, image_sdiff_of_injOn (hf.mono (coe_subset_vertices t.mem_faces)) ht]
  have h := orient_mul_orient_map hf e (m := [q]) (List.nodup_singleton q)
    (fun a ha => by
      rw [List.mem_singleton.1 ha]
      exact (mem_sdiff.1 (hq ▸ mem_singleton_self q)).2)
    (by rw [hun]; exact ⟨_, t.label_eq, t.card_eq⟩)
  simp only [List.map_singleton, List.toFinset_cons, List.toFinset_nil, insert_empty, inversions,
    List.countP_nil, add_zero, pow_zero, mul_one] at h
  rw [show e.cell ∪ ({q} : Finset ℕ) = t.cell by simpa using hun] at h
  simp only [sheetSign, SameStrata.lineMap, SameStrata.surfaceMap, LineCell.cell_mk,
    SurfaceCell.cell_mk, hd, hq, mul_assoc] at h ⊢
  rw [h]

/-- Turns go to turns. -/
theorem isTurn_lineMap_iff (e : LineCell K) {a b : ℕ} (ha : a ∈ K.vertices) (hb : b ∈ K.vertices) :
    IsTurn ((strata_map hf).lineMap e) (f a) (f b) ↔ IsTurn e a b := by
  have hins : ((strata_map hf).lineMap e).cell = e.cell.image f := rfl
  have hmem : ∀ {c}, c ∈ K.vertices → (f c ∈ e.cell.image f ↔ c ∈ e.cell) := fun {c} hc => by
    refine ⟨fun h => ?_, mem_image_of_mem f⟩
    obtain ⟨d, hd, hdc⟩ := mem_image.1 h
    exact hf (mem_vertices_of_mem e.mem_faces hd) hc hdc ▸ hd
  simp only [IsTurn, hins, hmem ha, hmem hb, ne_eq, hf.eq_iff ha hb]
  refine and_congr_right fun hab => and_congr_right fun hae => and_congr_right fun hbe => ?_
  have himg : insert (f a) (insert (f b) (e.cell.image f)) =
      (insert a (insert b e.cell)).image f := by simp
  have hsubV : insert a (insert b e.cell) ⊆ K.vertexFinset := by
    simp only [insert_subset_iff, mem_vertexFinset]
    exact ⟨ha, hb, subset_vertexFinset e.mem_faces⟩
  rw [himg, label_map_image hf hsubV]
  refine and_congr_right fun hlab => ?_
  have hS4 : e.cell ∪ ([a, b] : List ℕ).toFinset = insert a (insert b e.cell) := by
    ext c; simp
  have htop : K.IsTop (insert a (insert b e.cell)) := by
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 hlab
    refine ⟨σ, hσ, ?_⟩
    have h1 := K.card_le hσ
    have h2 := σ.1.is_le
    rw [card_insert_of_notMem (by simp [hab, hae]), card_insert_of_notMem hbe] at h1 ⊢
    have := e.card_eq
    omega
  have hab' : f a ≠ f b := fun h => hab (hf ha hb h)
  have h := orient_mul_orient_map hf e (m := [a, b]) (by simp [hab])
    (by simp [hae, hbe]) (by rwa [hS4])
  rw [hS4, List.map_cons, List.map_singleton, neg_one_pow_inversions_pair hab,
    neg_one_pow_inversions_pair hab', show ([a, b] : List ℕ).toFinset = {a, b} by simp,
    show ({a, b} : Finset ℕ).image f = {f a, f b} by simp] at h
  rw [h]

/-- The order of the sheets is kept. -/
theorem isNextSheet_surfaceMap_iff (e : LineCell K) (t t' : SurfaceCell K) :
    IsNextSheet ((strata_map hf).lineMap e) ((strata_map hf).surfaceMap t)
        ((strata_map hf).surfaceMap t') ↔
      IsNextSheet e t t' := by
  have hins : ((strata_map hf).lineMap e).cell = e.cell.image f := rfl
  have hinsV : ∀ {c : ℕ}, c ∈ K.vertices → insert c e.cell ⊆ K.vertexFinset := fun {c} hc => by
    simp only [insert_subset_iff, mem_vertexFinset]
    exact ⟨hc, subset_vertexFinset e.mem_faces⟩
  have hsurf : ∀ {c : ℕ}, c ∈ K.vertices →
      ((∃ s : SurfaceCell (K.map f), s.cell = insert (f c) (e.cell.image f)) ↔
        ∃ s : SurfaceCell K, s.cell = insert c e.cell) := fun {c} hc => by
    refine ⟨fun ⟨s, hs⟩ => ?_, fun ⟨s, hs⟩ => ⟨(strata_map hf).surfaceMap s, ?_⟩⟩
    · obtain ⟨s, rfl⟩ := (strata_map hf).surfaceMap_bijective.2 s
      refine ⟨s, ?_⟩
      have hs' : s.cell.image f = (insert c e.cell).image f := by
        rw [image_insert]; exact hs
      rw [← filter_image_of_injOn hf (subset_vertexFinset s.mem_faces), hs',
        filter_image_of_injOn hf (hinsV hc)]
    · rw [← image_insert, ← hs]; rfl
  have hturnV : ∀ {a b}, IsTurn e a b → a ∈ K.vertices ∧ b ∈ K.vertices := fun h =>
    ⟨mem_vertices_of_mem h.2.2.2.1 (mem_insert_self _ _),
      mem_vertices_of_mem h.2.2.2.1 (mem_insert_of_mem (mem_insert_self _ _))⟩
  have hturnim : ∀ {a' b'}, IsTurn ((strata_map hf).lineMap e) a' b' →
      ∃ a ∈ K.vertices, ∃ b ∈ K.vertices, f a = a' ∧ f b = b' := fun {a' b'} h => by
    have hV : ∀ c ∈ insert a' (insert b' ((strata_map hf).lineMap e).cell), c ∈ f '' K.vertices :=
      fun c hc => vertices_map hf ▸ mem_vertices_of_mem h.2.2.2.1 hc
    obtain ⟨a, ha, rfl⟩ := hV a' (mem_insert_self _ _)
    obtain ⟨b, hb, rfl⟩ := hV b' (mem_insert_of_mem (mem_insert_self _ _))
    exact ⟨a, ha, b, hb, rfl, rfl⟩
  constructor
  · rintro ⟨ht, ht', p', q', r', hp, hq, hpr, hrq⟩
    obtain ⟨r, hr, q, hqV, rfl, rfl⟩ := hturnim hrq
    obtain ⟨p, hpV, rfl⟩ : p' ∈ f '' K.vertices :=
      vertices_map hf ▸ mem_vertices_of_mem ((strata_map hf).surfaceMap t).mem_faces
        (hp ▸ mem_insert_self p' _)
    refine ⟨subset_of_image_subset hf e.mem_faces t.mem_faces ht,
      subset_of_image_subset hf e.mem_faces t'.mem_faces ht', p, q, r, ?_, ?_, ?_,
      (isTurn_lineMap_iff hf e hr hqV).1 hrq⟩
    · rw [← filter_image_of_injOn hf (subset_vertexFinset t.mem_faces),
        show t.cell.image f = (insert p e.cell).image f from
          hp.symm.trans (image_insert f p e.cell).symm,
        filter_image_of_injOn hf (hinsV hpV)]
    · rw [← filter_image_of_injOn hf (subset_vertexFinset t'.mem_faces),
        show t'.cell.image f = (insert q e.cell).image f from
          hq.symm.trans (image_insert f q e.cell).symm,
        filter_image_of_injOn hf (hinsV hqV)]
    · suffices key : ∀ a' b',
          Relation.ReflTransGen (fun a b => IsTurn ((strata_map hf).lineMap e) a b ∧
          ∀ s : SurfaceCell (K.map f), s.cell ≠ insert b ((strata_map hf).lineMap e).cell) a' b' →
          ∀ a ∈ K.vertices, ∀ b ∈ K.vertices, f a = a' → f b = b' →
            Relation.ReflTransGen (fun a b => IsTurn e a b ∧
              ∀ s : SurfaceCell K, s.cell ≠ insert b e.cell) a b from
        key _ _ hpr p hpV r hr rfl rfl
      intro a' b' h
      induction h with
      | refl =>
        intro a ha b hb h1 h2
        rw [hf ha hb (h1.trans h2.symm)]
      | @tail x y _ hxy ih =>
        intro a ha b hb h1 h2
        obtain ⟨x, hxV, y, hyV, rfl, rfl⟩ := hturnim hxy.1
        obtain rfl := hf hb hyV h2
        refine (ih a ha x hxV h1 rfl).tail
          ⟨(isTurn_lineMap_iff hf e hxV hb).1 hxy.1, fun s hs => ?_⟩
        obtain ⟨s', hs'⟩ := (hsurf hb).2 ⟨s, hs⟩
        exact hxy.2 s' hs'
  · rintro ⟨ht, ht', p, q, r, hp, hq, hpr, hrq⟩
    refine ⟨image_subset_image ht, image_subset_image ht', f p, f q, f r, ?_, ?_, ?_,
      (isTurn_lineMap_iff hf e (hturnV hrq).1 (hturnV hrq).2).2 hrq⟩
    · rw [hins, ← image_insert, hp]; rfl
    · rw [hins, ← image_insert, hq]; rfl
    · refine Relation.ReflTransGen.lift f (fun a b hab => ⟨?_, fun s hs => ?_⟩) _ _ hpr
      · exact (isTurn_lineMap_iff hf e (hturnV hab.1).1 (hturnV hab.1).2).2 hab.1
      · obtain ⟨s', hs'⟩ := (hsurf (hturnV hab.1).2).1 ⟨s, hs⟩
        exact hab.2 s' hs'

/-- Joining within surfaces is kept. -/
theorem surfaceJoined_surfaceMap_iff {v : ℕ} (hv : v ∈ K.vertices) (t t' : SurfaceCell K) :
    SurfaceJoined (K.map f) {f v} ((strata_map hf).surfaceMap t) ((strata_map hf).surfaceMap t') ↔
      SurfaceJoined K {v} t t' := by
  constructor
  · suffices key : ∀ s', SurfaceJoined (K.map f) {f v} ((strata_map hf).surfaceMap t) s' →
        ∀ r, (strata_map hf).surfaceMap r = s' → SurfaceJoined K {v} t r from
      fun h => key _ h t' rfl
    intro s' h
    induction h with
    | refl =>
      intro r hr
      rw [(strata_map hf).surfaceMap_bijective.1 hr]
      exact Relation.ReflTransGen.refl
    | @tail x y _ hxy ih =>
      intro r hr
      obtain ⟨x, rfl⟩ := (strata_map hf).surfaceMap_bijective.2 x
      subst hr
      obtain ⟨g', σ, hvg, hgx, hgy, hc, hl⟩ := hxy
      obtain ⟨g, hg, rfl⟩ :=
        exists_of_mem_faces_map (P := K) (f := f) (t := g') (by rw [mem_faces, hl]; rfl)
      rw [label_map_of_mem hf hg] at hl
      refine (ih x rfl).tail ⟨g, σ, ?_, subset_of_image_subset hf hg x.mem_faces hgx,
        subset_of_image_subset hf hg r.mem_faces hgy, card_image_of_mem hf hg ▸ hc, hl⟩
      rw [singleton_subset_iff] at hvg ⊢
      obtain ⟨u, hu, huv⟩ := mem_image.1 hvg
      exact hf (mem_vertices_of_mem hg hu) hv huv ▸ hu
  · refine Relation.ReflTransGen.lift (strata_map hf).surfaceMap (fun a b hab => ?_) t t'
    obtain ⟨g, σ, hvg, hga, hgb, hc, hl⟩ := hab
    have hg : g ∈ K.faces := mem_faces.2 (by rw [hl]; rfl)
    refine ⟨g.image f, σ, ?_, image_subset_image hga, image_subset_image hgb,
      (card_image_of_mem hf hg).symm ▸ hc, (label_map_of_mem hf hg).trans hl⟩
    rw [singleton_subset_iff] at hvg ⊢
    exact mem_image_of_mem f hvg

/-- The marking of the image of an edge. -/
def Marking.rename {e : LineCell K} (m : Marking e) : Marking ((strata_map hf).lineMap e) :=
  let eq : {t : SurfaceCell K // e.cell ⊆ t.cell} ≃
      {t : SurfaceCell (K.map f) // ((strata_map hf).lineMap e).cell ⊆ t.cell} :=
    Equiv.ofBijective (fun t => ⟨(strata_map hf).surfaceMap t.1, image_subset_image t.2⟩)
      ⟨fun t t' h => Subtype.ext ((strata_map hf).surfaceMap_bijective.1 (congrArg Subtype.val h)),
        fun ⟨t', ht'⟩ => by
          obtain ⟨t, rfl⟩ := (strata_map hf).surfaceMap_bijective.2 t'
          exact ⟨⟨t, subset_of_image_subset hf e.mem_faces t.mem_faces ht'⟩, rfl⟩⟩
  ⟨eq.symm.trans m.number, fun t' => by
    obtain ⟨t, rfl⟩ := eq.surjective t'
    change e.label.sheet (m.number (eq.symm (eq t))) = _
    rw [Equiv.symm_apply_apply]
    refine (m.sheet_eq t).trans ?_
    rw [← sheetSign_surfaceMap hf e t.1 t.2]
    rfl, fun t₁ t₂ h => by
    obtain ⟨t, rfl⟩ := eq.surjective t₁
    obtain ⟨t', rfl⟩ := eq.surjective t₂
    change m.number (eq.symm (eq t')) = finRotate _ (m.number (eq.symm (eq t)))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact m.next_eq t t' ((isNextSheet_surfaceMap_iff hf e t.1 t'.1).1 h)⟩

theorem Marking.number_rename {e : LineCell K} (m : Marking e)
    (t : {t : SurfaceCell K // e.cell ⊆ t.cell}) :
    (m.rename hf).number ⟨(strata_map hf).surfaceMap t.1, image_subset_image t.2⟩ = m.number t := by
  refine congrArg m.number ((Equiv.symm_apply_eq _).2 ?_)
  rfl

namespace GraphChoices

/-- Choices on a complex give choices on the renamed complex. -/
theorem exists_renamed (c : GraphChoices K) :
    ∃ c' : GraphChoices (K.map f), (strata_map hf).Corresponds c c' ∧
      ∀ (z : PointVertex K) (u : ℕ) (s p : Finset ℕ), u ∈ K.vertices → s ⊆ K.vertexFinset →
        ((c'.pointIso ((strata_map hf).pointVertexMap z)).GermMapsTo (f u) (s.image f) p ↔
          (c.pointIso z).GermMapsTo u s p) := by
  let eL := Equiv.ofBijective _ (strata_map hf).lineMap_bijective
  let eS := Equiv.ofBijective _ (strata_map hf).surfaceVertexMap_bijective
  let eP := Equiv.ofBijective _ (strata_map hf).pointVertexMap_bijective
  have key : ∀ z : PointVertex K, ∃ Φ : ((K.map f).link ((strata_map hf).pointVertexMap z).1.1).Iso
      (((strata_map hf).pointVertexMap z).1.2.linkModel
        ((K.map f).orient {((strata_map hf).pointVertexMap z).1.1})),
      (∀ s : Finset ℕ, s ⊆ K.vertexFinset → ∀ p,
        (Φ.MapsTo (s.image f) p ↔ (c.pointIso z).MapsTo s p)) ∧
      ∀ (u : ℕ) (s p : Finset ℕ), u ∈ K.vertices → s ⊆ K.vertexFinset →
        (Φ.GermMapsTo (f u) (s.image f) p ↔ (c.pointIso z).GermMapsTo u s p) := by
    intro z
    have hz : z.1.1 ∈ K.vertices := mem_faces.2 (by rw [z.2]; rfl)
    have hflink : Set.InjOn f (K.link z.1.1).vertices := hf.mono vertices_link_subset
    have ho : (K.map f).orient {f z.1.1} = K.orient {z.1.1} := by
      have := (strata_map hf).orient_image {z.1.1} 0 _ (by decide) z.2 rfl
      rwa [image_singleton, show relabelSign f {z.1.1} = 1 by
        simp [relabelSign, filter_singleton], mul_one] at this
    obtain ⟨a, ha⟩ := exists_iso_map (K.link z.1.1) hflink
    refine ⟨(a.symm.trans (c.pointIso z)).ofEq (link_map hf hz) (congrArg z.1.2.linkModel ho),
      ?_, ?_⟩
    all_goals
      have hsupp : ∀ x, ((K.link z.1.1).map f).support (a.toHomeomorph x).1 =
          ((K.link z.1.1).support x.1).image f := fun x => by
        rw [ha x, support_markPoint hflink]
      have hinj : ∀ x : (K.link z.1.1).Space, ∀ s ⊆ K.vertexFinset,
          ((K.link z.1.1).support x.1).image f = s.image f → (K.link z.1.1).support x.1 = s :=
        fun x s hs h => by
          have hsub : (K.link z.1.1).support x.1 ⊆ K.vertexFinset := fun v hv =>
            mem_vertexFinset.2 (vertices_link_subset (mem_vertexFinset.1 (mem_filter.1 hv).1))
          rw [← filter_image_of_injOn hf hs, ← h]
          exact (filter_image_of_injOn hf hsub).symm
    · intro s hs p
      refine Iso.mapsTo_ofEq.trans ?_
      constructor
      · intro h x hx
        have := h (a.toHomeomorph x) (by rw [hsupp, hx])
        simpa [Iso.trans, Iso.symm] using this
      · intro h y hy
        obtain ⟨x, rfl⟩ := a.toHomeomorph.surjective y
        have := h x (hinj x s hs (by rw [← hsupp]; exact hy))
        simpa [Iso.trans, Iso.symm] using this
    · intro u s p hu hs
      refine Iso.germMapsTo_ofEq.trans ?_
      have hcoord : ∀ x, (a.toHomeomorph x).1 (f u) = x.1 u := fun x => by
        rw [ha x]
        by_cases huL : u ∈ (K.link z.1.1).vertexFinset
        · exact markPoint_apply hflink huL x.1
        · rw [x.2.2.1 u huL]
          refine markPoint_eq_zero (fun h => ?_) _
          obtain ⟨v, hv, hvu⟩ := mem_image.1 h
          obtain rfl := hf (vertices_link_subset (mem_vertexFinset.1 hv)) hu hvu
          exact huL hv
      constructor
      · rintro ⟨δ, hδ, h⟩
        refine ⟨δ, hδ, fun x hx hxu => ?_⟩
        have := h (a.toHomeomorph x) (by rw [hsupp, hx]) (by rwa [hcoord])
        simpa [Iso.trans, Iso.symm] using this
      · rintro ⟨δ, hδ, h⟩
        refine ⟨δ, hδ, fun y hy hyu => ?_⟩
        obtain ⟨x, rfl⟩ := a.toHomeomorph.surjective y
        have := h x (hinj x s hs (by rw [← hsupp]; exact hy)) (by rwa [← hcoord])
        simpa [Iso.trans, Iso.symm] using this
  choose Φ hΦ hΦg using key
  obtain ⟨c', hm, ht, ha, hp⟩ : ∃ c' : GraphChoices (K.map f),
      (∀ e, c'.marking ((strata_map hf).lineMap e) = (c.marking e).rename hf) ∧
      (∀ e : LineCell K, ∀ v ∈ K.vertices, c'.turn ((strata_map hf).lineMap e) (f v) = c.turn e v) ∧
      (∀ z, c'.anchor ((strata_map hf).surfaceVertexMap z) =
        (strata_map hf).surfaceMap (c.anchor z)) ∧
      ∀ z, c'.pointIso ((strata_map hf).pointVertexMap z) = Φ z :=
    ⟨(eL.piCongrLeft (fun e' => Marking e') fun e => (c.marking e).rename hf,
      fun e' v => c.turn (eL.symm e') (Function.invFunOn f K.vertices v),
      fun z' => (strata_map hf).surfaceMap (c.anchor (eS.symm z')),
      eP.piCongrLeft (fun z' : PointVertex (K.map f) => ((K.map f).link z'.1.1).Iso
        (z'.1.2.linkModel ((K.map f).orient {z'.1.1}))) Φ),
      fun e => Equiv.piCongrLeft_apply_apply _ eL _ e,
      fun e v hv => by
        change c.turn (eL.symm (eL e)) _ = _
        rw [Equiv.symm_apply_apply, hf.leftInvOn_invFunOn hv],
      fun z => by
        change (strata_map hf).surfaceMap (c.anchor (eS.symm (eS z))) = _
        rw [Equiv.symm_apply_apply],
      fun z => Equiv.piCongrLeft_apply_apply _ eP _ z⟩
  refine ⟨c', ⟨fun e t => ?_, fun e v hv => ht e v (mem_vertices_of_mem e.mem_faces hv), ha,
    fun z s hs p => by rw [hp]; exact hΦ z s hs p⟩,
    fun z u s p hu hs => by rw [hp]; exact hΦg z u s p hu hs⟩
  rw [hm, Marking.number_rename]

variable {hf} {E E' : NetEnds k} {c : GraphChoices K} {c' : GraphChoices (K.map f)}

/-- The renamed choices fit together. -/
theorem IsFitting.renamed (hc : c.IsFitting E) (h : (strata_map hf).Corresponds c c')
    (hgerm : ∀ (z : PointVertex K) (u : ℕ) (s p : Finset ℕ),
      u ∈ K.vertices → s ⊆ K.vertexFinset →
        ((c'.pointIso ((strata_map hf).pointVertexMap z)).GermMapsTo (f u) (s.image f) p ↔
          (c.pointIso z).GermMapsTo u s p))
    (hsub : ↑E.faces ⊆ K.faces) (hE : ∀ t, t ∈ E'.faces ↔ ∃ s ∈ E.faces, s.image f = t)
    (hnum : ∀ v, ∀ s ∈ E.faces, v ∈ s → E'.number (f v) (s.image f) = E.number v s) :
    c'.IsFitting E' := by
  have hend : ∀ {v}, v ∈ K.vertices → ({f v} ∈ E'.faces ↔ {v} ∈ E.faces) := fun {v} hv => by
    rw [hE]
    refine ⟨fun ⟨s, hs, hsv⟩ => ?_, fun h => ⟨{v}, h, image_singleton f v⟩⟩
    rwa [← eq_of_image_eq hf (hsub hs) hv (hsv.trans (image_singleton f v).symm)]
  have hnum' : ∀ (e : LineCell K) v, v ∈ e.cell → ∀ t : {t : SurfaceCell K // e.cell ⊆ t.cell},
      ((finRotate _ ^ c'.turn ((strata_map hf).lineMap e) (f v))
        ((c'.marking ((strata_map hf).lineMap e)).number
        ⟨(strata_map hf).surfaceMap t.1, image_subset_image t.2⟩) : ℕ) =
        ((finRotate _ ^ c.turn e v) ((c.marking e).number t)) := fun e v hv t => by
    rw [h.turn e v hv,
      show (c'.marking ((strata_map hf).lineMap e)).number
        ⟨(strata_map hf).surfaceMap t.1, image_subset_image t.2⟩ = (c.marking e).number t from
        Fin.ext (h.number e t)]
    rfl
  have hpre : ∀ (e : LineCell K) {v'}, v' ∈ ((strata_map hf).lineMap e).cell →
      ∃ v ∈ e.cell, f v = v' := fun e {v'} hv => mem_image.1 hv
  have hsheet : ∀ (e : LineCell K)
      (t' : {t : SurfaceCell (K.map f) // ((strata_map hf).lineMap e).cell ⊆ t.cell}),
      ∃ t : {t : SurfaceCell K // e.cell ⊆ t.cell},
        t' = ⟨(strata_map hf).surfaceMap t.1, image_subset_image t.2⟩ := fun e ⟨t', ht'⟩ => by
    obtain ⟨t, rfl⟩ := (strata_map hf).surfaceMap_bijective.2 t'
    exact ⟨⟨t, subset_of_image_subset hf e.mem_faces t.mem_faces ht'⟩, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e' v' hv'
    obtain ⟨e, rfl⟩ := (strata_map hf).lineMap_bijective.2 e'
    obtain ⟨v, hv, rfl⟩ := hpre e hv'
    rw [h.turn e v hv]
    exact hc.isSymmetry e v hv
  · intro z'
    obtain ⟨z, rfl⟩ := (strata_map hf).surfaceVertexMap_bijective.2 z'
    rw [h.anchor]
    exact ⟨mem_image_of_mem f (hc.anchor_mem z).1, (hc.anchor_mem z).2⟩
  · intro v' x hv' hE' e' e'' t t' hve hve' hjoin
    obtain ⟨e, rfl⟩ := (strata_map hf).lineMap_bijective.2 e'
    obtain ⟨e₁, rfl⟩ := (strata_map hf).lineMap_bijective.2 e''
    obtain ⟨v, hv, rfl⟩ := hpre e hve
    obtain ⟨v₁, hv₁, hvv⟩ := hpre e₁ hve'
    have hvV := mem_vertices_of_mem e.mem_faces hv
    obtain rfl := hf (mem_vertices_of_mem e₁.mem_faces hv₁) hvV hvv
    obtain ⟨t, rfl⟩ := hsheet e t
    obtain ⟨t', rfl⟩ := hsheet e₁ t'
    rw [hnum' e v₁ hv, hnum' e₁ v₁ hv₁]
    refine hc.turn_line v₁ x ?_ (mt (hend hvV).2 hE') e e₁ t t' hv hv₁
      ((surfaceJoined_surfaceMap_iff hf hvV _ _).1 hjoin)
    rwa [← image_singleton, label_map_of_mem hf hvV] at hv'
  · intro e' v' t t₁ s' hve hE' hjoin hs' hcard hvs hst
    obtain ⟨e, rfl⟩ := (strata_map hf).lineMap_bijective.2 e'
    obtain ⟨v, hv, rfl⟩ := hpre e hve
    have hvV := mem_vertices_of_mem e.mem_faces hv
    obtain ⟨t, rfl⟩ := hsheet e t
    obtain ⟨t₁, rfl⟩ := (strata_map hf).surfaceMap_bijective.2 t₁
    obtain ⟨s, hs, rfl⟩ := (hE s').1 hs'
    have hvs' : v ∈ s := by
      obtain ⟨u, hu, huv⟩ := mem_image.1 hvs
      exact hf (mem_vertices_of_mem (hsub hs) hu) hvV huv ▸ hu
    rw [hnum' e v hv, hnum v s hs hvs']
    exact hc.turn_end e v t t₁ s hv ((hend hvV).1 hE')
      ((surfaceJoined_surfaceMap_iff hf hvV _ _).1 hjoin) hs
      (card_image_of_mem hf (hsub hs) ▸ hcard) hvs'
      (subset_of_image_subset hf (hsub hs) t₁.mem_faces hst)
  · intro z' e' p t t₀ u' he hmaps hg
    obtain ⟨z, rfl⟩ := (strata_map hf).pointVertexMap_bijective.2 z'
    obtain ⟨e, rfl⟩ := (strata_map hf).lineMap_bijective.2 e'
    obtain ⟨t, rfl⟩ := hsheet e t
    have hzmem : f z.1.1 ∈ ((strata_map hf).lineMap e).cell := by rw [he]; exact mem_insert_self _ _
    have hz : z.1.1 ∈ K.vertices := mem_faces.2 (by rw [z.2]; rfl)
    obtain ⟨v, hv, hvz⟩ := hpre e hzmem
    obtain rfl := hf (mem_vertices_of_mem e.mem_faces hv) hz hvz
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ e.cell, f u = u' :=
      hpre e (by rw [he]; exact mem_insert_of_mem (mem_singleton_self u'))
    have huV := mem_vertices_of_mem e.mem_faces hu
    have he' : e.cell = {z.1.1, u} := by
      rw [← filter_image_of_injOn hf (subset_vertexFinset e.mem_faces),
        show e.cell.image f = ({z.1.1, u} : Finset ℕ).image f by
          rw [image_insert, image_singleton]; exact he,
        filter_image_of_injOn hf (by simp [insert_subset_iff, mem_vertexFinset, hz, huV])]
    refine (hnum' e z.1.1 hv t).trans (hc.turn_point z e p t t₀ u he' ?_ ?_)
    · exact (h.mapsTo z {u} (singleton_subset_iff.2 (mem_vertexFinset.2 huV)) p.cell).1
        (by simpa only [image_singleton] using hmaps)
    · refine (hgerm z u _ _ huV ?_).1 ?_
      · exact (erase_subset _ _).trans (subset_vertexFinset t.1.mem_faces)
      · rw [image_erase_of_mem (hf.mono (coe_subset_vertices t.1.mem_faces)) (t.2 hv)]
        exact hg

end GraphChoices

end DefectTQFT
