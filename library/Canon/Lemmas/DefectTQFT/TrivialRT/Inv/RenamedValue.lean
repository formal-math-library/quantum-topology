/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.RenamedChoices
import Canon.Lemmas.DefectTQFT.TrivialRT.IndexSum

/-!
# The value under a renaming of the vertices

Corresponding choices on a complex and on the renamed one have one value, for data of the ends
that correspond.

## Main results

* `DefectTQFT.GraphChoices.netValue_renamed`.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

/-- A product of a symmetric function over the pairs ordered by a key does not depend on the key
and is carried along injective maps. -/
theorem prod_filter_lt_image {α β M : Type*} [DecidableEq α] [DecidableEq β] [CommMonoid M]
    {T : Finset α} {φ : α → β} (hφ : Set.InjOn φ T) {κ : α → ℕ} {κ' : β → ℕ}
    (hκ : Set.InjOn κ T) (hκ' : Set.InjOn κ' (T.image φ)) {g : α → α → M} {g' : β → β → M}
    (hg : ∀ a ∈ T, ∀ b ∈ T, g' (φ a) (φ b) = g a b ∧ g' (φ b) (φ a) = g a b) :
    ∏ q ∈ (T.image φ ×ˢ T.image φ).filter (fun q => κ' q.1 < κ' q.2), g' q.1 q.2 =
      ∏ q ∈ (T ×ˢ T).filter (fun q => κ q.1 < κ q.2), g q.1 q.2 := by
  refine (prod_bij (fun q _ => if κ' (φ q.1) < κ' (φ q.2) then (φ q.1, φ q.2) else (φ q.2, φ q.1))
    ?_ ?_ ?_ ?_).symm
  · intro q hq
    obtain ⟨hqT, hlt⟩ := mem_filter.1 hq
    obtain ⟨ha, hb⟩ := mem_product.1 hqT
    have hne : κ' (φ q.1) ≠ κ' (φ q.2) := fun h => hlt.ne (congrArg κ (hφ ha hb
      (hκ' (mem_coe.2 (mem_image_of_mem φ ha)) (mem_coe.2 (mem_image_of_mem φ hb)) h)))
    split_ifs with h
    · exact mem_filter.2 ⟨mem_product.2 ⟨mem_image_of_mem φ ha, mem_image_of_mem φ hb⟩, h⟩
    · exact mem_filter.2 ⟨mem_product.2 ⟨mem_image_of_mem φ hb, mem_image_of_mem φ ha⟩,
        lt_of_le_of_ne (not_lt.1 h) hne.symm⟩
  · intro q hq r hr h
    obtain ⟨hqT, hlt⟩ := mem_filter.1 hq
    obtain ⟨hrT, hlt'⟩ := mem_filter.1 hr
    obtain ⟨ha, hb⟩ := mem_product.1 hqT
    obtain ⟨hc, hd⟩ := mem_product.1 hrT
    split_ifs at h <;> simp only [Prod.mk.injEq] at h
    all_goals first
      | exact Prod.ext (hφ ha hc h.1) (hφ hb hd h.2)
      | exact Prod.ext (hφ ha hc h.2) (hφ hb hd h.1)
      | (rw [hφ ha hd h.1, hφ hb hc h.2] at hlt; exact absurd hlt hlt'.asymm)
      | (rw [hφ ha hd h.2, hφ hb hc h.1] at hlt; exact absurd hlt hlt'.asymm)
  · intro r hr
    obtain ⟨hrT, hlt⟩ := mem_filter.1 hr
    obtain ⟨ha', hb'⟩ := mem_product.1 hrT
    obtain ⟨a, ha, hea⟩ := mem_image.1 ha'
    obtain ⟨b, hb, heb⟩ := mem_image.1 hb'
    rw [← hea, ← heb] at hlt
    rcases lt_trichotomy (κ a) (κ b) with h | h | h
    · exact ⟨(a, b), mem_filter.2 ⟨mem_product.2 ⟨ha, hb⟩, h⟩,
        (if_pos hlt).trans (Prod.ext hea heb)⟩
    · exact absurd hlt (by rw [hκ ha hb h]; exact lt_irrefl _)
    · exact ⟨(b, a), mem_filter.2 ⟨mem_product.2 ⟨hb, ha⟩, h⟩,
        (if_neg hlt.asymm).trans (Prod.ext hea heb)⟩
  · intro q hq
    obtain ⟨ha, hb⟩ := mem_product.1 (mem_filter.1 hq).1
    split_ifs
    exacts [(hg _ ha _ hb).1.symm, (hg _ ha _ hb).2.symm]

variable {k : Type u} [Field k] {K : StratifiedComplex (trivialRTLabel k) 0} {f : ℕ → ℕ}

open StratifiedComplex

/-- The place of an index in the renamed complex. -/
def renameSlot (f : ℕ → ℕ) : Slot → Slot :=
  Sum.map (fun q => (q.1.image f, q.2.image f)) fun q => (q.1, f q.2)

/-- The places of indices on simplices and vertices. -/
def IsSlotOn (K : StratifiedComplex (trivialRTLabel k) 0) : Slot → Prop
  | .inl q => q.1 ⊆ K.vertexFinset ∧ q.2 ⊆ K.vertexFinset
  | .inr q => q.2 ∈ K.vertices

theorem injOn_renameSlot (hf : Set.InjOn f K.vertices) :
    Set.InjOn (renameSlot f) {i | IsSlotOn K i} := by
  rintro (⟨a, b⟩ | ⟨p, v⟩) hi (⟨a', b'⟩ | ⟨p', v'⟩) hj h
  · simp only [renameSlot, Sum.map_inl, Sum.inl.injEq, Prod.mk.injEq] at h
    obtain ⟨ha, hb⟩ : a ⊆ K.vertexFinset ∧ b ⊆ K.vertexFinset := hi
    obtain ⟨ha', hb'⟩ : a' ⊆ K.vertexFinset ∧ b' ⊆ K.vertexFinset := hj
    rw [← filter_image_of_injOn hf ha, ← filter_image_of_injOn hf hb, h.1, h.2,
      filter_image_of_injOn hf ha', filter_image_of_injOn hf hb']
  · simp [renameSlot] at h
  · simp [renameSlot] at h
  · simp only [renameSlot, Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, hvv⟩ := h
    obtain rfl : v = v' := hf (show v ∈ K.vertices from hi) (show v' ∈ K.vertices from hj) hvv
    rfl

variable (hf : Set.InjOn f K.vertices)
include hf

/-- The triangles of surfaces at the image of an edge. -/
theorem edgeTriangles_map {e : Finset ℕ} (he : e ⊆ K.vertexFinset) :
    edgeTriangles (K.map f) (e.image f) = (edgeTriangles K e).image (·.image f) := by
  classical
  ext t
  simp only [edgeTriangles, mem_filter, mem_image, mem_faceFinset]
  constructor
  · rintro ⟨ht, het, hc, σ, hσ⟩
    obtain ⟨s, hs, rfl⟩ := exists_of_mem_faces_map ht
    rw [label_map_of_mem hf hs] at hσ
    refine ⟨s, ⟨hs, ?_, card_image_of_mem hf hs ▸ hc, σ, hσ⟩, rfl⟩
    rw [← filter_image_of_injOn hf he, ← filter_image_of_injOn hf (subset_vertexFinset hs)]
    exact fun v hv => mem_filter.2 ⟨(mem_filter.1 hv).1, het (mem_filter.1 hv).2⟩
  · rintro ⟨s, ⟨hs, hes, hc, σ, hσ⟩, rfl⟩
    exact ⟨(mem_faces_map hf).2 ⟨s, hs, rfl⟩, image_subset_image hes,
      (card_image_of_mem hf hs).trans hc, σ, (label_map_of_mem hf hs).trans hσ⟩

theorem faceFinset_map : faceFinset (K.map f) = (faceFinset K).image (·.image f) := by
  ext t
  simp only [mem_faceFinset, mem_image, mem_faces_map hf]

/-- The places of the renamed complex. -/
theorem netSlots_map {E E' : NetEnds k}
    (hend : ∀ v ∈ K.vertices, {f v} ∈ E'.faces ↔ {v} ∈ E.faces) :
    netSlots (K.map f) E' = (netSlots K E).image (renameSlot f) := by
  classical
  ext i
  simp only [netSlots, mem_union, mem_image, mem_filter, mem_product, mem_biUnion, mem_faceFinset,
    mem_vertexFinset]
  constructor
  · rintro ((⟨⟨t, e⟩, ⟨⟨ht, he⟩, hc, hte⟩, rfl⟩ | ⟨v', ⟨hv', ⟨x, hx⟩, hE'⟩, rfl⟩) |
      ⟨v', hv', hi⟩)
    · obtain ⟨e, he', rfl⟩ := exists_of_mem_faces_map he
      rw [edgeTriangles_map hf (subset_vertexFinset he')] at hte
      obtain ⟨r, hr, rfl⟩ := mem_image.1 hte
      exact ⟨.inl (r, e), .inl (.inl ⟨(r, e), ⟨⟨mem_faceFinset.1 (mem_filter.1 hr).1, he'⟩,
        card_image_of_mem hf he' ▸ hc, hr⟩, rfl⟩), rfl⟩
    · obtain ⟨v, hv, rfl⟩ := vertices_map hf ▸ hv'
      refine ⟨.inr (∅, v), .inl (.inr ⟨v, ⟨hv, ⟨x, ?_⟩, mt (hend v hv).2 hE'⟩, rfl⟩), rfl⟩
      rwa [← image_singleton, label_map_of_mem hf hv] at hx
    · obtain ⟨v, hv, rfl⟩ := vertices_map hf ▸ hv'
      rw [← image_singleton, label_map_of_mem hf hv] at hi
      split at hi
      · next x hx =>
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hi
        refine ⟨.inr (p, v), .inr ⟨v, hv, ?_⟩, rfl⟩
        simp only [hx]
        exact mem_image_of_mem _ hp
      · simp at hi
  · rintro ⟨j, ((⟨⟨t, e⟩, ⟨⟨ht, he⟩, hc, hte⟩, rfl⟩ | ⟨v, ⟨hv, ⟨x, hx⟩, hE⟩, rfl⟩) |
      ⟨v, hv, hj⟩), rfl⟩
    · refine .inl (.inl ⟨(t.image f, e.image f), ⟨⟨(mem_faces_map hf).2 ⟨t, ht, rfl⟩,
        (mem_faces_map hf).2 ⟨e, he, rfl⟩⟩, (card_image_of_mem hf he).trans hc, ?_⟩, rfl⟩)
      rw [edgeTriangles_map hf (subset_vertexFinset he)]
      exact mem_image_of_mem _ hte
    · refine .inl (.inr ⟨f v, ⟨vertices_map hf ▸ Set.mem_image_of_mem f hv, ⟨x, ?_⟩,
        mt (hend v hv).1 hE⟩, rfl⟩)
      rw [← image_singleton, label_map_of_mem hf hv, hx]
    · refine .inr ⟨f v, vertices_map hf ▸ Set.mem_image_of_mem f hv, ?_⟩
      rw [← image_singleton, label_map_of_mem hf hv]
      split at hj
      · next x hx =>
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hj
        exact mem_image_of_mem _ hp
      · simp at hj

omit hf in
theorem isSlotOn_of_mem_netSlots {E : NetEnds k} {i : Slot} (hi : i ∈ netSlots K E) :
    IsSlotOn K i := by
  classical
  simp only [netSlots, mem_union, mem_image, mem_filter, mem_product, mem_biUnion, mem_faceFinset,
    mem_vertexFinset] at hi
  rcases hi with (⟨⟨t, e⟩, ⟨⟨ht, he⟩, -⟩, rfl⟩ | ⟨v, ⟨hv, -⟩, rfl⟩) | ⟨v, hv, hi⟩
  · exact ⟨subset_vertexFinset ht, subset_vertexFinset he⟩
  · exact hv
  · split at hi
    · obtain ⟨p, -, rfl⟩ := mem_image.1 hi
      exact hv
    · simp at hi

namespace GraphChoices

variable {c : GraphChoices K} {c' : GraphChoices (K.map f)} {E E' : NetEnds k}
  (h : (strata_map hf).Corresponds c c') (hsub : ↑E.faces ⊆ K.faces)
  (hE : ∀ t, t ∈ E'.faces ↔ ∃ s ∈ E.faces, s.image f = t)
  (hlet : ∀ σ, ∀ s ∈ E.faces, E'.letter σ (s.image f) = E.letter σ s)
  (hpt : ∀ v, {v} ∈ E.faces → E'.point (f v) = E.point v)
include h hsub hE

omit h in
theorem mem_ends_renamed {s : Finset ℕ} (hs : s ∈ K.faces) :
    s.image f ∈ E'.faces ↔ s ∈ E.faces := by
  rw [hE]
  exact ⟨fun ⟨r, hr, hrs⟩ => eq_of_image_eq hf (hsub hr) hs hrs ▸ hr, fun hs => ⟨s, hs, rfl⟩⟩

omit h in
theorem weight_renamed {s : Finset ℕ} (hs : s ∈ K.faces) :
    E'.weight (s.image f) = E.weight s :=
  if_congr (mem_ends_renamed hf hsub hE hs) rfl rfl

omit h hsub hE in
/-- The head of an edge goes to the head. -/
theorem head_renamed (e : LineCell K) : head ((strata_map hf).lineMap e) = f (head e) ∧
    tail ((strata_map hf).lineMap e) = f (tail e) := by
  have hh : IsHead ((strata_map hf).lineMap e) (f (head e)) :=
    ((strata_map hf).isHead_map e (head_mem e)).2 (isHead_head e)
  have ht : ¬ IsHead ((strata_map hf).lineMap e) (f (tail e)) :=
    mt ((strata_map hf).isHead_map e (tail_mem e)).1 (not_isHead_tail e)
  constructor
  · refine ((eq_head_or_tail _ hh.1).resolve_right fun h' => ?_).symm
    exact not_isHead_tail _ (h' ▸ hh)
  · refine ((eq_head_or_tail _ (mem_image_of_mem f (tail_mem e))).resolve_left fun h' => ?_).symm
    exact ht (h' ▸ isHead_head _)

omit hsub hE in
/-- An edge meets the same point of a sphere. -/
theorem siteKey_renamed (e : LineCell K) {v : ℕ} (hv : v ∈ e.cell) :
    c'.siteKey ((strata_map hf).lineMap e) (f v) = c.siteKey e v := by
  classical
  have hinj : Set.InjOn f e.cell := hf.mono (coe_subset_vertices e.mem_faces)
  have hsub : e.cell.erase v ⊆ K.vertexFinset :=
    (erase_subset _ _).trans (subset_vertexFinset e.mem_faces)
  have hiff : ∀ (z : PointVertex K) (p : Finset ℕ),
      ((c'.pointIso ((strata_map hf).pointVertexMap z)).MapsTo
          (((strata_map hf).lineMap e).cell.erase (f v)) p ↔
        (c.pointIso z).MapsTo (e.cell.erase v) p) := fun z p => by
    refine Iff.trans ?_ (h.mapsTo z _ hsub p)
    rw [image_erase_of_mem hinj hv]
    exact Iff.rfl
  by_cases hex : ∃ q : Σ z : PointVertex K, LineCell z.1.2.sphere,
      q.1.1.1 = v ∧ (c.pointIso q.1).MapsTo (e.cell.erase v) q.2.cell
  · obtain ⟨hz, hm⟩ := hex.choose_spec
    have hex' : ∃ q : Σ z : PointVertex (K.map f), LineCell z.1.2.sphere,
        q.1.1.1 = f v ∧
          (c'.pointIso q.1).MapsTo (((strata_map hf).lineMap e).cell.erase (f v)) q.2.cell :=
      ⟨⟨(strata_map hf).pointVertexMap hex.choose.1, hex.choose.2⟩, congrArg f hz,
        (hiff hex.choose.1 _).2 hm⟩
    rw [siteKey, siteKey, dif_pos hex, dif_pos hex']
    have key : ∀ (z : PointVertex (K.map f)) (p : LineCell z.1.2.sphere), z.1.1 = f v →
        (c'.pointIso z).MapsTo (((strata_map hf).lineMap e).cell.erase (f v)) p.cell →
        p.cell = hex.choose.2.cell := by
      intro z p hzv hp
      obtain ⟨z, rfl⟩ := (strata_map hf).pointVertexMap_bijective.2 z
      have hzV : z.1.1 ∈ K.vertices := mem_faces.2 (by rw [z.2]; rfl)
      have hz' : z.1.1 = hex.choose.1.1.1 :=
        (hf hzV (mem_vertices_of_mem e.mem_faces hv) hzv).trans hz.symm
      obtain rfl : z = hex.choose.1 := by
        refine Subtype.ext (Prod.ext hz' ?_)
        have h1 := z.2
        rw [hz', hex.choose.1.2] at h1
        exact (eq_of_heq (Sigma.mk.inj (Option.some.inj h1)).2).symm
      have hp' := (hiff hex.choose.1 _).1 hp
      have hface : e.cell.erase v ∈ (K.link hex.choose.1.1.1).faces := by
        rw [hz, mem_faces_link]
        refine ⟨notMem_erase _ _, ?_, by rw [insert_erase hv]; exact e.mem_faces⟩
        rw [← card_pos, card_erase_of_mem hv]
        have := e.card_eq
        omega
      obtain ⟨a, ha⟩ := exists_support_eq hface
      exact (hp' a ha).symm.trans (hm a ha)
    exact key _ _ hex'.choose_spec.1 hex'.choose_spec.2
  · rw [siteKey, siteKey, dif_neg hex, dif_neg]
    rintro ⟨⟨z, p⟩, hzv, hp⟩
    obtain ⟨z, rfl⟩ := (strata_map hf).pointVertexMap_bijective.2 z
    have hzV : z.1.1 ∈ K.vertices := mem_faces.2 (by rw [z.2]; rfl)
    exact hex ⟨⟨z, p⟩, hf hzV (mem_vertices_of_mem e.mem_faces hv) hzv, (hiff z _).1 hp⟩

variable {α α' : Slot → ℕ} (hα : ∀ i, IsSlotOn K i → α' (renameSlot f i) = α i)
include hα

theorem triangleAt_renamed {s : Finset ℕ} (hs : s ∈ K.faces) :
    c'.triangleAt E' α' (s.image f) = c.triangleAt E α s := by
  classical
  by_cases h3 : s.card = 3
  swap
  · rw [triangleAt, triangleAt, dif_neg h3, dif_neg fun h' => h3 (card_image_of_mem hf hs ▸ h')]
  have h3' : (s.image f).card = 3 := (card_image_of_mem hf hs).trans h3
  have hexp : c'.netExponent E' (s.image f) = c.netExponent E s := by
    rw [netExponent, netExponent]
    refine congrArg (2 + ·) (finsum_eq_of_bijective _ (strata_map hf).surfaceVertexMap_bijective
      fun z => ?_).symm
    have hz : ({z.1.1} : Finset ℕ) ∈ K.faces := mem_faces.2 (by rw [z.2]; rfl)
    have ha : c'.anchor ((strata_map hf).surfaceVertexMap z) =
        (strata_map hf).surfaceMap (c.anchor z) := h.anchor z
    rw [ha, show ({((strata_map hf).surfaceVertexMap z).1.1} : Finset ℕ) =
      ({z.1.1} : Finset ℕ).image f from (image_singleton f z.1.1).symm,
      weight_renamed hf hsub hE hz]
    refine if_congr ⟨fun h' => congrArg (Finset.image f) h', fun h' => ?_⟩ rfl rfl
    exact eq_of_image_eq hf (c.anchor z).mem_faces hs h'
  rw [triangleAt, triangleAt, dif_pos h3, dif_pos h3', surfaceAt, surfaceAt,
    label_map_of_mem hf hs, hexp]
  split
  · next σ hσ =>
    let t : SurfaceCell K := SurfaceCell.mk s σ hσ h3
    obtain ⟨π, hπ, he⟩ := (strata_map hf).exists_perm_triangle t
    have ho : (K.map f).orient (s.image f) = K.orient s * Equiv.Perm.sign π := by
      rw [hπ]
      exact (strata_map hf).orient_image _ 2 _ (by decide) hσ h3
    have hu : ∀ i, α' (.inl (s.image f, (s.image f).erase ((s.image f).orderEmbOfFin h3' i))) =
        α (.inl (s, s.erase (s.orderEmbOfFin h3 (π i)))) := fun i => by
      rw [← hα (.inl (s, s.erase (s.orderEmbOfFin h3 (π i))))
        ⟨subset_vertexFinset hs, (erase_subset _ _).trans (subset_vertexFinset hs)⟩]
      refine congrArg (fun r => α' (.inl (s.image f, r))) ?_
      refine (congrArg (s.image f).erase (he i)).trans ?_
      exact (image_erase_of_mem (hf.mono (coe_subset_vertices hs))
        (orderEmbOfFin_mem _ _ _)).symm
    dsimp only
    simp only [hu, ho]
    exact σ.toSurfaceAlgebra.counit_word_perm (SameStrata.eulerPow_comm σ _)
      (fun i => σ.vec (α (.inl (s, s.erase (s.orderEmbOfFin h3 i))))) π _
  · rfl

include hlet in
omit h in
theorem edgeAt_renamed {e : Finset ℕ} (he : e ∈ K.faces) :
    edgeAt (K.map f) E' α' (e.image f) = edgeAt K E α e := by
  classical
  by_cases h2 : e.card = 2
  swap
  · rw [edgeAt, edgeAt, if_neg h2, if_neg fun h' => h2 (card_image_of_mem hf he ▸ h')]
  rw [edgeAt, edgeAt, if_pos h2, if_pos ((card_image_of_mem hf he).trans h2)]
  rw [surfaceAt, surfaceAt, label_map_of_mem hf he]
  split
  swap
  · rfl
  next σ hσ =>
  have heV := subset_vertexFinset he
  have hTV : ∀ t ∈ edgeTriangles K e, t ⊆ K.vertexFinset := fun t ht =>
    subset_vertexFinset (mem_faceFinset.1 (mem_filter.1 ht).1)
  have hslot : ∀ t ∈ edgeTriangles K e, α' (.inl (t.image f, e.image f)) = α (.inl (t, e)) :=
    fun t ht => hα (.inl (t, e)) ⟨hTV t ht, heV⟩
  have hφ : Set.InjOn (fun t => Finset.image f t) (edgeTriangles K e : Set (Finset ℕ)) :=
    fun a ha b hb h' => by
      simp only at h'
      rw [← filter_image_of_injOn hf (hTV a ha), h', filter_image_of_injOn hf (hTV b hb)]
  have hkey : ∀ {L : StratifiedComplex (trivialRTLabel k) 0} {r : Finset ℕ}, r.card = 2 →
      Set.InjOn (fun t => (t \ r).sum id) (edgeTriangles L r : Set (Finset ℕ)) := by
    intro L r hr a ha b hb h'
    simp only [edgeTriangles, coe_filter, Set.mem_ofPred_eq] at ha hb
    obtain ⟨x, hx⟩ : ∃ x, a \ r = {x} := card_eq_one.1 (by
      rw [card_sdiff_of_subset ha.2.1, ha.2.2.1, hr])
    obtain ⟨y, hy⟩ : ∃ y, b \ r = {y} := card_eq_one.1 (by
      rw [card_sdiff_of_subset hb.2.1, hb.2.2.1, hr])
    simp only [hx, hy, sum_singleton, id_eq] at h'
    rw [← union_sdiff_of_subset ha.2.1, ← union_sdiff_of_subset hb.2.1, hx, hy, h']
  rw [edgeTriangles_map hf heV, weight_renamed hf hsub hE he]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine prod_filter_lt_image (κ' := fun t => (t \ e.image f).sum id)
      (g := fun a b => σ.coord (α (.inl (b, e)))
        (eulerPow σ (-E.weight e) * σ.copairingVec (α (.inl (a, e)))))
      (g' := fun a b => σ.coord (α' (.inl (b, e.image f)))
        (eulerPow σ (-E.weight e) * σ.copairingVec (α' (.inl (a, e.image f)))))
      hφ (hkey h2) ?_ fun a ha b hb => ?_
    · rw [← edgeTriangles_map hf heV]
      exact hkey ((card_image_of_mem hf he).trans h2)
    · exact ⟨by rw [hslot a ha, hslot b hb], by
        rw [hslot a ha, hslot b hb]
        exact σ.toSurfaceAlgebra.coord_mul_copairingVec_comm (SameStrata.eulerPow_comm σ _) _ _⟩
  · refine if_ctx_congr (mem_ends_renamed hf hsub hE he) (fun heE => ?_) fun _ => rfl
    rw [prod_image hφ]
    refine prod_congr rfl fun t ht => ?_
    rw [hslot t ht, hlet σ e heE]

include hpt in
theorem lineAt_renamed (e : LineCell K) :
    c'.lineAt E' α' ((strata_map hf).lineMap e) = c.lineAt E α e := by
  classical
  obtain ⟨hh, ht⟩ := head_renamed hf e
  have hsite : ∀ v ∈ e.cell,
      c'.siteIndexAt E' α' ((strata_map hf).lineMap e) (f v) = c.siteIndexAt E α e v :=
    fun v hv => by
    have hvV := mem_vertices_of_mem e.mem_faces hv
    rw [siteIndexAt, siteIndexAt, siteKey_renamed hf h e hv]
    have hend : {f v} ∈ E'.faces ↔ {v} ∈ E.faces := by
      rw [← image_singleton]; exact mem_ends_renamed hf hsub hE hvV
    by_cases hvE : {v} ∈ E.faces
    · rw [if_pos hvE, if_pos (hend.2 hvE), hpt v hvE]
    · rw [if_neg hvE, if_neg (mt hend.1 hvE)]
      exact hα (.inr (c.siteKey e v, v)) hvV
  have hsheet : ∀ i : Fin e.label.size,
      α' (.inl (((c'.marking ((strata_map hf).lineMap e)).number.symm i).1.cell, e.cell.image f)) =
        α (.inl (((c.marking e).number.symm i).1.cell, e.cell)) := fun i => by
    set t := (c.marking e).number.symm i with ht'
    have hnum : (c'.marking ((strata_map hf).lineMap e)).number.symm i =
        ⟨(strata_map hf).surfaceMap t.1, image_subset_image t.2⟩ := by
      refine (c'.marking ((strata_map hf).lineMap e)).number.symm_apply_eq.2 (Fin.ext ?_)
      have hn := h.number e t
      exact ((congrArg Fin.val ((c.marking e).number.apply_symm_apply i)).symm.trans hn.symm)
    rw [hnum]
    exact hα (.inl (t.1.cell, e.cell))
      ⟨subset_vertexFinset t.1.mem_faces, subset_vertexFinset e.mem_faces⟩
  have hTh := h.turn e (head e) (head_mem e)
  have hTt := h.turn e (tail e) (tail_mem e)
  unfold lineAt edgeMap
  rw [hh, ht, hsite _ (head_mem e), hsite _ (tail_mem e), hTh, hTt]
  change e.label.coord _ ((rotationMap e.label (c.turn e (head e)) *
    (List.ofFn fun i => e.label.act i ((e.label.sheet i).surface.copairingVec
      (α' (.inl (((c'.marking ((strata_map hf).lineMap e)).number.symm i).1.cell,
        e.cell.image f))))).prod *
    rotationMap e.label ((e.label.size - 1) * c.turn e (tail e))) _) = _
  simp only [hsheet]
  rfl

omit h hsub hE in
theorem pointAt_renamed (z : PointVertex K) :
    pointAt α' ((strata_map hf).pointVertexMap z) = pointAt α z := by
  classical
  have hz : z.1.1 ∈ K.vertices := mem_faces.2 (by rw [z.2]; rfl)
  have hval : ∀ p : LineCell z.1.2.sphere, α' (.inr (p.cell, f z.1.1)) =
      α (.inr (p.cell, z.1.1)) := fun p => hα (.inr (p.cell, z.1.1)) hz
  have ho : (K.map f).orient {f z.1.1} = K.orient {z.1.1} := by
    have := (strata_map hf).orient_image {z.1.1} 0 _ (by decide) z.2 rfl
    rwa [image_singleton, show relabelSign f {z.1.1} = 1 by
      simp [relabelSign, filter_singleton], mul_one] at this
  by_cases hp : ∀ p : LineCell z.1.2.sphere, α (.inr (p.cell, z.1.1)) < p.label.rank
  · rw [pointAt, pointAt, dif_pos hp]
    refine (dif_pos (show ∀ p : LineCell ((strata_map hf).pointVertexMap z).1.2.sphere,
      α' (.inr (p.cell, ((strata_map hf).pointVertexMap z).1.1)) < p.label.rank from
        fun p => (hval p).symm ▸ hp p)).trans ?_
    change z.1.2.element ((K.map f).orient {f z.1.1}) _ = _
    rw [ho]
    exact congrArg _ (funext fun p => Fin.ext (hval p))
  · rw [pointAt, pointAt, dif_neg hp]
    exact dif_neg fun hh => hp fun p => hval p ▸ hh p

omit h hα in
theorem regionAt_renamed {s : Finset ℕ} (hs : s ∈ K.faces) :
    regionAt (K.map f) E' (s.image f) = regionAt K E s := by
  rw [regionAt, regionAt, label_map_of_mem hf hs, card_image_of_mem hf hs,
    weight_renamed hf hsub hE hs]

omit hα in
include hlet hpt in
/-- The value is kept. -/
theorem netValue_renamed : c'.netValue E' = c.netValue E := by
  classical
  have hend : ∀ v ∈ K.vertices, {f v} ∈ E'.faces ↔ {v} ∈ E.faces := fun v hv => by
    rw [← image_singleton]; exact mem_ends_renamed hf hsub hE hv
  rw [netValue, netValue, netSlots_map hf hend]
  refine indexSum_map ((injOn_renameSlot hf).mono fun i hi => isSlotOn_of_mem_netSlots hi)
    (fun i hi => ?_) fun α α' _ hz hS' hz' => ?_
  · rcases i with ⟨t, e⟩ | ⟨p, v⟩
    · have htf : t ∈ K.faces := by
        simp only [netSlots, mem_union, mem_image, mem_filter, mem_product, mem_biUnion,
          mem_faceFinset] at hi
        rcases hi with (⟨⟨t', e'⟩, ⟨⟨ht, -⟩, -⟩, h'⟩ | ⟨v, -, h'⟩) | ⟨v, -, h'⟩
        · simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
          exact h'.1 ▸ ht
        · simp at h'
        · split at h'
          · simp at h'
          · simp at h'
      simp only [renameSlot, Sum.map_inl, netRank, slotRank, Sum.elim_inl]
      rw [label_map_of_mem hf htf]
    · have hv : v ∈ K.vertices := isSlotOn_of_mem_netSlots hi
      simp only [renameSlot, Sum.map_inr, netRank]
      rw [← image_singleton, label_map_of_mem hf hv]
  have hα : ∀ i, IsSlotOn K i → α' (renameSlot f i) = α i := fun i hi => by
    by_cases hiS : i ∈ netSlots K E
    · exact hS' i hiS
    · rw [hz i hiS, hz']
      rw [mem_image]
      rintro ⟨j, hj, hji⟩
      exact hiS (injOn_renameSlot hf (isSlotOn_of_mem_netSlots hj) hi hji ▸ hj)
  rw [netSummand, netSummand, faceFinset_map hf,
    prod_image fun a ha b hb => eq_of_image_eq hf (mem_faceFinset.1 ha) (mem_faceFinset.1 hb)]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (prod_congr rfl fun s hs => ?_)
    (finprod_eq_of_bijective _ (strata_map hf).lineMap_bijective
      fun e => (lineAt_renamed hf h hsub hE hpt hα e).symm).symm)
    (finprod_eq_of_bijective _ (strata_map hf).pointVertexMap_bijective
      fun z => (pointAt_renamed hf hα z).symm).symm
  have hs' := mem_faceFinset.1 hs
  rw [faceAt, faceAt, triangleAt_renamed hf h hsub hE hα hs',
    edgeAt_renamed hf hsub hE hlet hα hs', regionAt_renamed hf hsub hE hs']

end GraphChoices

end DefectTQFT
