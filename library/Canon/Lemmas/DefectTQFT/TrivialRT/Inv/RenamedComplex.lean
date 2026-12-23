/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarOrientation

/-!
# Facets, carriers and orientations under renamings

A renaming that is injective on the vertices keeps the property of having the facets of a manifold
with given ends, and a renaming that keeps the carriers keeps a complex carried and oriented by
its carrier.

## Main results

* `DefectTQFT.StratifiedComplex.HasFacets.map`;
* `DefectTQFT.StratifiedComplex.IsCarried.map`;
* `DefectTQFT.StratifiedComplex.IsOrientedBy.map`.
-/

open Finset

noncomputable section

namespace DefectTQFT.StratifiedComplex

universe u

variable {n : ℕ} {L : Fin (n + 1) → Type u} {K W : StratifiedComplex L 0} {f : ℕ → ℕ}
  {car car' : ℕ → Finset ℕ}

/-- The label of the image of a simplex. -/
theorem label_map_of_mem (hf : Set.InjOn f K.vertices) {s : Finset ℕ} (hs : s ∈ K.faces) :
    (K.map f).label (s.image f) = K.label s :=
  label_map_image hf (subset_vertexFinset hs)

/-- A simplex is determined by its image. -/
theorem eq_of_image_eq (hf : Set.InjOn f K.vertices) {s t : Finset ℕ} (hs : s ∈ K.faces)
    (ht : t ∈ K.faces) (h : s.image f = t.image f) : s = t := by
  rw [← filter_image_of_injOn hf (subset_vertexFinset hs), h,
    filter_image_of_injOn hf (subset_vertexFinset ht)]

theorem subset_of_image_subset (hf : Set.InjOn f K.vertices) {s t : Finset ℕ} (hs : s ∈ K.faces)
    (ht : t ∈ K.faces) (h : s.image f ⊆ t.image f) : s ⊆ t := by
  rw [← filter_image_of_injOn hf (subset_vertexFinset hs),
    ← filter_image_of_injOn hf (subset_vertexFinset ht)]
  exact fun v hv => mem_filter.2 ⟨(mem_filter.1 hv).1, h (mem_filter.1 hv).2⟩

theorem card_image_of_mem (hf : Set.InjOn f K.vertices) {s : Finset ℕ} (hs : s ∈ K.faces) :
    (s.image f).card = s.card :=
  card_image_of_injOn (hf.mono (coe_subset_vertices hs))

/-- The cofaces of an image are the images of the cofaces. -/
theorem isCoface_map_iff (hf : Set.InjOn f K.vertices) {s : Finset ℕ} (hs : s ∈ K.faces) {b : ℕ} :
    (K.map f).IsCoface (s.image f) b ↔ ∃ a, K.IsCoface s a ∧ f a = b := by
  have hins : ∀ a, K.IsCoface s a → insert a s ∈ K.faces := fun a ha => by
    rw [mem_faces, ha.2]; exact hs
  constructor
  · rintro ⟨hb, hlab⟩
    rw [label_map_of_mem hf hs] at hlab
    obtain ⟨r, hr, hrs⟩ := exists_of_mem_faces_map (P := K) (f := f) (t := insert b (s.image f))
      (by rw [mem_faces, hlab]; exact hs)
    obtain ⟨a, ha, rfl⟩ := mem_image.1 (hrs.symm ▸ mem_insert_self b (s.image f))
    have hsub : s ⊆ r :=
      subset_of_image_subset hf hs hr (by rw [hrs]; exact subset_insert _ _)
    have has : a ∉ s := fun h => hb (mem_image_of_mem f h)
    have hra : r = insert a s := by
      refine (eq_of_subset_of_card_le (insert_subset ha hsub) ?_).symm
      rw [card_insert_of_notMem has, ← card_image_of_mem hf hr, hrs, card_insert_of_notMem hb,
        card_image_of_mem hf hs]
    rw [← hrs, label_map_of_mem hf hr, hra] at hlab
    exact ⟨a, ⟨has, hlab⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨c, hc, hca⟩ := mem_image.1 h
      exact ha.1 (hf (mem_vertices_of_mem hs hc)
        (mem_vertices_of_mem (hins a ha) (mem_insert_self a s)) hca ▸ hc)
    · rw [← image_insert, label_map_of_mem hf (hins a ha), label_map_of_mem hf hs, ha.2]

/-- The signs of cofaces change by one sign for each simplex. -/
theorem exists_cofaceSign_map (hf : Set.InjOn f K.vertices) {s : Finset ℕ} (hs : s ∈ K.faces)
    {x : Σ i, L i} (hx : K.label s = some x) (hc : s.card = x.1) :
    ∃ ε : ℤˣ, ∀ a, K.IsCoface s a →
      (K.map f).cofaceSign (s.image f) (f a) = ε * K.cofaceSign s a := by
  refine ⟨(-1) ^ inversions ((s.sort (· ≤ ·)).map f), fun a ha => ?_⟩
  have hins : insert a s ∈ K.faces := by rw [mem_faces, ha.2]; exact hs
  set l := s.sort (· ≤ ·) ++ [a] with hl
  have hnd : l.Nodup :=
    (sort_nodup s _).append (List.nodup_singleton a) (by simpa using ha.1)
  have hset : l.toFinset = insert a s := by ext c; simp [hl]
  have htop : K.IsTop l.toFinset := by
    rw [hset]
    exact ⟨x, ha.2.trans hx, by rw [card_insert_of_notMem ha.1, hc]⟩
  have hnd' : ((s.sort (· ≤ ·)).map f).Nodup :=
    (sort_nodup s _).map_on fun a ha b hb h => hf (mem_vertices_of_mem hs ((mem_sort _).1 ha))
      (mem_vertices_of_mem hs ((mem_sort _).1 hb)) h
  have h1 := natSign_orient_map hf hnd htop
  rw [hl, List.map_append, List.map_singleton,
    natSign_append _ hnd' (List.nodup_singleton _)] at h1
  rw [cofaceSign, cofaceSign, ← h1, ← mul_assoc, ← mul_assoc]
  simp [inversions, Int.units_mul_self]
  congr
  ext
  simp

/-- Renamings keep facets. -/
theorem HasFacets.map {E E' : Set (Finset ℕ)} (h : K.HasFacets E) (hf : Set.InjOn f K.vertices)
    (hE : ∀ t, t ∈ E' ↔ ∃ s ∈ E, s.image f = t) : (K.map f).HasFacets E' := by
  have hback : ∀ {s}, s ∈ K.faces → (s.image f ∈ E' ↔ s ∈ E) := fun {s} hs => by
    rw [hE]
    exact ⟨fun ⟨r, hr, hrs⟩ => eq_of_image_eq hf (h.subset hr) hs hrs ▸ hr, fun hs => ⟨s, hs, rfl⟩⟩
  have hpull : ∀ {t x}, (K.map f).label t = some x →
      ∃ s ∈ K.faces, s.image f = t ∧ K.label s = some x ∧ t.card = s.card := fun {t x} ht => by
    obtain ⟨s, hs, rfl⟩ :=
      exists_of_mem_faces_map (P := K) (f := f) (t := t) (by rw [mem_faces, ht]; rfl)
    exact ⟨s, hs, rfl, by rwa [label_map_of_mem hf hs] at ht, card_image_of_mem hf hs⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t x y hs hts ht
    obtain ⟨s₀, hs₀, rfl, hsx, -⟩ := hpull hs
    obtain ⟨t₀, ht₀, rfl, hty, -⟩ := hpull ht
    exact h.frontier hsx (subset_of_image_subset hf ht₀ hs₀ hts) hty
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := (hE t).1 ht
    exact (mem_faces_map hf).2 ⟨s, h.subset hs, rfl⟩
  · intro t ht r hrt hr
    obtain ⟨s, hs, rfl⟩ := (hE t).1 ht
    have hne : (s.filter (f · ∈ r)).image f = r := by
      ext c
      refine ⟨fun hcm => ?_, fun hcr => ?_⟩
      · obtain ⟨d, hd, rfl⟩ := mem_image.1 hcm
        exact (mem_filter.1 hd).2
      · obtain ⟨d, hd, rfl⟩ := mem_image.1 (hrt hcr)
        exact mem_image_of_mem f (mem_filter.2 ⟨hd, hcr⟩)
    exact (hE r).2 ⟨_, h.mono s hs _ (filter_subset _ _) (image_nonempty.1 (hne.symm ▸ hr)), hne⟩
  · intro t ht x hx
    obtain ⟨s, hs, rfl, hsx, hc⟩ := hpull hx
    rw [hc]
    exact h.card_le s ((hback hs).1 ht) x hsx
  · intro t ht x hx htc
    obtain ⟨s, hs, rfl, hsx, hc⟩ := hpull hx
    obtain ⟨a, ha⟩ := h.exists_one s ((hback hs).1 ht) x hsx (hc ▸ htc)
    refine ⟨f a, fun b => ?_⟩
    rw [isCoface_map_iff hf hs]
    exact ⟨fun ⟨d, hd, hdb⟩ => hdb ▸ congrArg f ((ha d).1 hd),
      fun hb => ⟨a, (ha a).2 rfl, hb.symm⟩⟩
  · intro t ht x hx htc
    obtain ⟨s, hs, rfl, hsx, hc⟩ := hpull hx
    obtain ⟨a, b, hab, hall, hsgn⟩ :=
      h.exists_two s (fun h' => ht ((hback hs).2 h')) x hsx (hc ▸ htc)
    have ha := (hall a).2 (.inl rfl)
    have hb := (hall b).2 (.inr rfl)
    have hV : ∀ {d}, K.IsCoface s d → d ∈ K.vertices := fun {d} hd =>
      mem_vertices_of_mem (s := insert d s) (by rw [mem_faces, hd.2]; exact hs)
        (mem_insert_self d s)
    obtain ⟨ε, hε⟩ := exists_cofaceSign_map hf hs hsx (hc ▸ htc)
    refine ⟨f a, f b, fun h' => hab (hf (hV ha) (hV hb) h'), fun d => ?_, ?_⟩
    · rw [isCoface_map_iff hf hs]
      refine ⟨fun ⟨e, he, hed⟩ => ?_, ?_⟩
      · rcases (hall e).1 he with rfl | rfl
        exacts [.inl hed.symm, .inr hed.symm]
      · rintro (rfl | rfl)
        exacts [⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩]
    · rw [hε a ha, hε b hb, hsgn, mul_neg]

variable (hf : Set.InjOn f K.vertices) (hcar : ∀ x ∈ K.vertices, car' (f x) = car x)
include hf hcar

omit hf in
theorem biUnion_image_carrier {s : Finset ℕ} (hs : s ∈ K.faces) :
    (s.image f).biUnion car' = s.biUnion car := by
  rw [image_biUnion]
  exact biUnion_congr rfl fun x hx => hcar x (mem_vertices_of_mem hs hx)

/-- Renamings that keep carriers keep complexes carried. -/
theorem IsCarried.map (h : W.IsCarried K car) : W.IsCarried (K.map f) car' := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro t ht
    obtain ⟨s, hs, rfl⟩ := exists_of_mem_faces_map ht
    rw [biUnion_image_carrier hcar hs]
  · exact h.biUnion_mem s hs
  · rw [label_map_of_mem hf hs, h.label_eq s hs]
  · exact (card_image_of_mem hf hs).le.trans (h.card_le_biUnion s hs)

theorem simplicesOver_map (t : Finset ℕ) :
    (K.map f).simplicesOver car' t = (K.simplicesOver car t).image (·.image f) := by
  ext c
  simp only [mem_image, mem_simplicesOver]
  constructor
  · rintro ⟨hc, hct, hcc⟩
    obtain ⟨s, hs, rfl⟩ := exists_of_mem_faces_map hc
    exact ⟨s, ⟨hs, biUnion_image_carrier hcar hs ▸ hct, card_image_of_mem hf hs ▸ hcc⟩, rfl⟩
  · rintro ⟨s, ⟨hs, hst, hsc⟩, rfl⟩
    exact ⟨(mem_faces_map hf).2 ⟨s, hs, rfl⟩, (biUnion_image_carrier hcar hs).trans hst,
      (card_image_of_mem hf hs).trans hsc⟩

/-- Renamings that keep carriers keep the orientation by the carrier. -/
theorem IsOrientedBy.map (hc : W.IsCarried K car) (h : W.IsOrientedBy K car) :
    W.IsOrientedBy (K.map f) car' := by
  classical
  refine ⟨fun t ht Q hQ y hy hy0 hy1 hgen => ?_, fun t ht c hc' c' hc'' h1 h2 h3 h4 => ?_⟩
  · have himg : (Q ∘ f) '' K.vertices = Q '' (K.map f).vertices := by
      rw [vertices_map hf, Set.image_image]
      rfl
    have h1 := h.sum_hitSign t ht (Q ∘ f) (fun x hx => by
        have := hQ (f x) (by rw [vertices_map hf]; exact Set.mem_image_of_mem f hx)
        rwa [hcar x hx] at this) y hy hy0 hy1 (himg.symm ▸ hgen)
    rw [sum_signedHit_eq] at h1
    rw [sum_signedHit_eq, simplicesOver_map hf hcar, sum_image, ← h1]
    · refine sum_congr rfl fun s hs => ?_
      obtain ⟨hsA, -, hsc⟩ := mem_simplicesOver.1 hs
      let g : Fin t.card → ℕ := f ∘ s.orderEmbOfFin hsc
      have hg : Function.Injective g := fun i j hij => (s.orderEmbOfFin hsc).injective
        (hf (mem_vertices_of_mem hsA (orderEmbOfFin_mem s hsc i))
          (mem_vertices_of_mem hsA (orderEmbOfFin_mem s hsc j)) hij)
      have himg : univ.image g = s.image f := by
        rw [← image_image, image_orderEmbOfFin_univ]
      have hnd := List.nodup_ofFn.2 (s.orderEmbOfFin hsc).injective
      rw [← himg, ← natSign_mul_hitSign _ _ _ _ hg, ← List.map_ofFn,
        natSign_orient_map hf hnd (by
          rw [toFinset_ofFn, image_orderEmbOfFin_univ]; exact hc.isTop ht hs),
        ← Function.comp_assoc, natSign_mul_hitSign _ _ _ _ (s.orderEmbOfFin hsc).injective,
        image_orderEmbOfFin_univ]
    · intro s hs r hr hsr
      exact eq_of_image_eq hf (mem_simplicesOver.1 hs).1 (mem_simplicesOver.1 hr).1 hsr
  · obtain ⟨s, hs, rfl⟩ := exists_of_mem_faces_map hc'
    obtain ⟨s', hs', rfl⟩ := exists_of_mem_faces_map hc''
    rw [biUnion_image_carrier hcar hs] at h1
    rw [biUnion_image_carrier hcar hs'] at h3
    rw [card_image_of_mem hf hs] at h2
    rw [card_image_of_mem hf hs'] at h4
    refine Relation.ReflTransGen.lift (fun r : Finset ℕ => r.image f) (fun a b hab => ?_) _ _
      (h.connected t ht s hs s' hs' h1 h2 h3 h4)
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hab
    have hint : a.image f ∩ b.image f = (a ∩ b).image f :=
      (image_inter_of_injOn a b (hf.mono (by
        rw [Set.union_subset_iff]
        exact ⟨coe_subset_vertices g1, coe_subset_vertices g2⟩))).symm
    exact ⟨(mem_faces_map hf).2 ⟨a, g1, rfl⟩, (mem_faces_map hf).2 ⟨b, g2, rfl⟩,
      (biUnion_image_carrier hcar g1).trans g3, (biUnion_image_carrier hcar g2).trans g4,
      (card_image_of_mem hf g1).trans g5, (card_image_of_mem hf g2).trans g6,
      by rw [hint, card_image_of_injOn ((hf.mono (coe_subset_vertices g1)).mono
        (coe_subset.2 inter_subset_left))]; exact g7,
      by
        rw [hint, image_biUnion, ← g8]
        exact biUnion_congr rfl fun x hx =>
          hcar x (mem_vertices_of_mem g1 (mem_of_mem_inter_left hx))⟩

end DefectTQFT.StratifiedComplex
