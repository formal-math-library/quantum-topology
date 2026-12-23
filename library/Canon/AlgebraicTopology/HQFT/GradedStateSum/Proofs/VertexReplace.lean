/-
Replacing a vertex of a singular 3-manifold by a new one through bistellar moves.
-/
import Canon.Bridge.Proofs.CraneYetter.Moves.Sphere
import Canon.Other.Proofs.Lemmas.Manifold.Bistellar.Move

/-!
# A new vertex in the place of an old one

Let the link of the vertex `v` be a sphere and `w` a new vertex.  Along an order of the triangles of
the link by discs, replace the cone from `v` over a disc by the cone from `w` over its boundary in
the ball.  The first triangle is a 1–4 move, each later one a 2–3 or 3–2 move and the last one a
4–1 move, and each of them takes place on `w` and a tetrahedron of the star of `v`.  At the end `w`
stands in the place of `v`.

## Main definitions

* `Canon.Bistellar.vertexLink`: the triangles of the link of a vertex.
* `Canon.Bistellar.replaceVertex`: the tetrahedra with `w` in the place of `v`.

## Main results

* `Canon.Bistellar.exists_canFlip_partialReplace`: adding a triangle to the disc is one move.
* `Canon.Bistellar.partialReplace_vertexLink`: after the whole link `w` stands in the place of `v`.
-/

open Canon.Pachner (IsSphereTriangles edgesOf vertsOf mem_edgesOf mem_vertsOf)

namespace Canon.Bistellar

variable {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (v w : V)

/-- The triangles of the link of the vertex `v`. -/
def vertexLink : Finset (Finset V) :=
  (F.filter (v ∈ ·)).image (·.erase v)

/-- The tetrahedra with `w` in the place of `v`. -/
def replaceVertex : Finset (Finset V) :=
  F.image fun f => if v ∈ f then insert w (f.erase v) else f

/-- The tetrahedra after the cone from `v` over the disc `D` of its link has been replaced by the
cone from `w` over the boundary of that cone. -/
def partialReplace (D : Finset (Finset V)) : Finset (Finset V) :=
  (F \ D.image (insert v)) ∪ D.biUnion fun t =>
    ((insert v t).filter fun m => ∀ s ∈ D, t.erase m ⊆ s → s = t).image
      fun m => insert w ((insert v t).erase m)

variable {F v w}

/-- The triangles of the link of a vertex. -/
theorem mem_vertexLink {t : Finset V} : t ∈ vertexLink F v ↔ insert v t ∈ F ∧ v ∉ t := by
  simp only [vertexLink, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨f, ⟨hf, hv⟩, rfl⟩
    exact ⟨by rwa [Finset.insert_erase hv], Finset.notMem_erase v f⟩
  · rintro ⟨hf, hv⟩
    exact ⟨_, ⟨hf, Finset.mem_insert_self v t⟩, Finset.erase_insert hv⟩

/-- The tetrahedra of a partial replacement: the old ones outside the disc and the new cones. -/
theorem mem_partialReplace {D : Finset (Finset V)} {g : Finset V} :
    g ∈ partialReplace F v w D ↔ (g ∈ F ∧ ∀ t ∈ D, insert v t ≠ g) ∨
      ∃ t ∈ D, ∃ m ∈ insert v t, (∀ s ∈ D, t.erase m ⊆ s → s = t) ∧
        insert w ((insert v t).erase m) = g := by
  simp only [partialReplace, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_filter, not_exists, not_and, ne_eq, and_assoc]

/-- Replacing the cone over the empty disc changes nothing. -/
theorem partialReplace_empty : partialReplace F v w ∅ = F := by simp [partialReplace]

/-- **Adding a triangle to the disc is one move.** -/
theorem exists_canFlip_partialReplace (hw : ∀ f ∈ F, w ∉ f)
    (hL : IsSphereTriangles (vertexLink F v)) {D : Finset (Finset V)} (hD : D ⊆ vertexLink F v)
    {t : Finset V} (ht : t ∈ vertexLink F v) (htD : t ∉ D)
    (hcase : D = ∅ ∨ ∃ e ⊆ t, e ∈ edgesOf D ∧
      ((∀ c ∈ t, c ∉ e → c ∉ vertsOf D) ∨ ∃ e' ⊆ t, e' ∈ edgesOf D ∧ e' ≠ e)) :
    ∃ A B : Finset V, CanFlip (partialReplace F v w D) A B ∧ v ∈ A ∧ w ∈ B ∧
      A ∪ B = insert w (insert v t) ∧
      partialReplace F v w (insert t D) = flip (partialReplace F v w D) A B := by
  obtain ⟨htF, htv⟩ := mem_vertexLink.1 ht
  have ht3 := hL.card_eq t ht
  set f := insert v t with hf
  have hwf : w ∉ f := hw f htF
  have hwj : ∀ s ∈ D, w ∉ insert v s := fun s hs => hw _ (mem_vertexLink.1 (hD hs)).1
  have hvj : ∀ s ∈ D, v ∉ s := fun s hs => (mem_vertexLink.1 (hD hs)).2
  have hsubt : ∀ s ∈ D, ¬ t ⊆ s := fun s hs h => htD (by
    rwa [Finset.eq_of_subset_of_card_le h (by rw [ht3, hL.card_eq s (hD hs)])])
  have hinj : ∀ s ∈ D, insert v s ≠ f := fun s hs h => htD (by
    have := congrArg (·.erase v) h
    simp only [hf] at this
    rw [Finset.erase_insert (hvj s hs), Finset.erase_insert htv] at this
    exact this ▸ hs)
  let K := t.filter fun m => ∃ s ∈ D, t.erase m ⊆ s
  let B := insert w K
  let A := f \ K
  have hKt : K ⊆ t := Finset.filter_subset _ _
  have hKf : K ⊆ f := hKt.trans (Finset.subset_insert v t)
  have hKw : ∀ k ∈ K, k ≠ w := fun k hk h => hwf (h ▸ hKf hk)
  set U := insert w f with hU
  have hUw : U.erase w = f := Finset.erase_insert hwf
  have hAB : A ∪ B = U := by
    simp only [A, B, hU, Finset.union_insert, Finset.sdiff_union_of_subset hKf]
  have hBA : B ∪ A = U := by rw [Finset.union_comm, hAB]
  -- the tetrahedra of the cone that go
  have hgone : ∀ k ∈ K, ∃ s ∈ D, ∃ m ∈ insert v s, (∀ r ∈ D, s.erase m ⊆ r → r = s) ∧
      insert w ((insert v s).erase m) = U.erase k := by
    intro k hk
    obtain ⟨hkt, s, hsD, hks⟩ := Finset.mem_filter.1 hk
    have hs3 := hL.card_eq s (hD hsD)
    have hec : (t.erase k).card = 2 := by rw [Finset.card_erase_of_mem hkt, ht3]
    obtain ⟨m, hm, hmt⟩ : ∃ m ∈ s, m ∉ t.erase k := Finset.not_subset.1 fun h => by
      have := Finset.card_le_card h
      omega
    have hse : t.erase k = s.erase m := Finset.eq_of_subset_of_card_le
      (fun x hx => Finset.mem_erase.2 ⟨fun e : x = m => hmt (e ▸ hx), hks hx⟩)
      (by rw [Finset.card_erase_of_mem hm, hs3, hec])
    refine ⟨s, hsD, m, Finset.mem_insert_of_mem hm, fun r hr hsub => ?_, ?_⟩
    · rw [← hse] at hsub
      by_contra hne
      have hsub3 : ({r, s, t} : Finset (Finset V)) ⊆
          (vertexLink F v).filter fun q => t.erase k ⊆ q := by
        simp [Finset.insert_subset_iff, hD hr, hD hsD, ht, hsub, hks, Finset.erase_subset]
      have := Finset.card_le_card hsub3
      rw [hL.edge _ (mem_edgesOf.2 ⟨t, ht, Finset.erase_subset _ _, hec⟩),
        Finset.card_eq_three.2 ⟨r, s, t, hne, fun e => htD (e ▸ hr),
          fun e => htD (e ▸ hsD), rfl⟩] at this
      omega
    · rw [hU, Finset.erase_insert_of_ne (hKw k hk).symm, hf,
        Finset.erase_insert_of_ne fun e : v = k => htv (e ▸ hkt),
        Finset.erase_insert_of_ne fun e : v = m => hvj s hsD (e ▸ hm), hse]
  have hKedge : ∀ e ⊆ t, e ∈ edgesOf D → ∃ c ∈ K, c ∉ e ∧ e = t.erase c := by
    intro e het heD
    obtain ⟨r, hr, her, hec⟩ := mem_edgesOf.1 heD
    obtain ⟨c, hct, hce⟩ : ∃ c ∈ t, c ∉ e := Finset.not_subset.1 fun h => by
      have := Finset.card_le_card h
      omega
    have he : e = t.erase c := Finset.eq_of_subset_of_card_le
      (fun x hx => Finset.mem_erase.2 ⟨fun h => hce (h ▸ hx), het hx⟩)
      (by rw [Finset.card_erase_of_mem hct, ht3, hec])
    exact ⟨c, Finset.mem_filter.2 ⟨hct, r, hr, he ▸ her⟩, hce, he⟩
  have hmove : CanFlip (partialReplace F v w D) A B := by
    refine ⟨?_, ?_, Finset.insert_nonempty _ _, ?_, ?_⟩
    · simp only [A, B, Finset.disjoint_insert_right, Finset.mem_sdiff]
      exact ⟨fun h => hwf h.1, Finset.sdiff_disjoint⟩
    · rw [hAB, Finset.card_insert_of_notMem hwf, Finset.card_insert_of_notMem htv, ht3]
    · intro b hb
      rw [hAB]
      rcases Finset.mem_insert.1 hb with rfl | hk
      · rw [hUw]
        exact mem_partialReplace.2 (Or.inl ⟨htF, hinj⟩)
      · obtain ⟨s, hs, m, hm, hrim, he⟩ := hgone b hk
        exact mem_partialReplace.2 (Or.inr ⟨s, hs, m, hm, hrim, he⟩)
    · intro g hg hBg
      rcases mem_partialReplace.1 hg with ⟨hgF, -⟩ | ⟨s, hs, m, -, -, rfl⟩
      · exact hw g hgF (hBg (Finset.mem_insert_self w K))
      have hKs : K ⊆ s := fun x hx =>
        (Finset.mem_insert.1 (Finset.mem_of_mem_erase
          ((Finset.mem_insert.1 (hBg (Finset.mem_insert_of_mem hx : x ∈ B))).resolve_left
            (hKw x hx)))).resolve_left fun h => htv (h ▸ hKt hx)
      rcases hcase with rfl | ⟨e, het, heD, hcase⟩
      · simp at hs
      obtain ⟨c, hcK, hce, hec⟩ := hKedge e het heD
      rcases hcase with hnew | ⟨e', he't, he'D, hne⟩
      · exact hnew c (hKt hcK) hce (mem_vertsOf.2 ⟨s, hs, hKs hcK⟩)
      obtain ⟨c', hc'K, -, he'c⟩ := hKedge e' he't he'D
      have hcc : c ≠ c' := fun h => hne (by rw [he'c, hec, h])
      -- two vertices in `K` put the third one there, so `t` would be in the disc
      have hKall : t ⊆ K := by
        intro x hx
        by_contra hxK
        refine hxK (Finset.mem_filter.2 ⟨hx, s, hs, ?_⟩)
        have hcx : c ≠ x := fun h => hxK (h ▸ hcK)
        have hc'x : c' ≠ x := fun h => hxK (h ▸ hc'K)
        have hpair : ({c, c'} : Finset V) = t.erase x := Finset.eq_of_subset_of_card_le
          (by simp [Finset.insert_subset_iff, hKt hcK, hKt hc'K, hcx, hc'x])
          (by rw [Finset.card_erase_of_mem hx, ht3, Finset.card_pair hcc])
        rw [← hpair]
        simp [Finset.insert_subset_iff, hKs hcK, hKs hc'K]
      exact hsubt s hs (hKall.trans hKs)
  refine ⟨A, B, hmove, ?_, Finset.mem_insert_self w K, hAB, ?_⟩
  · exact Finset.mem_sdiff.2 ⟨Finset.mem_insert_self v t, fun h => htv (hKt h)⟩
  ext g
  rw [mem_flip, mem_partialReplace]
  constructor
  · rintro (⟨hgF, hgne⟩ | ⟨s, hs, m, hm, hrim, rfl⟩)
    · refine Or.inl ⟨mem_partialReplace.2
        (Or.inl ⟨hgF, fun s hs => hgne s (Finset.mem_insert_of_mem hs)⟩), fun hgo => ?_⟩
      obtain ⟨b, hb, he⟩ := mem_omitting.1 hgo
      rw [hAB] at he
      rcases Finset.mem_insert.1 hb with rfl | hk
      · exact hgne t (Finset.mem_insert_self _ _) (hUw.symm.trans he)
      · exact hw g hgF (he ▸ Finset.mem_erase.2 ⟨(hKw b hk).symm, Finset.mem_insert_self w f⟩)
    rcases Finset.mem_insert.1 hs with rfl | hsD
    · refine Or.inr (mem_omitting.2 ⟨m, Finset.mem_sdiff.2 ⟨hm, fun hmK => ?_⟩, ?_⟩)
      · obtain ⟨-, r, hr, hmr⟩ := Finset.mem_filter.1 hmK
        exact htD (hrim r (Finset.mem_insert_of_mem hr) hmr ▸ hr)
      · rw [hBA, hU, Finset.erase_insert_of_ne fun e : w = m => hwf (e ▸ hm)]
    · refine Or.inl ⟨mem_partialReplace.2 (Or.inr ⟨s, hsD, m, hm,
        fun r hr => hrim r (Finset.mem_insert_of_mem hr), rfl⟩), fun hgo => htD ?_⟩
      obtain ⟨b, -, he⟩ := mem_omitting.1 hgo
      rw [hAB] at he
      have hsub : s.erase m ⊆ t := fun x hx => by
        obtain ⟨hxm, hxs⟩ := Finset.mem_erase.1 hx
        have hxU : x ∈ U := Finset.mem_of_mem_erase (a := b) (he ▸ Finset.mem_insert_of_mem
          (Finset.mem_erase.2 ⟨hxm, Finset.mem_insert_of_mem hxs⟩))
        rcases Finset.mem_insert.1 hxU with rfl | hxf
        · exact absurd (Finset.mem_insert_of_mem hxs) (hwj s hsD)
        · exact (Finset.mem_insert.1 hxf).resolve_left fun h => hvj s hsD (h ▸ hxs)
      exact hrim t (Finset.mem_insert_self _ _) hsub ▸ hsD
  · rintro (⟨hg, hgo⟩ | hg)
    · rcases mem_partialReplace.1 hg with ⟨hgF, hgne⟩ | ⟨s, hsD, m, hm, hrim, rfl⟩
      · refine Or.inl ⟨hgF, fun s hs => ?_⟩
        rcases Finset.mem_insert.1 hs with rfl | hs
        · exact fun e => hgo (mem_omitting.2
            ⟨w, Finset.mem_insert_self _ _, by rw [hAB, hUw]; exact e⟩)
        · exact hgne s hs
      · refine Or.inr ⟨s, Finset.mem_insert_of_mem hsD, m, hm, fun r hr hsub => ?_, rfl⟩
        rcases Finset.mem_insert.1 hr with rfl | hr
        swap
        · exact hrim r hr hsub
        exfalso
        have hs3 := hL.card_eq s (hD hsD)
        have hms : m ∈ s := by
          by_contra hms
          rw [Finset.erase_eq_of_notMem hms] at hsub
          exact htD (Finset.eq_of_subset_of_card_le hsub (by omega) ▸ hsD)
        obtain ⟨k, hkt, hks⟩ : ∃ k ∈ r, k ∉ s.erase m := Finset.not_subset.1 fun h => by
          have := Finset.card_le_card h
          rw [Finset.card_erase_of_mem hms] at this
          omega
        have he : s.erase m = r.erase k := Finset.eq_of_subset_of_card_le
          (fun x hx => Finset.mem_erase.2 ⟨fun h => hks (h ▸ hx), hsub hx⟩)
          (by rw [Finset.card_erase_of_mem hkt, Finset.card_erase_of_mem hms, ht3, hs3])
        have hkK : k ∈ K := Finset.mem_filter.2 ⟨hkt, s, hsD, he ▸ Finset.erase_subset _ _⟩
        refine hgo (mem_omitting.2 ⟨k, Finset.mem_insert_of_mem hkK, ?_⟩)
        rw [hAB, hU, Finset.erase_insert_of_ne (hKw k hkK).symm, hf,
          Finset.erase_insert_of_ne fun e : v = k => htv (e ▸ hkt),
          Finset.erase_insert_of_ne fun e : v = m => hvj s hsD (e ▸ hms), he]
    · obtain ⟨a, ha, rfl⟩ := mem_omitting.1 hg
      obtain ⟨haf, haK⟩ := Finset.mem_sdiff.1 ha
      refine Or.inr ⟨t, Finset.mem_insert_self _ _, a, haf, fun r hr hsub => ?_, ?_⟩
      · rcases Finset.mem_insert.1 hr with rfl | hr
        · rfl
        exfalso
        rcases Finset.mem_insert.1 haf with rfl | h
        · rw [Finset.erase_eq_of_notMem htv] at hsub
          exact hsubt r hr hsub
        · exact haK (Finset.mem_filter.2 ⟨h, r, hr, hsub⟩)
      · rw [hBA, hU, Finset.erase_insert_of_ne fun e : w = a => hwf (e ▸ haf)]

/-- After the whole link `w` stands in the place of `v`. -/
theorem partialReplace_vertexLink (hL : IsSphereTriangles (vertexLink F v)) :
    partialReplace F v w (vertexLink F v) = replaceVertex F v w := by
  ext g
  simp only [mem_partialReplace, replaceVertex, Finset.mem_image]
  constructor
  · rintro (⟨hg, hne⟩ | ⟨t, ht, m, hm, hrim, rfl⟩)
    · refine ⟨g, hg, if_neg fun h => hne (g.erase v) ?_ (Finset.insert_erase h)⟩
      exact mem_vertexLink.2 ⟨by rwa [Finset.insert_erase h], Finset.notMem_erase v g⟩
    obtain ⟨htF, htv⟩ := mem_vertexLink.1 ht
    rcases Finset.mem_insert.1 hm with rfl | hmt
    · exact ⟨_, htF, if_pos (Finset.mem_insert_self m t)⟩
    · exfalso
      obtain ⟨s, hs, hne, hsub⟩ := hL.exists_other
        (by rw [Finset.card_erase_of_mem hmt, hL.card_eq t ht]) ht (Finset.erase_subset m t)
      exact hne (hrim s hs hsub)
  · rintro ⟨f, hf, rfl⟩
    split_ifs with h
    · have ht : f.erase v ∈ vertexLink F v :=
        mem_vertexLink.2 ⟨by rwa [Finset.insert_erase h], Finset.notMem_erase v f⟩
      refine Or.inr ⟨_, ht, v, Finset.mem_insert_self _ _, fun s hs hsub => ?_, by
        rw [Finset.insert_erase h]⟩
      rw [Finset.erase_idem] at hsub
      exact (Finset.eq_of_subset_of_card_le hsub
        (by rw [hL.card_eq _ ht, hL.card_eq _ hs])).symm
    · exact Or.inl ⟨hf, fun t _ e => h (e ▸ Finset.mem_insert_self v t)⟩

end Canon.Bistellar
