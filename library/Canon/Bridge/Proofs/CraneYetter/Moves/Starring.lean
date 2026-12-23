import Canon.Bridge.Proofs.CraneYetter.Moves.Basic
import Canon.Bridge.Proofs.CraneYetter.Moves.Sphere

/-!
# Starring an edge by bistellar moves

The link of an edge `uv` of good facets is a sphere. Along an order of its triangles by discs,
the partial starrings replace the cone over a disc by the cone from `w` over its boundary, and
each triangle that is added is one bistellar move. So starring an edge is a chain of bistellar
moves of signed 4-simplices.

## Main results

* `Canon.Pachner.IsGoodFacets.isSphereTriangles_linkTriangles`: the link of an edge.
* `Canon.Pachner.IsGoodFacets.transGen_starFacets`: starring an edge is a chain of moves.
-/

namespace Canon.Pachner

variable {V : Type*}

section Sets

variable [DecidableEq V] (F : Finset (Finset V)) (u v w : V)

/-- The triangles of the link of the edge `uv`. -/
def linkTriangles : Finset (Finset V) := (F.filter fun f => {u, v} ⊆ f).image (· \ {u, v})

/-- The 4-simplices after the cone over the disc `D` of the link of `uv` has been replaced by the
cone from `w` over its boundary. -/
def partialStar (D : Finset (Finset V)) : Finset (Finset V) :=
  (F \ D.image ({u, v} ∪ ·)) ∪ D.biUnion fun t =>
    (({u, v} ∪ t).filter fun m => ∀ s ∈ D, t.erase m ⊆ s → s = t).image
      fun m => insert w (({u, v} ∪ t).erase m)

variable {F u v w}

/-- A pair is disjoint from a set without its two members. -/
theorem disjoint_pair {x : Finset V} (hu : u ∉ x) (hv : v ∉ x) : Disjoint {u, v} x := by
  simp [Finset.disjoint_left, hu, hv]

/-- The triangles of the link of an edge. -/
theorem mem_linkTriangles {t : Finset V} :
    t ∈ linkTriangles F u v ↔ {u, v} ∪ t ∈ F ∧ u ∉ t ∧ v ∉ t := by
  simp only [linkTriangles, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨f, ⟨hf, huv⟩, rfl⟩
    exact ⟨by rwa [Finset.union_sdiff_of_subset huv], by simp, by simp⟩
  · rintro ⟨hf, hu, hv⟩
    exact ⟨_, ⟨hf, Finset.subset_union_left⟩, by
      rw [Finset.union_sdiff_cancel_left]
      exact disjoint_pair hu hv⟩

/-- The simplices of a partial starring: the old ones outside the disc and the new cones. -/
theorem mem_partialStar {D : Finset (Finset V)} {g : Finset V} :
    g ∈ partialStar F u v w D ↔ (g ∈ F ∧ ∀ t ∈ D, {u, v} ∪ t ≠ g) ∨
      ∃ t ∈ D, ∃ m ∈ {u, v} ∪ t, (∀ s ∈ D, t.erase m ⊆ s → s = t) ∧
        insert w (({u, v} ∪ t).erase m) = g := by
  simp only [partialStar, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_filter, not_exists, not_and, ne_eq, and_assoc]

/-- Starring the empty disc changes nothing. -/
theorem partialStar_empty : partialStar F u v w ∅ = F := by simp [partialStar]

namespace IsGoodFacets

variable (hF : IsGoodFacets F) (huv : u ≠ v)
include hF huv

/-- The link of an edge consists of triangles. -/
theorem card_of_mem_linkTriangles {t : Finset V} (ht : t ∈ linkTriangles F u v) : t.card = 3 := by
  obtain ⟨hf, hu, hv⟩ := mem_linkTriangles.1 ht
  have := hF.card_eq _ hf
  rw [Finset.card_union_of_disjoint (disjoint_pair hu hv),
    Finset.card_pair huv] at this
  omega

omit hF huv in
/-- A 4-simplex at an edge gives a triangle of its link. -/
theorem sdiff_mem_linkTriangles {f : Finset V} (hf : f ∈ F) (hsub : {u, v} ⊆ f) :
    f \ {u, v} ∈ linkTriangles F u v :=
  Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hf, hsub⟩)

omit hF in
/-- The faces at `uv` are the faces of its link. -/
theorem card_cofacesOfCard (k : ℕ) :
    (cofacesOfCard F {u, v} (k + 2)).card =
      ((linkTriangles F u v).biUnion (Finset.powersetCard k)).card := by
  refine Finset.card_bij' (fun s _ => s \ {u, v}) (fun x _ => {u, v} ∪ x)
    (fun s hs => ?_) (fun x hx => ?_) (fun s hs => ?_) (fun x hx => ?_)
  · simp only [cofacesOfCard, facesOfCard, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_powersetCard] at hs ⊢
    obtain ⟨⟨f, hf, hsf, hc⟩, hsub⟩ := hs
    refine ⟨_, sdiff_mem_linkTriangles hf (hsub.trans hsf), Finset.sdiff_subset_sdiff hsf
      le_rfl, ?_⟩
    rw [Finset.card_sdiff_of_subset hsub, hc, Finset.card_pair huv]
    omega
  · simp only [cofacesOfCard, facesOfCard, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_powersetCard] at hx ⊢
    obtain ⟨t, ht, hxt, hc⟩ := hx
    obtain ⟨hf, hu, hv⟩ := mem_linkTriangles.1 ht
    refine ⟨⟨_, hf, Finset.union_subset_union le_rfl hxt, ?_⟩, Finset.subset_union_left⟩
    rw [Finset.card_union_of_disjoint ?_, Finset.card_pair huv, hc]
    · omega
    · exact disjoint_pair (fun h => hu (hxt h)) fun h => hv (hxt h)
  · exact Finset.union_sdiff_of_subset (Finset.mem_filter.1 hs).2
  · simp only [Finset.mem_biUnion, Finset.mem_powersetCard] at hx
    obtain ⟨t, ht, hxt, -⟩ := hx
    obtain ⟨-, hu, hv⟩ := mem_linkTriangles.1 ht
    exact Finset.union_sdiff_cancel_left
      (disjoint_pair (fun h => hu (hxt h)) fun h => hv (hxt h))

/-- The link of an edge is a sphere. -/
theorem isSphereTriangles_linkTriangles (hedge : ∃ f ∈ F, {u, v} ⊆ f) :
    IsSphereTriangles (linkTriangles F u v) where
  card_eq t ht := hF.card_of_mem_linkTriangles huv ht
  edge e he := by
    obtain ⟨t, ht, het, hec⟩ := mem_edgesOf.1 he
    obtain ⟨hf, hu, hv⟩ := mem_linkTriangles.1 ht
    have hd : Disjoint {u, v} e := disjoint_pair (fun h => hu (het h)) fun h => hv (het h)
    have hc : ({u, v} ∪ e).card = 4 := by
      rw [Finset.card_union_of_disjoint hd, Finset.card_pair huv, hec]
    rw [← hF.tetrahedron _ hc _ hf (Finset.union_subset_union le_rfl het)]
    refine Finset.card_bij' (fun s _ => {u, v} ∪ s) (fun f _ => f \ {u, v})
      (fun s hs => ?_) (fun f hf => ?_) (fun s hs => ?_) (fun f hf => ?_)
    · obtain ⟨hs, hes⟩ := Finset.mem_filter.1 hs
      exact Finset.mem_filter.2 ⟨(mem_linkTriangles.1 hs).1, Finset.union_subset_union le_rfl hes⟩
    · obtain ⟨hf, hef⟩ := Finset.mem_filter.1 hf
      refine Finset.mem_filter.2
        ⟨sdiff_mem_linkTriangles hf (Finset.subset_union_left.trans hef), fun x hx => ?_⟩
      exact Finset.mem_sdiff.2
        ⟨hef (Finset.mem_union_right _ hx), fun h => Finset.disjoint_right.1 hd hx h⟩
    · obtain ⟨-, hu, hv⟩ := mem_linkTriangles.1 (Finset.mem_filter.1 hs).1
      exact Finset.union_sdiff_cancel_left (disjoint_pair hu hv)
    · exact Finset.union_sdiff_of_subset
        (Finset.subset_union_left.trans (Finset.mem_filter.1 hf).2)
  connected s hs t ht := by
    obtain ⟨hsF, hsu, hsv⟩ := mem_linkTriangles.1 hs
    obtain ⟨htF, htu, htv⟩ := mem_linkTriangles.1 ht
    have h := hF.star_connected {u, v} (Or.inl (Finset.card_pair huv)) _ hsF _ htF
      Finset.subset_union_left Finset.subset_union_left
    have key := Relation.ReflTransGen.lift (p := fun p q => p ∈ linkTriangles F u v ∧
      q ∈ linkTriangles F u v ∧ (p ∩ q).card = 2) (· \ {u, v}) ?_ _ _ h
    · rwa [Function.onFun, Finset.union_sdiff_cancel_left (disjoint_pair hsu hsv),
        Finset.union_sdiff_cancel_left (disjoint_pair htu htv)] at key
    · rintro f g ⟨hf, hg, hef, heg, hc⟩
      refine ⟨sdiff_mem_linkTriangles hf hef, sdiff_mem_linkTriangles hg heg, ?_⟩
      rw [show f \ {u, v} ∩ (g \ {u, v}) = (f ∩ g) \ {u, v} by ext x; simp; tauto,
        Finset.card_sdiff_of_subset (Finset.subset_inter hef heg), hc, Finset.card_pair huv]
  euler := by
    obtain ⟨f, hf, hsub⟩ := hedge
    have h := hF.euler _ (Finset.card_pair huv) f hf hsub
    rw [card_cofacesOfCard huv 1, card_cofacesOfCard huv 2,
      card_cofacesOfCard huv 3] at h
    have h₁ : (linkTriangles F u v).biUnion (Finset.powersetCard 1) =
        (vertsOf (linkTriangles F u v)).map ⟨singleton, Finset.singleton_injective⟩ := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_map, mem_vertsOf,
        Function.Embedding.coeFn_mk, Finset.card_eq_one]
      constructor
      · rintro ⟨t, ht, hxt, a, rfl⟩
        exact ⟨a, ⟨t, ht, hxt (Finset.mem_singleton_self a)⟩, rfl⟩
      · rintro ⟨a, ⟨t, ht, hat⟩, rfl⟩
        exact ⟨t, ht, by simpa, a, rfl⟩
    have h₃ : (linkTriangles F u v).biUnion (Finset.powersetCard 3) = linkTriangles F u v := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_powersetCard]
      constructor
      · rintro ⟨t, ht, hxt, hc⟩
        rwa [Finset.eq_of_subset_of_card_le hxt (by rw [hc, hF.card_of_mem_linkTriangles huv ht])]
      · exact fun hx => ⟨x, hx, le_rfl, hF.card_of_mem_linkTriangles huv hx⟩
    rw [h₁, h₃, Finset.card_map] at h
    exact h

end IsGoodFacets

end Sets

section Signs

variable [LinearOrder V] {F : Finset (Finset V)} {u v w : V}

/-- Signed moves see the signs of the 4-simplices only. -/
theorem SignedMove.congr {F' : Finset (Finset V)} {σ σ' τ τ' : Finset V → ℤˣ}
    (h : SignedMove (F, σ) (F', σ')) (hτ : ∀ f ∈ F, τ f = σ f) (hτ' : ∀ f ∈ F', τ' f = σ' f) :
    SignedMove (F, τ) (F', τ') := by
  obtain ⟨A, B, hm, hA2, hF', hsame, c, hB, hA⟩ := h
  dsimp only at hm hF' hsame hB hA
  refine ⟨A, B, hm, hA2, hF', fun f hf hfo => ?_, c, fun b hb => ?_, fun a ha => ?_⟩
  · change τ' f = τ f
    rw [hτ f hf, hτ' f (hF' ▸ Bistellar.mem_flip.2 (Or.inl ⟨hf, hfo⟩)), hsame f hf hfo]
  · exact (hτ _ (hm.mem b hb)).trans (hB b hb)
  · refine (hτ' _ (hF' ▸ Bistellar.mem_flip.2 (Or.inr ?_))).trans (hA a ha)
    exact Bistellar.mem_omitting.2 ⟨a, ha, by rw [Finset.union_comm]⟩

/-- The position of a vertex after another one has been left out. -/
theorem position_erase_add {U : Finset V} {a b : V} (hb : b ∈ U) :
    position (U.erase b) a + (if b < a then 1 else 0) = position U a := by
  unfold position
  rw [Finset.filter_erase]
  split_ifs with h
  · exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hb, h⟩)
  · rw [Finset.erase_eq_of_notMem (by simp [h]), add_zero]

/-- The signs of two vertices in a 5-simplex and in its two faces opposite them. -/
theorem neg_one_pow_position {U : Finset V} {a w : V} (ha : a ∈ U) (hw : w ∈ U) (hne : a ≠ w) :
    (-1 : ℤˣ) ^ (position (U.erase w) a + position (U.erase a) w) =
      -((-1) ^ position U w * (-1) ^ position U a) := by
  have h : position U w + position U a =
      position (U.erase w) a + position (U.erase a) w + 1 := by
    rw [← position_erase_add (a := a) hw, ← position_erase_add (a := w) ha]
    rcases lt_or_gt_of_ne hne with h | h <;> simp [h, h.not_gt] <;> omega
  rw [← pow_add, h, pow_succ, mul_neg, mul_one, neg_neg]

variable (F u v w)

/-- The signs after a partial starring are those of the old 4-simplices with `w` in the place of a
vertex. -/
def IsPartialSign (σ : Finset V → ℤˣ) (D : Finset (Finset V)) (σ' : Finset V → ℤˣ) : Prop :=
  ∀ g ∈ partialStar F u v w D, (w ∉ g → σ' g = σ g) ∧
    ∀ t ∈ D, ∀ m ∈ {u, v} ∪ t, g = insert w (({u, v} ∪ t).erase m) →
      σ' g = replaceSign σ g w m

variable {F u v w}

namespace IsGoodFacets

variable (hF : IsGoodFacets F) (huv : u ≠ v) (hw : ∀ f ∈ F, w ∉ f)
include hF huv hw

/-- Adding a triangle to the disc is one signed move. -/
theorem exists_signedMove_partialStar (hedge : ∃ f ∈ F, {u, v} ⊆ f) {σ : Finset V → ℤˣ}
    (hσ : IsCoherent F σ) {D : Finset (Finset V)} (hD : D ⊆ linkTriangles F u v) {t : Finset V}
    (ht : t ∈ linkTriangles F u v) (htD : t ∉ D)
    (hcase : D = ∅ ∨ ∃ e ⊆ t, e ∈ edgesOf D ∧
      ((∀ c ∈ t, c ∉ e → c ∉ vertsOf D) ∨ ∃ e' ⊆ t, e' ∈ edgesOf D ∧ e' ≠ e))
    {σ' : Finset V → ℤˣ} (hσ' : IsPartialSign F u v w σ (insert t D) σ') :
    ∃ τ, IsPartialSign F u v w σ D τ ∧
      SignedMove (partialStar F u v w D, τ) (partialStar F u v w (insert t D), σ') := by
  classical
  have hL := hF.isSphereTriangles_linkTriangles huv hedge
  obtain ⟨htF, htu, htv⟩ := mem_linkTriangles.1 ht
  have ht3 := hL.card_eq t ht
  set f := {u, v} ∪ t with hf
  have hwf : w ∉ f := hw f htF
  have hwt : w ∉ t := fun h => hwf (Finset.mem_union_right _ h)
  have hwj : ∀ s ∈ D, w ∉ {u, v} ∪ s := fun s hs => hw _ (mem_linkTriangles.1 (hD hs)).1
  -- a triangle of `D` and `t`
  have hsubt : ∀ s ∈ D, ¬ t ⊆ s := fun s hs h => htD (by
    rwa [Finset.eq_of_subset_of_card_le h (by rw [ht3, hL.card_eq s (hD hs)])])
  let K := t.filter fun m => ∃ s ∈ D, t.erase m ⊆ s
  let B := insert w K
  let A := f \ K
  have hKf : K ⊆ f := (Finset.filter_subset _ _).trans Finset.subset_union_right
  have hwK : w ∉ K := fun h => hwf (hKf h)
  set U := insert w f with hU
  have hwU : w ∈ U := Finset.mem_insert_self w f
  have hUw : U.erase w = f := Finset.erase_insert hwf
  have hfA : ∀ m, m ∈ A ↔ m ∈ f ∧ m ∉ K := fun m => Finset.mem_sdiff
  have hAB : A ∪ B = U := by
    simp only [A, B, hU, Finset.union_insert, Finset.sdiff_union_of_subset hKf]
  have hBA : B ∪ A = U := by rw [Finset.union_comm, hAB]
  -- the 4-simplices of the cone that go
  have hgone : ∀ k ∈ K, ∃ s ∈ D, ∃ m ∈ s, m ∉ t ∧ k ∉ s ∧ s.erase m = t.erase k ∧
      (∀ s' ∈ D, s.erase m ⊆ s' → s' = s) ∧
      insert w (({u, v} ∪ s).erase m) = U.erase k := by
    intro k hk
    obtain ⟨hkt, s, hsD, hks⟩ := Finset.mem_filter.1 hk
    have hs3 := hL.card_eq s (hD hsD)
    have hec : (t.erase k).card = 2 := by rw [Finset.card_erase_of_mem hkt, ht3]
    have hk' : k ∉ s := fun h => hsubt s hsD fun x hx =>
      if hxk : x = k then hxk ▸ h else hks (Finset.mem_erase.2 ⟨hxk, hx⟩)
    obtain ⟨m, hm, hmt⟩ : ∃ m ∈ s, m ∉ t.erase k := Finset.not_subset.1 fun h => by
      have := Finset.card_le_card h
      omega
    have hmt' : m ∉ t := fun h => hmt (Finset.mem_erase.2 ⟨fun e => hk' (e ▸ hm), h⟩)
    have hse : s.erase m = t.erase k := (Finset.eq_of_subset_of_card_le
      (fun x hx => Finset.mem_erase.2 ⟨fun e : x = m => hmt (e ▸ hx), hks hx⟩)
      (by rw [Finset.card_erase_of_mem hm, hs3, hec])).symm
    refine ⟨s, hsD, m, hm, hmt', hk', hse, fun s' hs' hsub => ?_, ?_⟩
    · rw [hse] at hsub
      by_contra hne
      have hsub3 : ({s', s, t} : Finset (Finset V)) ⊆
          (linkTriangles F u v).filter fun q => t.erase k ⊆ q := by
        simp [Finset.insert_subset_iff, hD hs', hD hsD, ht, hsub, hks, Finset.erase_subset]
      have := Finset.card_le_card hsub3
      rw [hL.edge _ (mem_edgesOf.2 ⟨t, ht, Finset.erase_subset _ _, hec⟩),
        Finset.card_eq_three.2 ⟨s', s, t, hne, fun e => htD (e ▸ hs'),
          fun e => htD (e ▸ hsD), rfl⟩] at this
      omega
    · obtain ⟨-, hsu, hsv⟩ := mem_linkTriangles.1 (hD hsD)
      have hmuv : m ∉ ({u, v} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => hsu (e ▸ hm), fun e => hsv (e ▸ hm)⟩
      have hkuv : k ∉ ({u, v} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => htu (e ▸ hkt), fun e => htv (e ▸ hkt)⟩
      rw [hU, Finset.erase_insert_of_ne (fun e : w = k => hwK (e ▸ hk)), hf,
        Finset.erase_union_distrib, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hmuv,
        Finset.erase_eq_of_notMem hkuv, hse]
  have hKne : ∀ k ∈ K, k ≠ w := fun k hk e => hwK (e ▸ hk)
  have hmove : CanMove (partialStar F u v w D) A B := by
    refine ⟨?_, ?_, Finset.insert_nonempty _ _, ?_, ?_⟩
    · simp only [A, B, Finset.disjoint_insert_right, Finset.mem_sdiff]
      exact ⟨fun h => hwf h.1, Finset.sdiff_disjoint⟩
    · rw [hAB, Finset.card_insert_of_notMem hwf, hF.card_eq f htF]
    · intro b hb
      rw [hAB]
      rcases Finset.mem_insert.1 hb with rfl | hk
      · rw [hUw]
        refine mem_partialStar.2 (Or.inl ⟨htF, fun s hs e => htD ?_⟩)
        obtain ⟨-, hsu, hsv⟩ := mem_linkTriangles.1 (hD hs)
        have := congrArg (· \ ({u, v} : Finset V)) e
        simp only [hf] at this
        rw [Finset.union_sdiff_cancel_left (disjoint_pair hsu hsv),
          Finset.union_sdiff_cancel_left (disjoint_pair htu htv)] at this
        exact this ▸ hs
      · obtain ⟨s, hs, m, hm, -, -, -, hrim, he⟩ := hgone b hk
        exact mem_partialStar.2 (Or.inr ⟨s, hs, m, Finset.mem_union_right _ hm, hrim, he⟩)
    · intro g hg hBg
      rcases mem_partialStar.1 hg with ⟨hgF, -⟩ | ⟨s, hs, m, -, -, rfl⟩
      · exact hw g hgF (hBg (Finset.mem_insert_self w K))
      have hKs : K ⊆ s := fun x hx => by
        have := hBg (Finset.mem_insert_of_mem hx : x ∈ B)
        rcases Finset.mem_union.1 (Finset.mem_of_mem_erase
          ((Finset.mem_insert.1 this).resolve_left (hKne x hx))) with h | h
        · have hxt := (Finset.mem_filter.1 hx).1
          rcases Finset.mem_insert.1 h with rfl | h
          · exact absurd hxt htu
          · obtain rfl := Finset.mem_singleton.1 h
            exact absurd hxt htv
        · exact h
      rcases hcase with rfl | ⟨e, het, heD, hcase⟩
      · simp at hs
      obtain ⟨r, hr, her, hec⟩ := mem_edgesOf.1 heD
      obtain ⟨c, hct, hce⟩ : ∃ c ∈ t, c ∉ e := Finset.not_subset.1 fun h => by
        have := Finset.card_le_card h
        omega
      have hec' : e = t.erase c := Finset.eq_of_subset_of_card_le
        (fun x hx => Finset.mem_erase.2 ⟨fun h => hce (h ▸ hx), het hx⟩)
        (by rw [Finset.card_erase_of_mem hct, ht3, hec])
      have hcK : c ∈ K := Finset.mem_filter.2 ⟨hct, r, hr, hec' ▸ her⟩
      rcases hcase with hnew | ⟨e', he't, he'D, hne⟩
      · exact hnew c hct hce (mem_vertsOf.2 ⟨s, hs, hKs hcK⟩)
      obtain ⟨r', hr', he'r, he'c⟩ := mem_edgesOf.1 he'D
      obtain ⟨c', hc't, hc'e⟩ : ∃ c ∈ t, c ∉ e' := Finset.not_subset.1 fun h => by
        have := Finset.card_le_card h
        omega
      have he'c' : e' = t.erase c' := Finset.eq_of_subset_of_card_le
        (fun x hx => Finset.mem_erase.2 ⟨fun h => hc'e (h ▸ hx), he't hx⟩)
        (by rw [Finset.card_erase_of_mem hc't, ht3, he'c])
      have hc'K : c' ∈ K := Finset.mem_filter.2 ⟨hc't, r', hr', he'c' ▸ he'r⟩
      have hcc : c ≠ c' := fun h => hne (by rw [he'c', hec', h])
      -- two vertices in `K` put the third one there, so `t` would be in `D`
      have hKall : t ⊆ K := by
        intro x hx
        by_contra hxK
        refine hxK (Finset.mem_filter.2 ⟨hx, s, hs, ?_⟩)
        have hxc : x ≠ c := fun h => hxK (h ▸ hcK)
        have hxc' : x ≠ c' := fun h => hxK (h ▸ hc'K)
        have hpair : ({c, c'} : Finset V) = t.erase x := Finset.eq_of_subset_of_card_le
          (by simp [Finset.insert_subset_iff, hct, hc't, hxc.symm, hxc'.symm])
          (by rw [Finset.card_erase_of_mem hx, ht3, Finset.card_pair hcc])
        rw [← hpair]
        simp [Finset.insert_subset_iff, hKs hcK, hKs hc'K]
      exact hsubt s hs (hKall.trans hKs)
  have hin : ∀ k ∈ K, U.erase k ∈ Bistellar.omitting A B := fun k hk =>
    Bistellar.mem_omitting.2 ⟨k, Finset.mem_insert_of_mem hk, by rw [hAB]⟩
  have hflip : partialStar F u v w (insert t D) = Bistellar.flip (partialStar F u v w D) A B := by
    ext g
    rw [Bistellar.mem_flip, mem_partialStar]
    constructor
    · rintro (⟨hgF, hgne⟩ | ⟨s, hs, m, hm, hrim, rfl⟩)
      · refine Or.inl ⟨mem_partialStar.2
          (Or.inl ⟨hgF, fun s hs => hgne s (Finset.mem_insert_of_mem hs)⟩), fun hgo => ?_⟩
        obtain ⟨b, hb, he⟩ := Bistellar.mem_omitting.1 hgo
        rw [hAB] at he
        rcases Finset.mem_insert.1 hb with rfl | hk
        · exact hgne t (Finset.mem_insert_self _ _) (hUw.symm.trans he)
        · exact hw g hgF (he ▸ Finset.mem_erase.2 ⟨(hKne b hk).symm, hwU⟩)
      rcases Finset.mem_insert.1 hs with rfl | hsD
      · refine Or.inr (Bistellar.mem_omitting.2 ⟨m, (hfA m).2 ⟨hm, fun hmK => ?_⟩, ?_⟩)
        · obtain ⟨-, r, hr, hmr⟩ := Finset.mem_filter.1 hmK
          exact htD (hrim r (Finset.mem_insert_of_mem hr) hmr ▸ hr)
        · rw [hBA, hU, Finset.erase_insert_of_ne fun e : w = m => hwf (e ▸ hm)]
      · refine Or.inl ⟨mem_partialStar.2 (Or.inr ⟨s, hsD, m, hm,
          fun r hr => hrim r (Finset.mem_insert_of_mem hr), rfl⟩), fun hgo => htD ?_⟩
        obtain ⟨b, hb, he⟩ := Bistellar.mem_omitting.1 hgo
        rw [hAB] at he
        have hsub : s.erase m ⊆ t := by
          intro x hx
          obtain ⟨hxm, hxs⟩ := Finset.mem_erase.1 hx
          have hxU : x ∈ U := Finset.mem_of_mem_erase (a := b) (he ▸ Finset.mem_insert_of_mem
            (Finset.mem_erase.2 ⟨hxm, Finset.mem_union_right _ hxs⟩))
          obtain ⟨-, hsu, hsv⟩ := mem_linkTriangles.1 (hD hsD)
          rcases Finset.mem_insert.1 hxU with rfl | hxf
          · exact absurd (Finset.mem_union_right _ hxs) (hwj s hsD)
          rcases Finset.mem_union.1 hxf with h | h
          · rcases Finset.mem_insert.1 h with rfl | h
            · exact absurd hxs hsu
            · obtain rfl := Finset.mem_singleton.1 h
              exact absurd hxs hsv
          · exact h
        exact hrim t (Finset.mem_insert_self _ _) hsub ▸ hsD
    · rintro (⟨hg, hgo⟩ | hg)
      · rcases mem_partialStar.1 hg with ⟨hgF, hgne⟩ | ⟨s, hsD, m, hm, hrim, rfl⟩
        · refine Or.inl ⟨hgF, fun s hs => ?_⟩
          rcases Finset.mem_insert.1 hs with rfl | hs
          · exact fun e => hgo (Bistellar.mem_omitting.2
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
          have hkK : k ∈ K :=
            Finset.mem_filter.2 ⟨hkt, s, hsD, he ▸ Finset.erase_subset _ _⟩
          refine hgo ?_
          convert hin k hkK using 1
          obtain ⟨-, hsu, hsv⟩ := mem_linkTriangles.1 (hD hsD)
          have hmuv : m ∉ ({u, v} : Finset V) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun e => hsu (e ▸ hms), fun e => hsv (e ▸ hms)⟩
          have hkuv : k ∉ ({u, v} : Finset V) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun e => htu (e ▸ hkt), fun e => htv (e ▸ hkt)⟩
          rw [hU, Finset.erase_insert_of_ne (hKne k hkK).symm, hf, Finset.erase_union_distrib,
            Finset.erase_union_distrib, Finset.erase_eq_of_notMem hmuv,
            Finset.erase_eq_of_notMem hkuv, he]
      · obtain ⟨a, ha, rfl⟩ := Bistellar.mem_omitting.1 hg
        obtain ⟨haf, haK⟩ := (hfA a).1 ha
        refine Or.inr ⟨t, Finset.mem_insert_self _ _, a, haf, fun r hr hsub => ?_, ?_⟩
        · rcases Finset.mem_insert.1 hr with rfl | hr
          · rfl
          · exfalso
            rcases Finset.mem_union.1 haf with h | h
            · rw [Finset.erase_eq_of_notMem] at hsub
              · exact hsubt r hr hsub
              · intro hat
                rcases Finset.mem_insert.1 h with rfl | h
                · exact htu hat
                · obtain rfl := Finset.mem_singleton.1 h
                  exact htv hat
            · exact haK (Finset.mem_filter.2 ⟨h, r, hr, hsub⟩)
        · rw [hBA, hU, Finset.erase_insert_of_ne fun e : w = a => hwf (e ▸ haf)]
  -- the signs
  let c : ℤˣ := σ f * (-1) ^ position U w
  have hcw : σ f = c * (-1) ^ position U w := by
    rw [mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
  have hrep : ∀ m ∈ f, replaceSign σ (U.erase m) w m = -(c * (-1) ^ position U m) := by
    intro m hm
    have hmw : m ≠ w := fun e => hwf (e ▸ hm)
    have e1 : insert m ((U.erase m).erase w) = U.erase w := by
      rw [Finset.erase_right_comm, Finset.insert_erase
        (Finset.mem_erase.2 ⟨hmw, Finset.mem_insert_of_mem hm⟩)]
    rw [replaceSign, e1, neg_one_pow_position (Finset.mem_insert_of_mem hm) hwU hmw, hUw,
      mul_neg, mul_assoc]
  let τ : Finset V → ℤˣ := fun g =>
    if w ∈ g then if g ⊆ U then ∏ k ∈ U \ g, c * (-1) ^ position U k else σ' g else σ g
  have hτ : ∀ k ∈ K, τ (U.erase k) = c * (-1) ^ position U k := by
    intro k hk
    simp only [τ, if_pos (Finset.mem_erase.2 ⟨(hKne k hk).symm, hwU⟩ : w ∈ U.erase k),
      if_pos (Finset.erase_subset k U)]
    rw [show U \ U.erase k = {k} from ?_, Finset.prod_singleton]
    ext x
    have hkU : k ∈ U := Finset.mem_insert_of_mem (hKf hk)
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    exact ⟨fun h => by_contra fun hne => h.2 ⟨hne, h.1⟩,
      fun h => ⟨h ▸ hkU, fun h' => h'.1 h⟩⟩
  have hA2 : 2 ≤ A.card := Finset.card_pair huv ▸ Finset.card_le_card fun x hx =>
    (hfA x).2 ⟨Finset.mem_union_left _ hx, fun hxK => Finset.disjoint_left.1
      (disjoint_pair htu htv) hx (Finset.mem_filter.1 hxK).1⟩
  refine ⟨τ, fun g hg => ⟨fun h => if_neg h, ?_⟩, A, B, hmove, hA2, hflip,
    fun g hg hgo => ?_, c, fun b hb => ?_, fun a ha => ?_⟩
  · intro s hs m hm he
    by_cases hgU : g ⊆ U
    · have hg6 : g.card = 5 := by
        rw [he, Finset.card_insert_of_notMem (fun h => hwj s hs (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem hm, hF.card_eq _ (mem_linkTriangles.1 (hD hs)).1]
      obtain ⟨k, hkU, hkg⟩ : ∃ k ∈ U, k ∉ g := Finset.not_subset.1 fun h => by
        have := Finset.card_le_card h
        rw [← hAB, hmove.card_eq] at this
        omega
      have hge : g = U.erase k := Finset.eq_of_subset_of_card_le
        (fun x hx => Finset.mem_erase.2 ⟨fun h => hkg (h ▸ hx), hgU hx⟩)
        (by rw [Finset.card_erase_of_mem hkU, ← hAB, hmove.card_eq, hg6])
      have hkK : k ∈ K := by
        have hkB : k ∈ B := by
          have hk : k ∈ A ∪ B := hAB.symm ▸ hkU
          refine (Finset.mem_union.1 hk).resolve_left fun hkA => hmove.not_face g hg ?_
          intro x hx
          rw [hge]
          exact Finset.mem_erase.2 ⟨fun e => Finset.disjoint_left.1 hmove.disjoint hkA (e ▸ hx),
            hAB ▸ Finset.mem_union_right _ hx⟩
        refine (Finset.mem_insert.1 hkB).resolve_left fun e => ?_
        exact hkg (e ▸ he.symm ▸ Finset.mem_insert_self w _)
      rw [hge, hτ k hkK, replaceSign]
      have hm' : m ∉ g := by
        rw [he, Finset.mem_insert, not_or]
        exact ⟨fun e => hwj s hs (e ▸ hm), Finset.notMem_erase _ _⟩
      have e1 : insert m ((U.erase k).erase w) = {u, v} ∪ s := by
        rw [← hge, he, Finset.erase_insert fun h => hwj s hs (Finset.mem_of_mem_erase h),
          Finset.insert_erase hm]
      have hτf : (U.erase k).erase w = f.erase k := by rw [Finset.erase_right_comm, hUw]
      have hkf : k ∈ f := hKf hkK
      have hco := hσ (f.erase k) k m (Finset.notMem_erase k f)
        (hτf ▸ fun h => hm' (hge ▸ Finset.mem_of_mem_erase h))
        (fun e => htD ?_) (by rwa [Finset.insert_erase hkf])
        (by rw [← hτf, e1]; exact (mem_linkTriangles.1 (hD hs)).1)
      swap
      · have h2 : f = {u, v} ∪ s := by
          rw [← e1, hτf, ← e, Finset.insert_erase hkf]
        obtain ⟨-, hsu, hsv⟩ := mem_linkTriangles.1 (hD hs)
        have := congrArg (· \ ({u, v} : Finset V)) h2
        simp only [hf] at this
        rw [Finset.union_sdiff_cancel_left (disjoint_pair htu htv),
          Finset.union_sdiff_cancel_left (disjoint_pair hsu hsv)] at this
        exact this ▸ hs
      rw [← hτf, e1, hτf, Finset.insert_erase hkf, faceSign, faceSign] at hco
      have hP := neg_one_pow_position hkU hwU (hKne k hkK)
      rw [hUw, pow_add] at hP
      rw [e1, pow_add]
      exact ((by decide : ∀ sf sj pa px pb pw pk : ℤˣ, sf * pa = -(sj * px) →
        pa * pb = -(pw * pk) → sj * (px * pb) = sf * pw * pk) _ _ _ _ _ _ _ hco hP).symm
    · simp only [τ, if_pos (he ▸ Finset.mem_insert_self w _ : w ∈ g), if_neg hgU]
      refine (hσ' g ?_).2 s (Finset.mem_insert_of_mem hs) m hm he
      refine hflip ▸ Bistellar.mem_flip.2 (Or.inl ⟨hg, fun h => hgU ?_⟩)
      obtain ⟨b, -, hb⟩ := Bistellar.mem_omitting.1 h
      exact hb ▸ hAB ▸ Finset.erase_subset _ _
  · have hmem : g ∈ partialStar F u v w (insert t D) :=
      hflip ▸ Bistellar.mem_flip.2 (Or.inl ⟨hg, hgo⟩)
    change σ' g = τ g
    by_cases hwg : w ∈ g
    · by_cases hgU : g ⊆ U
      · exfalso
        have hg5 : g.card = 5 := by
          rcases mem_partialStar.1 hg with ⟨hgF, -⟩ | ⟨s, hs, m, hm, -, rfl⟩
          · exact hF.card_eq g hgF
          · rw [Finset.card_insert_of_notMem fun h => hwj s hs (Finset.mem_of_mem_erase h),
              Finset.card_erase_of_mem hm, hF.card_eq _ (mem_linkTriangles.1 (hD hs)).1]
        obtain ⟨k, hkU, hkg⟩ : ∃ k ∈ U, k ∉ g := Finset.not_subset.1 fun h => by
          have := Finset.card_le_card h
          rw [← hAB, hmove.card_eq] at this
          omega
        have hge : g = U.erase k := Finset.eq_of_subset_of_card_le
          (fun x hx => Finset.mem_erase.2 ⟨fun h => hkg (h ▸ hx), hgU hx⟩)
          (by rw [Finset.card_erase_of_mem hkU, ← hAB, hmove.card_eq, hg5])
        rcases Finset.mem_union.1 (hAB.symm ▸ hkU : k ∈ A ∪ B) with hkA | hkB
        · refine hmove.not_face g hg fun x hx => ?_
          rw [hge]
          exact Finset.mem_erase.2 ⟨fun e => Finset.disjoint_left.1 hmove.disjoint hkA (e ▸ hx),
            hAB ▸ Finset.mem_union_right _ hx⟩
        · exact hgo (Bistellar.mem_omitting.2 ⟨k, hkB, by rw [hAB, hge]⟩)
      · simp only [τ, if_pos hwg, if_neg hgU]
    · simp only [τ, if_neg hwg]
      exact (hσ' g hmem).1 hwg
  · change τ ((A ∪ B).erase b) = c * (-1) ^ position (A ∪ B) b
    rw [hAB]
    rcases Finset.mem_insert.1 hb with rfl | hk
    · rw [show τ (U.erase b) = σ (U.erase b) from if_neg (Finset.notMem_erase b U), hUw, hcw]
    · exact hτ b hk
  · change σ' ((A ∪ B).erase a) = -(c * (-1) ^ position (A ∪ B) a)
    rw [hAB]
    obtain ⟨haf, -⟩ := (hfA a).1 ha
    have he : U.erase a = insert w (f.erase a) := by
      rw [hU, Finset.erase_insert_of_ne fun e : w = a => hwf (e ▸ haf)]
    have hmem : U.erase a ∈ partialStar F u v w (insert t D) :=
      hflip ▸ Bistellar.mem_flip.2
        (Or.inr (Bistellar.mem_omitting.2 ⟨a, ha, by rw [hBA]⟩))
    rw [(hσ' _ hmem).2 t (Finset.mem_insert_self _ _) a haf he, hrep a haf]

/-- Starring an edge is a chain of bistellar moves, and the signs go along. -/
theorem transGen_starFacets (hedge : ∃ f ∈ F, {u, v} ⊆ f) {σ : Finset V → ℤˣ}
    (hσ : IsCoherent F σ) :
    Relation.TransGen SignedMove (F, σ) (starFacets F u v w, starSign σ u v w) := by
  classical
  have hL := hF.isSphereTriangles_linkTriangles huv hedge
  set L := linkTriangles F u v with hLdef
  have key : ∀ σ', IsPartialSign F u v w σ L σ' →
      Relation.TransGen SignedMove (F, σ) (partialStar F u v w L, σ') := by
    refine hL.exhaustion_induction (P := fun D => ∀ σ', IsPartialSign F u v w σ D σ' →
      Relation.TransGen SignedMove (F, σ) (partialStar F u v w D, σ')) ?_ ?_ ?_
    · obtain ⟨f, hf, hsub⟩ := hedge
      exact ⟨_, sdiff_mem_linkTriangles hf hsub⟩
    · intro t ht σ' hσ'
      obtain ⟨τ, hτ, hstep⟩ := hF.exists_signedMove_partialStar huv hw hedge hσ
        (Finset.empty_subset _) ht (Finset.notMem_empty _) (Or.inl rfl) hσ'
      rw [partialStar_empty] at hstep
      refine Relation.TransGen.single (hstep.congr (fun f hf => ?_) fun _ _ => rfl)
      exact ((hτ f (by rwa [partialStar_empty])).1 (hw f hf)).symm
    · intro D hD t ht htD e het heD hcase ih σ' hσ'
      obtain ⟨τ, hτ, hstep⟩ := hF.exists_signedMove_partialStar huv hw hedge hσ hD ht htD
        (Or.inr ⟨e, het, heD, hcase⟩) hσ'
      exact (ih τ hτ).tail hstep
  have heq : partialStar F u v w L = starFacets F u v w := by
    ext g
    simp only [mem_partialStar, starFacets, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro (⟨hg, hne⟩ | ⟨t, ht, m, hm, hrim, rfl⟩)
      · exact Or.inl (Or.inl ⟨hg, fun h => hne _ (sdiff_mem_linkTriangles hg h)
          (Finset.union_sdiff_of_subset h)⟩)
      · obtain ⟨htF, htu, htv⟩ := mem_linkTriangles.1 ht
        have ht3 := hL.card_eq t ht
        rcases hm with h | h
        · rcases Finset.mem_insert.1 h with rfl | h
          · exact Or.inl (Or.inr ⟨_, ⟨htF, Finset.subset_union_left⟩, rfl⟩)
          · obtain rfl := Finset.mem_singleton.1 h
            exact Or.inr ⟨_, ⟨htF, Finset.subset_union_left⟩, rfl⟩
        · exfalso
          obtain ⟨t', ht', hne, hsub⟩ := hL.exists_other
            (by rw [Finset.card_erase_of_mem h, ht3]) ht (Finset.erase_subset m t)
          exact hne (hrim t' ht' hsub)
    · rintro ((⟨hg, hn⟩ | ⟨f, ⟨hf, hsub⟩, rfl⟩) | ⟨f, ⟨hf, hsub⟩, rfl⟩)
      · exact Or.inl ⟨hg, fun t _ e => hn (e ▸ Finset.subset_union_left)⟩
      all_goals
        have ht := sdiff_mem_linkTriangles hf hsub
        have he : {u, v} ∪ f \ {u, v} = f := Finset.union_sdiff_of_subset hsub
      · refine Or.inr ⟨_, ht, u, by simp, fun s hs h => ?_, by rw [he]⟩
        rw [Finset.erase_eq_of_notMem (by simp)] at h
        exact (Finset.eq_of_subset_of_card_le h
          (by rw [hL.card_eq _ ht, hL.card_eq _ hs])).symm
      · refine Or.inr ⟨_, ht, v, by simp, fun s hs h => ?_, by rw [he]⟩
        rw [Finset.erase_eq_of_notMem (by simp)] at h
        exact (Finset.eq_of_subset_of_card_le h
          (by rw [hL.card_eq _ ht, hL.card_eq _ hs])).symm
  rw [← heq]
  refine key _ fun g hg => ⟨fun h => if_neg h, fun t ht m hm he => ?_⟩
  obtain ⟨htF, htu, htv⟩ := mem_linkTriangles.1 ht
  have hwg : w ∈ g := he ▸ Finset.mem_insert_self w _
  have hgF : g ∉ F := fun h => hw g h hwg
  obtain ⟨s, hs, m', hm', hrim, hg'⟩ := (mem_partialStar.1 hg).resolve_left fun h => hgF h.1
  -- the vertex that `w` replaces is `u` or `v`
  have hm'uv : m' = u ∨ m' = v := by
    rcases Finset.mem_union.1 hm' with h | h
    · simpa using h
    · exfalso
      obtain ⟨s', hs', hne, hsub⟩ := hL.exists_other
        (by rw [Finset.card_erase_of_mem h, hL.card_eq s hs]) hs (Finset.erase_subset m' s)
      exact hne (hrim s' hs' hsub)
  have hwt : w ∉ {u, v} ∪ t := hw _ htF
  have hwu : u ≠ w := fun e => hwt (e ▸ by simp)
  have hwv : v ≠ w := fun e => hwt (e ▸ by simp)
  rw [starSign, if_pos hwg]
  congr 1
  have hu : u ∈ g ↔ m ≠ u := by
    rw [he, Finset.mem_insert, Finset.mem_erase]
    simp [hwu, ne_comm]
  have hv : v ∈ g ↔ m ≠ v := by
    rw [he, Finset.mem_insert, Finset.mem_erase]
    simp [hwv, ne_comm]
  have hu' : u ∈ g ↔ m' ≠ u := by
    rw [← hg', Finset.mem_insert, Finset.mem_erase]
    simp [hwu, ne_comm]
  have hv' : v ∈ g ↔ m' ≠ v := by
    rw [← hg', Finset.mem_insert, Finset.mem_erase]
    simp [hwv, ne_comm]
  rcases hm'uv with rfl | rfl
  · rw [if_neg fun h => hu'.1 h rfl]
    exact (not_ne_iff.1 fun h => hu'.1 (hu.2 h) rfl).symm
  · rw [if_pos (hu'.2 fun h => huv h.symm)]
    exact (not_ne_iff.1 fun h => hv'.1 (hv.2 h) rfl).symm

end IsGoodFacets

end Signs

end Canon.Pachner
