/-
Sides near a point, under open embeddings and products.
-/
import Canon.Lemmas.DefectTQFT.Polyhedral.Side

/-!
# Sides near a point

The maps that attach half spaces to a closed subset, under homeomorphisms of the model, embeddings
and products with a space.

## Main definition

* `CutOpen.HasSidesAt A S D x`: near `x` finitely many sides fill the complement of `A`.

## Main results

* `CutOpen.HasSidesAt.map`, `CutOpen.HasSidesAt.map_of_isEmbedding`, `CutOpen.HasSidesAt.prod`
-/

open Set Filter Topology

namespace CutOpen

variable {X Y H H' Z σ τ : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace H]
  [TopologicalSpace H'] [TopologicalSpace Z] {A : Set X} {S : σ → Set X} {D : Set H} {q : H → X}

/-- The product of a local homeomorphism with a space. -/
theorem isLocalHomeomorph_prodMap {f : X → Y} (hf : IsLocalHomeomorph f) :
    IsLocalHomeomorph (Prod.map f (id : Z → Z)) := fun x => by
  obtain ⟨e, he, rfl⟩ := hf x.1
  exact ⟨e.prod (.refl Z), ⟨he, trivial⟩, rfl⟩

/-- The same over subsets. -/
theorem isLocalHomeomorph_restrictPreimage_prod {T : Set X}
    (h : IsLocalHomeomorph (T.restrictPreimage q)) (V : Set Z) :
    IsLocalHomeomorph ((T ×ˢ V).restrictPreimage (Prod.map q (id : Z → Z))) :=
  ((Homeomorph.Set.prod T V).symm.isLocalHomeomorph.comp
    (isLocalHomeomorph_prodMap (Z := V) h)).comp (Homeomorph.Set.prod (q ⁻¹' T) V).isLocalHomeomorph

theorem isLocalHomeomorph_restrictPreimage_empty (q : H → X) :
    IsLocalHomeomorph ((∅ : Set X).restrictPreimage q) :=
  fun y => y.2.elim

/-- A side described by another model. -/
theorem IsSide.comp_homeomorph (h : IsSide A S D q) (e : H' ≃ₜ H) :
    IsSide A S (e ⁻¹' D) (q ∘ e) where
  continuous := h.continuous.comp e.continuous
  mem_iff y := h.mem_iff _
  isOpenEmbedding := by
    have he : IsOpenEmbedding ((Dᶜ).restrictPreimage e) := e.isOpenEmbedding.restrictPreimage _
    exact h.isOpenEmbedding.comp he
  finite_fibre x hx := (h.finite_fibre x hx).preimage (f := e) e.injective.injOn
  isLocalHomeomorph i := (h.isLocalHomeomorph i).comp
    (e.isOpenEmbedding.restrictPreimage (q ⁻¹' S i)).isLocalHomeomorph

/-- A side in an open part is a side. -/
theorem IsSide.map {f : X → Y} (hf : IsOpenEmbedding f) {A : Set Y} {S : σ → Set Y}
    (h : IsSide (f ⁻¹' A) (fun i => f ⁻¹' S i) D q) : IsSide A S D (f ∘ q) where
  continuous := hf.continuous.comp h.continuous
  mem_iff y := h.mem_iff y
  isOpenEmbedding := hf.comp h.isOpenEmbedding
  finite_fibre y hy := by
    by_cases hr : y ∈ range f
    · obtain ⟨x, rfl⟩ := hr
      exact (h.finite_fibre x hy).subset fun z hz => hf.injective hz
    · exact finite_empty.subset fun z hz => hr ⟨q z, hz⟩
  isLocalHomeomorph i := (hf.restrictPreimage (S i)).isLocalHomeomorph.comp (h.isLocalHomeomorph i)

/-- All fibres of a side are finite. -/
theorem IsSide.finite_preimage (h : IsSide A S D q) (x : X) : (q ⁻¹' {x}).Finite := by
  by_cases hx : x ∈ A
  · exact h.finite_fibre x hx
  · refine Set.Subsingleton.finite fun y hy z hz => ?_
    have hD {w : H} (hw : q w = x) : w ∈ Dᶜ := fun hwD => hx (hw ▸ (h.mem_iff w).2 hwD)
    exact congrArg Subtype.val (h.isOpenEmbedding.injective
      (a₁ := ⟨y, hD hy⟩) (a₂ := ⟨z, hD hz⟩) (Eq.trans hy (Eq.symm hz)))

/-- Off the wall a side is a local homeomorphism. -/
theorem IsSide.isLocalHomeomorph_compl (h : IsSide A S D q) :
    IsLocalHomeomorph (Aᶜ.restrictPreimage q) := by
  have hD : q ⁻¹' Aᶜ = Dᶜ := Set.ext fun y => not_congr (h.mem_iff y)
  have h1 : IsOpenEmbedding ((q ⁻¹' Aᶜ).domRestrict q) := hD ▸ h.isOpenEmbedding
  refine (IsOpenEmbedding.of_continuous_injective_isOpenMap (h.continuous.restrictPreimage)
    (fun y z hyz => h1.injective (congrArg Subtype.val hyz)) fun U hU => ?_).isLocalHomeomorph
  convert (h1.isOpenMap U hU).preimage continuous_subtype_val using 1
  ext x
  exact ⟨fun ⟨y, hy, hyx⟩ => ⟨y, hy, congrArg Subtype.val hyx⟩,
    fun ⟨y, hy, hyx⟩ => ⟨y, hy, Subtype.ext hyx⟩⟩

/-- Products of a side with a space, of which the part `V` lies off the wall. -/
theorem IsSide.prodMap (h : IsSide A S D q) {V : Set Z} (hV : IsOpen V) {A' : Set (X × Z)}
    {S' : τ → Set (X × Z)} {D' : Set (H × Z)} (hA' : A'ᶜ = Aᶜ ×ˢ V) (hD' : D'ᶜ = Dᶜ ×ˢ V)
    (hS' : ∀ i, ∃ (T : Set X) (W : Set Z),
      S' i = T ×ˢ W ∧ IsLocalHomeomorph (T.restrictPreimage q)) :
    IsSide A' S' D' (Prod.map q id) where
  continuous := h.continuous.prodMap continuous_id
  mem_iff y := by
    refine not_iff_not.1 ?_
    change Prod.map q id y ∈ A'ᶜ ↔ y ∈ D'ᶜ
    rw [hA', hD']
    exact and_congr_left fun _ => not_congr (h.mem_iff _)
  isOpenEmbedding := by
    rw [hD']
    exact (h.isOpenEmbedding.prodMap hV.isOpenEmbedding_subtypeVal).comp
      (Homeomorph.Set.prod Dᶜ V).isOpenEmbedding
  finite_fibre x _ := ((h.finite_preimage x.1).image fun y => (y, x.2)).subset fun y hy =>
    ⟨y.1, congrArg Prod.fst hy, Prod.ext rfl (congrArg Prod.snd hy).symm⟩
  isLocalHomeomorph i := by
    obtain ⟨T, W, hTW, hT⟩ := hS' i
    rw [hTW]
    exact isLocalHomeomorph_restrictPreimage_prod hT W

/-- Near `x` compact parts of finitely many sides fill the complement of `A`. -/
def HasSidesAt (A : Set X) (S : σ → Set X) (D : Set H) (x : X) : Prop :=
  ∃ (m : ℕ) (q : Fin m → H → X) (K : Set H), IsCompact K ∧ (∀ k, IsSide A S D (q k)) ∧
    ∀ᶠ y in 𝓝 x, y ∉ A → ∃ k, ∃ h ∈ K, q k h = y

/-- Sides with any finite set of indices. -/
theorem hasSidesAt_of_finite {κ : Type*} [Finite κ] {q : κ → H → X} {K : Set H} (hK : IsCompact K)
    (hq : ∀ k, IsSide A S D (q k)) {x : X}
    (hx : ∀ᶠ y in 𝓝 x, y ∉ A → ∃ k, ∃ h ∈ K, q k h = y) : HasSidesAt A S D x := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  refine ⟨m, fun k => q (e.symm k), K, hK, fun k => hq _, hx.mono fun y hy hyA => ?_⟩
  obtain ⟨k, h⟩ := hy hyA
  exact ⟨e k, by simpa using h⟩

/-- Near inner points of `A` there are no sides. -/
theorem hasSidesAt_of_mem_nhds {x : X} (hA : A ∈ 𝓝 x) : HasSidesAt A S D x :=
  ⟨0, fun k => k.elim0, ∅, isCompact_empty, fun k => k.elim0,
    mem_of_superset hA fun _ hy hyA => (hyA hy).elim⟩

/-- Sides for some of the strata. -/
theorem HasSidesAt.of_strata {x : X} (h : HasSidesAt A S D x) {S' : τ → Set X}
    (hS : ∀ i, ∃ j, S' i = S j) : HasSidesAt A S' D x := by
  obtain ⟨m, q, K, hK, hq, hx⟩ := h
  exact ⟨m, q, K, hK, fun k => ⟨(hq k).continuous, (hq k).mem_iff, (hq k).isOpenEmbedding,
    (hq k).finite_fibre, fun i => (hS i).elim fun j hj => hj ▸ (hq k).isLocalHomeomorph j⟩, hx⟩

/-- Sides described by another model. -/
theorem HasSidesAt.comp_homeomorph {x : X} (h : HasSidesAt A S D x) (e : H' ≃ₜ H) :
    HasSidesAt A S (e ⁻¹' D) x := by
  obtain ⟨m, q, K, hK, hq, hx⟩ := h
  refine ⟨m, fun k => q k ∘ e, e ⁻¹' K, e.isClosedEmbedding.isCompact_preimage hK,
    fun k => (hq k).comp_homeomorph e, hx.mono fun y hy hyA => ?_⟩
  obtain ⟨k, h, hh, rfl⟩ := hy hyA
  exact ⟨k, e.symm h, by simpa using hh, congrArg (q k) (e.apply_symm_apply h)⟩

/-- Open embeddings carry sides along. -/
theorem HasSidesAt.map {f : X → Y} (hf : IsOpenEmbedding f) {A : Set Y} {S : σ → Set Y} {x : X}
    (h : HasSidesAt (f ⁻¹' A) (fun i => f ⁻¹' S i) D x) : HasSidesAt A S D (f x) := by
  obtain ⟨m, q, K, hK, hq, hx⟩ := h
  refine ⟨m, fun k => f ∘ q k, K, hK, fun k => (hq k).map hf, ?_⟩
  rw [← hf.map_nhds_eq, eventually_map]
  exact hx.mono fun y hy hyA => (hy hyA).imp fun k ⟨h, hh, hy⟩ => ⟨h, hh, congrArg f hy⟩

/-- Products with a locally compact space. -/
theorem HasSidesAt.prod {x : X} (h : HasSidesAt A S D x) [LocallyCompactSpace Z] {V : Set Z}
    (hV : IsOpen V) {A' : Set (X × Z)} {S' : τ → Set (X × Z)} {D' : Set (H × Z)}
    (hA' : A'ᶜ = Aᶜ ×ˢ V) (hD' : D'ᶜ = Dᶜ ×ˢ V)
    (hS' : ∀ q : H → X, IsSide A S D q → ∀ i, ∃ (T : Set X) (W : Set Z),
      S' i = T ×ˢ W ∧ IsLocalHomeomorph (T.restrictPreimage q)) (z : Z) :
    HasSidesAt A' S' D' (x, z) := by
  obtain ⟨m, q, K, hK, hq, hx⟩ := h
  obtain ⟨C, hC, hz⟩ := exists_compact_mem_nhds z
  refine ⟨m, fun k => Prod.map (q k) id, K ×ˢ C, hK.prod hC,
    fun k => (hq k).prodMap hV hA' hD' (hS' _ (hq k)), ?_⟩
  filter_upwards [continuous_fst.continuousAt.eventually hx,
    continuous_snd.continuousAt.preimage_mem_nhds hz] with p hp hpC hpA
  have hp' : p ∈ Aᶜ ×ˢ V := hA' ▸ hpA
  obtain ⟨k, g, hg, hgp⟩ := hp hp'.1
  exact ⟨k, (g, p.2), ⟨hg, hpC⟩, Prod.ext hgp rfl⟩

section Embedding

variable {f : X → Y} {A : Set Y} {S : σ → Set Y}

/-- A closed embedding that covers the complement of `A` is open there. -/
theorem isOpen_image_of_disjoint (hf : IsEmbedding f) (hA : IsClosed A) (hAf : Aᶜ ⊆ range f)
    {U : Set X} (hU : IsOpen U) (hUA : ∀ x ∈ U, f x ∉ A) : IsOpen (f '' U) := by
  obtain ⟨W, hW, rfl⟩ := hf.isInducing.isOpen_iff.1 hU
  convert hW.inter hA.isOpen_compl using 1
  refine Subset.antisymm (image_subset_iff.2 fun x hx => ⟨hx, hUA x hx⟩) fun y hy => ?_
  obtain ⟨x, rfl⟩ := hAf hy.2
  exact ⟨x, hy.1, rfl⟩

theorem isOpenEmbedding_comp_of_notMem (hf : IsEmbedding f) (hA : IsClosed A) (hAf : Aᶜ ⊆ range f)
    {g : H → X} (hg : IsOpenEmbedding g) (hgA : ∀ y, f (g y) ∉ A) : IsOpenEmbedding (f ∘ g) := by
  refine ⟨hf.comp hg.isEmbedding, ?_⟩
  rw [range_comp]
  exact isOpen_image_of_disjoint hf hA hAf hg.isOpen_range (forall_mem_range.2 hgA)

/-- Sides in a subspace that covers the complement of `A`. -/
theorem HasSidesAt.map_of_isEmbedding (hf : IsEmbedding f) (hA : IsClosed A) (hAf : Aᶜ ⊆ range f)
    (hS : ∀ i, S i ⊆ range f ∨ Disjoint (S i) (range f)) {x : X}
    (h : HasSidesAt (f ⁻¹' A) (fun i => f ⁻¹' S i) D x) : HasSidesAt A S D (f x) := by
  obtain ⟨m, q, K, hK, hq, hx⟩ := h
  refine ⟨m, fun k => f ∘ q k, K, hK, fun k => ⟨hf.continuous.comp (hq k).continuous,
    (hq k).mem_iff, ?_, fun y hy => ?_, fun i => ?_⟩, ?_⟩
  · exact isOpenEmbedding_comp_of_notMem hf hA hAf (hq k).isOpenEmbedding
      fun y h => y.2 (((hq k).mem_iff y).1 h)
  · by_cases hr : y ∈ range f
    · obtain ⟨x, rfl⟩ := hr
      exact ((hq k).finite_fibre x hy).subset fun z hz => hf.injective hz
    · exact finite_empty.subset fun z hz => hr ⟨q k z, hz⟩
  · refine IsLocalHomeomorph.comp (g := (S i).restrictPreimage f) ?_ ((hq k).isLocalHomeomorph i)
    rcases hS i with h | h
    · convert (hf.homeomorphOfSubsetRange h).isLocalHomeomorph
      exact funext fun x => Subtype.ext (by simp)
    · exact fun x => (disjoint_left.1 h x.2 (mem_range_self x.1)).elim
  · rw [hf.isInducing.nhds_eq_comap, eventually_comap] at hx
    filter_upwards [hx] with y hy hyA
    obtain ⟨x, rfl⟩ := hAf hyA
    exact (hy x rfl hyA).imp fun k ⟨h, hh, hx⟩ => ⟨h, hh, congrArg f hx⟩

end Embedding

end CutOpen
