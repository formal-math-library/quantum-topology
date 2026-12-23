/-
A triangulation of a compact three-manifold lifted to its universal covering.
-/
import Canon.Bridge.Proofs.EquivariantSphere.ManifoldFaces
import Canon.Bridge.Proofs.EquivariantSphere.Region
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.Manifold3.EquivariantSphere.Colouring
import Canon.Lemmas.Manifold3.EquivariantSphere.CoverCells
import Canon.Lemmas.TopManifold.LocalConnectivity
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Data.Prod.Lex
import Mathlib.SetTheory.Cardinal.Order

/-!
# The lifted triangulation

A finite triangulation of a three-manifold lifts to a colourable manifold complex in every simply
connected covering.  Its vertices are ordered by their images first, so that the deck
transformations are translations, and every vertex has a translate in one finite set.

## Main definitions

* `EquivariantSphere.LiftedComplex`: the lifted triangulation with its map onto the covering.

## Main results

* `EquivariantSphere.exists_liftedComplex`
-/

open Set Filter Topology
open Geometry (SimplicialComplex)

noncomputable section

namespace EquivariantSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M X : Type*} [TopologicalSpace M]
  [TopologicalSpace X] {K : SimplicialComplex ℝ E}

/-- A triangulation of a covering by lifts of the simplices of a triangulation of the base, with
the deck transformations as translations. -/
structure LiftedComplex (K : SimplicialComplex ℝ E) (φ : K.Polyhedron ≃ₜ M) (p : X → M)
    (V : Type*) [LinearOrder V] where
  /-- The tetrahedra. -/
  tets : Set (Finset V)
  /-- A finite set of vertices meeting all orbits. -/
  start : Finset V
  /-- The vertex below a vertex. -/
  vertexMap : V → E
  /-- The homeomorphism onto the covering. -/
  homeo : polyhedron tets ≃ₜ X
  /-- The tetrahedra triangulate a manifold. -/
  isManifoldComplex : IsManifoldComplex tets
  /-- The vertices can be coloured. -/
  isColourable : IsColourable tets
  /-- Every vertex has a translate in the finite set. -/
  exists_translation_mem : ∀ v, ∃ f, IsTranslation tets f ∧ f v ∈ start
  /-- Every vertex is in a tetrahedron. -/
  exists_mem : ∀ v, ∃ s ∈ tets, v ∈ s
  /-- The vertex map is injective on each tetrahedron. -/
  injOn_vertexMap : ∀ s ∈ tets, InjOn vertexMap (s : Set V)
  /-- A tetrahedron lies over a face. -/
  exists_mem_faces : ∀ s ∈ tets, ∃ q ∈ K.faces, vertexMap '' (s : Set V) = q
  /-- Over the base the homeomorphism is affine on every tetrahedron. -/
  map_homeo : ∀ s ∈ tets, ∀ w : polyhedron tets, (w : V → ℝ) ∈ cell s →
    ∃ hy : (∑ v ∈ s, w.1 v • vertexMap v) ∈ K.space,
      p (homeo w) = φ ⟨∑ v ∈ s, w.1 v • vertexMap v, hy⟩
  /-- A deck transformation is a translation. -/
  exists_translation_deck : ∀ g : X ≃ₜ X, p ∘ g = p → ∃ f, IsTranslation tets f ∧
    (∀ v, vertexMap (f v) = vertexMap v) ∧
    ∀ w : polyhedron tets, ∃ hw : (fun v => w.1 (f.symm v)) ∈ polyhedron tets,
      homeo ⟨_, hw⟩ = g (homeo w)

variable {e : K.space ≃ₜ M} {p : X → M}

/-- The deck transformation `g` as a bijection of the lifted vertices. -/
def deckEquiv (e : K.space ≃ₜ M) {p : X → M} (g : X ≃ₜ X) (hg : p ∘ g = p) :
    LiftVertex e p ≃ LiftVertex e p :=
  g.toEquiv.subtypeEquiv fun x => by
    show ({below e p x} : Finset E) ∈ K.faces ↔ ({below e p (g x)} : Finset E) ∈ K.faces
    rw [below, below, show p (g x) = p x from congrFun hg x]

/-- The bijection of the vertices has the values of the deck transformation. -/
theorem deckEquiv_apply (g : X ≃ₜ X) (hg : p ∘ g = p) (v : LiftVertex e p) :
    (deckEquiv e g hg v).1 = g v.1 :=
  rfl

/-- A deck transformation keeps the image of a vertex. -/
theorem below_deckEquiv (g : X ≃ₜ X) (hg : p ∘ g = p) (v : LiftVertex e p) :
    below e p (deckEquiv e g hg v).1 = below e p v.1 := by
  rw [deckEquiv_apply, below, below, show p (g v.1) = p v.1 from congrFun hg v.1]

/-- A deck transformation takes lifts of cells to lifts of cells. -/
theorem IsCellLift.map_deck {t : Finset (LiftVertex e p)} {s : Finset E} {L : E → X}
    (h : IsCellLift e p t s L) (g : X ≃ₜ X) (hg : p ∘ g = p) :
    IsCellLift e p ((deckEquiv e g hg).finsetCongr t) s (g ∘ L) := by
  refine ⟨h.mem_faces, h.card_eq, ⟨g.continuous.comp_continuousOn h.isLiftOn.1, fun y hy =>
    (congrFun hg (L y)).trans (h.isLiftOn.2 y hy)⟩, ⟨fun v hv => ?_, fun v hv v' hv' he => ?_,
    fun z hz => ?_⟩, fun v hv => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hv
    simpa [below_deckEquiv] using h.bijOn.mapsTo hu
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.1 hv'
    simp only [Equiv.coe_toEmbedding, below_deckEquiv] at he
    rw [h.bijOn.injOn hu hu' he]
  · obtain ⟨u, hu, rfl⟩ := h.bijOn.surjOn hz
    exact ⟨_, Finset.mem_map_of_mem _ hu, below_deckEquiv g hg u⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hv
    show g (L (below e p (deckEquiv e g hg u).1)) = _
    rw [below_deckEquiv, h.apply_vertex u hu]
    rfl

/-- A deck transformation keeps the lifted cells. -/
theorem deckEquiv_mem_liftCells (g : X ≃ₜ X) (hg : p ∘ g = p) (t : Finset (LiftVertex e p)) :
    (deckEquiv e g hg).finsetCongr t ∈ liftCells e p ↔ t ∈ liftCells e p := by
  refine ⟨fun ⟨s, L, h⟩ => ?_, fun ⟨s, L, h⟩ => ⟨s, _, h.map_deck g hg⟩⟩
  have hg' : p ∘ g.symm = p := funext fun x => by
    simpa using (congrFun hg (g.symm x)).symm
  have heq : (deckEquiv e g.symm hg').finsetCongr ((deckEquiv e g hg).finsetCongr t) = t := by
    rw [Equiv.finsetCongr_apply, Equiv.finsetCongr_apply, Finset.map_map]
    convert Finset.map_refl (s := t) using 2
    ext v
    exact g.symm_apply_apply v.1
  exact ⟨s, _, heq ▸ h.map_deck g.symm hg'⟩

/-- A point all whose triangles are in two tetrahedra lies over an interior point. -/
theorem exists_openEmbedding_of_mem_interiorPart (hp : IsCoveringMap p)
    (hchart : ∀ s ∈ K.faces, ∀ y : K.space, (y : E) ∈ Canon.openFace s →
      (∀ u : Finset E, u.card = 3 → s ⊆ u →
        {q ∈ K.faces | q.card = 4 ∧ u ⊆ q}.ncard ≠ 1) →
      ∃ c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), e y ∈ c.source)
    (h : polyhedron (liftCells e p) ≃ₜ X) (hh : ∀ w, h w = coverMap w)
    (w : polyhedron (liftCells e p)) (hw : w.1 ∈ interiorPart (liftCells e p)) :
    ∃ b : EuclideanSpace ℝ (Fin 3) → polyhedron (liftCells e p),
      IsOpenEmbedding b ∧ w ∈ range b := by
  classical
  obtain ⟨t, s, L, hc, hwt⟩ := exists_isCellLift_of_mem w
  set x := coverMap w
  set y := vertexPoint t w.1
  have hys := hc.vertexPoint_mem hwt
  have hyx : below e p x = y := by
    simp only [x]
    rw [coverMap_eq hp hc hwt, hc.isLiftOn.below_apply hc.mem_faces hys]
  -- the open face of the image
  set F₀ := t.filter fun v => w.1 v ≠ 0
  have hF₀ : ∑ v ∈ F₀, w.1 v = 1 := by rw [Finset.sum_filter_ne_zero]; exact hwt.2.2
  have hinj : InjOn (fun v : LiftVertex e p => below e p v.1) (F₀ : Set (LiftVertex e p)) :=
    hc.bijOn.injOn.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
  set F := F₀.image fun v => below e p v.1
  have hF : F ∈ K.faces := K.down_closed hc.mem_faces
    ((Finset.image_subset_image (Finset.filter_subset _ _)).trans hc.image_eq.le)
    ((Finset.nonempty_of_sum_ne_zero (hF₀ ▸ one_ne_zero)).image _)
  have hyF : y ∈ Canon.openFace F := by
    set b : E → ℝ := fun z => ∑ v ∈ F₀ with below e p v.1 = z, w.1 v
    have hb : ∀ v ∈ F₀, b (below e p v.1) = w.1 v := fun v hv =>
      Finset.sum_eq_single_of_mem v (Finset.mem_filter.2 ⟨hv, rfl⟩) fun u hu hne =>
        (hne (hinj (Finset.mem_filter.1 hu).1 hv (Finset.mem_filter.1 hu).2)).elim
    refine ⟨b, fun z hz => ?_, ?_, ?_⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hz
      rw [hb v hv]
      exact (hwt.2.1 v).lt_of_ne (Finset.mem_filter.1 hv).2.symm
    · rw [Finset.sum_image hinj, Finset.sum_congr rfl hb, hF₀]
    · rw [Finset.sum_image hinj, Finset.sum_congr rfl fun v hv => by rw [hb v hv]]
      exact Finset.sum_filter_of_ne fun v _ hv => left_ne_zero_of_smul hv
  obtain ⟨c, hcy⟩ := hchart F hF ⟨y, K.convexHull_subset_space hc.mem_faces hys⟩ hyF <| by
    intro u hu3 hFu hone
    obtain ⟨q, hq⟩ := Set.ncard_eq_one.1 hone
    obtain ⟨hqK, hq4, huq⟩ := hq.ge (mem_singleton q)
    have hyu : y ∈ convexHull ℝ (u : Set E) :=
      convexHull_mono (Finset.coe_subset.2 hFu) (Canon.openFace_subset_convexHull F hyF)
    obtain ⟨t₀, L₀, h₀, w₀, hw₀, hx₀⟩ := exists_coverMap_eq hp hqK hq4 (x := x)
      (hyx ▸ convexHull_mono (Finset.coe_subset.2 huq) hyu)
    obtain rfl := injective_coverMap hp hx₀
    set F' := t₀.filter fun v => below e p v.1 ∈ u
    have hF'u : F'.image (fun v => below e p v.1) = u := by
      refine Finset.Subset.antisymm (fun z hz => ?_) fun z hz => ?_
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hz
        exact (Finset.mem_filter.1 hv).2
      · obtain ⟨v, hv, rfl⟩ := h₀.bijOn.surjOn (huq hz)
        exact Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨hv, hz⟩, rfl⟩
    have hF'3 : F'.card = 3 := by
      rw [← Finset.card_image_of_injOn
        (h₀.bijOn.injOn.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))), hF'u, hu3]
    refine hw.2 F' hF'3 (Set.ncard_eq_one.2 ⟨t₀, eq_singleton_iff_unique_mem.2
      ⟨⟨⟨q, L₀, h₀⟩, Finset.filter_subset _ _⟩, ?_⟩⟩) ?_
    · rintro t' ⟨⟨s', L', h'⟩, hF't'⟩
      obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < F'.card)
      have hus' : u ⊆ s' := by
        rw [← hF'u]
        exact (Finset.image_subset_image hF't').trans h'.image_eq.le
      obtain rfl : s' = q := hq.le ⟨h'.mem_faces, h'.card_eq, hus'⟩
      exact h'.eq_of_mem hp h₀ (hF't' hv) (Finset.mem_filter.1 hv).1
    · obtain ⟨b, -, hb₁, hb⟩ := Finset.mem_convexHull'.1 hyu
      refine mem_cell_of_subset hw₀ (Finset.filter_subset _ _) fun v hv => ?_
      by_cases hv₀ : v ∈ t₀
      · rw [h₀.weight_eq hw₀ huq hb₁
          (hb.trans (hc.apply_vertexPoint_eq hp h₀ hwt hw₀).1) hv₀,
          if_neg fun h => hv (Finset.mem_filter.2 ⟨hv₀, h⟩)]
      · exact hw₀.1 v hv₀
  obtain ⟨f, hxf, hpf⟩ := hp.isLocalHomeomorph x
  have hpx : p x = e ⟨y, K.convexHull_subset_space hc.mem_faces hys⟩ := by
    simp only [x]
    rw [coverMap_eq hp hc hwt]
    exact hc.isLiftOn.2 ⟨y, K.convexHull_subset_space hc.mem_faces hys⟩ hys
  let d : OpenPartialHomeomorph (polyhedron (liftCells e p)) (EuclideanSpace ℝ (Fin 3)) :=
    (h.toOpenPartialHomeomorph.trans f).trans c
  have hwd : w ∈ d.source := by
    simp only [d, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      Homeomorph.toOpenPartialHomeomorph_apply, OpenPartialHomeomorph.coe_trans, univ_inter,
      mem_inter_iff, mem_preimage, Function.comp_apply, hh]
    exact ⟨hxf, by rw [← hpf, hpx]; exact hcy⟩
  obtain ⟨r, hr, hrd⟩ := Metric.isOpen_iff.1 d.open_target _ (d.map_source hwd)
  let b := (OpenPartialHomeomorph.univBall (d w) r).trans d.symm
  have hb : b.source = univ := by
    refine eq_univ_of_forall fun z => ⟨by simp [OpenPartialHomeomorph.univBall_source], ?_⟩
    refine hrd ?_
    rw [← OpenPartialHomeomorph.univBall_target (d w) hr]
    exact (OpenPartialHomeomorph.univBall _ r).map_source
      (by simp [OpenPartialHomeomorph.univBall_source])
  exact ⟨b, b.isOpenEmbedding hb, 0, by
    simp [b, OpenPartialHomeomorph.univBall_apply_zero, d.left_inv hwd]⟩

/-- **A triangulation of a three-manifold lifts to a simply connected covering.** -/
theorem exists_liftedComplex.{u} {M : Type*} {X : Type u} [TopologicalSpace M] [TopologicalSpace X]
    [SimplyConnectedSpace X] (hM : TopManifold.IsTopologicalManifold 3 M) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (φ : K.Polyhedron ≃ₜ M) {p : X → M} (hp : IsCoveringMap p) :
    ∃ (V : Type u) (_ : LinearOrder V), Nonempty (LiftedComplex K φ p V) := by
  classical
  have := hM.t2Space
  have := hM.locallyPathConnectedSpace
  have := hp.locallyPathConnectedSpace
  have := hp.t2Space
  obtain ⟨e, he⟩ := exists_spaceHomeomorph hK φ
  have hpure := fun r hr => exists_tetrahedron_superset hM hK φ (r := r) hr
  obtain ⟨h, hh⟩ := exists_coverHomeomorph (e := e) hp hK hpure
  let π : LiftVertex e p → E := fun v => below e p v.1
  -- the vertices ordered by their images first
  let : LinearOrder E := linearOrderOfSTO WellOrderingRel
  let : LinearOrder (Lex X) := linearOrderOfSTO WellOrderingRel
  let ord : LinearOrder (LiftVertex e p) :=
    LinearOrder.lift' (fun v => toLex (π v, toLex v.1)) fun v v' h =>
      Subtype.ext (congrArg (fun q : E ×ₗ Lex X => ofLex (ofLex q).2) h)
  have hlt : ∀ a b : LiftVertex e p, π a ≠ π b → (a < b ↔ π a < π b) := fun a b hne => by
    show toLex (π a, toLex a.1) < toLex (π b, toLex b.1) ↔ _
    rw [Prod.Lex.toLex_lt_toLex]
    simp [hne]
  have htrans : ∀ (g : X ≃ₜ X) (hg : p ∘ g = p),
      IsTranslation (liftCells e p) (deckEquiv e g hg) := fun g hg => by
    refine ⟨deckEquiv_mem_liftCells g hg, ?_⟩
    rintro t ⟨s, L, hc⟩ a ha b hb hab
    have hne : π a ≠ π b := fun he => hab.ne (hc.bijOn.injOn ha hb he)
    refine (hlt _ _ ?_).2 ?_ <;> simp only [π, below_deckEquiv]
    · exact hne
    · exact (hlt a b hne).1 hab
  -- one vertex over each vertex of the complex
  have hfin : (range π).Finite :=
    (hK.preimage (f := fun z : E => ({z} : Finset E)) Finset.singleton_injective.injOn).subset
      (range_subset_iff.2 fun v => v.2)
  let := hfin.fintype
  refine ⟨LiftVertex e p, ord, ⟨{
    tets := liftCells e p
    start := Finset.univ.image (rangeSplitting π)
    vertexMap := π
    homeo := h
    isManifoldComplex := ⟨fun t ⟨s, L, hc⟩ => hc.card, finite_star_liftCells hp hK, ?_, ?_⟩
    isColourable := ?_
    exists_translation_mem := ?_
    exists_mem := ?_
    injOn_vertexMap := fun t ⟨s, L, hc⟩ => hc.bijOn.injOn
    exists_mem_faces := fun t ⟨s, L, hc⟩ => ⟨s, hc.mem_faces, hc.bijOn.image_eq⟩
    map_homeo := ?_
    exists_translation_deck := ?_ }⟩⟩
  · intro F hF
    rcases {t ∈ liftCells e p | F ⊆ t}.eq_empty_or_nonempty with h0 | ⟨t₁, ⟨s₁, L₁, h₁⟩, hF₁⟩
    · simp [h0]
    have hu : (F.image π).card = 3 := by
      rw [Finset.card_image_of_injOn (h₁.bijOn.injOn.mono (Finset.coe_subset.2 hF₁)), hF]
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < F.card)
    refine (Set.ncard_le_ncard_of_injOn (fun t => t.image π) ?_ ?_ (hK.sep _)).trans
      (ncard_tetrahedra_le_two hM hK φ hu)
    · rintro t ⟨⟨s, L, hc⟩, hFt⟩
      simp only [π, hc.image_eq]
      exact ⟨hc.mem_faces, hc.card_eq, hc.image_eq ▸ Finset.image_subset_image hFt⟩
    · rintro t ⟨⟨s, L, hc⟩, hFt⟩ t' ⟨⟨s', L', hc'⟩, hFt'⟩ heq
      simp only [π, hc.image_eq, hc'.image_eq] at heq
      subst heq
      exact hc.eq_of_mem hp hc' (hFt hv) (hFt' hv)
  · intro w hw
    exact exists_openEmbedding_of_mem_interiorPart hp (fun s hs y hy hne => by
      rw [he]
      exact exists_chart_of_forall_ncard_ne_one hM hK φ hs y hy hne) h hh w hw
  · have : SimplyConnectedSpace (polyhedron (liftCells e p)) :=
      h.toHomotopyEquiv.simplyConnectedSpace
    have := h.isOpenEmbedding.locallyPathConnectedSpace
    exact @isColourable_of_simplyConnected _ _ ord.toDecidableEq ‹_› ‹_›
  · intro v
    set u := rangeSplitting π ⟨π v, mem_range_self v⟩
    have hu : π u = π v := apply_rangeSplitting π ⟨π v, mem_range_self v⟩
    have hpu : p v.1 = p u.1 := e.symm.injective (Subtype.ext hu.symm)
    obtain ⟨g, hg, hgv⟩ := hp.exists_homeomorph_of_simplyConnected hp v.1 u.1 hpu
    exact ⟨_, htrans g hg, Finset.mem_image.2 ⟨_, Finset.mem_univ _, Subtype.ext hgv.symm⟩⟩
  · intro v
    obtain ⟨q, hq, hq4, hvq⟩ := hpure _ v.2
    have hvq' : π v ∈ q := Finset.singleton_subset_iff.1 hvq
    obtain ⟨L, hL, hLv⟩ := exists_isLiftOn hp hq (x := v.1) (subset_convexHull ℝ _ hvq')
    obtain ⟨t, hc⟩ := exists_isCellLift hq hq4 hL
    obtain ⟨u, hu, huv⟩ := hc.bijOn.surjOn hvq'
    obtain rfl : u = v := Subtype.ext <| by
      rw [← hc.apply_vertex u hu, show below e p u.1 = below e p v.1 from huv, hLv]
    exact ⟨t, ⟨q, L, hc⟩, hu⟩
  · rintro t ⟨s, L, hc⟩ w hw
    have hy := hc.vertexPoint_mem hw
    refine ⟨K.convexHull_subset_space hc.mem_faces hy, ?_⟩
    rw [hh, coverMap_eq hp hc hw]
    exact (hc.isLiftOn.2 ⟨_, K.convexHull_subset_space hc.mem_faces hy⟩ hy).trans (he _)
  · intro g hg
    refine ⟨_, htrans g hg, below_deckEquiv g hg, fun w => ?_⟩
    obtain ⟨t, s, L, hc, hw⟩ := exists_isCellLift_of_mem w
    set f := deckEquiv e g hg
    have hw' : (fun v => w.1 (f.symm v)) ∈ cell (f.finsetCongr t) := by
      refine ⟨fun v hv => hw.1 _ fun hv' => hv ?_, fun v => hw.2.1 _, ?_⟩
      · simpa using Finset.mem_map_of_mem f.toEmbedding hv'
      · simpa [Finset.sum_map] using hw.2.2
    have hc' := hc.map_deck g hg
    refine ⟨mem_iUnion₂.2 ⟨_, ⟨s, _, hc'⟩, hw'⟩, ?_⟩
    have hpt : vertexPoint (f.finsetCongr t) (fun v => w.1 (f.symm v)) = vertexPoint t w.1 := by
      simp [vertexPoint, Finset.sum_map, f, below_deckEquiv]
    rw [hh, hh, coverMap_eq hp hc' hw', coverMap_eq hp hc hw, hpt]
    rfl

end EquivariantSphere
