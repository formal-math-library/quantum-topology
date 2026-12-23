import Canon.Bridge.Proofs.CraneYetter.Moves.Good
import Canon.Bridge.Proofs.CraneYetter.Moves.Manifold
import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialFour.Facets
import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialFour.TriangleLink
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.EulerCount
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.VertexStar

/-!
# The 4-simplices of a combinatorial 4-manifold are good facets

A tetrahedron of a combinatorial 4-manifold is in two 4-simplices, the link of a triangle is a
circle, and the link of an edge is a link of a vertex in a triangulated three-sphere, hence
connected and of Euler characteristic two.

## Main results

* `Canon.OrientedCombinatorialFourManifold.isGoodFacets`: the 4-simplices are good facets.
* `CraneYetter.Bridge.isGoodFacets_topFacets`: those of an oriented triangulation.
* `CraneYetter.Bridge.complexOf_topFacets`: their faces are the complex.
-/

namespace Canon.OrientedCombinatorialFourManifold

open Pachner SimplicialComplex

variable {V : Type} [DecidableEq V] [Fintype V] (W : OrientedCombinatorialFourManifold V)
  {F : Finset (Finset V)} (hF : ∀ f, f ∈ F ↔ f ∈ W.faces ∧ f.card = 5)

include hF

/-- The faces are the sets that lie in a 4-simplex. -/
theorem exists_mem_superset_iff {s : Finset V} (hs : s.Nonempty) :
    (∃ f ∈ F, s ⊆ f) ↔ s ∈ W.faces := by
  refine ⟨fun ⟨f, hf, hsf⟩ => (W.isRelLowerSet_faces ((hF f).1 hf).1).2 hsf hs, fun h => ?_⟩
  obtain ⟨t, ht⟩ := W.exists_simplex_four_superset h
  exact ⟨t.vertices, (hF _).2 ⟨t.2.2, t.card_vertices⟩, ht⟩

/-- A tetrahedron is in two 4-simplices. -/
theorem card_filter_tetrahedron {τ : Finset V} (hτ : τ.card = 4) {f : Finset V} (hf : f ∈ F)
    (hτf : τ ⊆ f) : (F.filter fun g => τ ⊆ g).card = 2 := by
  classical
  have hne : τ.Nonempty := Finset.card_pos.1 (by omega)
  have hτK := (W.exists_mem_superset_iff hF hne).1 ⟨f, hf, hτf⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨a, b, hab, ha, hb, haf, hbf, hall⟩ :=
    exists_pair_cofaces_of_vertexLink (by norm_num) (W.isCombinatorialFourManifold x) hτK hx hτ
  refine Finset.card_eq_two.2 ⟨insert a τ, insert b τ,
    fun h => hab ((Finset.insert_inj ha).1 h), Finset.ext fun g => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hF]
  constructor
  · rintro ⟨⟨hgK, hgc⟩, hτg⟩
    obtain ⟨c, hcg, hcτ⟩ := Finset.not_subset.1 (show ¬ g ⊆ τ from fun h => by
      have := Finset.card_le_card h
      omega)
    have hg : g = insert c τ := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hcg hτg) (by rw [Finset.card_insert_of_notMem hcτ, hτ, hgc])).symm
    exact (hall c hcτ (hg ▸ hgK)).imp (fun e => by rw [hg, e]) fun e => by rw [hg, e]
  · rintro (rfl | rfl)
    · exact ⟨⟨haf, by rw [Finset.card_insert_of_notMem ha, hτ]⟩, Finset.subset_insert _ _⟩
    · exact ⟨⟨hbf, by rw [Finset.card_insert_of_notMem hb, hτ]⟩, Finset.subset_insert _ _⟩

/-- The 4-simplices at a triangle are connected through tetrahedra. -/
theorem reflTransGen_starAdj_triangle {e : Finset V} (he : e.card = 3) {f g : Finset V}
    (hf : f ∈ F) (hg : g ∈ F) (hef : e ⊆ f) (heg : e ⊆ g) :
    Relation.ReflTransGen (StarAdj F e) f g := by
  classical
  have hne : e.Nonempty := Finset.card_pos.1 (by omega)
  have heK : e ∈ W.faces := (W.exists_mem_superset_iff hF hne).1 ⟨f, hf, hef⟩
  obtain ⟨S, hS⟩ := OrderedSimplicialComplex.exists_simplex
    (K := W.toOrderedSimplicialComplex) (n := 2) heK he
  have hconn := W.connected_linkGraph_triangle S
  rw [hS] at hconn
  -- two 4-simplices at the tetrahedron on the triangle and a vertex
  have share : ∀ (c : V) (h h' : Finset V), h ∈ F → h' ∈ F → c ∉ e → insert c e ⊆ h →
      insert c e ⊆ h' → Relation.ReflTransGen (StarAdj F e) h h' := by
    intro c h h' hh hh' hc hsub hsub'
    by_cases hne' : h = h'
    · exact hne' ▸ .refl
    refine .single ⟨hh, hh', (Finset.subset_insert _ _).trans hsub,
      (Finset.subset_insert _ _).trans hsub', ?_⟩
    have hle := Finset.card_le_card (Finset.subset_inter hsub hsub')
    rw [Finset.card_insert_of_notMem hc, he] at hle
    have hlt : (h ∩ h').card < 5 := by
      by_contra hge
      have hc' := ((hF h').1 hh').2
      exact hne' (Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          (by rw [((hF h).1 hh).2]; omega))) (by rw [((hF h).1 hh).2, hc']))
    omega
  have vert : ∀ h ∈ F, e ⊆ h → ∃ c : linkVertices W.toAbstractSimplicialComplex e,
      insert c.1 e ⊆ h := by
    intro h hh heh
    obtain ⟨c, hch, hce⟩ := Finset.not_subset.1 (show ¬ h ⊆ e from fun h' => by
      have := Finset.card_le_card h'
      have := ((hF h).1 hh).2
      omega)
    exact ⟨⟨c, hce, (W.exists_mem_superset_iff hF (Finset.insert_nonempty _ _)).1
      ⟨h, hh, Finset.insert_subset hch heh⟩⟩, Finset.insert_subset hch heh⟩
  obtain ⟨a, ha⟩ := vert f hf hef
  obtain ⟨b, hb⟩ := vert g hg heg
  have hwalk := (SimpleGraph.reachable_iff_reflTransGen a b).1 (hconn.preconnected a b)
  suffices ∀ c, Relation.ReflTransGen (linkGraph W.toAbstractSimplicialComplex e).Adj a c →
      ∀ h ∈ F, insert c.1 e ⊆ h → Relation.ReflTransGen (StarAdj F e) f h from
    this b hwalk g hg hb
  intro c hc
  induction hc with
  | refl => exact fun h hh hsub => share a.1 f h hf hh a.2.1 ha hsub
  | @tail c d _ hcd ih =>
    intro h hh hsub
    obtain ⟨hne', hcd⟩ := hcd
    have hK : insert c.1 (insert d.1 e) ∈ W.faces := by
      rcases hcd with hcd | hcd
      · exact hcd
      · rwa [Finset.insert_comm]
    have hcard : (insert c.1 (insert d.1 e)).card = 5 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem d.2.1, he]
      rw [Finset.mem_insert]
      exact fun h => h.elim (fun h => hne' (Subtype.ext h)) c.2.1
    have hm := (hF _).2 ⟨hK, hcard⟩
    exact (ih _ hm (Finset.insert_subset_insert _ (Finset.subset_insert _ _))).trans
      (share d.1 _ h hm hh d.2.1 (Finset.subset_insert _ _) hsub)

/-- The link of an edge is connected and has Euler characteristic two. -/
theorem edge_link {e : Finset V} (he : e.card = 2) {f : Finset V} (hf : f ∈ F) (hef : e ⊆ f) :
    (∀ g ∈ F, e ⊆ g → Relation.ReflTransGen (StarAdj F e) f g) ∧
      ((cofacesOfCard F e 3).card : ℤ) - (cofacesOfCard F e 4).card +
        (cofacesOfCard F e 5).card = 2 := by
  classical
  obtain ⟨v, x, hvx, rfl⟩ := Finset.card_eq_two.1 he
  have heK : {v, x} ∈ W.faces :=
    (W.exists_mem_superset_iff hF (Finset.insert_nonempty _ _)).1 ⟨f, hf, hef⟩
  obtain ⟨j, rfl⟩ : x ∈ Set.range (W.linkEmb v) := by
    rw [W.range_linkEmb]
    exact ⟨by simpa using hvx.symm, by rwa [Finset.pair_comm] at heK⟩
  have hM : IsTopologicalManifoldWithBoundary 3 SphereThree :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      manifoldInterior_eq_univ_of_chartedSpace
  have hb : manifoldBoundary 3 SphereThree = ∅ :=
    manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace
  -- a face of the link at the vertex of the edge, as a face at the edge
  let φ : Finset (Fin (W.linkSize v)) → Finset V := fun c => insert v (c.map (W.linkEmb v))
  have hφv : ∀ c : Finset (Fin (W.linkSize v)), v ∉ c.map (W.linkEmb v) := fun c h => by
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
    exact W.linkEmb_ne v i hi
  have hφc : ∀ c, (φ c).card = c.card + 1 := fun c => by
    rw [Finset.card_insert_of_notMem (hφv c), Finset.card_map]
  have hφinj : Function.Injective φ := fun c d h => Finset.map_injective (W.linkEmb v) (by
    rw [← Finset.erase_insert (hφv c), ← Finset.erase_insert (hφv d)]
    exact congrArg (fun s => s.erase v) h)
  have hφj : ∀ c, {v, W.linkEmb v j} ⊆ φ c ↔ j ∈ c := fun c => by
    simp [φ, Finset.insert_subset_iff, W.linkEmb_ne v j]
  have hφmem : ∀ (c : Finset (Fin (W.linkSize v))) (k : ℕ), 0 < k →
      (c ∈ (W.linkComplex v).faces ∧ c.card = k ↔
      φ c ∈ W.faces ∧ (φ c).card = k + 1) := fun c k hk => by
    rw [hφc, Nat.add_right_cancel_iff]
    exact ⟨fun h => ⟨h.1.2, h.2⟩,
      fun h => ⟨⟨Finset.card_pos.1 (by omega), h.1⟩, h.2⟩⟩
  have hsurj : ∀ s ∈ W.faces, v ∈ s → ∃ c, φ c = s := fun s hs hv => by
    obtain ⟨c, hc⟩ := W.exists_map_linkEmb_eq v hs hv
    exact ⟨c, by simp only [φ, hc, Finset.insert_erase hv]⟩
  constructor
  · intro g hg heg
    obtain ⟨cf, rfl⟩ := hsurj f ((hF f).1 hf).1 (hef (by simp))
    obtain ⟨cg, rfl⟩ := hsurj g ((hF g).1 hg).1 (heg (by simp))
    refine ((W.linkTriangulation v).reflTransGen_starAdj_vertex hM
      ((W.linkTriangulation v).mem_tets.2 ((hφmem cf 4 (by omega)).2 ((hF _).1 hf)))
      ((W.linkTriangulation v).mem_tets.2 ((hφmem cg 4 (by omega)).2 ((hF _).1 hg)))
      ((hφj cf).1 hef) ((hφj cg).1 heg)).lift φ fun a b hab => ?_
    obtain ⟨ha, hb', hja, hjb, hab⟩ := hab
    refine ⟨(hF _).2 ((hφmem a 4 (by omega)).1 ((W.linkTriangulation v).mem_tets.1 ha)),
      (hF _).2 ((hφmem b 4 (by omega)).1 ((W.linkTriangulation v).mem_tets.1 hb')),
      (hφj a).2 (Finset.singleton_subset_iff.1 hja), (hφj b).2 (Finset.singleton_subset_iff.1 hjb),
      ?_⟩
    rw [← Finset.insert_inter_distrib, ← Finset.map_inter]
    exact (hφc _).trans (congrArg (· + 1) hab)
  · have hcount : ∀ k, (cofacesOfCard F {v, W.linkEmb v j} (k + 2)).card =
        (((W.linkTriangulation v).simplicesOfDim k).filter (j ∈ ·)).card := fun k => by
      have hmemS : ∀ c : Finset (Fin (W.linkTriangulation v).numVertices),
          c ∈ ((W.linkTriangulation v).simplicesOfDim k).filter (j ∈ ·) ↔
            (c ∈ (W.linkTriangulation v).complex.faces ∧ c.card = k + 1) ∧ j ∈ c := fun c => by
        simp [Triangulation.simplicesOfDim]
      refine (congrArg Finset.card (Finset.ext fun s => ?_)).trans
        (Finset.card_image_of_injective _ hφinj)
      rw [cofacesOfCard, Finset.mem_filter, mem_facesOfCard]
      constructor
      · rintro ⟨⟨hc, hex⟩, hes⟩
        have hsK := (W.exists_mem_superset_iff hF (Finset.card_pos.1 (by omega))).1 hex
        obtain ⟨c, rfl⟩ := hsurj s hsK (hes (by simp))
        exact Finset.mem_image.2
          ⟨c, (hmemS c).2 ⟨(hφmem c (k + 1) (by omega)).2 ⟨hsK, hc⟩, (hφj c).1 hes⟩, rfl⟩
      · intro hs
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hs
        obtain ⟨hc, hjc⟩ := (hmemS c).1 hc
        obtain ⟨hK, hk⟩ := (hφmem c (k + 1) (by omega)).1 hc
        exact ⟨⟨hk, (W.exists_mem_superset_iff hF (Finset.insert_nonempty _ _)).2 hK⟩,
          (hφj c).2 hjc⟩
    rw [hcount 1, hcount 2, hcount 3]
    convert (W.linkTriangulation v).card_faces_at_vertex hM hb j <;> exact Iff.rfl

/-- The 4-simplices of a combinatorial 4-manifold are good facets. -/
theorem isGoodFacets : IsGoodFacets F :=
  ⟨fun f hf => ((hF f).1 hf).2, fun _ hτ _ hf hτf => W.card_filter_tetrahedron hF hτ hf hτf,
    fun _ he _ hf _ hg hef heg => he.elim (fun h => (W.edge_link hF h hf hef).1 _ hg heg)
      fun h => W.reflTransGen_starAdj_triangle hF h hf hg hef heg,
    fun _ he _ hf hef => (W.edge_link hF he hf hef).2⟩

end Canon.OrientedCombinatorialFourManifold

namespace CraneYetter.Bridge

open Canon.Pachner

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
  (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex) (oT : T.Orientation 4)

/-- The 4-simplices are the facets with five vertices. -/
theorem mem_topFacets_iff (f : Finset (Fin T.numVertices)) :
    f ∈ topFacets T ↔ f ∈ (combinatorialFourManifold T hT oT).faces ∧ f.card = 5 :=
  mem_topFacets

include hT oT

/-- The 4-simplices of an oriented combinatorial triangulation are good facets. -/
theorem isGoodFacets_topFacets : IsGoodFacets (topFacets T) :=
  (combinatorialFourManifold T hT oT).isGoodFacets (mem_topFacets_iff hT oT)

/-- The faces of the 4-simplices are the complex, with the empty face. -/
theorem complexOf_topFacets : complexOf (topFacets T) = insert ∅ T.complex.faces := by
  ext s
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [complexOf]
  simp only [complexOf, Set.mem_ofPred_eq, Set.mem_insert_iff, hs.ne_empty, false_or]
  exact (combinatorialFourManifold T hT oT).exists_mem_superset_iff (mem_topFacets_iff hT oT) hs

end CraneYetter.Bridge
