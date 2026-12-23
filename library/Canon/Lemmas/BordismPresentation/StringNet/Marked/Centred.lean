import Canon.Lemmas.BordismPresentation.StringNet.Marked.Cut
import Canon.Lemmas.BordismPresentation.StringNet.Marked.FaceStar
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.SameGraph

/-!
# Graphs with marked points and one vertex at the centre of every face

Every graph with marked points has the value under every function that is local off the corners of
a graph with one vertex at the centre of every face, straight strands across the edges and straight
edges from the marked points.

## Main definitions and results

* `BordismPresentation.StringNets.dualPoints`: the points of these strands and edges.
* `BordismPresentation.StringNets.IsMarkedCentred`: such a graph.
* `BordismPresentation.StringNets.exists_isMarkedCentred`: every graph with marked points has one.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set Filter Topology
open _root_.BordismPresentation.StringNet FurtherTheorems.AnnularNets
open scoped Manifold

universe w w' s v u t

variable {C : Type u}
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {D V E F : Type t} [Finite D] {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition σ M base)
  (o : _root_.StringNet.Orientation M) {Φ : Set F} {η : ℝ} {A : E → C} {Y : Φ → C}

/-- The points of the straight strands across the edges and of the straight edges from the marked
points. -/
def dualPoints (Φ : Set F) : Set S :=
  (⋃ d, (centralPlaces M).crossPath Δ d '' Icc 0 1) ∪ ⋃ f : Φ, markedArc Δ f '' Icc 0 1

/-- The legs in a shrunk polygon are on the strands and the edges from the marked points. -/
theorem faceDisc_mem_dualPoints (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) {f : F} {z : ℂ}
    (hz : z ∈ (faceLegs base o η A Y f).map Leg.point) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    faceDisc Δ η f ((1 - t : ℝ) * squareCentre + (t : ℝ) * z) ∈ dualPoints Δ Φ := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
  rcases List.mem_append.1 hx with h | h
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
    rw [markEnds] at hy
    split_ifs at hy with hf
    · refine .inr (mem_iUnion.2 ⟨⟨f, hf⟩, 2 * η + (1 - 2 * η) * (1 - t), ?_, ?_⟩)
      · constructor <;> nlinarith [hη.1, hη.2, ht.1, ht.2]
      · rw [← faceDisc_smul_squareCentre]
        simp
    · simp at hy
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
    obtain rfl : M.face d = f := (_root_.StringNet.mem_walk_base_iff M base.2 f d).1 hd
    refine .inl (mem_iUnion.2 ⟨d, (1 / 2 - η) * t, ?_, ?_⟩)
    · constructor <;> nlinarith [hη.1, hη.2, ht.1, ht.2]
    · exact crossPath_eq_faceDisc ⟨hη.1.le, by linarith [hη.2]⟩ d ht

/-- Below the line of a side the strand across it is outside the shrunk polygons. -/
theorem edgeKite_mid_notMem_faceDisc (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) (d : D) {v : ℝ}
    (hv : v ∈ Ico 0 η) (g : F) : edgeKite Δ d ⟨1 / 2, v⟩ ∉ faceDisc Δ η g '' unitSquare := by
  rcases hv.1.eq_or_lt with rfl | h0
  · rintro ⟨z, hz, hze⟩
    refine Δ.cell_notMem g _ (homothety_mem_openUnitSquare (r := 1 - 2 * η)
      ⟨by linarith [hη.2], by linarith [hη.1]⟩ hz) ?_
    show faceDisc Δ η g z ∈ Δ.skeleton
    rw [hze]
    exact edgeKite_mem_skeleton Δ d rfl ⟨by norm_num, by norm_num⟩
  · refine edgeKite_notMem_faceDisc Δ (by linarith [hη.2]) d ?_ h0 hv.2 g
    constructor <;> rw [abs_of_nonneg (show (0 : ℝ) ≤ (⟨1 / 2, v⟩ : ℂ).im from hv.1)] <;>
      simp <;> linarith [hv.2, hη.2]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The graph has a vertex at the centre of every face, with straight legs, the colour `ψ f` and the
colours `A` on the strands across the edges, and one-valent vertices at the marked points, with
straight edges to the centres. -/
structure IsMarkedCentred [Preadditive C] (η : ℝ) (A : E → C) (Y : Φ → C)
    (ψ : ∀ f, 𝟙_ C ⟶ lineObj (faceEnds base o Y A f)) (G : GraphData C S) : Prop where
  support_eq : G.support = dualPoints Δ Φ
  vertex : ∀ w, (∃ f, G.vertex w = Δ.cell f squareCentre) ∨ ∃ f : Φ, G.vertex w = markedArc Δ f 0
  star : ∀ f, ∃ v, G.IsStar (faceDisc Δ η f) unitSquare v squareCentre
      ((faceLegs base o η A Y f).map Leg.point) ∧
    ∃ he : G.ends v = faceEnds base o Y A f, G.vertexColour v ≫ castLine he = ψ f
  leg : ∀ f : Φ, HasLegAlong G (markedArc Δ f) (Y f) η

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- The legs of a star are on the graph. -/
theorem IsStar.mem_support {G : GraphData C S} {h : ℂ → S} {Q : Set ℂ} {v : Fin G.numVertices}
    {m : ℂ} {q : List ℂ} (hs : G.IsStar h Q v m q) {z : ℂ} (hz : z ∈ q) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : h ((1 - t : ℝ) * m + (t : ℝ) * z) ∈ G.support := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  have hi' : i < (G.halfEdges v).length := hs.2.2.1 ▸ hi
  obtain ⟨ψ, -, -, -, hI, hψ⟩ := hs.2.2.2.2.1 i _ _
    (List.getElem?_eq_getElem hi') (List.getElem?_eq_getElem hi)
  rw [← hψ t ht]
  refine edge_mem_support _ _ ?_
  cases (G.halfEdges v)[i].2
  · exact ⟨sub_nonneg.2 (hI ht).2, sub_le_self 1 (hI ht).1⟩
  · exact hI ht

variable {K U : Set S}

/-- The strand of a bundled graph is on it. -/
theorem IsBundledOff.mem_support {G : GraphData C S} (H : IsBundledOff Δ o K G η A) (hη : 0 < η)
    (d : D) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) (η / 4)) : edgeKite Δ d ⟨1 / 2, v⟩ ∈ G.support := by
  obtain ⟨e, ψ, -, -, -, pI, pg⟩ := H.strand d
  have ht : 1 - 2 * v / η ∈ Icc (0 : ℝ) 1 :=
    ⟨by rw [sub_nonneg, div_le_one hη]; linarith [hv.2, hη],
      by linarith [div_nonneg (mul_nonneg zero_le_two hv.1) hη.le]⟩
  have hg := pg _ ht
  rw [show η * (1 - (1 - 2 * v / η)) / 2 = v by field_simp [hη.ne']; ring] at hg
  rw [← hg]
  refine edge_mem_support _ e ?_
  cases o.1 d
  · exact ⟨sub_nonneg.2 (pI ht).2, sub_le_self 1 (pI ht).1⟩
  · exact pI ht

variable [T2Space S] [PivotalCategoryB C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  {X : Type w'} [AddCommGroup X] [Module k X] {g : ColouredGraph C σ univ → X}

/-- **Every graph with marked points has one vertex at the centre of every face**, up to functions
that are local off the corners. -/
theorem exists_isMarkedCentred (hg : IsLocalIn k (range Δ.point)ᶜ g) {G : ColouredGraph C σ univ}
    (hG : IsMarkedGraph (range Δ.point) (markedArc Δ) Y G.toGraphData) :
    ∃ η ∈ Ioo (0 : ℝ) (1 / 4), ∃ (G' : ColouredGraph C σ univ) (A : E → C)
      (ψ : ∀ f, 𝟙_ C ⟶ lineObj (faceEnds base o Y A f)), g G = g G' ∧
        IsMarkedCentred Δ o η A Y ψ G'.toGraphData := by
  classical
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have := Fintype.ofFinite F
  -- one strand across each edge
  obtain ⟨H, K, hK, hKa, hag, -⟩ := hG.exists_cut (finite_range Δ.point) (δ := 1 / 4) (by norm_num)
  obtain ⟨hlegs, hmem⟩ := isMarkedGraph_iff.1 hG
  choose ε hε hl using hlegs
  obtain ⟨η₀, hη₀ε, hη₀⟩ : ∃ η₀ : ℝ, (∀ f, η₀ < ε f) ∧ η₀ ∈ Ioi (0 : ℝ) := by
    have h : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ f, x < ε f :=
      eventually_all.2 fun f => nhdsWithin_le_nhds (Iio_mem_nhds (hε f).1)
    exact (h.and self_mem_nhdsWithin).exists
  have hKd : ∀ η ∈ Ioo (0 : ℝ) (1 / 4), ∀ d, Disjoint (bandDisc Δ η d '' unitSquare) K :=
    fun η hη d => disjoint_right.2 fun x hx => by
      obtain ⟨f, t, ht, rfl⟩ := mem_iUnion.1 (hKa hx)
      exact markedArc_notMem_bandDisc Δ hη f ⟨ht.1, by linarith [ht.2]⟩ d
  obtain ⟨η, hη, hηη₀, G₁, A, hgG₁, hag₁, HB⟩ := exists_isBundledOff Δ o hg (subset_univ _) G H hK
    hag hKd hη₀
  have h2 : η < 1 / 2 := by linarith [hη.2]
  have hη' : η / 4 ∈ Ioo (0 : ℝ) (1 / 4) := ⟨by linarith [hη.1], by linarith [hη.1, hη.2]⟩
  have hB : IsClosed (⋃ d, bandDisc Δ η d '' unitSquare) := isClosed_iUnion_of_finite fun d =>
    (isCompact_unitSquare.image_of_continuousOn
      (continuousOn_disc (isEmbeddedDisc_bandDisc Δ hη d))).isClosed
  have hleg₁ : ∀ f : Φ, HasLegAlong G₁.toGraphData (markedArc Δ f) (Y f) η := fun f =>
    ((hl f).mono (hηη₀.trans (hη₀ε f)).le).of_agreeOutside hη.1 hag₁ (by
      refine disjoint_left.2 fun x hx hxB => ?_
      obtain ⟨t, ht, rfl⟩ := hx
      obtain ⟨d, hd⟩ := mem_iUnion.1 hxB
      exact markedArc_notMem_bandDisc Δ hη f ⟨ht.1, ht.2.trans_lt h2⟩ d hd)
  have hmem₁ : ∀ x ∈ range Δ.point, x ∈ G₁.support → ∃ f : Φ, markedArc Δ f 0 = x := by
    refine fun x hx hxs => hmem x hx (support_sdiff_subset hB hag₁.2 ⟨hxs, fun hxB => ?_⟩)
    obtain ⟨d, w, hw, rfl⟩ := mem_iUnion.1 hxB
    exact (isEmbeddedDisc_bandDisc Δ hη d).mapsTo hw hx
  have hK1 : K ⊆ ⋃ f : Φ, markedArc Δ f '' Icc 0 1 := hKa.trans (iUnion_mono fun f =>
    image_mono (Icc_subset_Icc_right (by norm_num)))
  -- one vertex in every face
  choose c hc using HB.exists_faceValue hη (subset_univ _) hK1 hleg₁
  set h : F → ℂ → S := fun f => faceDisc Δ (η / 4) f
  have hd : ∀ f, IsEmbeddedDisc σ (range Δ.point)ᶜ (h f) := fun f =>
    isEmbeddedDisc_faceDisc Δ hη' f
  have hcl : ∀ f, IsClosed (h f '' unitSquare) := fun f =>
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc (hd f))).isClosed
  have key : ∀ T : Finset F, ∃ G' : ColouredGraph C σ univ, g G₁ = g G' ∧
      G₁.AgreeOutside G'.toGraphData (⋃ f, h f '' unitSquare) ∧
      (∀ f ∈ T, ∃ v, G'.IsStar (h f) unitSquare v squareCentre
          ((faceLegs base o (η / 4) A Y f).map Leg.point) ∧
        ∃ he : G'.ends v = (faceLegs base o (η / 4) A Y f).map Leg.colour,
          G'.vertexColour v ≫ castLine he = c f) ∧
      ∀ f ∉ T, HasValue G'.toGraphData (h f) unitSquare _ (c f) := by
    intro T
    induction T using Finset.induction with
    | empty => exact ⟨G₁, rfl, agreeOutside_self _ _, fun f hf => absurd hf (Finset.notMem_empty f),
        fun f _ => hc f⟩
    | @insert f T hfT ih =>
      obtain ⟨G₂, hg₂, hag₂, hdone, htodo⟩ := ih
      obtain ⟨G₃, v₀, E', hR, ha, hs⟩ := exists_replacement G₂ ((hd f).mono (subset_univ _))
        isPiece_unitSquare (hasLegs_of_hasValue G₂ (hd f) (htodo f hfT) isPiece_unitSquare)
        squareCentre_mem_interior (c f)
      obtain ⟨he, hcol⟩ := hR.colour_new
      have hval : HasValue G₃.toGraphData (h f) unitSquare _ (c f) :=
        hcol ▸ .vertex v₀ squareCentre he hs
      refine ⟨G₃, hg₂.trans (hg.eq_of_hasValue (hd f) (htodo f hfT) hval ha),
        AgreeOutside.trans hag₂
          (agreeOutside_mono (subset_iUnion (fun f => h f '' unitSquare) f) ha),
        fun f' hf' => ?_, fun f' hf' => ?_⟩
      · rcases Finset.mem_insert.1 hf' with rfl | hf'
        · exact ⟨v₀, hs, he, hcol⟩
        · obtain ⟨v₁, hs₁, he₁, hc₁⟩ := hdone f' hf'
          obtain ⟨v₁', he', hcol', hs₁'⟩ := exists_isStar_of_agreeOutside (hcl f) ha
            isPiece_unitSquare (disjoint_faceDisc Δ hη' fun e => hfT (e ▸ hf')) hs₁
          refine ⟨v₁', hs₁', he'.symm.trans he₁, ?_⟩
          rw [← hcol', ← hc₁, Category.assoc, castLine, eqToHom_trans]
      · rw [Finset.mem_insert, not_or] at hf'
        exact hasValue_of_agreeOutside (hcl f) ha (htodo f' hf'.2) isPiece_unitSquare
          (disjoint_faceDisc Δ hη' hf'.1)
  obtain ⟨G', hgG', hag', hdone, -⟩ := key Finset.univ
  have hW : IsClosed (⋃ f, h f '' unitSquare) := isClosed_iUnion_of_finite hcl
  -- the graph outside the shrunk polygons
  have hout : ∀ x ∈ G₁.support, x ∉ ⋃ f, h f '' unitSquare →
      (∃ f : Φ, ∃ t ∈ Ico 0 η, markedArc Δ f t = x) ∨
        ∃ d, ∃ v ∈ Icc (0 : ℝ) (η / 4), x = edgeKite Δ d ⟨1 / 2, v⟩ ∧ x ∉ range G₁.vertex := by
    intro x hx hxW
    by_cases hp : x ∈ range Δ.point
    · obtain ⟨f, hf⟩ := hmem₁ x hp hx
      exact .inl ⟨f, 0, ⟨le_rfl, hη.1⟩, hf⟩
    rcases exists_faceDisc_or_edgeKite Δ hη' hp with ⟨f, hf⟩ | ⟨d, v, hv, u, hu, rfl⟩
    · exact absurd (mem_iUnion.2 ⟨f, image_mono openUnitSquare_subset hf⟩) hxW
    rcases HB.middle d v hv u hu hx with hxK | ⟨rfl, hn⟩
    · obtain ⟨f, t, ht, hft⟩ := mem_iUnion.1 (hK1 hxK)
      refine .inl ⟨f, t, ⟨ht.1, not_le.1 fun hle => hxW ?_⟩, hft⟩
      exact mem_iUnion.2 ⟨f, hft ▸ image_mono openUnitSquare_subset
        (markedArc_mem_faceDisc Δ (by linarith [hη'.2]) f ⟨by linarith [hη.1], ht.2⟩)⟩
    · exact .inr ⟨d, v, hv, rfl, hn⟩
  refine ⟨η / 4, hη', G', A, fun f => c f ≫ castLine (map_colour_faceLegs f),
    hgG₁.trans hgG', ?_, ?_, fun f => ?_, fun f => ?_⟩
  · refine Subset.antisymm (fun x hx => ?_) (union_subset (iUnion_subset fun d => ?_)
      (iUnion_subset fun f => ?_))
    · by_cases hxW : x ∈ ⋃ f, h f '' unitSquare
      · obtain ⟨f, hf⟩ := mem_iUnion.1 hxW
        obtain ⟨v, hs, -⟩ := hdone f (Finset.mem_univ f)
        rcases hx with ⟨w, rfl⟩ | hx
        · obtain rfl := hs.2.2.2.2.2.1 w hf
          have hz : sideLinePoint base (η / 4) (base.1 f) (1 / 2) ∈
              (faceLegs base o (η / 4) A Y f).map Leg.point :=
            List.mem_map.2 ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨base.1 f,
              (_root_.StringNet.mem_walk_base_iff M base.2 f _).2 (base.2 f), rfl⟩), rfl⟩
          have := faceDisc_mem_dualPoints Δ o hη' hz (t := 0) ⟨le_rfl, zero_le_one⟩
          rw [hs.2.2.2.1]
          simpa using this
        · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
          obtain ⟨z, hz, y, hy, hye⟩ := hs.2.2.2.2.2.2 e t ht hf
          obtain ⟨r, hr, rfl⟩ := mem_segment_iff_exists.1 hy
          rw [← hye]
          exact faceDisc_mem_dualPoints Δ o hη' hz hr
      · rcases hout x (support_sdiff_subset hW hag'.2 ⟨hx, hxW⟩) hxW with
          ⟨f, t, ht, rfl⟩ | ⟨d, v, hv, rfl, -⟩
        · exact .inr (mem_iUnion.2 ⟨f, t, ⟨ht.1, by linarith [ht.2, hη.2]⟩, rfl⟩)
        · exact .inl (mem_iUnion.2 ⟨d, 1 / 2 - v, ⟨by linarith [hv.2, hη.2], by linarith [hv.1]⟩,
            crossPath_eq_edgeKite d ⟨hv.1, by linarith [hv.2, hη.2]⟩⟩)
    · have hhalf : ∀ d, ∀ t ∈ Icc (0 : ℝ) (1 / 2),
          (centralPlaces M).crossPath Δ d t ∈ G'.support := by
        intro d t ht
        have hl : 0 < 1 / 2 - η / 4 := by linarith [hη.2]
        rcases le_or_gt t (1 / 2 - η / 4) with hle | hgt
        · have hs : t / (1 / 2 - η / 4) ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg ht.1 hl.le, (div_le_one hl).2 hle⟩
          have e := crossPath_eq_faceDisc (Δ := Δ) ⟨hη'.1.le, by linarith [hη'.2]⟩ d hs
          rw [mul_div_cancel₀ _ hl.ne'] at e
          rw [e]
          obtain ⟨v, hs', -⟩ := hdone (M.face d) (Finset.mem_univ _)
          exact IsStar.mem_support hs' (List.mem_map.2 ⟨_, List.mem_append_right _ (List.mem_map.2
            ⟨d, (_root_.StringNet.mem_walk_base_iff M base.2 _ d).2 rfl, rfl⟩), rfl⟩) hs
        · have hv : 1 / 2 - t ∈ Ico 0 (η / 4) := ⟨by linarith [ht.2], by linarith⟩
          have e := crossPath_eq_edgeKite (Δ := Δ) d (v := 1 / 2 - t)
            ⟨hv.1, by linarith [hv.2, hη.2]⟩
          rw [sub_sub_cancel] at e
          rw [e]
          refine support_sdiff_subset hW hag'.1
            ⟨HB.mem_support Δ o hη.1 d ⟨hv.1, hv.2.le⟩, fun hm => ?_⟩
          obtain ⟨f, hf⟩ := mem_iUnion.1 hm
          exact edgeKite_mid_notMem_faceDisc Δ hη' d hv f hf
      rintro _ ⟨t, ht, rfl⟩
      rcases le_total t (1 / 2) with hle | hle
      · exact hhalf d t ⟨ht.1, hle⟩
      · have := hhalf (M.flip d) (1 - t) ⟨by linarith [ht.2], by linarith⟩
        rwa [DualPlaces.crossPath_flip, sub_sub_cancel] at this
    · rintro _ ⟨t, ht, rfl⟩
      rcases lt_or_ge t (2 * (η / 4)) with hlt | hge
      · refine support_sdiff_subset hW hag'.1
          ⟨(hleg₁ f).mem_support ⟨ht.1, by linarith [hη.1]⟩, fun hm => ?_⟩
        obtain ⟨f', hf'⟩ := mem_iUnion.1 hm
        exact markedArc_notMem_faceDisc Δ (by linarith [hη'.2]) f ⟨ht.1, hlt⟩ f' hf'
      · have h1 : 0 < 1 - 2 * (η / 4) := by linarith [hη.2]
        set s := (t - 2 * (η / 4)) / (1 - 2 * (η / 4)) with hs
        have e := faceDisc_smul_squareCentre Δ f (η / 4) s
        rw [hs, mul_div_cancel₀ _ h1.ne', add_sub_cancel, ← hs] at e
        rw [← e]
        obtain ⟨v, hs', -⟩ := hdone f (Finset.mem_univ _)
        have := IsStar.mem_support hs' (z := 0) (List.mem_map.2 ⟨⟨0, (Y f, false)⟩,
          List.mem_append_left _ (List.mem_map.2 ⟨_, by simp [markEnds], rfl⟩), rfl⟩) (t := 1 - s)
          ⟨sub_nonneg.2 ((div_le_one h1).2 (by linarith [ht.2])),
            sub_le_self 1 (div_nonneg (by linarith) h1.le)⟩
        simpa using this
  · intro w
    by_cases hw : G'.vertex w ∈ ⋃ f, h f '' unitSquare
    · obtain ⟨f, hf⟩ := mem_iUnion.1 hw
      obtain ⟨v, hs, -⟩ := hdone f (Finset.mem_univ f)
      obtain rfl := hs.2.2.2.2.2.1 w hf
      exact .inl ⟨f, hs.2.2.2.1.trans (by simp [h, faceDisc])⟩
    · obtain ⟨w₁, hw₁, -⟩ := hag'.2.2 w hw
      rw [← hw₁] at hw ⊢
      rcases hout _ (.inl ⟨w₁, rfl⟩) hw with ⟨f, t, ht, hft⟩ | ⟨-, -, -, -, hn⟩
      · rcases ht.1.eq_or_lt with rfl | h0
        · exact .inr ⟨f, hft.symm⟩
        · exact absurd ⟨w₁, hft.symm⟩ ((hleg₁ f).notMem_vertex ⟨h0, ht.2⟩)
      · exact absurd ⟨w₁, rfl⟩ hn
  · obtain ⟨v, hs, he, hcol⟩ := hdone f (Finset.mem_univ f)
    exact ⟨v, hs, he.trans (map_colour_faceLegs f), by
      simp only [← hcol, castLine, Category.assoc, eqToHom_trans]⟩
  · refine ((hleg₁ f).mono (by linarith [hη.1])).of_agreeOutside hη'.1 hag'
      (disjoint_left.2 fun x hx hxW => ?_)
    obtain ⟨t, ht, rfl⟩ := hx
    obtain ⟨f', hf'⟩ := mem_iUnion.1 hxW
    exact markedArc_notMem_faceDisc Δ (by linarith [hη'.2]) f ⟨ht.1, by linarith [ht.2, hη'.1]⟩ f'
      hf'

end BordismPresentation.StringNets
