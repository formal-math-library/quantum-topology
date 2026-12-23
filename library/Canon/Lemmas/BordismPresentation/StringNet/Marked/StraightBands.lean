import Canon.Lemmas.BordismPresentation.StringNet.Marked.DualGraph
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Reading
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Trim
import Canon.Lemmas.BordismPresentation.StringNet.Normal.BandSquare
import Canon.Lemmas.BordismPresentation.StringNet.Normal.DualBand
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Class

/-!
# A marked dual graph in the bands

Away from the edges from the marked points a marked dual graph is a dual graph, one strand across
every edge.  These edges do not meet the low bands, so there a graph with marked points, trimmed off
the vertices of the decomposition, is a graph without marked points.

## Main definitions and results

* `BordismPresentation.StringNets.markedRays`: the paths from the marked points.
* `BordismPresentation.StringNets.IsTrimmed.eventually_isBandValue`: the bands of a trimmed graph.
* `BordismPresentation.StringNets.IsRecentred.eventually_isBandValue`: those of a dual graph.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D] {σ : SurfaceOrientation S}
  {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {o : _root_.StringNet.Orientation M} {Φ : Set F} {A : E → C} {Y : Φ → C}
  {Δ Δ' : CellDecomposition σ M base} {a : ℂ}

theorem cornerPoint_mem : cornerPoint ∈ openUnitSquare := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [cornerPoint]

/-- The points of the straight paths from the marked points to the moved centres. -/
def markedRays (Δ : CellDecomposition σ M base) (Φ : Set F) : Set S :=
  ⋃ f : Φ, slantArc Δ f '' Icc 0 1

omit [T2Space S] in
theorem slantArc_mem_markedRays (f : Φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    slantArc Δ f t ∈ markedRays Δ Φ :=
  mem_iUnion.2 ⟨f, t, ht, rfl⟩

theorem isClosed_markedRays (Δ : CellDecomposition σ M base) (Φ : Set F) :
    IsClosed (markedRays Δ Φ) :=
  have : Finite F := Finite.of_surjective _ M.face_surjective
  isClosed_iUnion_of_finite fun f => (isCompact_Icc.image_of_continuousOn
    (continuousOn_iff_continuous_domRestrict.2 (isPLPath_slantArc Δ f).1)).isClosed

omit [T2Space S] in
/-- Off the vertices of the decomposition these paths are in the polygons. -/
theorem mem_cell_of_mem_markedRays {x : S} (hx : x ∈ markedRays Δ Φ) (hP : x ∉ range Δ.point) :
    ∃ f ∈ Φ, x ∈ Δ.cell f '' openUnitSquare := by
  obtain ⟨f, t, ht, rfl⟩ := mem_iUnion.1 hx
  refine ⟨f, f.2, _, smul_mem_openUnitSquare cornerPoint_mem ⟨ht.1.lt_of_ne' ?_, ht.2⟩, rfl⟩
  rintro rfl
  exact hP (slantArc_zero Δ f ▸ mem_range_self _)

omit [T2Space S] [PivotalCategoryB C] in
/-- **Away from the edges from the marked points** a marked dual graph is a dual graph. -/
theorem IsRecentred.agreeOutside (h : IsRecentred Δ Δ' cornerPoint)
    (ψ : ∀ f, 𝟙_ C ⟶ lineObj (faceEnds base o Y A f))
    (ψ' : ∀ f, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 A f)
    (hψ : ∀ f ∉ Φ, HEq (ψ f) (ψ' f)) :
    (markedDualData Δ o A Y ψ).AgreeOutside
      ((apexPlaces M cornerPoint_mem).dualData Δ' o A ψ') (markedRays Δ' Φ) := by
  set G := markedDualData Δ o A Y ψ
  set G' := (apexPlaces M cornerPoint_mem).dualData Δ' o A ψ'
  have hc : ∀ f, Δ'.cell f cornerPoint = Δ.cell f squareCentre := fun f => by
    simpa using h f 0 ⟨le_rfl, zero_le_one⟩ 0 zero_mem_rim
  have hedge : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1,
      G.edge (markedEdgeNumber M Φ (.inl e)) t = G'.edge (edgeNumber M e) t := fun e t ht => by
    simp only [G, G', markedDualData_edge, Sum.elim_inl]
    exact (h.crossPath_eq cornerPoint_mem _ ht).trans (by simp [DualPlaces.dualData])
  have hcol : ∀ e, G.colour (markedEdgeNumber M Φ (.inl e)) = G'.colour (edgeNumber M e) :=
    fun e => by simp [G, G', DualPlaces.dualData, markedDualData]
  have hvert : ∀ f, G'.vertex (faceNumber M f) = G.vertex (markedVertexNumber M Φ (.inl f)) :=
    fun f => by
      simp only [G, G', markedDualData_vertex, Sum.elim_inl, ← hc]
      simp [DualPlaces.dualData, apexPlaces]
  have hgerm : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1, G.germ (markedEdgeNumber M Φ (.inl (M.edge d)), o.1 d) t =
      G'.germ (dualHalfEdge o d) t := fun d t ht => by
    rw [germ_markedDualData_inl, h.crossPath_eq cornerPoint_mem d ht]
    exact (DualPlaces.germ_dualHalfEdge ..).symm
  have hhe : ∀ f ∉ Φ, G.halfEdges (markedVertexNumber M Φ (.inl f)) =
      (_root_.StringNet.walk M (base.1 f)).map
        fun d => (markedEdgeNumber M Φ (.inl (M.edge d)), o.1 d) := fun f hf => by
    simp [G, markedDualData, markedHalfEdges, hf]
  have hhe' : ∀ f, G'.halfEdges (faceNumber M f) =
      (_root_.StringNet.walk M (base.1 f)).map (dualHalfEdge o) := fun f => by
    simp [G', DualPlaces.dualData]
  have hends : ∀ f ∉ Φ, G.ends (markedVertexNumber M Φ (.inl f)) = G'.ends (faceNumber M f) :=
    fun f hf => by
      refine ((congrArg (List.map fun a => (G.colour a.1, a.2)) (hhe f hf)).trans
        (List.map_map ..)).trans (Eq.trans ?_ ((congrArg (List.map fun a => (G'.colour a.1, a.2))
          (hhe' f)).trans (List.map_map ..)).symm)
      exact List.map_congr_left fun d _ => Prod.ext (hcol _) rfl
  have hvc : ∀ f ∉ Φ, HEq (G.vertexColour (markedVertexNumber M Φ (.inl f)))
      (G'.vertexColour (faceNumber M f)) := fun f hf => by
    have e : HEq (G'.vertexColour (faceNumber M f)) (ψ' f) := by
      have key : ∀ (g : F) (_ : g = f), HEq (ψ' g) (ψ' f) := by rintro _ rfl; rfl
      exact (comp_eqToHom_heq _ _).trans (key _ ((faceNumber M).symm_apply_apply f))
    rw [markedDualData_vertexColour]
    exact (comp_castLine_heq _ _).trans ((comp_castLine_heq _ _).trans ((hψ f hf).trans e.symm))
  have hray : ∀ f ∈ Φ, G.vertex (markedVertexNumber M Φ (.inl f)) ∈ markedRays Δ' Φ :=
    fun f hf => by
      have := slantArc_mem_markedRays (Δ := Δ') ⟨f, hf⟩ (right_mem_Icc.2 zero_le_one)
      rw [slantArc, one_smul, hc] at this
      exact (markedDualData_vertex Δ o A Y ψ (.inl f)).symm ▸ this
  refine ⟨⟨fun e x hx y hy hxy hn => ?_, fun v hv => ?_⟩,
    fun e x hx y hy hxy hn => ?_, fun v hv => ?_⟩
  · obtain ⟨e | f, rfl⟩ := (markedEdgeNumber M Φ).surjective e
    · exact ⟨edgeNumber M e, id, (hcol e).symm, strictMonoOn_id, continuousOn_id,
        fun t ht => ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩,
        fun t ht => (hedge e t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩).symm⟩
    · refine absurd ?_ (hn x ⟨le_rfl, hxy.le⟩)
      rw [markedDualData_edge, Sum.elim_inr, h.markedArc_eq f hx]
      exact slantArc_mem_markedRays f hx
  · obtain ⟨f | f, rfl⟩ := (markedVertexNumber M Φ).surjective v
    · have hf : f ∉ Φ := fun hf => hv (hray f hf)
      refine ⟨faceNumber M f, hvert f, hends f hf,
        eq_of_heq ((comp_eqToHom_heq _ _).trans (hvc f hf)), fun i a hi => ?_⟩
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans
        ((congrArg (·[i]?) (hhe f hf)).symm.trans hi))
      exact ⟨dualHalfEdge o d, (congrArg (·[i]?) (hhe' f)).trans ((List.getElem?_map ..).trans
        (congrArg _ hd)), 1, ⟨one_pos, le_rfl⟩, id, rfl, strictMonoOn_id, continuousOn_id,
        mapsTo_id _, fun t ht => (hgerm d t ht).symm⟩
    · refine absurd ?_ hv
      rw [markedDualData_vertex, Sum.elim_inr, h.markedArc_eq f ⟨le_rfl, zero_le_one⟩]
      exact slantArc_mem_markedRays f ⟨le_rfl, zero_le_one⟩
  · obtain ⟨e, rfl⟩ := (edgeNumber M).surjective e
    exact ⟨markedEdgeNumber M Φ (.inl e), id, hcol e, strictMonoOn_id, continuousOn_id,
      fun t ht => ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩,
      fun t ht => hedge e t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩⟩
  · obtain ⟨f, rfl⟩ := (faceNumber M).surjective v
    have hf : f ∉ Φ := fun hf => hv (hvert f ▸ hray f hf)
    refine ⟨markedVertexNumber M Φ (.inl f), (hvert f).symm, (hends f hf).symm,
      eq_of_heq ((comp_eqToHom_heq _ _).trans (hvc f hf).symm), fun i a hi => ?_⟩
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans
      ((congrArg (·[i]?) (hhe' f)).symm.trans hi))
    exact ⟨(markedEdgeNumber M Φ (.inl (M.edge d)), o.1 d), (congrArg (·[i]?) (hhe f hf)).trans
      ((List.getElem?_map ..).trans (congrArg _ hd)), 1, ⟨one_pos, le_rfl⟩, id, rfl,
      strictMonoOn_id, continuousOn_id, mapsTo_id _, fun t ht => hgerm d t ht⟩

omit [Preadditive C] in
/-- **Low bands of a trimmed graph** are those of a graph off the vertices of the decomposition with
which it agrees away from the edges from the marked points. -/
theorem IsTrimmed.eventually_isBandValue {G' : ColouredGraph C σ univ}
    {G H : ColouredGraph C σ (range Δ.point)ᶜ} {K : Set S} (hK : IsClosed K)
    (ht : IsTrimmed Δ Φ K G' H) (ha : G'.AgreeOutside G.toGraphData (markedRays Δ Φ)) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ d B T c, IsBandValue G.toGraphData (bandDisc Δ η d) B T c →
      IsBandValue H.toGraphData (bandDisc Δ η d) B T c := by
  set R := markedRays Δ Φ
  have hR := isClosed_markedRays Δ Φ
  have hag : G.AgreeOutside H.toGraphData (R ∪ K) :=
    AgreeOutside.trans (agreeOutside_mono subset_union_left ha.symm)
      (agreeOutside_mono subset_union_right ht.agree)
  have hKR : ∀ x ∈ R ∪ K, x ∈ G.support ∪ H.support → x ∈ R := by
    rintro x (hx | hx) hs
    · exact hx
    by_contra hxR
    have key : ∀ y, (∃ f : Φ, ∃ t ∈ Ico (0 : ℝ) 1, slantArc Δ f t = y) → y ∈ R := by
      rintro _ ⟨f, t, ht, rfl⟩
      exact slantArc_mem_markedRays f (Ico_subset_Icc_self ht)
    exact hxR (key x (hs.elim (fun hs => ht.left x hx (support_sdiff_subset hR ha.2 ⟨hs, hxR⟩))
      (ht.right x hx)))
  have hL : IsClosed ((R ∪ K) ∩ (G.support ∪ H.support)) :=
    (hR.union hK).inter ((isClosed_support G).union (isClosed_support H))
  have hLo : ∀ x ∈ (R ∪ K) ∩ (G.support ∪ H.support), ∃ f, x ∈ Δ.cell f '' openUnitSquare :=
    fun x hx => by
      obtain ⟨f, -, hf⟩ := mem_cell_of_mem_markedRays (hKR x hx.1 hx.2)
        (hx.2.elim (fun h => support_subset_part G h) fun h => support_subset_part H h)
      exact ⟨f, hf⟩
  filter_upwards [eventually_disjoint_bandDisc Δ hL hLo] with η hη d B T c hb
  exact hb.of_agreeOutside H hL (AgreeOutside.of_support hag (fun x hx => ⟨hx.2, .inl hx.1⟩)
    fun x hx => ⟨hx.2, .inr hx.1⟩) (hη d)

omit [T2Space S] [PivotalCategoryB C] [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- Colours of the vertices of a dual graph that are the given ones in the faces without a marked
point. -/
theorem exists_dualColour (ψ : ∀ f, 𝟙_ C ⟶ lineObj (faceEnds base o Y A f)) :
    ∃ ψ' : ∀ f, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 A f,
      ∀ f ∉ Φ, HEq (ψ f) (ψ' f) := by
  classical
  have hw : ∀ f ∉ Φ, lineObj (faceEnds base o Y A f) =
      _root_.StringNet.boundaryWord M o base.1 A f := fun f hf => by
    simp only [faceEnds, markEnds, hf, dif_neg, not_false_eq_true, List.nil_append]
    exact Autonomous.listObj_eq_of_map_eq (by simp [Function.comp_def])
  refine ⟨fun f => if hf : f ∈ Φ then 0 else ψ f ≫ eqToHom (hw f hf), fun f hf => ?_⟩
  beta_reduce
  rw [dif_neg hf]
  exact (comp_eqToHom_heq _ _).symm

/-- **The reading of the bands**: a marked dual graph trimmed off the vertices of the decomposition
is one strand in every low band. -/
theorem IsRecentred.eventually_isBandValue (h : IsRecentred Δ Δ' cornerPoint)
    {ψ : ∀ f, 𝟙_ C ⟶ lineObj (faceEnds base o Y A f)} {G' : ColouredGraph C σ univ}
    (hG' : G'.toGraphData = markedDualData Δ o A Y ψ) {H : ColouredGraph C σ (range Δ'.point)ᶜ}
    {K : Set S} (hK : IsClosed K) (ht : IsTrimmed Δ' Φ K G' H) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ d, o.1 d = true → IsBandValue H.toGraphData (bandDisc Δ' η d)
      [(A (M.edge d), false)] [(A (M.edge d), true)] (turnOn (A (M.edge d), true)) := by
  obtain ⟨ψ', hψ⟩ := exists_dualColour ψ
  set G := (apexPlaces M cornerPoint_mem).dualGraph Δ' o A ψ'
  obtain ⟨vf, ve, place, time, len, dir, E, hcol, -⟩ :=
    exists_isExitFamily ((apexPlaces M cornerPoint_mem).isDualGraph_dualGraph Δ' o A ψ')
  have hb : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ d, o.1 d = true → IsBandValue G.toGraphData (bandDisc Δ' η d)
      [(A (M.edge d), false)] [(A (M.edge d), true)] (turnOn (A (M.edge d), true)) :=
    eventually_all.2 fun d => by
      by_cases hd : o.1 d = true
      · have := StringNets.eventually_isBandValue E hd
        rw [hcol] at this
        exact this.mono fun η h _ => h
      · exact Eventually.of_forall fun η h => absurd h hd
  filter_upwards [hb, ht.eventually_isBandValue (G := G) hK (hG' ▸ h.agreeOutside ψ ψ' hψ)]
    with η h1 h2 d hd using h2 _ _ _ _ (h1 d hd)

end BordismPresentation.StringNets
