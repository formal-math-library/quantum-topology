import Canon.Lemmas.BordismPresentation.StringNet.Cells.Germ
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.SmallMove
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Centred
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Recell

/-!
# Trimming the edges from the marked points

The edges from the marked points begin along the straight paths towards a point of the polygon near
its second corner, at constant speed.  Graphs with marked points are carried off the points by a
small move near the marked points, the same one for graphs that agree there.

## Main definitions and results

* `BordismPresentation.StringNets.exists_linear_start`: paths that begin along each other.
* `BordismPresentation.StringNets.slantArc`: the straight path from the first corner of a face.
* `BordismPresentation.StringNets.IsMarkedGraph.exists_linear`: the edge begins along it at
  constant speed.
* `BordismPresentation.StringNets.IsTrimmed`: a graph off the points, changed near marked points.
* `BordismPresentation.StringNets.exists_isTrimmed`: two graphs trimmed together.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet FurtherTheorems.AnnularNets
open scoped Manifold

universe s v u t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]

/-- **Piecewise-linear paths that begin along each other** do so at constant speed. -/
theorem exists_linear_start {γ γ' : ℝ → S} (hγ : IsPLPath γ) (hγ' : IsPLPath γ') {ε : ℝ}
    (hε : 0 < ε) {ψ : ℝ → ℝ} (h0 : ψ 0 = 0) (hm : StrictMonoOn ψ (Icc 0 ε))
    (hc : ContinuousOn ψ (Icc 0 ε)) (h : ∀ t ∈ Icc 0 ε, γ (ψ t) = γ' t) :
    ∃ c > 0, ∃ ε' ∈ Ioc 0 ε, c * ε' ≤ 1 ∧ ∀ t ∈ Icc 0 ε', γ (c * t) = γ' t := by
  have h00 : γ 0 = γ' 0 := by rw [← h 0 ⟨le_rfl, hε.le⟩, h0]
  have hmem := mem_chart_source ℂ (γ 0)
  have he := (PL.plGroupoid 𝓘(ℝ, ℂ)).chart_mem_maximalAtlas (γ 0)
  set e := chartAt ℂ (γ 0)
  obtain ⟨δ, hδ, hδ1, u, hu⟩ := exists_segment_germ hγ he ⟨le_rfl, one_pos⟩ hmem
  obtain ⟨δ', hδ', -, u', hu'⟩ := exists_segment_germ hγ' he ⟨le_rfl, one_pos⟩ (h00 ▸ hmem)
  simp only [zero_add] at hu hu' hδ1
  -- a short time at which both paths are straight in the chart
  have hev : ∀ᶠ t in 𝓝[Icc 0 ε] 0, ψ t < δ :=
    (hc 0 ⟨le_rfl, hε.le⟩).eventually (isOpen_Iio.mem_nhds (by rwa [h0]))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  obtain ⟨t, ht, htr, htε, htδ⟩ : ∃ t, 0 < t ∧ t < r ∧ t ≤ ε ∧ t ≤ δ' :=
    ⟨min (r / 2) (min ε δ'), by positivity, (min_le_left _ _).trans_lt (half_lt_self hr),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hψt : 0 < ψ t := h0 ▸ hm ⟨le_rfl, hε.le⟩ ⟨ht.le, htε⟩ ht
  have hψδ : ψ t < δ := hball ⟨by simpa [abs_of_pos ht] using htr, ht.le, htε⟩
  have key : ψ t • u = t • u' := by
    have h1 := (hu _ ⟨hψt.le, hψδ.le⟩).2
    rw [h t ⟨ht.le, htε⟩, (hu' t ⟨ht.le, htδ⟩).2, h00] at h1
    exact (add_left_cancel h1).symm
  have hct : ψ t / t * t = ψ t := div_mul_cancel₀ _ ht.ne'
  refine ⟨ψ t / t, div_pos hψt ht, t, ⟨ht, htε⟩, hct.trans_le (hψδ.le.trans hδ1),
    fun x hx => ?_⟩
  have hx' : ψ t / t * x ∈ Icc 0 δ := ⟨by have := hx.1; positivity,
    (mul_le_mul_of_nonneg_left hx.2 (by positivity)).trans (hct.trans_le hψδ.le)⟩
  refine e.injOn (hu _ hx').1 (hu' x ⟨hx.1, hx.2.trans htδ⟩).1 ?_
  rw [(hu _ hx').2, (hu' x ⟨hx.1, hx.2.trans htδ⟩).2, h00, div_mul_eq_mul_div, mul_comm,
    mul_div_assoc, ← smul_smul, div_eq_inv_mul, ← smul_smul, key, smul_smul t⁻¹,
    inv_mul_cancel₀ ht.ne', one_smul]

variable {D V E F : Type t} [Finite D] {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition σ M base) {Φ : Set F}

/-- A point of the square near its second corner. -/
noncomputable def cornerPoint : ℂ :=
  ⟨7 / 8, 1 / 8⟩

/-- The path from the first corner of a marked face straight to the point `cornerPoint` of the
polygon. -/
noncomputable def slantArc (f : Φ) (t : ℝ) : S :=
  Δ.cell f (t • cornerPoint)

/-- The path starts at the marked point. -/
theorem slantArc_zero (f : Φ) : slantArc Δ f 0 = Δ.point (M.vert (base.1 f)) := by
  rw [← markedArc_zero Δ f, slantArc, markedArc, zero_smul, zero_smul]

/-- The path is piecewise linear. -/
theorem isPLPath_slantArc (f : Φ) : IsPLPath (slantArc Δ f) := by
  refine isPLMap_congr (isPLMap_comp_affine (Δ.isPLMap_cell f)
    (AffineMap.lineMap (0 : ℂ) cornerPoint) fun t ht => ?_) fun t _ => by
      simp [slantArc, AffineMap.lineMap_apply]
  have := ht.1
  have := ht.2
  constructor <;> constructor <;> simp [AffineMap.lineMap_apply, cornerPoint] <;> linarith

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]

omit [Preadditive C] in
/-- **A small disc round a one-valent vertex**, in which the graph runs straight down from the
centre. -/
theorem exists_oneLegDisc {U : Set S} (G : ColouredGraph C σ U) {p : Fin G.numVertices}
    {a : Fin G.numEdges × Bool} (hp : G.halfEdges p = [a]) {O : Set S}
    (hO : O ∈ 𝓝 (G.vertex p)) :
    ∃ h : ℂ → S, IsEmbeddedDisc σ U h ∧ h squareCentre = G.vertex p ∧ h '' unitSquare ⊆ O ∧
      G.support ∩ h '' unitSquare = h '' segment ℝ squareCentre ⟨1 / 2, 0⟩ := by
  obtain ⟨g, hg, hs⟩ := G.star p
  obtain ⟨r, hr, hd, hsmall⟩ := exists_isEmbeddedDisc_homothety hg (hs.2.2.2.1 ▸ hO)
  replace hs := IsStar.shrink hg.injOn hs
    (fun z hz => isPiece_unitSquare.frontier_subset (hs.2.1 z hz)) hr
  set h := fun w => g (squareCentre + r • (w - squareCentre))
  have hq : ((List.range (G.halfEdges p).length).map fun i : ℕ =>
      (⟨(i + 1 : ℝ) / ((G.halfEdges p).length + 1), 0⟩ : ℂ)) = [⟨1 / 2, 0⟩] := by
    simp [hp]
    norm_num
  simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map,
    Function.comp_def, hq] at hs
  refine ⟨h, hd, hs.2.2.2.1.symm, ?_, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (hsmall w hw).2
  · rintro x ⟨⟨w, rfl⟩ | hx, hxd⟩
    · rw [hs.2.2.2.2.2.1 w hxd, hs.2.2.2.1]
      exact mem_image_of_mem h (left_mem_segment ℝ _ _)
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨z, hz, h'⟩ := hs.2.2.2.2.2.2 e t ht hxd
      rwa [List.mem_singleton.1 hz] at h'
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨?_, mem_image_of_mem h (isPiece_unitSquare.convex.segment_subset
      (openUnitSquare_subset squareCentre_mem) ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩ hw)⟩
    obtain ⟨t, ht, rfl⟩ := mem_segment_iff_exists.1 hw
    exact IsStar.mem_support hs (List.mem_singleton_self _) ht

variable {Δ} {Y : Φ → C}

/-- **The edge from a marked point begins at constant speed.** -/
theorem IsMarkedGraph.exists_linear {G : ColouredGraph C σ univ}
    (hG : IsMarkedGraph (range Δ.point) (slantArc Δ) Y G.toGraphData) (f : Φ) :
    ∃ p e, G.vertex p = slantArc Δ f 0 ∧ G.halfEdges p = [(e, true)] ∧ G.colour e = Y f ∧
      ∃ c > 0, ∃ ε ∈ Ioc (0 : ℝ) 1, c * ε ≤ 1 ∧
        ∀ t ∈ Icc 0 ε, G.edge e (c * t) = slantArc Δ f t := by
  obtain ⟨p, e, hp, hpe, -, he, ε, hε, ψ, h0, hm, hc, -, hψ⟩ := hG.leg f
  obtain ⟨c, hc0, ε', hε', h⟩ :=
    exists_linear_start (G.isPLPath e) (isPLPath_slantArc Δ f) hε.1 h0 hm hc hψ
  exact ⟨p, e, hp, hpe, he, c, hc0, ε', ⟨hε'.1, hε'.2.trans hε.2⟩, h⟩

variable (Δ Φ) in
/-- The graph `H` off the points of the cell decomposition agrees with `G` outside `D`, and in `D`
both run along the beginnings of the edges from the marked points. -/
structure IsTrimmed (D : Set S) (G : ColouredGraph C σ univ)
    (H : ColouredGraph C σ (range Δ.point)ᶜ) : Prop where
  agree : G.AgreeOutside H.toGraphData D
  left : ∀ x ∈ D, x ∈ G.support → ∃ f : Φ, ∃ t ∈ Ico (0 : ℝ) 1, slantArc Δ f t = x
  right : ∀ x ∈ D, x ∈ H.support → ∃ f : Φ, ∃ t ∈ Ico (0 : ℝ) 1, slantArc Δ f t = x

/-- **Two graphs trimmed together**, away from a closed set in which they differ. -/
theorem exists_isTrimmed [T2Space S]
    (hΦ : ∀ f f' : Φ, M.vert (base.1 f) = M.vert (base.1 f') → f = f')
    {G G' : ColouredGraph C σ univ}
    (hG : IsMarkedGraph (range Δ.point) (slantArc Δ) Y G.toGraphData)
    (hG' : IsMarkedGraph (range Δ.point) (slantArc Δ) Y G'.toGraphData)
    {K : Set S} (hK : IsClosed K) (hKP : Disjoint K (range Δ.point))
    (ha : G.AgreeOutside G'.toGraphData K) :
    ∃ D, IsClosed D ∧ Disjoint D K ∧ ∃ H H' : ColouredGraph C σ (range Δ.point)ᶜ,
      IsTrimmed Δ Φ D G H ∧ IsTrimmed Δ Φ D G' H' ∧
        ∀ K₁ ⊆ K, G.AgreeOutside G'.toGraphData K₁ → H.AgreeOutside H'.toGraphData K₁ := by
  classical
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have hP := finite_range Δ.point
  have hinj : ∀ f f' : Φ, slantArc Δ f 0 = slantArc Δ f' 0 → f = f' := fun f f' h =>
    hΦ f f' (Δ.point_injective (by simpa only [slantArc_zero] using h))
  have hmem : ∀ f : Φ, slantArc Δ f 0 ∈ range Δ.point := fun f =>
    slantArc_zero Δ f ▸ mem_range_self _
  obtain ⟨W, hW, hWd⟩ := hP.t2_separation
  have hWP : ∀ f : Φ, ∀ x ∈ range Δ.point, x ∈ W (slantArc Δ f 0) → x = slantArc Δ f 0 :=
    fun f x hx hxW => hWd.eq hx (hmem f) (not_disjoint_iff.2 ⟨x, (hW x).1, hxW⟩)
  -- small discs round the marked points, in which the graph runs down from the centre
  have hdisc : ∀ f : Φ, ∃ h : ℂ → S, IsEmbeddedDisc σ univ h ∧ h squareCentre = slantArc Δ f 0 ∧
      h '' unitSquare ⊆ W (slantArc Δ f 0) ∩ Kᶜ ∧
      G.support ∩ h '' unitSquare = h '' segment ℝ squareCentre ⟨1 / 2, 0⟩ ∧
      G.support ∩ h '' unitSquare ⊆ slantArc Δ f '' Ico 0 1 := by
    intro f
    obtain ⟨p, e, hp, hpe, -, c, hc, ε, hε, -, hlin⟩ := hG.exists_linear f
    obtain ⟨O, hO, hOG⟩ := exists_nhds_edge G hpe (t₀ := c * (ε / 2))
      (mul_pos hc (half_pos hε.1))
    obtain ⟨h, hd, hhc, hhO, hs⟩ := exists_oneLegDisc G hpe
      (O := O ∩ (W (slantArc Δ f 0) ∩ Kᶜ)) (inter_mem hO (by
        rw [hp]
        exact inter_mem ((hW _).2.mem_nhds (hW _).1)
          (hK.isOpen_compl.mem_nhds fun h => disjoint_left.1 hKP h (hmem f))))
    refine ⟨h, hd, hhc.trans hp, hhO.trans inter_subset_right, hs, fun x hx => ?_⟩
    obtain ⟨t, ht, rfl⟩ := hOG ⟨hx.1, (hhO hx.2).1⟩
    have h2 : t / c ≤ ε / 2 := (div_le_iff₀' hc).2 ht.2
    refine ⟨t / c, ⟨div_nonneg ht.1 hc.le, by linarith [hε.1, hε.2]⟩, ?_⟩
    rw [← hlin _ ⟨div_nonneg ht.1 hc.le, by linarith [hε.1]⟩, mul_div_cancel₀ _ hc.ne']
  choose h hd hhc hhW hleg hsub using hdisc
  have hdisj : Pairwise fun a b => Disjoint (h a '' unitSquare) (h b '' unitSquare) :=
    fun a b hab => (hWd (hmem a) (hmem b) fun e => hab (hinj a b e)).mono
      ((hhW a).trans inter_subset_left) ((hhW b).trans inter_subset_left)
  -- the move of the centres down the legs
  have hm : (⟨1 / 2, 1 / 4⟩ : ℂ) ∈ openUnitSquare :=
    ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  obtain ⟨g, hg, hg', hray⟩ := exists_apexMove squareCentre_mem hm
  obtain ⟨φ, hφ, hφh, hφfix⟩ := exists_multiDiscMove hd hdisj (fun _ => hg) fun _ => hg'
  set D := ⋃ f, h f '' unitSquare
  have hDcl : IsClosed D := isClosed_iUnion_of_finite fun f =>
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc (hd f))).isClosed
  have hfix : ∀ x ∉ D, φ x = x := fun x hx => hφfix x fun f hf =>
    hx (mem_iUnion.2 ⟨f, image_mono openUnitSquare_subset hf⟩)
  have hkeep : ∀ x, φ x ∈ D ↔ x ∈ D := fun x => by
    refine ⟨fun hx => by_contra fun hn => hn (hfix x hn ▸ hx), fun hx => ?_⟩
    obtain ⟨f, z, hz, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨f, g z, (hg.mapsTo g.injective).2 hz, (hφh f z hz).symm⟩
  have hDK : Disjoint D K := disjoint_iUnion_left.2 fun f =>
    disjoint_left.2 fun x hx => (hhW f hx).2
  have hq : (⟨1 / 2, 0⟩ : ℂ) ∈ unitSquare := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hseg : ∀ {m : ℂ}, m ∈ openUnitSquare → segment ℝ m ⟨1 / 2, 0⟩ ⊆ unitSquare := fun h =>
    isPiece_unitSquare.convex.segment_subset (openUnitSquare_subset h) hq
  -- a trimmed graph
  have key : ∀ {G₁ : ColouredGraph C σ univ},
      IsMarkedGraph (range Δ.point) (slantArc Δ) Y G₁.toGraphData →
      G₁.support \ K ⊆ G.support → ∃ H : ColouredGraph C σ (range Δ.point)ᶜ,
        H.toGraphData = mapData φ G₁.toGraphData ∧ IsTrimmed Δ Φ D G₁ H := by
    intro G₁ hG₁ hsupp
    have hG₁D : ∀ y ∈ G₁.support, y ∈ D → y ∈ G.support := fun y hy hyD =>
      hsupp ⟨hy, disjoint_left.1 hDK hyD⟩
    -- the moved graph in a disc
    have hin : ∀ x ∈ φ '' G₁.support, ∀ f, x ∈ h f '' unitSquare →
        x ∈ h f '' segment ℝ ⟨1 / 2, 1 / 4⟩ ⟨1 / 2, 0⟩ := by
      rintro _ ⟨y, hy, rfl⟩ f ⟨z, hz, hzy⟩
      have hz' := (hg'.mapsTo g.symm.injective).2 hz
      have e := hφh f _ hz'
      rw [g.apply_symm_apply, hzy, φ.injective.eq_iff] at e
      have hyf : y ∈ h f '' unitSquare := e ▸ mem_image_of_mem _ hz'
      obtain ⟨w, hw, hwy⟩ := (hleg f).subset ⟨hG₁D y hy (mem_iUnion.2 ⟨f, hyf⟩), hyf⟩
      refine ⟨z, ?_, hzy⟩
      have hwz := (hd f).injOn (hseg squareCentre_mem hw) hz' (hwy.trans e.symm)
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
      obtain rfl : a = 1 - b := by linarith
      rw [← g.apply_symm_apply z, ← hwz, hray b ⟨hb, by linarith⟩ _ ⟨hq, fun h => h.2.1.ne rfl⟩]
      exact ⟨1 - b, b, ha, hb, hab, rfl⟩
    have harc : ∀ x ∈ φ '' G₁.support, x ∈ D → ∃ f : Φ, ∃ t ∈ Ico (0 : ℝ) 1,
        slantArc Δ f t = x := by
      intro x hx hxD
      obtain ⟨f, hf⟩ := mem_iUnion.1 hxD
      refine ⟨f, hsub f (hleg f ▸ image_mono ?_ (hin x hx f hf))⟩
      refine (convex_segment _ _).segment_subset ?_ (right_mem_segment ℝ _ _)
      exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        apply Complex.ext <;> simp <;> norm_num⟩
    have hoff : Disjoint (φ '' G₁.support) (range Δ.point) := disjoint_left.2 fun x hx hxP => by
      have hxD : x ∈ D := by
        by_contra hxD
        obtain ⟨y, hy, rfl⟩ := hx
        rw [hfix y (mt (hkeep y).2 hxD)] at hxP hxD
        obtain ⟨f, rfl⟩ := hG₁.mem_range y hxP hy
        exact hxD (mem_iUnion.2 ⟨f, hhc f ▸ mem_image_of_mem _ (openUnitSquare_subset
          squareCentre_mem)⟩)
      obtain ⟨f, hf⟩ := mem_iUnion.1 hxD
      obtain ⟨w, hw, hwx⟩ := hin x hx f hf
      rw [(hd f).injOn (hseg hm hw) (openUnitSquare_subset squareCentre_mem)
        (hwx.trans ((hWP f x hxP (hhW f hf).1).trans (hhc f).symm))] at hw
      obtain ⟨a, b, ha, hb, hab, e⟩ := hw
      have := congrArg Complex.im e
      simp at this
      linarith
    rw [← support_mapData] at hoff
    obtain ⟨H, hH⟩ := exists_graph_compl (mapGraph hφ (mapsTo_univ φ univ) G₁) hP hoff
    refine ⟨H, hH, hH ▸ agreeOutside_mapData G₁ hDcl hfix hkeep, fun x hxD hx => ?_,
      fun x hxD hx => ?_⟩
    · obtain ⟨f, hf⟩ := mem_iUnion.1 hxD
      exact ⟨f, hsub f ⟨hG₁D x hx hxD, hf⟩⟩
    · rw [hH, support_mapData] at hx
      exact harc x hx hxD
  obtain ⟨H, hH, hGH⟩ := key hG fun _ hx => hx.1
  obtain ⟨H', hH', hGH'⟩ := key hG' (support_sdiff_subset hK ha.2)
  refine ⟨D, hDcl, hDK, H, H', hGH, hGH', fun K₁ hK₁ ha₁ => ?_⟩
  rw [hH, hH']
  have := AgreeOutside.mapData (φ := φ) ha₁
  rwa [show φ '' K₁ = K₁ from (image_congr fun x hx =>
    hfix x (disjoint_right.1 hDK (hK₁ hx))).trans (image_id' K₁)] at this

end BordismPresentation.StringNets
