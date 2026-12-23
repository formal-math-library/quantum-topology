/-
Every graph of a spine handlebody is drawn in the drawing space, up to a number.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.Drawable
import Canon.Homfly.GraphBasis.Proofs.Spanning.Reading
import Canon.Homfly.GraphBasis.Proofs.Spanning.Upright
import Canon.Homfly.GraphBasis.Proofs.Spanning.Weight
import Canon.Homfly.GraphBasis.Proofs.Spine.Handlebody
import Canon.Lemmas.DGGPR.PlainCobordism

/-!
# Graphs of a spine handlebody drawn in its drawing space

A graph in the manifold of a spine handlebody is compressed into a neighbourhood of the spine,
read in the chart of the spine and its squares are set upright.  So the vector of any filling
with this manifold is a multiple of that of a drawing in a given open part of the drawing space
that holds the spine and reaches the marked points.

## Main results

* `SkeinStructure.GraphBasis.IsLocalTheory.exists_drawnFilling_smul`: the transfer.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory DGGPR DGGPR.Gluing RibbonGraphB Set Filter Function
  Manifold
open CGP (nearLevel mem_nearLevel_iff)

noncomputable section

universe w v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C}

/-- A set that holds the inner points of the spine and reaches the marked points gives a
neighbourhood of the spine whose inner points are in the image of the set. -/
theorem exists_spineNhd (M : DecoratedCobordism DecoratedSurface.empty S)
    (hG : M.graph.nhd.Nonempty) {V : Set (ℝ × ℝ × ℝ)} (hV : IsOpen V) (hVD : V ⊆ drawingSpace M)
    (hsupp : M.graph.diagram.support ∩ openCube ⊆ V)
    (hend : ∀ a ∈ M.graph.top.pts, ∃ (Q : Set (ℝ × ℝ)) (δ : ℝ), IsOpen Q ∧ a.1 ∈ Q ∧ 0 < δ ∧
      ∀ q ∈ Q, ∀ z ∈ Ioo (1 - δ) 1, (q.1, q.2, z) ∈ V) :
    ∃ U : Set M.toBordismB.carrier, IsOpen U ∧ M.graph.support ⊆ U ∧
      ∀ x ∈ U, (∀ y, x ≠ M.toBordismB.outCollar (halfLineMk 0, y)) →
        x ∈ M.graph.chart hG '' V := by
  set c := M.toBordismB.outCollar
  obtain ⟨ε, -, a, ha, -, -, hgerm, -⟩ := exists_topGerms M.graph
  choose hn G hgood using hgerm
  choose Q δ hQ haQ hδ hQV using fun i => hend (a i) (ha ▸ mem_range_self i)
  have hz₁ : ∀ i, ∃ z₁ ∈ nearLevel true (G i).width, 1 - δ i < z₁ := fun i => by
    obtain ⟨z₂, hz₂, -⟩ := (G i).height_small 1 one_pos
    obtain ⟨h0, h1, h2⟩ := nearLevel_true.1 hz₂
    refine ⟨max z₂ (1 - δ i / 2), nearLevel_true.2 ⟨lt_max_of_lt_left h0,
      max_lt h1 (by linarith [hδ i]), lt_max_of_lt_left h2⟩,
      lt_max_of_lt_right (by linarith [hδ i])⟩
  choose z₁ hz₁ hzδ using hz₁
  let tube : ↥S.marks → Set M.toBordismB.carrier := fun i =>
    c '' {q | halfLineCoord q.1 < (G i).height (z₁ i) ∧
      q.2 ∈ interior ((G i).map '' ((G i).dom ∩ Q i))}
  have hloc : ∀ v ∈ V, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (M.graph.chart hG) v := fun v hv =>
    (DGGPR.isLocalDiffeomorphAt_chart M.graph.isOpen_nhd (M.graph.contMDiffOn_chart hG)
      (M.graph.preservesAt_chart hG) (hVD hv).1).1
  refine ⟨M.graph.chart hG '' V ∪ ⋃ i, tube i,
    (Manifold.isOpen_image_of_isLocalDiffeomorphAt hV hloc).union (isOpen_iUnion fun i => ?_),
    ?_, ?_⟩
  · exact M.toBordismB.isLocalDiffeomorph_outCollar.isLocalHomeomorph.isOpenMap _
      (((isOpen_gt' ((G i).height (z₁ i))).preimage
        (continuous_halfLineCoord.comp continuous_fst)).inter
        (isOpen_interior.preimage continuous_snd))
  · rintro x ((hx | ⟨y, ⟨p, hp, rfl⟩, rfl⟩) | ⟨y, ⟨p, hp, rfl⟩, rfl⟩)
    · obtain ⟨_, z, hz, rfl⟩ := mem_iUnion.1 hx
      exact Or.inl ⟨z, hsupp hz, rfl⟩
    · exact hp.elim
    · refine Or.inr (mem_iUnion.2 ⟨⟨p, hp⟩, (halfLineMk 0, p.pt), ⟨?_, ?_⟩, rfl⟩)
      · show halfLineCoord (halfLineMk 0) < _
        rw [halfLineCoord_mk_of_nonneg le_rfl]
        exact (G ⟨p, hp⟩).height_pos _ (hz₁ _)
      · set i : ↥S.marks := ⟨p, hp⟩
        have hl : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (G i).map (a i).1 :=
          isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
            (by
              filter_upwards [(G i).isOpen_dom.mem_nhds (G i).mem_dom] with q hq using
                (G i).contMDiffOn_map.contMDiffAt ((G i).isOpen_dom.mem_nhds hq))
            (G i).bijective_map
        obtain ⟨Φ, hΦ, heq⟩ := hl
        show p.pt ∈ interior _
        rw [mem_interior_iff_mem_nhds, show p.pt = (G i).map (a i).1 from (G i).map_eq.symm, heq hΦ]
        refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
          ((Φ.open_source.inter ((G i).isOpen_dom.inter (hQ i)))) inter_subset_left).mem_nhds
          ⟨_, ⟨hΦ, (G i).mem_dom, haQ i⟩, rfl⟩) ?_
        rintro _ ⟨q, ⟨hq, hq'⟩, rfl⟩
        exact ⟨q, hq', heq hq⟩
  · rintro x (hx | hx) hne
    · exact hx
    · obtain ⟨i, ⟨u, y⟩, ⟨hu, hy⟩, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨q, ⟨hq, hqQ⟩, rfl⟩ := interior_subset hy
      have h0 : 0 < halfLineCoord u := (halfLineCoord_nonneg u).lt_of_ne fun h0 => hne ((G i).map q)
        (by rw [h0, halfLineMk_coord])
      obtain ⟨z, hz, e⟩ := (G i).exists_height_eq (hz₁ i) h0 hu.le
      have hanti : StrictAntiOn (G i).height (nearLevel true (G i).width) :=
        strictAntiOn_of_deriv_neg (CGP.convex_nearLevel _ _)
          (G i).contDiffOn_height.continuousOn fun z hz => by
            have := (G i).height_deriv z (interior_subset hz)
            simp only [outward, if_true, one_mul] at this
            linarith
      have hlt : z₁ i < z := lt_of_not_ge fun hle =>
        ((hanti.antitoneOn hz (hz₁ i) hle).trans_lt (e ▸ hu)).false
      refine ⟨_, hQV i q hqQ z ⟨(hzδ i).trans hlt, (nearLevel_true.1 hz).2.1⟩, ?_⟩
      rw [((G i).product q hq z hz).2, e, halfLineMk_coord]

variable {k : Type w} [Field k] [BraidedCategory C] [Preadditive C] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}

/-- **The transfer.** The vector of a filling with the manifold of a spine handlebody is a
multiple of that of a drawing in a given part of the drawing space that holds the spine and
reaches the marked points. -/
theorem IsLocalTheory.exists_drawnFilling_smul (hT : IsLocalTheory θ obj map μ u)
    {M : DecoratedCobordism DecoratedSurface.empty S} (hM : M.graph.IsSpine)
    (T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) M.toBordismB) (n : ℤ)
    {V : Set (ℝ × ℝ × ℝ)} (hV : IsOpen V) (hVD : V ⊆ drawingSpace M)
    (hsupp : M.graph.diagram.support ∩ openCube ⊆ V)
    (hend : ∀ a ∈ M.graph.top.pts, ∃ (Q : Set (ℝ × ℝ)) (δ : ℝ), IsOpen Q ∧ a.1 ∈ Q ∧ 0 < δ ∧
      ∀ q ∈ Q, ∀ z ∈ Ioo (1 - δ) 1, (q.1, q.2, z) ∈ V) :
    ∃ (D : Diagram M.graph.bottom M.graph.top) (hD : D.support ∩ openCube ⊆ M.graph.nhd),
      D.support ∩ openCube ⊆ V ∧ ∃ c : k,
        fillingVector map u (⟨M.toBordismB, T, n⟩ : DecoratedCobordism DecoratedSurface.empty S) =
          c • fillingVector map u (drawnFilling M D hD) := by
  suffices h : ∃ (D : Diagram M.graph.bottom M.graph.top)
      (hD : D.support ∩ openCube ⊆ M.graph.nhd), D.support ∩ openCube ⊆ V ∧
      fillingVector map u
          (⟨M.toBordismB, T, M.weight⟩ : DecoratedCobordism DecoratedSurface.empty S) =
        fillingVector map u (drawnFilling M D hD) by
    obtain ⟨D, hD, hDV, e⟩ := h
    obtain ⟨c, hc⟩ := hT.exists_fillingVector_weight M.toBordismB T M.weight n
    exact ⟨D, hD, hDV, c, hc.trans (by rw [e])⟩
  -- a neighbourhood of the spine
  obtain ⟨U, hU, hGU, hUV⟩ : ∃ U : Set M.toBordismB.carrier, IsOpen U ∧ M.graph.support ⊆ U ∧
      ∀ x ∈ U, (∀ y, x ≠ M.toBordismB.outCollar (halfLineMk 0, y)) →
        ∃ hG : M.graph.nhd.Nonempty, x ∈ M.graph.chart hG '' V := by
    by_cases hG : M.graph.nhd.Nonempty
    · obtain ⟨U, h1, h2, h3⟩ := exists_spineNhd M hG hV hVD hsupp hend
      exact ⟨U, h1, h2, fun x hx hne => ⟨hG, h3 x hx hne⟩⟩
    · refine ⟨∅, isOpen_empty, ?_, fun x hx => hx.elim⟩
      rintro x ((hx | ⟨y, ⟨p, hp, -⟩, -⟩) | ⟨y, ⟨p, hp, -⟩, -⟩)
      · exact absurd (mem_iUnion.1 hx).1 hG
      · exact hp.elim
      · obtain ⟨_, -, h, -⟩ := M.graph.marks_top p hp
        exact absurd h hG
  -- the compressed graph
  obtain ⟨ε, hε, hst⟩ := T.exists_isStraightBelow_outCollar
  obtain ⟨ψ, K, hK, hKi, hfix, hor, hψU⟩ := IsSpine.exists_compression hM hU hGU hε
    (L := T.support) fun q hq hmem => (hst.1 q hq).1 hmem
  have hψ : CGP.IsBordismEquiv M.toBordismB M.toBordismB ψ :=
    DGGPR.isBordismEquiv_of_eq_off ψ hor hK (fun x hx => (hKi hx).1) hfix
  rw [hT.fillingVector_congr (DecoratedCobordism.isDiffeomorphic_map
    (⟨M.toBordismB, T, M.weight⟩ : DecoratedCobordism DecoratedSurface.empty S) ψ hψ)]
  set T' := T.map ψ hψ
  have hin : ∀ h, ∀ x ∈ T'.diagram.support ∩ openCube,
      ∃ hG : M.graph.nhd.Nonempty, T'.chart h x ∈ M.graph.chart hG '' V := fun h x hx =>
    hUV _ (hψU (T.support_map ψ hψ ▸ Or.inl (Or.inl (mem_iUnion.2 ⟨h, x, hx, rfl⟩))))
      fun y => T'.chart_ne_outEnd h (T'.support_subset_nhd hx) y
  by_cases hG : M.graph.nhd.Nonempty
  swap
  · -- nothing to draw
    refine ⟨M.graph.diagram, M.graph.support_subset_nhd, hsupp, hT.fillingVector_congr
      ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, ?_, rfl⟩⟩
    show T'.figure.map id = M.graph.figure
    rw [BordismFigure.map_id_eq, figure_eq_empty M.graph hG]
    refine Prod.ext (eq_empty_of_forall_notMem fun z hz => ?_)
      (eq_empty_of_forall_notMem fun z hz => ?_)
    · obtain ⟨h, w, hw, hc, -⟩ := (T'.mem_figure_fst_iff z).1 hz
      exact hG (hin h w.1 ⟨T'.diagram.fst_mem_support_of_mem_figure hw, hc⟩).1
    · obtain ⟨h, w, ⟨c, rfl⟩, -⟩ := (T'.mem_figure_snd_iff z).1 hz
      exact hG (hin h (T'.diagram.plaque c ((0 : ℝ), (0 : ℝ))) ⟨T'.diagram.plaque_mem_support c
        ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩, T'.diagram.plaque_mem_openCube c
          ((0 : ℝ), (0 : ℝ)) ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩⟩).1
  set χ := M.graph.chart hG
  have hbot : ∀ G : CobordismGraph (S := DecoratedSurface.empty) (S' := S) M.toBordismB,
      ∀ a ∈ G.bottom.pts,
      False := fun G a ha => (bottom_pts_eq_empty G ▸ ha : a ∈ (∅ : Set _))
  -- the map of space
  obtain ⟨Θ, hΘ, hinj, hmem, hdet, hends, hcov, hfigΘ⟩ : ∃ Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      ContDiff ℝ ∞ Θ ∧ InjOn Θ T'.diagram.support ∧
      (∀ x ∈ T'.diagram.support, x ∈ openCube → Θ x ∈ V) ∧
      (∀ x ∈ T'.diagram.support, 0 < det3 (fderiv ℝ Θ x (1, 0, 0)) (fderiv ℝ Θ x (0, 1, 0))
        (fderiv ℝ Θ x (0, 0, 1))) ∧
      (∀ a ∈ T'.top.pts, ∃ b ∈ M.graph.top.pts, CarriesEnd Θ true a b) ∧
      (∀ b ∈ M.graph.top.pts, ∃ a ∈ T'.top.pts,
        Θ (a.1.1, a.1.2, level true) = (b.1.1, b.1.2, level true)) ∧
      T'.figure = Figure.image (𝓡∂ (2 + 1)) χ ((innerFigure T'.diagram.figure).map Θ) := by
    by_cases h : T'.nhd.Nonempty
    · exact exists_reading M.graph T' hG h hV (fun x hx => (hVD hx).1) (fun x hx => (hVD hx).2)
        hend fun x hx => (hin h x hx).2
    · have hnone : ∀ x ∈ T'.diagram.support, x ∈ openCube → False := fun x hx hc =>
        h ⟨x, T'.support_subset_nhd ⟨hx, hc⟩⟩
      refine ⟨id, contDiff_id, injOn_id _, fun x hx hc => (hnone x hx hc).elim, fun x _ => ?_,
        fun a ha => ?_, fun b hb => ?_, ?_⟩
      · rw [fderiv_id]
        norm_num [det3]
      · obtain ⟨_, -, h', -⟩ := T'.top_end a ha
        exact absurd h' h
      · obtain ⟨p, hp, -⟩ := M.graph.top_end b hb
        obtain ⟨_, -, h', -⟩ := T'.marks_top p hp
        exact absurd h' h
      · rw [figure_eq_empty T' h]
        refine Prod.ext (eq_empty_of_forall_notMem ?_).symm (eq_empty_of_forall_notMem ?_).symm
        · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          exact hnone _ (T'.diagram.fst_mem_support_of_mem_figure hz.1) hz.2
        · rintro _ ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, -⟩
          exact hnone (T'.diagram.plaque c ((0 : ℝ), (0 : ℝ))) (T'.diagram.plaque_mem_support c
            ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩) (T'.diagram.plaque_mem_openCube c
              ((0 : ℝ), (0 : ℝ)) ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩)
  -- squares upright
  have hΘd : Differentiable ℝ Θ := hΘ.differentiable (by simp)
  obtain ⟨g, K', hK', hK'V, hgfix, hgdet, hgup⟩ := exists_upright_diffeomorph
    (f := fun c q => Θ (T'.diagram.plaque c q)) (O := V)
    (fun c => hΘ.comp (T'.diagram.plaque_contDiff c))
    (fun c q hq x y hxy => by
      have hκ := (T'.diagram.plaque_contDiff c).differentiable (by simp) q
      rw [fderiv_comp_space (hΘd _) hκ, fderiv_comp_space (hΘd _) hκ] at hxy
      exact T'.diagram.plaque_immersion c q hq
        (injective_of_det3_pos _ (hdet _ (T'.diagram.plaque_mem_support c hq)) hxy))
    (fun c c' q hq q' hq' e => T'.diagram.plaque_injective c c' q q' hq hq'
      (hinj (T'.diagram.plaque_mem_support c hq) (T'.diagram.plaque_mem_support c' hq') e))
    hV fun c q hq => hmem _ (T'.diagram.plaque_mem_support c hq)
      (T'.diagram.plaque_mem_openCube c q hq)
  have hgd : Differentiable ℝ g := g.contMDiff.contDiff.differentiable (by simp)
  have hgS : IsSupportedIn g V := ⟨hgdet, K', hK', hK'V, hgfix⟩
  have hface : ∀ b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool,
      ((b.1.1, b.1.2, level true) : ℝ × ℝ × ℝ) ∉ openCube := fun b hb =>
    lt_irrefl (1 : ℝ) (by simpa [level] using hb.2.2)
  have hnear : ∀ b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool,
      (g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) =ᶠ[𝓝 (b.1.1, b.1.2, level true)] id := fun b =>
    eventually_of_mem (hK'.isClosed.isOpen_compl.mem_nhds fun hb => hface b (hVD (hK'V hb)).2)
      hgfix
  set Θ' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := g ∘ Θ
  have hmem' : ∀ x ∈ T'.diagram.support, x ∈ openCube → Θ' x ∈ V := fun x hx hc =>
    hgS.apply_mem_iff.2 (hmem x hx hc)
  obtain ⟨D, hD⟩ := exists_diagram_map (A' := M.graph.bottom) (B' := M.graph.top) (Θ := Θ')
    T'.diagram (g.contMDiff.contDiff.comp hΘ) (g.injective.comp_injOn hinj)
    (fun x hx hc => (hVD (hmem' x hx hc)).2)
    (fun x hx => by
      rw [fderiv_comp x (hgd _) (hΘd _)]
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
      rw [det3_map]
      exact mul_pos (hgdet _) (hdet x hx))
    hgup
    (fun top a ha => by
      cases top
      · exact (hbot T' a ha).elim
      obtain ⟨b, hb, hc⟩ := hends a ha
      refine ⟨b, hb, hc.congr ?_⟩
      have h1 := (hΘ.continuous.continuousAt (x := (a.1.1, a.1.2, level true))).eventually
        (show ∀ᶠ y in 𝓝 (Θ (a.1.1, a.1.2, level true)), g y = y by rw [hc.2.1]; exact hnear b)
      exact h1)
    (fun top b hb => by
      cases top
      · exact (hbot M.graph b hb).elim
      obtain ⟨a, ha, e⟩ := hcov b hb
      refine ⟨a, ha, ?_⟩
      show g (Θ _) = _
      rw [e]
      exact (hnear b).self_of_nhds)
  have hcube : ∀ x ∈ T'.diagram.support, Θ' x ∈ openCube → x ∈ openCube := fun x hx hc => by
    rcases DGGPR.mem_openCube_or_face T'.diagram hx with h | ⟨top, a, ha, rfl⟩
    · exact h
    cases top
    · exact (hbot T' a ha).elim
    obtain ⟨b, -, hb⟩ := hends a ha
    have e : Θ' (a.1.1, a.1.2, level true) = (b.1.1, b.1.2, level true) := by
      show g (Θ _) = _
      rw [hb.2.1]
      exact (hnear b).self_of_nhds
    exact absurd (e ▸ hc) (hface b)
  have hDV : D.support ∩ openCube ⊆ V := by
    refine CobordismGraph.support_inter_subset D ?_ ?_
    · intro z hz hc
      rw [hD] at hz
      obtain ⟨z₀, hz₀, rfl⟩ := hz
      have hs := T'.diagram.fst_mem_support_of_mem_figure hz₀
      exact hmem' _ hs (hcube _ hs hc)
    · intro w hw q
      rw [hD] at hw
      obtain ⟨_, ⟨c, rfl⟩, rfl⟩ := hw
      exact hmem' _ (T'.diagram.plaque_mem_support c q.2) (T'.diagram.plaque_mem_openCube c q q.2)
  have hinner : innerFigure D.figure = ((innerFigure T'.diagram.figure).map Θ).map g := by
    rw [Figure.map_map hΘd hgd]
    refine Prod.ext (Set.ext fun z => ?_) (by show D.figure.2 = _; rw [hD]; rfl)
    constructor
    · rintro ⟨hz, hc⟩
      rw [hD] at hz
      obtain ⟨z₀, hz₀, rfl⟩ := hz
      exact ⟨z₀, ⟨hz₀, hcube _ (T'.diagram.fst_mem_support_of_mem_figure hz₀) hc⟩, rfl⟩
    · rintro ⟨z₀, ⟨hz₀, hc⟩, rfl⟩
      exact ⟨hD ▸ mem_image_of_mem _ hz₀,
        (hVD (hmem' _ (T'.diagram.fst_mem_support_of_mem_figure hz₀) hc)).2⟩
  have hDn : D.support ∩ openCube ⊆ M.graph.nhd := fun x hx => (hVD (hDV hx)).1
  refine ⟨D, hDn, hDV, hT.fillingVector_congr ?_⟩
  -- the figures correspond
  obtain ⟨H, hH, happ, hgN, hout⟩ := exists_chartDiffeo M.graph.isOpen_nhd
    (M.graph.contMDiffOn_chart hG) (M.graph.injOn_chart hG) (M.graph.preservesAt_chart hG)
    g hgdet hK' (hK'V.trans fun x hx => (hVD hx).1) hgfix
  refine ⟨H, hH, ?_, rfl⟩
  have key := DGGPR.Spanning.map_sup_figureImage M.graph.isOpen_nhd (M.graph.contMDiffOn_chart hG)
    hgd hgN hK' (hK'V.trans fun x hx => (hVD hx).1) H happ hout (∅, ∅)
    (fun z hz => hz.elim) (fun w hw => hw.elim) ((innerFigure T'.diagram.figure).map Θ)
    (by
      rintro _ ⟨z, hz, rfl⟩
      exact (hVD (hmem _ (T'.diagram.fst_mem_support_of_mem_figure hz.1) hz.2)).1)
    (by
      rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩ q
      exact (hVD (hmem _ (T'.diagram.plaque_mem_support c q.2)
        (T'.diagram.plaque_mem_openCube c q q.2))).1)
  rw [show ((∅, ∅) : BordismFigure C M.toBordismB.carrier) = ⊥ from rfl, bot_sup_eq,
    bot_sup_eq, ← hinner]
    at key
  show T'.figure.map H = (M.graph.redraw D hDn).figure
  rw [figure_eq_image_innerFigure (M.graph.redraw D hDn) hG, hfigΘ]
  exact key

end SkeinStructure.GraphBasis

end
