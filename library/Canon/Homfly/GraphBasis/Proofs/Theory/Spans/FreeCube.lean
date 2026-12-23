/-
A loop put in a free cube of a component of a decorated cobordism.
-/
import Canon.Homfly.GraphBasis.Proofs.Manifold.GraphMaps
import Canon.Homfly.GraphBasis.Proofs.Manifold.LoopGraph
import Canon.Lemmas.CGP.VoidGluing
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.OrientationAtlas
import Canon.Lemmas.Manifold.MorseGeneric
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Lemmas.RibbonGraph.SupportComplement
import Mathlib.Analysis.Convex.PathConnected

/-!
# A loop in a free cube

Every component of a decorated cobordism contains, inside and off the graph, the cube of a
positive chart.  The graph with a loop drawn in that cube is again a graph, and the two form a
cube family of the empty row and of the loop.

## Main results

* `SkeinStructure.GraphBasis.exists_freeChart`: a positive chart off the graph in a component.
* `SkeinStructure.GraphBasis.exists_loopInsertion`: the graph with a loop there.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set Function Filter
open DGGPR.Spanning (column columnFigure isCompact_column IsCubeFamily)

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

/-- The exchange of the first two coordinates of space. -/
private def spaceSwap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.2.1, p.1, p.2.2)

/-- The exchange of two coordinates reverses the orientation of space. -/
private theorem spaceSwap_preservesAt_neg (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) spaceSwap p := by
  let X : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let Y : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let Z : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have h : HasFDerivAt spaceSwap (Y.prod (X.prod Z)) p := (Y.prod (X.prod Z)).hasFDerivAt
  refine (Manifold.Orientation.preservesAt_or_neg _ _ ?_).resolve_left
    (not_preservesAt_space_of_det3_neg ?_)
  · rw [mfderiv_eq_fderiv, h.fderiv]
    exact (show Function.Involutive spaceSwap from fun _ => rfl).bijective
  · rw [h.fderiv]
    simp [det3, X, Y, Z]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}

/-- An open set of inner points is not covered by the points of a graph. -/
theorem exists_notMem_support (T : CobordismGraph (S := S) (S' := S') W) {O : Set W.carrier}
    (hO : IsOpen O) (hne : O.Nonempty) (hint : ∀ x ∈ O, (𝓡∂ (2 + 1)).IsInteriorPoint x) :
    ∃ x ∈ O, x ∉ T.support := by
  by_contra! hall
  have hend : ∀ y, W.boundaryMap y ∉ O := fun y hy =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint _ hy)
      (show W.boundaryMap y ∈ (𝓡∂ (2 + 1)).boundary W.carrier by
        rw [← W.range_boundaryMap]; exact ⟨y, rfl⟩)
  have hchart : ∀ x ∈ O, ∃ h, ∃ q ∈ T.diagram.support ∩ openCube, T.chart h q = x := by
    intro x hx
    rcases hall x hx with (h | ⟨y, -, rfl⟩) | ⟨y, -, rfl⟩
    · obtain ⟨h, q, hq, e⟩ := mem_iUnion.1 h
      exact ⟨h, q, hq, e⟩
    · exact absurd hx (hend (Sum.inl y))
    · exact absurd hx (hend (Sum.inr y))
  obtain ⟨x, hx⟩ := hne
  obtain ⟨h, q, hq, rfl⟩ := hchart x hx
  obtain ⟨q', ⟨hqN, hqO⟩, hq'⟩ := T.diagram.dense_compl_support.inter_open_nonempty _
    ((T.contMDiffOn_chart h).continuousOn.isOpen_inter_preimage T.isOpen_nhd hO)
    ⟨q, T.support_subset_nhd hq, hx⟩ |>.imp fun q' hq' => (⟨hq'.1, hq'.2⟩ : _ ∧ _)
  obtain ⟨h', q'', hq'', e⟩ := hchart _ hqO
  exact hq' (T.injOn_chart h (T.support_subset_nhd hq'') hqN e ▸ hq''.1)

/-- **A free chart.** Every component contains the image of a positive chart about the column that
takes values inside and off the graph. -/
theorem exists_freeChart (T : CobordismGraph (S := S) (S' := S') W) (x : W.carrier) :
    ∃ (φ : ℝ × ℝ × ℝ → W.carrier) (U : Set (ℝ × ℝ × ℝ)), IsOpen U ∧ column ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ U ∧ InjOn φ U ∧
      (∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        W.orientation φ p) ∧
      ∀ p ∈ U, φ p ∈ connectedComponent x ∧ (𝓡∂ (2 + 1)).IsInteriorPoint (φ p) ∧
        φ p ∉ T.support := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) W.carrier
  obtain ⟨Ω, hΩ, ⟨y₁, hy₁⟩, hΩt, hΩm⟩ := (𝓡∂ (2 + 1)).exists_isOpen_symm_mem_interior x
    (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
  set e := extChartAt (𝓡∂ (2 + 1)) x
  have hΩi : Ω ⊆ interior e.target := interior_maximal hΩt hΩ
  have hOopen : IsOpen (e.symm '' Ω) := Manifold.isOpen_extChartAt_symm_image x hΩi hΩ
  obtain ⟨_, ⟨y₀, hy₀, rfl⟩, hy₀T⟩ := exists_notMem_support T hOopen
    ⟨_, y₁, hy₁, rfl⟩ fun z ⟨y, hy, e⟩ => e ▸ (hΩm y hy).2
  have hopen : IsOpen (Ω ∩ e.symm ⁻¹' T.supportᶜ) :=
    ((Manifold.continuousOn_extChartAt_symm_interior x).mono hΩi).isOpen_inter_preimage hΩ
      T.isClosed_support.isOpen_compl
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen y₀ ⟨hy₀, hy₀T⟩
  let L : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    spaceCoord.toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin 3) ℝ).symm
  set ε : ℝ := r / (‖(L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)))‖ * 4 + 1) with hεdef
  have hε : 0 < ε := by positivity
  let g : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin (2 + 1)) := fun p => y₀ + ε • L p
  have hg : ∀ p ∈ Metric.ball (0 : ℝ × ℝ × ℝ) 4, g p ∈ Metric.ball y₀ r := by
    intro p hp
    rw [mem_ball_zero_iff] at hp
    rw [mem_ball_iff_norm, show g p - y₀ = ε • L p by simp [g], norm_smul,
      Real.norm_of_nonneg hε.le, hεdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have h1 := (L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))).le_opNorm p
    have h2 : ‖L p‖ < ‖(L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)))‖ * 4 + 1 := by
      refine lt_of_le_of_lt h1 (lt_add_of_le_of_pos (mul_le_mul_of_nonneg_left hp.le ?_) one_pos)
      positivity
    exact mul_lt_mul_of_pos_left h2 hr
  let φ₀ : ℝ × ℝ × ℝ → W.carrier := e.symm ∘ g
  have hmem : ∀ p ∈ Metric.ball (0 : ℝ × ℝ × ℝ) 4, φ₀ p ∈ connectedComponent x ∧
      (𝓡∂ (2 + 1)).IsInteriorPoint (φ₀ p) ∧ φ₀ p ∉ T.support := fun p hp =>
    have h := hball (hg p hp)
    ⟨(hΩm _ h.1).1, (hΩm _ h.1).2, h.2⟩
  have hld : ∀ p ∈ Metric.ball (0 : ℝ × ℝ × ℝ) 4,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ₀ p := by
    intro p hp
    have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) (𝓡∂ (2 + 1)) ∞ e.symm
        (g p) :=
      Manifold.isLocalDiffeomorphAt_extChartAt_symm x (hΩi (hball (hg p hp)).1)
    let G : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1)))⟯
        EuclideanSpace ℝ (Fin (2 + 1)) :=
      { toFun := g
        invFun := fun q => L.symm (ε⁻¹ • (q - y₀))
        left_inv := fun p => by simp [g, smul_smul, hε.ne']
        right_inv := fun q => by simp [g, smul_smul, hε.ne']
        contMDiff_toFun := (show ContDiff ℝ ∞ g by fun_prop).contMDiff
        contMDiff_invFun := (show ContDiff ℝ ∞ fun q => L.symm (ε⁻¹ • (q - y₀)) by
          fun_prop).contMDiff }
    exact IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) W.carrier (G.isLocalDiffeomorph p) h2
  have hinj : InjOn φ₀ (Metric.ball 0 4) := fun p hp q hq h => by
    have := e.symm.injOn (hΩt (hball (hg p hp)).1) (hΩt (hball (hg q hq)).1) h
    simpa [g, hε.ne'] using this
  have hcol : column ⊆ Metric.ball (0 : ℝ × ℝ × ℝ) 4 := fun p hp => by
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hp
    simp only [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, max_lt_iff, abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) W.orientation
    (f := φ₀) (n := ∞) (by simp) (convex_ball (0 : ℝ × ℝ × ℝ) 4).isPreconnected hld with hpos | hneg
  · exact ⟨φ₀, _, Metric.isOpen_ball, hcol, fun p hp => (hld p hp).contMDiffAt.contMDiffWithinAt,
      hinj, hpos, hmem⟩
  have hsw : ∀ p ∈ Metric.ball (0 : ℝ × ℝ × ℝ) 4, spaceSwap p ∈ Metric.ball (0 : ℝ × ℝ × ℝ) 4 :=
    fun p hp => by
      simp only [mem_ball_zero_iff, spaceSwap, Prod.norm_def, max_lt_iff] at hp ⊢
      tauto
  have hswd : ContDiff ℝ ∞ spaceSwap := by unfold spaceSwap; fun_prop
  exact ⟨φ₀ ∘ spaceSwap, _, Metric.isOpen_ball, hcol,
    fun p hp =>
      ((hld _ (hsw p hp)).contMDiffAt.comp p hswd.contMDiff.contMDiffAt).contMDiffWithinAt,
    fun p hp q hq h => by
      simpa [spaceSwap, Prod.ext_iff, and_left_comm] using hinj (hsw p hp) (hsw q hq) h,
    fun p hp => (hneg _ (hsw p hp)).of_neg_right.comp (spaceSwap_preservesAt_neg p)
      ((hld _ (hsw p hp)).mdifferentiableAt (by simp))
      (hswd.contMDiff.mdifferentiableAt (by simp)),
    fun p hp => hmem _ (hsw p hp)⟩

/-- **A loop inserted.** In the component of every point a loop of colour `A` can be drawn off the
graph: the cobordism with and without it is a cube family of the loop and the empty row. -/
theorem exists_loopInsertion (W : DecoratedCobordism S S') (A : C) (x : W.toBordismB.carrier) :
    ∃ G : CobordismGraph (S := S) (S' := S') W.toBordismB,
      W.graph.figure.1 ⊆ G.figure.1 ∧
      (∃ z ∈ G.figure.1, z.1 ∈ connectedComponent x ∧ z.2.2.2 = A) ∧
      IsCubeFamily ![W, ⟨W.toBordismB, G, W.weight⟩]
        ![RibbonDiagramB.id FreeMonoidalCategory.unit, loopExpr A] := by
  obtain ⟨φ, U, hU, hcol, hφ, hφi, hφo, hmem⟩ := exists_freeChart W.graph x
  have hcube : openCube ⊆ column := fun p ⟨⟨h1, h2⟩, h3⟩ =>
    ⟨⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2⟩, by linarith [h3.1], by linarith [h3.2]⟩
  have hAc : IsClosed (φ '' column) :=
    (isCompact_column.image_of_continuousOn (hφ.continuousOn.mono hcol)).isClosed
  obtain ⟨T', hT', hoff⟩ := exists_chart_notMem W.graph hAc
    (fun z ⟨p, hp, e⟩ => e ▸ (hmem p (hcol hp)).2.1)
    (disjoint_right.2 fun z ⟨p, hp, e⟩ => e ▸ (hmem p (hcol hp)).2.2)
  obtain ⟨L, hL, hLc⟩ := exists_loopGraph (S := S) (S' := S') (W := W.toBordismB) A
    (hφ.mono (hcube.trans hcol)) (hφi.mono (hcube.trans hcol))
    fun p hp => hφo p (hcol (hcube hp))
  obtain ⟨G, hG1, hG2⟩ := T'.exists_union L fun h₁ h₂ a ha b hb e =>
    hoff h₁ a ha (e ▸ image_mono hcube (hLc h₂ b hb))
  rw [hT', hL] at hG1 hG2
  refine ⟨G, hG1 ▸ subset_union_left, ?_, ?_⟩
  · obtain ⟨w, hw, hwA⟩ : ∃ w ∈ (loopExpr A).figure.1, w.2.2.2 = A := by
      refine ⟨((1 / 2, 1 / 4, (3 / 8 : ℝ)), (0, 0, 1), (1, 0, 0), A),
        ((mem_loopExpr_middle A).2 ⟨3 / 8, ⟨by norm_num, by norm_num⟩, 1, one_pos, 1, one_pos, 0,
          Or.inl rfl⟩).1, rfl⟩
    exact ⟨_, hG1.ge (Or.inr (mem_image_of_mem _ hw)),
      (hmem _ (hcol (hcube (loopExpr_mem_openCube A hw)))).1, hwA⟩
  refine ⟨W.toBordismB, φ, U, W.graph.figure, W.weight, hU, hcol, hφ, hφi, hφo,
    fun z hz ⟨p, hp, e⟩ => (hmem p (hcol (DGGPR.Spanning.columnSlab_subset_column hp))).2.2
      (e ▸ (W.graph.fst_mem_of_mem_figure hz).1), fun w hw q ⟨p, hp, e⟩ =>
        (hmem p (hcol hp)).2.2 (e ▸ ?_), fun i => ?_⟩
  · refine Or.inl (Or.inl ?_)
    rw [W.graph.iUnion_chart_image_support_eq]
    exact Or.inr (mem_iUnion₂.2 ⟨w, hw, q, rfl⟩)
  fin_cases i
  all_goals refine ⟨Diffeomorph.refl _ W.toBordismB.carrier ∞, CGP.isBordismEquiv_refl _, rfl, ?_⟩
  · show W.graph.figure.map id =
      _ ⊔ Figure.image _ φ (columnFigure (RibbonDiagramB.id FreeMonoidalCategory.unit))
    rw [BordismFigure.map_id_eq, columnFigure_id_unit]
    simp [Figure.image]
    exact Prod.mk_le_mk.2 ⟨empty_subset _, empty_subset _⟩
  · show G.figure.map id = _ ⊔ Figure.image _ φ (columnFigure (loopExpr A))
    rw [BordismFigure.map_id_eq, columnFigure_loopExpr]
    exact Prod.ext hG1 hG2

end SkeinStructure.GraphBasis

end
