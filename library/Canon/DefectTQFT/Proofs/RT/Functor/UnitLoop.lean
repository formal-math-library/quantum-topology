/-
Inserting a small loop coloured by the unit into a decorated cobordism.
-/
import Canon.DGGPR.Proofs.Local.UnionInBordism
import Canon.DGGPR.Proofs.LawsHold.SupportClosed
import Canon.DefectTQFT.Proofs.RT.Functor.LocalEquivalence
import Canon.DefectTQFT.Proofs.RT.Functor.LoopChart
import Canon.DefectTQFT.Proofs.RT.Functor.RestrictNhd
import Canon.Lemmas.CGP.VoidGluing
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.RibbonDiagram.Colours
import Canon.Lemmas.RibbonDiagram.RowDuality
import Canon.Lemmas.RibbonDiagram.UnknotLoop.Isotopy

/-!
# A small loop coloured by the unit

Near an inner point outside the graph, a decorated cobordism can get a small unknot coloured by
the unit object, without change of local equivalence.

## Main results

* `DefectTQFT.exists_unitLoop`: the cobordism with the loop.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR DGGPR.Spanning

noncomputable section

universe v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A figure without points and coupons has empty images. -/
private theorem image_empty_figure {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (χ : ℝ × ℝ × ℝ → X) :
    RibbonGraphB.Figure.image (C := C) (𝓡∂ (2 + 1)) χ (∅, ∅) = (∅, ∅) :=
  Prod.ext (Set.image_empty _) (eq_empty_of_forall_notMem fun _ hw => hw.elim fun _ h => h.1.elim)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The empty row has an empty cylinder. -/
private theorem cylinder_unit :
    (RibbonDiagramB.boundary (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))
      ).cylinder.1 = (∅ : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)) :=
  eq_empty_of_forall_notMem fun _ hz => by
    obtain ⟨a, ha, -⟩ := hz
    exact ha

/-- The column figure of an expression between two empty rows is its figure in the slab. -/
private theorem columnFigure_unit
    (E : RibbonDiagramB C (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))
      FreeMonoidalCategory.unit) :
    columnFigure E = ({z ∈ E.figure.1 | z.1 ∈ columnSlab}, E.figure.2) := by
  have h (a : ℝ) : ((RibbonDiagramB.boundary
      (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).cylinder.map (shift a)).1 = ∅ :=
    (congrArg (Set.image _) cylinder_unit).trans (Set.image_empty _)
  rw [columnFigure, h, h, empty_union, union_empty]

variable [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S T : DecoratedSurface C}

/-- The closure of a strand coloured by the unit has the value of the empty expression. -/
theorem eval_closure_unit (hθ : TensorCat.IsRibbon θ) :
    RibbonDiagramB.eval θ (RibbonDiagramB.id
      (FreeMonoidalCategory.of ((𝟙_ C), true) : FreeMonoidalCategory (C × Bool))).closure =
      RibbonDiagramB.eval θ (RibbonDiagramB.id
        (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))) := by
  rw [RibbonDiagramB.eval_closure_row hθ, RibbonDiagramB.eval_id, RibbonDiagramB.eval_id]
  exact TensorCat.ribbonDim_unit θ hθ.1.app_unit

/-- **A unit loop.** A cobordism with an inner point outside its graph is locally equivalent to
one that has, on the same bordism, all its points and coupons and a point coloured by the unit in
the component of that point. -/
theorem exists_unitLoop (hθ : TensorCat.IsRibbon θ) (M : DecoratedCobordism S T)
    {x : M.toBordismB.carrier} (hx : (𝓡∂ (2 + 1)).IsInteriorPoint x)
    (hxM : x ∉ M.graph.support) :
    ∃ G : CobordismGraph (S := S) (S' := T) M.toBordismB,
      LocallyEquivalent θ M ⟨M.toBordismB, G, M.weight⟩ ∧
      M.graph.figure.1 ⊆ G.figure.1 ∧
      ∃ z ∈ G.figure.1, z.1 ∈ connectedComponent x ∧ z.2.2.2 = 𝟙_ C := by
  have : LocallyConnectedSpace M.toBordismB.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) M.toBordismB.carrier
  set V := M.graph.supportᶜ ∩ (range M.toBordismB.inEnd ∪ range M.toBordismB.outEnd)ᶜ ∩ connectedComponent x with hV
  have hxV : x ∈ V := by
    refine ⟨⟨hxM, ?_⟩, mem_connectedComponent⟩
    intro h
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hx ?_
    change x ∈ (𝓡∂ (2 + 1)).boundary M.toBordismB.carrier
    rw [M.toBordismB.boundary_eq]
    rcases h with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨(Manifold.halfLineMk 0, y), (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩
    · exact Or.inr ⟨(Manifold.halfLineMk 0, y), (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩
  have hVo : IsOpen V :=
    ((M.graph.isClosed_support.isOpen_compl.inter ((isCompact_range M.toBordismB.inEnd.continuous).union
      (isCompact_range M.toBordismB.outEnd.continuous)).isClosed.isOpen_compl).inter
        isOpen_connectedComponent)
  obtain ⟨χ, U, hU, hcol, hχ, hinj, hmaps, hpos⟩ :=
    exists_column_chart M.toBordismB.orientation hx hVo hxV
  set K := χ '' column with hK
  have hKc : IsClosed K :=
    (isCompact_column.image_of_continuousOn (hχ.continuousOn.mono hcol)).isClosed
  have hKV : K ⊆ V := image_subset_iff.2 fun p hp => hmaps (hcol hp)
  obtain ⟨T₁, hT₁, hT₁K⟩ := M.graph.exists_figure_eq_forall_chart_notMem hKc
    (disjoint_left.2 fun y hy => (hKV hy).1.1) (fun y hy => (hKV hy).1.2 (Or.inl ⟨y, rfl⟩))
    (fun y hy => (hKV hy).1.2 (Or.inr ⟨y, rfl⟩))
  set E₁ := (RibbonDiagramB.id
    (FreeMonoidalCategory.of ((𝟙_ C), true) : FreeMonoidalCategory (C × Bool))).closure
  obtain ⟨D, hD, hiso⟩ := RibbonDiagramB.UnknotLoop.exists_isomorphic_roundAnnulus (𝟙_ C)
  have hDcube : D.support ⊆ openCube :=
    RibbonGraphB.support_subset_openCube_of_pts_eq_empty D rfl rfl
  have hcubecol : openCube ⊆ columnSlab := fun p hp =>
    ⟨⟨Ioo_subset_Icc_self hp.1.1, Ioo_subset_Icc_self hp.1.2⟩, by linarith [hp.2.1],
      by linarith [hp.2.2]⟩
  have hcubeU : openCube ⊆ U := hcubecol.trans (columnSlab_subset_column.trans hcol)
  let T₂ : CobordismGraph (S := S.unmarked) (S' := T.unmarked) M.toBordismB :=
    { bottom := Boundary.empty
      top := Boundary.empty
      diagram := D
      nhd := openCube
      chart := fun _ => χ
      isOpen_nhd := isOpen_openCube
      support_subset_nhd := inter_subset_right
      contMDiffOn_chart := fun _ => hχ.mono hcubeU
      injOn_chart := fun _ => hinj.mono hcubeU
      preservesAt_chart := fun _ p hp => hpos p (hcubeU hp)
      bottom_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_bottom := fun p hp => (Set.notMem_empty p hp).elim
      top_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_top := fun p hp => (Set.notMem_empty p hp).elim }
  have hne : T₂.nhd.Nonempty :=
    ⟨(1 / 2, 1 / 2, 1 / 2), ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
      by norm_num, by norm_num⟩
  have hDfig : columnFigure E₁ = D.figure := by
    rw [columnFigure_unit, ← hD]
    exact Prod.ext (Set.ext fun z => ⟨fun h => h.1, fun h =>
      ⟨h, hcubecol (hDcube (D.mem_support_of_mem_figure_fst h))⟩⟩) rfl
  have hT₂ : T₂.figure = RibbonGraphB.Figure.image (𝓡∂ (2 + 1)) χ (columnFigure E₁) := by
    rw [hDfig, CobordismGraph.figure, iSup_pos hne]
    congr 1
    exact Prod.ext (Set.ext fun z => ⟨fun h => h.1, fun h =>
      ⟨h, hDcube (D.mem_support_of_mem_figure_fst h)⟩⟩) rfl
  obtain ⟨G, hG1, hG2⟩ := CobordismGraph.exists_union T₁ T₂ fun h₁ _ a ha b hb e =>
    hT₁K h₁ a ha (e ▸ mem_image_of_mem χ (columnSlab_subset_column (hcubecol hb)))
  have hG : G.figure =
      M.graph.figure ⊔ RibbonGraphB.Figure.image (𝓡∂ (2 + 1)) χ (columnFigure E₁) := by
    refine Prod.ext ?_ ?_
    · rw [hG1, hT₁, hT₂]; rfl
    · rw [hG2, hT₁, hT₂]; rfl
  refine ⟨G, LocallyEquivalent.symm (.rel _ _ (.inr ⟨![E₁, RibbonDiagramB.id _],
    eval_closure_unit hθ, M.toBordismB, χ, U, M.graph.figure, M.weight, ?_⟩)), ?_, ?_⟩
  · refine ⟨hU, hcol, hχ, hinj, hpos, fun z hz hzK => ?_, fun w hw q hq => ?_, fun i => ?_⟩
    · obtain ⟨p, hp, e⟩ := hzK
      have h := hKV ⟨p, columnSlab_subset_column hp, e⟩
      exact h.1.1 (M.graph.fst_mem_of_mem_figure hz).1
    · refine (hKV hq).1.1 (Or.inl (Or.inl ?_))
      rw [M.graph.iUnion_chart_image_support_eq]
      exact Or.inr (mem_iUnion₂.2 ⟨w, hw, mem_range_self q⟩)
    · fin_cases i
      · exact ⟨Diffeomorph.refl _ M.toBordismB.carrier _, CGP.isBordismEquiv_refl M.toBordismB, rfl,
          (BordismFigure.map_id_eq G.figure).trans hG⟩
      · refine ⟨Diffeomorph.refl _ M.toBordismB.carrier _, CGP.isBordismEquiv_refl M.toBordismB, rfl, (BordismFigure.map_id_eq M.graph.figure).trans ?_⟩
        have h0 : columnFigure (RibbonDiagramB.id
            (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))) = (∅, ∅) := by
          rw [columnFigure_unit]
          exact Prod.ext (eq_empty_of_forall_notMem fun z hz =>
            (cylinder_unit (C := C)).subset hz.1) rfl
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, h0,
          image_empty_figure]
        exact Prod.ext (union_empty _).symm (union_empty _).symm
  · intro z hz
    rw [hG]
    exact Or.inl hz
  · obtain ⟨z, hz, hcolour⟩ : (𝟙_ C) ∈ D.figure.colours := by
      rw [hiso.colours_eq]
      exact ⟨_, ⟨(0 : Fin 1), 0, left_mem_Icc.2 zero_le_one, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
    refine ⟨pushPoint χ z, ?_, (hKV (mem_image_of_mem χ (columnSlab_subset_column
      (hcubecol (hDcube (D.mem_support_of_mem_figure_fst hz)))))).2, hcolour⟩
    rw [hG, hDfig]
    exact Or.inr ⟨z, hz, rfl⟩

end DefectTQFT

end
