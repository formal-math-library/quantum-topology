/-
A loop coloured by the unit in the chart of a column.
-/
import Canon.DefectTQFT.Proofs.RT.Functor.UnitLoop
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Union
import Canon.Lemmas.RibbonDiagram.ClosureFigure
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# Loops coloured by the unit

In the column of a chart of an oriented 3-manifold sits a small unknot coloured by the unit
object; a graph off the column and the loop together form a graph.  Charts of space shrink
affinely into every nonempty open set.

## Main definitions

* `DefectTQFT.RT.unitClosure`: the closure of a strand coloured by the unit.

## Main results

* `DefectTQFT.RT.exists_loop`: the loop.
* `DefectTQFT.RT.exists_withLoop`: a graph with a loop off it.
* `DefectTQFT.RT.exists_subchart`: a smaller column inside an open set.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR.Spanning
open LatticeConjectures.Skein (IsSpaceChart)

noncomputable section

universe v u

namespace DefectTQFT.RT

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The closure of a strand coloured by the unit. -/
def unitClosure : RibbonDiagramB C (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))
    FreeMonoidalCategory.unit :=
  (RibbonDiagramB.id
    (FreeMonoidalCategory.of ((𝟙_ C), true) : FreeMonoidalCategory (C × Bool))).closure

variable {C}

/-- A drawing of the closure of the unit strand, without coupons and with a strand. -/
theorem exists_drawn_unitClosure :
    ∃ D : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      D.figure = (unitClosure C).figure ∧ IsEmpty (Fin D.graph.coupons) ∧
      D.figure.1.Nonempty := by
  obtain ⟨D, hD, hiso⟩ := RibbonDiagramB.UnknotLoop.exists_isomorphic_roundAnnulus (𝟙_ C)
  refine ⟨D, hD, ⟨fun c => ?_⟩, ?_⟩
  · have h : D.figure.2 = ∅ := by
      rw [hD]
      exact RibbonDiagramB.figure_closure_snd _ rfl
    exact (h.subset ⟨c, rfl⟩ : _)
  · obtain ⟨z, hz, -⟩ : (𝟙_ C) ∈ D.figure.colours := by
      rw [hiso.colours_eq]
      exact ⟨_, ⟨(0 : Fin 1), 0, left_mem_Icc.2 zero_le_one, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
    exact ⟨z, hz⟩

/-- The points of the open cube lie in the slab of the column. -/
theorem openCube_subset_columnSlab : openCube ⊆ columnSlab := fun p hp =>
  ⟨⟨Ioo_subset_Icc_self hp.1.1, Ioo_subset_Icc_self hp.1.2⟩, by linarith [hp.2.1],
    by linarith [hp.2.2]⟩

/-- The points of the open cube lie in the column. -/
theorem openCube_subset_column : openCube ⊆ column :=
  openCube_subset_columnSlab.trans columnSlab_subset_column

/-- The empty expression shows nothing in the column, and the closure of the unit strand only
itself. -/
theorem columnFigure_unit_pair :
    columnFigure (RibbonDiagramB.id (FreeMonoidalCategory.unit :
        FreeMonoidalCategory (C × Bool))) = ((⊥ : Figure C)) ∧
      columnFigure (unitClosure C) = (unitClosure C).figure := by
  have hc : ∀ a : ℝ, ((RibbonDiagramB.boundary
      (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).cylinder.map
        (shift a)).1 = ∅ := fun a =>
    eq_empty_of_forall_notMem fun _ hz => by
      obtain ⟨_, ⟨b, hb, -⟩, -⟩ := hz
      exact hb
  constructor
  · rw [columnFigure, hc, hc, empty_union, union_empty, RibbonGraphB.figure_id_unit]
    exact Prod.ext (eq_empty_of_forall_notMem fun _ hz => hz.1) rfl
  · obtain ⟨D, hD, -, -⟩ := exists_drawn_unitClosure (C := C)
    rw [columnFigure, hc, hc, empty_union, union_empty, ← hD]
    exact Prod.ext (Set.ext fun z => ⟨fun h => h.1, fun h => ⟨h, openCube_subset_columnSlab
      (support_subset_openCube_of_pts_eq_empty D rfl rfl
        (D.mem_support_of_mem_figure_fst h))⟩⟩) rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {χ : ℝ × ℝ × ℝ → M} {U : Set (ℝ × ℝ × ℝ)}

omit [MonoidalCategory C] [RightRigidCategory C] [IsManifold I ∞ M] in
/-- The empty figure has an empty image. -/
theorem image_bot : Figure.image I χ (⊥ : Figure C) = ⊥ :=
  Prod.ext (Set.image_empty _) (eq_empty_of_forall_notMem fun _ hw => hw.elim fun _ h => h.1.elim)

/-- **The loop in a column.** -/
theorem exists_loop (hχ : IsSpaceChart o χ U) (hcol : column ⊆ U) :
    ∃ K : InManifold C o, K.figure = Figure.image I χ (columnFigure (unitClosure C)) ∧
      K.support ⊆ χ '' openCube ∧ K.strands.Nonempty := by
  obtain ⟨D, hD, -, z, hz⟩ := exists_drawn_unitClosure (C := C)
  have hsup : D.support ⊆ openCube := support_subset_openCube_of_pts_eq_empty D rfl rfl
  let P : InManifold.Drawing C o := InManifold.Drawing.mk D U χ hχ.isOpen
    (hsup.trans (openCube_subset_column.trans hcol)) hχ.contMDiffOn hχ.injOn hχ.preservesAt
  refine ⟨P.graph, ?_, ?_, ⟨_, mem_image_of_mem _ hz⟩⟩
  · rw [InManifold.Drawing.figure_graph, columnFigure_unit_pair.2, ← hD]
    rfl
  · rw [InManifold.Drawing.support_graph]
    exact image_mono hsup

/-- **A graph and a loop off it.** -/
theorem exists_withLoop [T2Space M] (T : InManifold C o) (hχ : IsSpaceChart o χ U)
    (hcol : column ⊆ U) (hT : Disjoint T.support (χ '' column)) :
    ∃ G : InManifold C o,
      G.figure = T.figure ⊔ Figure.image I χ (columnFigure (unitClosure C)) ∧
      G.support ⊆ T.support ∪ χ '' column ∧ G.strands.Nonempty := by
  obtain ⟨K, hK, hKs, e, he⟩ := exists_loop (C := C) hχ hcol
  have hd : Disjoint T.support K.support :=
    hT.mono_right (hKs.trans (image_mono openCube_subset_column))
  refine ⟨LatticeConjectures.Skein.unionGraph T K, ?_, ?_, e, ?_⟩
  · rw [LatticeConjectures.Skein.figure_unionGraph hd, hK]
  · rw [LatticeConjectures.Skein.support_unionGraph hd]
    exact union_subset_union_right _ (hKs.trans (image_mono openCube_subset_column))
  · exact (congrArg Prod.fst (LatticeConjectures.Skein.figure_unionGraph hd)).ge (Or.inr he)

/-- The affine map of space that shrinks by `ε` towards `c`. -/
def shrinkTo (c : ℝ × ℝ × ℝ) (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  c + ε • p

theorem contDiff_shrinkTo (c : ℝ × ℝ × ℝ) (ε : ℝ) : ContDiff ℝ ∞ (shrinkTo c ε) :=
  contDiff_const.add (contDiff_id.const_smul ε)

theorem fderiv_shrinkTo (c : ℝ × ℝ × ℝ) (ε : ℝ) (p w : ℝ × ℝ × ℝ) :
    fderiv ℝ (shrinkTo c ε) p w = ε • w := by
  rw [show fderiv ℝ (shrinkTo c ε) p = ε • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) from
    ((((hasFDerivAt_id p).const_smul ε).const_add c)).fderiv]
  rfl

theorem injective_shrinkTo {c : ℝ × ℝ × ℝ} {ε : ℝ} (hε : ε ≠ 0) :
    Function.Injective (shrinkTo c ε) := fun _ _ h =>
  smul_right_injective _ hε (add_left_cancel h)

theorem det3_shrinkTo_pos {c : ℝ × ℝ × ℝ} {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (shrinkTo c ε) p (1, 0, 0)) (fderiv ℝ (shrinkTo c ε) p (0, 1, 0))
      (fderiv ℝ (shrinkTo c ε) p (0, 0, 1)) := by
  simp only [fderiv_shrinkTo, det3, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero]
  ring_nf
  positivity

/-- Every nonempty open set of space holds a shrunk column. -/
theorem exists_shrinkTo {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ c ε, 0 < ε ∧ column ⊆ shrinkTo c ε ⁻¹' W := by
  obtain ⟨q, hq⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hW q hq
  obtain ⟨B, hB⟩ := isCompact_column.isBounded.subset_ball 0
  refine ⟨q, r / (|B| + 1), by positivity, fun p hp => hball ?_⟩
  have h1 := mem_ball_zero_iff.1 (hB hp)
  rw [mem_ball_iff_norm, shrinkTo, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity), div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (h1.trans_le (le_abs_self B) |>.trans (lt_add_one _)) hr

/-- A chart after a shrinking is a chart. -/
theorem isSpaceChart_comp_shrinkTo (hχ : IsSpaceChart o χ U) {c : ℝ × ℝ × ℝ} {ε : ℝ} (hε : 0 < ε) :
    IsSpaceChart o (χ ∘ shrinkTo c ε) (shrinkTo c ε ⁻¹' U) where
  isOpen := hχ.isOpen.preimage (contDiff_shrinkTo c ε).continuous
  contMDiffOn := hχ.contMDiffOn.comp (contDiff_shrinkTo c ε).contMDiff.contMDiffOn fun _ hp => hp
  injOn _ hp _ hq h := injective_shrinkTo hε.ne' (hχ.injOn hp hq h)
  preservesAt p hp := (hχ.preservesAt _ hp).comp
    (preservesAt_space_of_det3_pos (det3_shrinkTo_pos hε p))
    (hχ.mdifferentiableAt hp) ((contDiff_shrinkTo c ε).contMDiff.mdifferentiableAt (by simp))

/-- **A smaller column inside an open set** that meets the domain of a chart. -/
theorem exists_subchart (hχ : IsSpaceChart o χ U) {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W)
    (hne : (U ∩ W).Nonempty) :
    ∃ (χ' : ℝ × ℝ × ℝ → M) (U' : Set (ℝ × ℝ × ℝ)), IsSpaceChart o χ' U' ∧ column ⊆ U' ∧
      χ' '' column ⊆ χ '' (U ∩ W) := by
  obtain ⟨c, ε, hε, hc⟩ := exists_shrinkTo (hχ.isOpen.inter hW) hne
  exact ⟨_, _, isSpaceChart_comp_shrinkTo hχ hε, fun p hp => (hc hp).1,
    image_subset_iff.2 fun p hp => ⟨_, hc hp, rfl⟩⟩

end DefectTQFT.RT

end
