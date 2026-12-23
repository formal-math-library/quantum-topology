/-
Dual graphs without boundary, changed in a set, up to homeomorphism.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Equivalence

/-!
# Dual graphs with figures added

In a closed bordism a homeomorphism between two regular systems carries one dual graph to the
other.  It also carries a graph that is the dual graph off some set and arbitrary in the set, as
soon as it is smooth there.

## Main definitions

* `FieldTheoryResults.Orbifold.figureWithin F U`: the pieces of a figure inside a set.

## Main results

* `FieldTheoryResults.Orbifold.figureWithin_map`: images of the pieces inside a set.
* `FieldTheoryResults.Orbifold.map_figure_ribbons`: closed dual graphs go to dual graphs.
* `FieldTheoryResults.Orbifold.exists_graph_of_regular`: graphs changed in a set.
-/

open Set Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open BordismB DGGPR RibbonGraphB DefectTQFT DefectTQFT.TetraSystem

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C]

section Within

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]

/-- The pieces of a figure inside the set `U`. -/
def figureWithin (F : BordismFigure C X) (U : Set X) : BordismFigure C X :=
  ({z ∈ F.1 | z.1 ∈ U}, {w ∈ F.2 | range w.1 ⊆ U})

/-- The pieces inside a set go to those inside its image. -/
theorem figureWithin_map (F : BordismFigure C X) (U : Set X) {e : X → Y} (he : Injective e) :
    (figureWithin F U).map e = figureWithin (F.map e) (e '' U) := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy.1, rfl⟩, mem_image_of_mem _ hy.2⟩
  · rintro ⟨⟨y, hy, rfl⟩, hz⟩
    exact ⟨y, ⟨hy, he.mem_set_image.1 hz⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy.1, rfl⟩, (range_comp e y.1).trans_subset (image_mono hy.2)⟩
  · rintro ⟨⟨y, hy, rfl⟩, hw⟩
    exact ⟨y, ⟨hy, fun x hx => he.mem_set_image.1 (hw (by
      obtain ⟨q, rfl⟩ := hx
      exact ⟨q, rfl⟩))⟩, rfl⟩

end Within

variable [MonoidalCategory C] [RightRigidCategory C] {S S' : DecoratedSurface C}

section Closed

variable {V V' : BordismB S.surface S'.surface}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {e : V.carrier ≃ₜ V'.carrier}
  {hB : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V'.carrier}
  (hT : T.IsRegular) (hT' : (T.map e hB).IsRegular) (hfree : ∀ a, T.mate a ≠ none)
include hT hT' hfree

/-- A homeomorphism of regular systems without free faces carries one dual graph to the
other. -/
theorem map_figure_ribbons {d : T.DualData C} (hd : d.MarksMatch)
    (hd' : (d.map e hB).MarksMatch) :
    (d.ribbons hT hd).figure.map e = ((d.map e hB).ribbons hT' hd').figure :=
  DualData.figure_map hT hT' hd hd'
    (fun a _ ht => tangentMap_legFrame hT hT' a ht (Or.inr (hfree a)))
    fun t _ _ => (T.chart_map e hB t _).symm

end Closed

/-- **Graphs changed in a set go along.**  A homeomorphism between regular systems of closed
bordisms that is smooth at a closed set `L` carries a graph with its points on the dual graph and
in `L` to a graph of the other bordism, diffeomorphic to it. -/
theorem exists_graph_of_regular [IsEmpty S.surface.carrier] [IsEmpty S'.surface.carrier]
    (M : DecoratedCobordism S S') {W : BordismB S.surface S'.surface}
    {T : TetraSystem M.toBordismB.carrier ((𝓡∂ (2 + 1)).boundary M.toBordismB.carrier)}
    (e : M.toBordismB.carrier ≃ₜ W.carrier)
    {hB : e '' (𝓡∂ (2 + 1)).boundary M.toBordismB.carrier = (𝓡∂ (2 + 1)).boundary W.carrier}
    (hT : T.IsRegular) (hT' : (T.map e hB).IsRegular) (hfree : ∀ a, T.mate a ≠ none)
    {L : Set M.toBordismB.carrier} (hL : IsClosed L)
    (hreg : ∀ x ∈ L, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ e x)
    (hsupp : M.graph.support ⊆ (⋃ a, T.legPoint a '' Icc 0 1) ∪
      (⋃ t, T.plaque t '' unitSquare) ∪ L) :
    ∃ G : CobordismGraph (S := S) (S' := S') W,
      G.figure = M.graph.figure.map e ∧ M.IsDiffeomorphic ⟨W, G, M.weight⟩ := by
  have hempty : (𝓡∂ (2 + 1)).boundary M.toBordismB.carrier = ∅ := by
    rw [M.toBordismB.boundary_eq, eq_empty_iff_forall_notMem]
    rintro x (⟨z, -, -⟩ | ⟨z, -, -⟩) <;> exact isEmptyElim z.2
  have hleg : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ e (T.legPoint a t) := fun a t ht =>
    (tangentMap_legFrame hT hT' (hB := hB) a ht (Or.inr (hfree a))).1
  have hsquare : ∀ t, ∀ p ∈ unitSquare,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ e (T.plaque t p) := fun t _ hp =>
    isLocalDiffeomorphAt_chart hT hT' (hB := hB) t (Or.inl ⟨_, T.plaque_coord_mem t hp, rfl⟩)
  set A := (⋃ a, T.legPoint a '' Icc 0 1) ∪ (⋃ t, T.plaque t '' unitSquare) ∪ L
  have hcl : IsClosed A :=
    (((isCompact_iUnion fun a => T.isCompact_legPoint_image a isCompact_Icc subset_rfl).union
      (isCompact_iUnion fun t => T.isCompact_plaque_image hT t)).isClosed).union hL
  have hloc : ∀ x ∈ A, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ e x := by
    rintro x ((hx | hx) | hx)
    · obtain ⟨a, t, ht, rfl⟩ := mem_iUnion.1 hx
      exact hleg a t ht
    · obtain ⟨t, p, hp, rfl⟩ := mem_iUnion.1 hx
      exact hsquare t p hp
    · exact hreg x hx
  obtain ⟨d, -, -, -, hde⟩ :=
    exists_diffeomorph_rel e hcl (hempty.trans_subset (empty_subset _)) hloc
  have hd : CGP.IsBordismEquiv M.toBordismB W d := by
    refine ⟨preserves_of_meets_components d.isLocalDiffeomorph fun x => ?_,
      ⟨1, one_pos, fun p => isEmptyElim p.2⟩, ⟨1, one_pos, fun p => isEmptyElim p.2⟩⟩
    obtain ⟨t, y, rfl⟩ := T.cell_surjective x
    have hmid : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ unitSquare :=
      ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    have hA : T.plaque t (1 / 2, 1 / 2) ∈ A :=
      Or.inl (Or.inr (mem_iUnion.2 ⟨t, _, hmid, rfl⟩))
    refine ⟨T.plaque t (1 / 2, 1 / 2), ?_, (preservesAt_chart hT hT' (hB := hB) t
      (Or.inl ⟨_, T.plaque_coord_mem t hmid, rfl⟩)).congr_of_eventuallyEq (hde _ hA).symm⟩
    have : PreconnectedSpace (stdSimplex ℝ (Fin 4)) :=
      Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 4)).isPreconnected
    refine (isPreconnected_range (T.cell t).continuous).subset_connectedComponent ⟨y, rfl⟩ ?_
    exact ⟨_, (T.chart_of_mem (openTetrahedron_mem_stdSimplex
      (DualModel.square_mem_openTetrahedron (T.plaque_coord_mem t hmid)))).symm⟩
  refine ⟨M.graph.map d hd, ?_, ⟨d, hd, (CobordismGraph.figure_map M.graph d hd).symm, rfl⟩⟩
  refine (CobordismGraph.figure_map M.graph d hd).trans
    (figure_map_congr (fun z hz => ?_) fun w hw q => ?_)
  · exact hde _ (hsupp (M.graph.fst_mem_of_mem_figure hz).1)
  · refine (hde _ (hsupp (Or.inl (Or.inl ?_)))).eq_of_nhds
    rw [M.graph.iUnion_chart_image_support_eq]
    exact Or.inr (mem_iUnion₂.2 ⟨w, hw, mem_range_self q⟩)

end FieldTheoryResults.Orbifold

end
