import Canon.Lemmas.BordismPresentation.StringNet.Cells.DualCrossing
import Canon.Lemmas.BordismPresentation.StringNet.Cells.DualStar

/-!
# Existence of dual graphs

Every cell decomposition has, for all colours, a dual graph with chosen vertices in the polygons,
chosen crossing points on the edges and straight paths between them in the coordinates of the
polygons.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s v u t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C]
  (P : DualPlaces M) (Δ : CellDecomposition σ M base) (o : _root_.StringNet.Orientation M)
  (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X f)

/-- The dual graph drawn at the given places. -/
noncomputable def DualPlaces.dualGraph : ColouredGraph C σ (range Δ.point)ᶜ where
  toGraphData := P.dualData Δ o X ψ
  vertex_injective := P.vertex_injective Δ o X ψ
  vertex_mem := P.vertex_mem Δ o X ψ
  isPLPath _ := P.isPLPath_crossPath Δ _
  edge_zero := P.edge_zero Δ o X ψ
  edge_one := P.edge_one Δ o X ψ
  edge_injOn := P.edge_injOn Δ o X ψ
  edge_mem i _ ht := P.edge_mem Δ o X ψ i ht
  edge_disjoint i i' hne _ ht _ ht' := P.edge_disjoint Δ o X ψ i i' hne ht ht'
  nodup_halfEdges i := nodup_dualHalfEdges o ((faceNumber M).symm i)
  mem_halfEdges := P.mem_halfEdges Δ o X ψ
  star := P.exists_star Δ o X ψ

/-- **It is a dual graph of the decomposition.** -/
theorem DualPlaces.isDualGraph_dualGraph : IsDualGraph Δ o X ψ (P.dualGraph Δ o X ψ) := by
  refine ⟨faceNumber M, edgeNumber M, fun f => ?_, fun e => ?_, fun d hd => ?_, fun f => ?_⟩
  · refine ⟨P.apex f, P.apex_mem f, ?_⟩
    show Δ.cell f (P.apex f) = Δ.cell ((faceNumber M).symm (faceNumber M f))
      (P.apex ((faceNumber M).symm (faceNumber M f)))
    rw [Equiv.symm_apply_apply]
  · exact congrArg X ((edgeNumber M).symm_apply_apply e)
  · obtain ⟨h, a, ha, ha4, hau, hau', hdisc, hh⟩ := P.exists_crossingDisc Δ d
    have hedge : ∀ t, (P.dualGraph Δ o X ψ).edge (edgeNumber M (M.edge d)) t =
        P.crossPath Δ d t := fun t => by
      show P.crossPath Δ (positiveDart o ((edgeNumber M).symm (edgeNumber M (M.edge d)))) t = _
      rw [Equiv.symm_apply_apply, positiveDart_edge, if_pos hd]
    refine ⟨h, fun v => P.time d + a * (v - 1 / 2), fun v => 1 / 2 + a * (v - 1 / 2), hdisc,
      fun x _ y _ hxy => by nlinarith, by fun_prop,
      fun v hv => ⟨by nlinarith [hv.1, hv.2], by nlinarith [hv.1, hv.2]⟩,
      fun x _ y _ hxy => by nlinarith, by fun_prop,
      fun v hv => ⟨by nlinarith [hv.1, hv.2], by nlinarith [hv.1, hv.2]⟩,
      fun v hv => ⟨(hh v hv).1.symm, (hedge _).trans (hh v hv).2.symm⟩, fun t ht => ?_⟩
    refine (iff_of_eq (congrArg (· ∈ Δ.skeleton) (hedge t))).trans
      ((P.crossPath_mem_skeleton_iff Δ d ht).trans ?_)
    simp
  · have hw : (P.dualData Δ o X ψ).halfEdges (faceNumber M f) =
        (_root_.StringNet.walk M (base.1 f)).map
          (fun d => (edgeNumber M (M.edge d), o.1 d)) := by
      simp [DualPlaces.dualData]
    have key : ∀ (g : F), g = f →
        ∀ (h₁ : _root_.StringNet.boundaryWord M o base.1 X g =
          lineObj (((_root_.StringNet.walk M (base.1 g)).map (dualHalfEdge o)).map
            fun a => (X ((edgeNumber M).symm a.1), a.2)))
          (h₂ : lineObj (((_root_.StringNet.walk M (base.1 g)).map (dualHalfEdge o)).map
            fun a => (X ((edgeNumber M).symm a.1), a.2)) =
            _root_.StringNet.boundaryWord M o base.1 X f),
          (ψ g ≫ eqToHom h₁) ≫ eqToHom h₂ = ψ f := by
      rintro g rfl h₁ h₂
      simp
    exact ⟨hw, (dualWord_eq o X _).trans
      (congrArg (_root_.StringNet.boundaryWord M o base.1 X)
        ((faceNumber M).symm_apply_apply f)),
      key _ ((faceNumber M).symm_apply_apply f) _ _⟩

omit P in
/-- Places for dual graphs: the centres of the polygons and the middles of the darts. -/
noncomputable def centralPlaces (M : CombinatorialMapB D V E F) : DualPlaces M where
  apex _ := ⟨1 / 2, 1 / 2⟩
  time _ := 1 / 2
  apex_mem _ := ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  time_mem _ := ⟨by norm_num, by norm_num⟩
  time_flip _ := by norm_num

omit P in
/-- **Dual graphs exist.** -/
theorem exists_isDualGraph : ∃ G, IsDualGraph Δ o X ψ G :=
  ⟨_, (centralPlaces M).isDualGraph_dualGraph Δ o X ψ⟩

end BordismPresentation.StringNets
