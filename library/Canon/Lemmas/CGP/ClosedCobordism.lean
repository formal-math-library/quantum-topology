/-
Closed decorated cobordisms: a ribbon graph in a closed 3-manifold with the zero class.
-/
import Canon.CGP.ZInvariant
import Canon.Lemmas.CGP.DiffeomorphicEquivalence
import Canon.Lemmas.CGP.EmptyCobordism
import Canon.Lemmas.Manifold.Orientation.OpensTop
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.RibbonGraph.InManifoldMap
import Canon.Lemmas.RibbonGraph.MeridianDisc

/-!
# Closed decorated cobordisms

A bordism between two surfaces without points is a closed 3-manifold.  A closed ribbon graph
drawn in it, all of whose colours are homogeneous of degree `0`, with the zero class and a weight,
is a decorated cobordism as soon as every connected component contains a ribbon of projective
colour.  When the manifold is connected, the invariant `Z` of this decorated cobordism is computed
from the invariant `N` of the graph.

## Main definitions

* `CGP.CobordismGraph.ofDrawing W P`: a drawing in the closed bordism `W`, as a ribbon graph of a
  bordism between decorated surfaces without points.
* `CGP.DecoratedCobordism.ofClosed W P hdeg hadm n`: the closed decorated cobordism with the
  graph drawn by `P`, the zero class and the weight `n`.

## Main results

* `RibbonGraphB.Diagram.support_subset_openCube`: a ribbon diagram without free ends lies in the
  open cube.
* `CGP.DecoratedCobordism.isValue_ofClosed`: for a connected closed decorated cobordism,
  `Z = δ ^ n · η · λ ^ b₁ · N`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory Set

noncomputable section

/-- A ribbon diagram without free ends lies in the open cube. -/
theorem RibbonGraphB.Diagram.support_subset_openCube {C : Type*} [Category C]
    [MonoidalCategory C] [RightRigidCategory C]
    (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty) : Λ.support ⊆ openCube := by
  rintro p (hp | hp)
  · obtain ⟨ρ, s, hs, rfl⟩ := mem_iUnion.1 hp
    refine Λ.strand_mem_openCube ρ s hs fun e he => ?_
    obtain ⟨top, a, ha, -⟩ := Λ.free_end (ρ, e) he
    rw [ite_self, Boundary.empty_pts] at ha
    exact ha.elim
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
    exact Λ.plaque_mem_openCube c q hq

namespace CGP

variable {r : ℕ} [NeZero r] {E E' : DecoratedSurface r} [IsEmpty E.surface.carrier]
  [IsEmpty E'.surface.carrier]

namespace CobordismGraph

/-- A drawing `P` in the oriented manifold of a bordism `W` between two decorated surfaces without
points, as a ribbon graph of the bordism: no ribbon ends on the boundary. -/
def ofDrawing (W : BordismB E.surface E'.surface)
    (P : InManifold.Drawing (WeightModuleB r) W.orientation) :
    CobordismGraph (S := E) (S' := E') W where
  bottom := Boundary.empty
  top := Boundary.empty
  diagram := P.diagram
  nhd := P.nhd
  chart _ := P.chart
  isOpen_nhd := P.isOpen_nhd
  support_subset_nhd := inter_subset_left.trans P.support_subset_nhd
  contMDiffOn_chart _ := P.contMDiffOn_chart
  injOn_chart _ := P.injOn_chart
  preservesAt_chart _ := P.preservesAt_chart
  bottom_end a ha := by
    rw [Boundary.empty_pts] at ha
    exact ha.elim
  marks_bottom p _ := isEmptyElim p.pt
  top_end a ha := by
    rw [Boundary.empty_pts] at ha
    exact ha.elim
  marks_top p _ := isEmptyElim p.pt

/-- The points of the graph of a closed bordism given by a drawing are those of the ribbon graph
that it draws in the manifold. -/
theorem support_ofDrawing (W : BordismB E.surface E'.surface)
    (P : InManifold.Drawing (WeightModuleB r) W.orientation) :
    (ofDrawing (E := E) (E' := E') W P).support = P.graph.support := by
  rw [CobordismGraph.support, E.marks_eq_empty_of_isEmpty, E'.marks_eq_empty_of_isEmpty,
    InManifold.Drawing.support_graph]
  simp only [image_empty, union_empty]
  ext x
  constructor
  · intro hx
    obtain ⟨h, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact ⟨p, hp.1, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact mem_iUnion.2 ⟨⟨p, P.support_subset_nhd hp⟩, p,
      ⟨hp, P.diagram.support_subset_openCube hp⟩, rfl⟩

/-- The figure of the graph of a closed bordism given by a drawing is the image of the figure of
its diagram. -/
theorem figure_ofDrawing (W : BordismB E.surface E'.surface)
    (P : InManifold.Drawing (WeightModuleB r) W.orientation) (h : P.nhd.Nonempty) :
    (ofDrawing (E := E) (E' := E') W P).figure =
      ManifoldFigure.ofChart P.chart P.diagram.figure := by
  have hfig : ({z ∈ P.diagram.figure.1 | z.1 ∈ openCube}, P.diagram.figure.2) =
      P.diagram.figure := by
    refine Prod.ext (Set.ext fun z => ⟨fun hz => hz.1, fun hz => ⟨hz, ?_⟩⟩) rfl
    obtain ⟨ρ, s, hs, a, -, b, -, c, rfl⟩ := hz
    exact P.diagram.support_subset_openCube (Or.inl (mem_iUnion.2 ⟨ρ, s, hs, rfl⟩))
  rw [CobordismGraph.figure]
  exact (iSup_pos (f := fun h' => ManifoldFigure.ofChart
    ((ofDrawing (E := E) (E' := E') W P).chart h')
    ({z ∈ P.diagram.figure.1 | z.1 ∈ openCube}, P.diagram.figure.2)) h).trans
      (congrArg (ManifoldFigure.ofChart P.chart) hfig)

/-- The figure of the graph of a closed bordism given by a drawing is, up to the parametrisations
of the coupons, the figure of the ribbon graph that it draws in the manifold. -/
theorem figure_ofDrawing_isSame (W : BordismB E.surface E'.surface)
    (P : InManifold.Drawing (WeightModuleB r) W.orientation) (h : P.nhd.Nonempty) :
    (ofDrawing (E := E) (E' := E') W P).figure.IsSame P.graph.figure := by
  rw [figure_ofDrawing W P h]
  exact ManifoldFigure.isSame_ofChart_image _ _

end CobordismGraph

omit [NeZero r] in
/-- The image under a map `j` of the image of a figure of space under a map `φ` is its image
under `j ∘ φ`, when both are differentiable at the points of the figure. -/
theorem ManifoldFigure.map_ofChart {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] (j : X → Y) (φ : ℝ × ℝ × ℝ → X)
    (F : Figure (WeightModuleB r))
    (hj : ∀ z ∈ F.1, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (φ z.1))
    (hφ : ∀ z ∈ F.1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ z.1) :
    (ManifoldFigure.ofChart φ F).map j = ManifoldFigure.ofChart (j ∘ φ) F := by
  refine Prod.ext ?_ ?_
  · change (fun z => _) '' ((fun z => _) '' F.1) = (fun z => _) '' F.1
    rw [image_image]
    refine image_congr fun z hz => ?_
    simp only [mfderiv_comp z.1 (hj z hz) (hφ z hz)]
    rfl
  · change (fun w => _) '' ((fun w => _) '' F.2) = (fun w => _) '' F.2
    rw [image_image]
    rfl

omit [NeZero r] in
/-- The part of a figure in the whole manifold is the figure. -/
theorem ManifoldFigure.part_univ {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (T : ManifoldFigure r X) :
    T.part univ = T := by
  refine Prod.ext (Set.ext fun z => ⟨fun hz => hz.1, fun hz => ⟨hz, mem_univ _⟩⟩)
    (Set.ext fun w => ⟨fun hw => hw.1, fun hw => ⟨hw, ?_⟩⟩)
  exact ⟨w.1 ⟨(0, 0), by simp [unitSquare]⟩, mem_range_self _, mem_univ _⟩

namespace DecoratedCobordism

/-- The inclusion of the complement of the ribbon graph drawn by `P` in a closed bordism into the
complement of the graph of the bordism, which has the same points. -/
def closedCompl (W : BordismB E.surface E'.surface)
    (P : InManifold.Drawing (WeightModuleB r) W.orientation) :
    C(↥(P.graph.support)ᶜ, ↥((CobordismGraph.ofDrawing (E := E) (E' := E') W P).support)ᶜ) :=
  ⟨fun y => ⟨y.1, fun hy => y.2 ((CobordismGraph.support_ofDrawing W P).subset hy)⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The **closed decorated cobordism** given by a closed ribbon graph, drawn by `P` in a bordism
`W` between two decorated surfaces without points, with the zero class and the weight `n`.  The
colours of the ribbons are homogeneous of degree `0`, as the zero class asks, and every connected
component of the manifold contains a point of a ribbon of projective colour, so that it is
admissible. -/
def ofClosed (W : BordismB E.surface E'.surface)
    (P : InManifold.Drawing (WeightModuleB r) W.orientation)
    (hdeg : ∀ ρ, WeightModuleB.hasDegree r 0 (P.diagram.colouring.ribbon ρ))
    (hadm : ∀ x : W.carrier, ∃ (ρ : Fin P.diagram.graph.ribbons) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 ∧
      P.chart (P.diagram.strand ρ s) ∈ connectedComponent x ∧
      Projective (P.diagram.colouring.ribbon ρ)) (n : ℤ) : DecoratedCobordism E E' where
  toBordismB := W
  graph := CobordismGraph.ofDrawing W P
  cohomologyClass := 0
  restrict_in :=
    ⟨⟨fun x => isEmptyElim x.1, continuous_of_discreteTopology⟩, fun x _ => isEmptyElim x.1,
      fun x => isEmptyElim x.1, by rw [map_zero, E.cohomologyClass_eq_zero_of_isEmpty]⟩
  restrict_out :=
    ⟨⟨fun x => isEmptyElim x.1, continuous_of_discreteTopology⟩, fun x _ => isEmptyElim x.1,
      fun x => isEmptyElim x.1, by rw [map_zero, E'.cohomologyClass_eq_zero_of_isEmpty]⟩
  compatible ρ := by
    obtain ⟨p, u, v, hdisc, hnhd⟩ :=
      P.diagram.exists_isMeridianDisc ρ P.isOpen_nhd P.support_subset_nhd
    obtain ⟨μ, -, hμ⟩ := P.exists_isMeridian_of_isMeridianDisc hdisc hnhd
    have hp : p ∈ P.nhd := by simpa using hnhd 0 0 (by norm_num)
    refine ⟨⟨p, hp⟩, p, u, v, closedCompl W P (μ 1),
      (FundamentalGroup.circleLoop μ).map (closedCompl W P).continuous, hdisc, hnhd,
      fun t => ?_, ?_⟩
    · refine (hμ (Circle.exp (2 * Real.pi * t))).trans ?_
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      rfl
    · rw [map_zero, neg_zero]
      exact hdeg ρ
  weight := n
  admissible x _ := by
    obtain ⟨ρ, s, hs, hmem, hproj⟩ := hadm x
    exact Or.inr ⟨⟨_, P.support_subset_nhd
      (Or.inl (mem_iUnion.2 ⟨ρ, s, ⟨hs.1.le, hs.2.le⟩, rfl⟩))⟩, ρ, s, hs, hmem, hproj⟩

/-- The invariant `Z` of a connected closed decorated cobordism, for `r ≥ 2` not divisible by `4`:
if `v` is a value of the invariant `N` of the graph, read in the manifold as an open subset of
itself, with the zero class, then `δ ^ n · η · λ ^ b₁ · v` is a value of `Z`, where `n` is the
weight and `b₁` the first Betti number of the manifold. -/
theorem isValue_ofClosed (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) (W : BordismB E.surface E'.surface)
    [ConnectedSpace W.carrier]
    (P : InManifold.Drawing (WeightModuleB r) W.orientation)
    (hdeg : ∀ ρ, WeightModuleB.hasDegree r 0 (P.diagram.colouring.ribbon ρ))
    (hadm : ∀ x : W.carrier, ∃ (ρ : Fin P.diagram.graph.ribbons) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 ∧
      P.chart (P.diagram.strand ρ s) ∈ connectedComponent x ∧
      Projective (P.diagram.colouring.ribbon ρ)) (n : ℤ) {v : ℂ}
    (hv : IsTripleValue (P.graph.mapDiffeomorph
      (Manifold.diffeomorphOpensTop (𝓡∂ (2 + 1)) W.carrier ∞)
      W.orientation.preserves_diffeomorphOpensTop) 0 v) :
    (ofClosed (E := E) (E' := E') W P hdeg hadm n).IsValue
      ((lambda r * deltaPlus r) ^ n *
        (eta r * lambda r ^ (bettiNumber 1 W.carrier).toNat * v)) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty W.carrier)
  obtain ⟨ρ₀, s₀, hs₀, -, -⟩ := hadm x₀
  have hne : P.nhd.Nonempty := ⟨_, P.support_subset_nhd
    (Or.inl (mem_iUnion.2 ⟨ρ₀, s₀, ⟨hs₀.1.le, hs₀.2.le⟩, rfl⟩))⟩
  have hfig : ManifoldFigure.map Subtype.val
      (ManifoldFigure.map (Manifold.diffeomorphOpensTop (𝓡∂ (2 + 1)) W.carrier ∞)
        P.graph.figure) = P.graph.figure :=
    (ManifoldFigure.map_map _ _ _
      (fun z _ => (Manifold.diffeomorphOpensTop (𝓡∂ (2 + 1)) W.carrier ∞).mdifferentiable
        (by simp) _)
      (fun z _ => (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)).trans
      (ManifoldFigure.map_id _)
  refine ⟨hr, h4, 1, fun _ => ⊤, fun _ => v, fun _ => isConnected_univ (α := W.carrier),
    fun i j hij => absurd (Subsingleton.elim i j) hij, iUnion_const _, fun _ =>
      ⟨W.orientation.restrictOpens ⊤, P.graph.mapDiffeomorph _
        W.orientation.preserves_diffeomorphOpensTop, 0,
        W.orientation.restrictOpens_preserves ⊤, ?_, ⟨⟨fun y => ⟨y.1.1, fun hy => y.2 ?_⟩,
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩, fun y => rfl, ?_⟩,
        hv⟩, ?_⟩
  · refine (ManifoldFigure.IsSame.of_eq hfig).trans ?_
    change ManifoldFigure.IsSame P.graph.figure
      ((CobordismGraph.ofDrawing (E := E) (E' := E') W P).figure.part
        ((⊤ : TopologicalSpace.Opens W.carrier) : Set W.carrier))
    rw [TopologicalSpace.Opens.coe_top, ManifoldFigure.part_univ]
    exact (CobordismGraph.figure_ofDrawing_isSame W P hne).symm
  · exact (InManifold.mapDiffeomorph_support _ _ _).superset
      ⟨_, (CobordismGraph.support_ofDrawing (E := E) (E' := E') W P).subset hy, rfl⟩
  · have h0 : (ofClosed (E := E) (E' := E') W P hdeg hadm n).cohomologyClass = 0 := rfl
    rw [h0, map_zero, map_zero, neg_zero]
  · rw [pow_one, Fin.prod_univ_one]
    rfl

end DecoratedCobordism

end CGP
