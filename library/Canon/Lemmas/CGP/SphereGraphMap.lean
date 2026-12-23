/-
The surgery invariant `N` on manifolds diffeomorphic to the 3-sphere.
-/
import Canon.Lemmas.CGP.PresentationDiffeomorphic
import Canon.Lemmas.CGP.SpherePresentation
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph
import Canon.Lemmas.RibbonGraph.DrawingFigure
import Canon.Lemmas.RibbonGraph.InManifoldMap
import Canon.Manifold.Orientation.ModelChange

/-!
# The surgery invariant `N` on manifolds diffeomorphic to the 3-sphere

A surgery presentation of a ribbon graph `T` of `M` is also one of the image of `T` under an
orientation-preserving diffeomorphism `ψ : M → M'`, with the surgery map followed by `ψ`; the
manifold `M'` may have another model.  So the values of the invariant `N` on the graphs of the
3-sphere with the zero class, which are values of the renormalised invariant `F'`, are also
values of `N` on their images in a manifold diffeomorphic to the 3-sphere, for instance the
3-sphere charted over the half-space.

## Main definitions

* `CGP.halfSpaceSphereDrawing Λ`, `CGP.halfSpaceSphereGraph Λ`: the drawing of a closed ribbon
  diagram `Λ` of the cube in the 3-sphere charted over the half-space, and the ribbon graph that
  it draws.

## Main results

* `CGP.IsSurgeryPresentation.comp_diffeomorph`: surgery presentations and diffeomorphisms.
* `CGP.isComputablePresentation_zero_of_emptyTube`: with the zero class, a presentation by the
  empty link whose diagram `Λ` has a projective colour is computable.
* `CGP.isSurgeryValue_zero_of_emptyTube`: a value of `F'` on `Λ` is then a value of `N` on the
  graph that `Λ` presents.
* `CGP.isSurgeryValue_halfSpaceSphereGraph`: the same in the 3-sphere charted over the
  half-space.
-/

open CategoryTheory MonoidalCategory Set Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace CGP

open AlgebraicTopology QuantumGroup UnrolledSl2

universe u u'

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type u'} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}

/-- The zero class is compatible with the image under an orientation-preserving diffeomorphism
of the ribbon graph of a drawing all of whose colours are homogeneous of degree `0`. -/
theorem isCompatible_zero_mapDiffeomorph {r : ℕ} [NeZero r]
    (P : RibbonGraphB.InManifold.Drawing (WeightModuleB r) o)
    (h : ∀ ρ, WeightModuleB.hasDegree r 0 (P.diagram.colouring.ribbon ρ))
    (ψ : M ≃ₘ^∞⟮I, I'⟯ M') (hψ : o.Preserves o' ψ) :
    IsCompatible r (P.graph.mapDiffeomorph ψ hψ) 0 := by
  have h' := isCompatible_zero (P.mapDiffeomorph ψ hψ) h
  rwa [RibbonGraphB.InManifold.Drawing.mapDiffeomorph_graph] at h'

/-- With the zero class, a surgery presentation by the empty link of a ribbon graph, by a
diagram `Λ` with a ribbon of projective colour, is computable. -/
theorem isComputablePresentation_zero_of_emptyTube
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty}
    {κ : Fin 0 → Fin Λ.graph.ribbons} {T : RibbonGraphB.InManifold C o}
    (hP : IsSurgeryPresentation emptyTube φ Λ κ T) (hΛ : ∃ ρ, Projective (Λ.colouring.ribbon ρ)) :
    IsComputablePresentation T 0 emptyTube φ Λ κ 0 :=
  ⟨isPresentationColouring_zero hP, Or.inr ⟨rfl, hΛ⟩⟩

/-- With the zero class, for `r` not divisible by `4`, the invariant `N` of a compatible ribbon
graph presented by the empty link is the renormalised invariant `F'` of the graph: every value
of `F'` on the diagram `Λ` of the presentation, which has a ribbon of projective colour, is a
value of `N`. -/
theorem isSurgeryValue_zero_of_emptyTube {r : ℕ} [NeZero r] (h4 : ¬ 4 ∣ r)
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty}
    {κ : Fin 0 → Fin Λ.graph.ribbons} {T : RibbonGraphB.InManifold (WeightModuleB r) o}
    (hc : IsCompatible r T 0) (hP : IsSurgeryPresentation emptyTube φ Λ κ T)
    (hΛ : ∃ ρ, Projective (Λ.colouring.ribbon ρ))
    {x : ℂ} (hx : IsRenormalizedValue r Λ x) :
    IsSurgeryValue r T 0 x := by
  refine ⟨h4, hc, 0, emptyLink, emptyTube, φ, Λ, κ, 0, fun i => i.elim0, x,
    isComputablePresentation_zero_of_emptyTube hP hΛ, fun i => i.elim0, ?_, ?_⟩
  · exact (isColouredValue_zero_iff _ _ _).2 hx
  · rw [surgeryNormalization, Matrix.posInertia_of_isEmpty, Matrix.negInertia_of_isEmpty]
    simp

/-- The drawing of a closed ribbon diagram `Λ` of the cube in the 3-sphere charted over the
half-space, by the inverse stereographic projection. -/
def halfSpaceSphereDrawing
    (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty) :
    RibbonGraphB.InManifold.Drawing C
      (Manifold.OverHalfSpace.orientation 3 (Manifold.sphereOrientation 3)) :=
  (RibbonGraphB.sphereDrawing Λ).mapDiffeomorph
    (Manifold.OverHalfSpace.diffeomorph 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
    preserves_diffeomorph_overHalfSpace_sphere

/-- The ribbon graph drawn by a closed ribbon diagram `Λ` of the cube in the 3-sphere charted
over the half-space: the image of `Λ` under the inverse stereographic projection. -/
def halfSpaceSphereGraph
    (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty) :
    RibbonGraphB.InManifold C
      (Manifold.OverHalfSpace.orientation 3 (Manifold.sphereOrientation 3)) :=
  (halfSpaceSphereDrawing Λ).graph

/-- The graph drawn in the 3-sphere charted over the half-space is the image of the graph drawn
in the 3-sphere under the identity of the 3-sphere. -/
theorem halfSpaceSphereGraph_eq
    (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty) :
    halfSpaceSphereGraph Λ = (RibbonGraphB.sphereGraph Λ).mapDiffeomorph
      (Manifold.OverHalfSpace.diffeomorph 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
      preserves_diffeomorph_overHalfSpace_sphere :=
  (RibbonGraphB.sphereDrawing Λ).mapDiffeomorph_graph _ _

/-- The empty link presents the graph drawn by `Λ` in the 3-sphere charted over the
half-space. -/
theorem isSurgeryPresentation_halfSpaceSphereGraph
    (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty) (κ : Fin 0 → Fin Λ.graph.ribbons) :
    IsSurgeryPresentation emptyTube
      (fun y => Manifold.OverHalfSpace.diffeomorph 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞
        (id y)) Λ κ (halfSpaceSphereGraph Λ) := by
  rw [halfSpaceSphereGraph_eq]
  exact (isSurgeryPresentation_sphereGraph Λ κ).comp_diffeomorph _ _

/-- In the 3-sphere charted over the half-space, with the zero class, for `r` not divisible by
`4`, every value of `F'` on a closed diagram `Λ` with colours of degree `0`, one of them
projective, is a value of `N` on the graph that `Λ` draws. -/
theorem isSurgeryValue_halfSpaceSphereGraph {r : ℕ} [NeZero r] (h4 : ¬ 4 ∣ r)
    (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty)
    (hdeg : ∀ ρ, WeightModuleB.hasDegree r 0 (Λ.colouring.ribbon ρ))
    (hΛ : ∃ ρ, Projective (Λ.colouring.ribbon ρ)) (κ : Fin 0 → Fin Λ.graph.ribbons)
    {x : ℂ} (hx : IsRenormalizedValue r Λ x) :
    IsSurgeryValue r (halfSpaceSphereGraph Λ) 0 x :=
  isSurgeryValue_zero_of_emptyTube h4 (isCompatible_zero (halfSpaceSphereDrawing Λ) hdeg)
    (isSurgeryPresentation_halfSpaceSphereGraph Λ κ) hΛ hx

end CGP
