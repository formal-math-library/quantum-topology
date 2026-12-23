/-
Surgery presentations of the image of a ribbon graph under a diffeomorphism.
-/
import Canon.CGP.SurgeryPresentation
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph
import Canon.Lemmas.RibbonGraph.DrawingFigure
import Canon.Manifold.Orientation.ModelChange

/-!
# Surgery presentations of the image of a ribbon graph under a diffeomorphism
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

/-- A surgery presentation of a ribbon graph `T` is a surgery presentation of the image of `T`
under an orientation-preserving diffeomorphism `ψ`, with the surgery map followed by `ψ`. -/
theorem IsSurgeryPresentation.comp_diffeomorph {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty}
    {κ : Fin n → Fin Λ.graph.ribbons} {T : RibbonGraphB.InManifold C o}
    (h : IsSurgeryPresentation Tb φ Λ κ T) (ψ : M ≃ₘ^∞⟮I, I'⟯ M') (hψ : o.Preserves o' ψ) :
    IsSurgeryPresentation Tb (fun y => ψ (φ y)) Λ κ (T.mapDiffeomorph ψ hψ) := by
  obtain ⟨hmap, hκ, hann, hfig⟩ := h
  exact ⟨hmap.comp_diffeomorph ψ hψ, hκ, hann,
    RibbonGraphB.InManifold.mapDiffeomorph_figure_eq_image hfig ψ hψ⟩

/-- The identity of the 3-sphere, from the 3-sphere to the 3-sphere charted over the half-space,
preserves orientation. -/
theorem preserves_diffeomorph_overHalfSpace_sphere :
    (Manifold.sphereOrientation 3).Preserves
      (Manifold.OverHalfSpace.orientation 3 (Manifold.sphereOrientation 3))
      (Manifold.OverHalfSpace.diffeomorph 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) :=
  Manifold.ModelChange.preserves_equiv _ _ _

end CGP
