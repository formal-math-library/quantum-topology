/-
The space of a sphere is not zero.
-/
import Canon.Bridge.Proofs.Surface.OfType
import Canon.DefectTQFT.Proofs.RT.Handlebody.Closing.Sphere
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.QuantumRepresentation
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Count
import Canon.DGGPR.Proofs.Spanning.Neck.RowSphere
import Canon.Lemmas.CGP.UnitBall.Halves
import Canon.Lemmas.DGGPR.PlainCobordism

/-!
# The space of a sphere

The 3-sphere without ribbons is the gluing of two balls along a sphere and has a number other than
zero.  So the space of a surface of genus zero without marked points is not zero.

## Main results

* `DefectTQFT.HandlebodyModel.nontrivial_obj_of_genus_zero`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory DGGPR Set

noncomputable section

universe v

namespace DefectTQFT.HandlebodyModel

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D)

include hθ hD in
/-- **The space of a surface of genus zero without marked points is not zero.** -/
theorem nontrivial_obj_of_genus_zero (S : DecoratedSurface C) (hS : S.marks = ∅)
    (hg : Surface.IsOfType S.surface.carrier 0 0 0) : Nontrivial (Z.obj S) := by
  have htype := hg.isSurfaceOfType
  have := htype.connectedSpace
  have := S.surface.finiteDimensional_cohomologyOne
  have : Subsingleton (singularCohomologyB ℝ S.surface.carrier ℝ 1) := by
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.surface.carrier
    have := pathConnectedSpace_iff_connectedSpace.2 htype.connectedSpace
    exact (Module.finrank_zero_iff (R := ℝ)).1
      (ClosedOrientedManifold.finrank_cohomologyOne_of_isSurfaceOfType htype)
  obtain ⟨φ, hφ, -⟩ := Spanning.exists_diffeomorph_sphere_vectors_of_subsingleton S.surface
    (ι := Empty) (p := Empty.elim) (q := Empty.elim) (fun a => a.elim) (fun a => a.elim)
    (fun a => a.elim) (fun a => a.elim)
  let S₀ : DecoratedSurface C := DecoratedSurface.ofExtended
    ⟨ClosedOrientedManifold.sphere 2, ⊥,
      ClosedOrientedManifold.exists_isIntersectionForm_isLagrangian_sphere ⊥⟩
  suffices h : Nontrivial (Z.obj S₀) by
    obtain ⟨i, -, -⟩ := MappingCylinder.exists_isCylinderOperator Z.isGraphTQFT.1
      (S := S) (T := S₀) φ hφ (by rw [hS, image_empty]; rfl)
    exact i.toLinearEquiv.toEquiv.nontrivial
  obtain ⟨B', j₁, j₂, hB, -⟩ := CGP.UnitBall.exists_isGluing_ball
  let M : DecoratedCobordism DecoratedSurface.empty S₀ :=
    DecoratedCobordism.plain rfl rfl B'.reverse 0
  let N : DecoratedCobordism S₀ DecoratedSurface.empty :=
    DecoratedCobordism.plain rfl rfl B' 0
  obtain ⟨β, hβ, -⟩ := S₀.isLagrangian
  let X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty :=
    DecoratedCobordism.plain rfl rfl (BordismB.sphere 2) (0 + 0 - β.maslovIndexB
      (M.toBordismB.pushLagrangian (DecoratedSurface.empty : DecoratedSurface C).lagrangian)
      S₀.lagrangian
      (N.toBordismB.pullLagrangian (DecoratedSurface.empty : DecoratedSurface C).lagrangian))
  have hX : M.IsGluing N X := by
    have hsM : M.graph.support = ∅ := CobordismGraph.support_withoutRibbons rfl rfl _
    have hsN : N.graph.support = ∅ := CobordismGraph.support_withoutRibbons rfl rfl _
    have hsX : X.graph.support = ∅ := CobordismGraph.support_withoutRibbons rfl rfl _
    have hfM : M.graph.figure = (∅, ∅) := CobordismGraph.figure_withoutRibbons rfl rfl _
    have hfN : N.graph.figure = (∅, ∅) := CobordismGraph.figure_withoutRibbons rfl rfl _
    have hfX : X.graph.figure = (∅, ∅) := CobordismGraph.figure_withoutRibbons rfl rfl _
    refine ⟨j₁, j₂, hB, ?_, ?_, ?_, β, hβ, rfl⟩
    · rw [hsM, hsN, hsX]
      exact ((congrArg₂ (· ∪ ·) (image_empty j₁) (image_empty j₂)).trans (union_empty _)).symm
    · simp [hfM, hfN, hfX, BordismFigure.map]
    · simp [hfM, hfN, hfX, BordismFigure.map]
  refine nontrivial_of_ne (fillingVector Z.map Z.unit M) 0 fun h => ?_
  refine closedValue_plain_sphere_ne_zero hθ hD Z X.weight ?_
  show Z.unit.inv.hom ((Z.unit.hom ≫ Z.map X).hom 1) = 0
  rw [show Z.map X = Z.map M ≫ Z.map N from Z.isGraphTQFT.1.map_comp M N X hX, ← Category.assoc]
  show Z.unit.inv.hom ((Z.map N).hom (fillingVector Z.map Z.unit M)) = 0
  rw [h, map_zero, map_zero]

end DefectTQFT.HandlebodyModel

end
