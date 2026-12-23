/-
Mapping cylinders of diffeomorphisms which move the Lagrangian subspace, and their composites.
-/
import Canon.Bordism.Glue
import Canon.Bordism.SumDiffeomorph
import Canon.DGGPR.CobordismOperations
import Canon.DGGPR.DecoratedSurface
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.CylinderUnitLeft
import Canon.Lemmas.Bordism.ExtendedMorphismLaws
import Canon.Lemmas.Bordism.Relabel
import Canon.Lemmas.Bordism.SumLagrangian
import Canon.Lemmas.CGP.CylinderCobordism
import Canon.Lemmas.CGP.CylinderMap
import Canon.Lemmas.CGP.CylinderPoint
import Canon.Lemmas.CGP.CylinderUnique
import Canon.Lemmas.CGP.GluingDiffeomorphic
import Canon.Lemmas.CGP.GluingExists.CoreFigure
import Canon.Lemmas.CGP.GluingExists.Cover
import Canon.Lemmas.CGP.GluingExists.Drawing
import Canon.Lemmas.CGP.GluingExists.EndGerm
import Canon.Lemmas.CGP.GluingExists.Fibre
import Canon.Lemmas.CGP.GluingExists.Joint
import Canon.Lemmas.CGP.GluingMappingCylinder
import Canon.Lemmas.CGP.GraphCollar
import Canon.Lemmas.CGP.PositiveLoop
import Canon.Lemmas.CGP.RightUnit
import Canon.Lemmas.CGP.Union.Figure
import Canon.Lemmas.DGGPR.EmptyUnion
import Canon.Lemmas.DGGPR.LawsHold.CollarAbsorption
import Canon.Lemmas.DGGPR.LawsHold.CylinderGluing
import Canon.Lemmas.DGGPR.LawsHold.CylinderUnique
import Canon.Lemmas.DGGPR.LawsHold.CylinderUnit
import Canon.Lemmas.DGGPR.LawsHold.FigureSeam
import Canon.Lemmas.DGGPR.LawsHold.GluingCongr
import Canon.Lemmas.DGGPR.LawsHold.GraphCollar
import Canon.Lemmas.DGGPR.LawsHold.Relabel
import Canon.Lemmas.DGGPR.LawsHold.Ribbons
import Canon.Lemmas.DGGPR.LawsHold.Support
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.DGGPR.Operations.CoreFigure
import Canon.Lemmas.DGGPR.Operations.Cylinder
import Canon.Lemmas.DGGPR.Operations.Gluing
import Canon.Lemmas.DGGPR.Operations.Gluing.Chart
import Canon.Lemmas.DGGPR.Operations.Gluing.FaceGerms
import Canon.Lemmas.DGGPR.Operations.Gluing.Graph
import Canon.Lemmas.DGGPR.Operations.Gluing.Joint
import Canon.Lemmas.DGGPR.Operations.Gluing.Seams
import Canon.Lemmas.DGGPR.Universal.Laws
import Canon.Lemmas.DGGPR.Universal.SurfaceIso
import Canon.Lemmas.Manifold.CollarTwist
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# Mapping cylinders and Lagrangian subspaces

A decorated cobordism may be read between the same surfaces with other Lagrangian subspaces; only
the weights of gluings see the difference.  So every orientation-preserving diffeomorphism which
carries the marked points has a mapping cylinder, and two of them glue to the mapping cylinder of
the composite with weight minus a Maslov index.

## Main definitions

* `DefectTQFT.MappingCylinder.rechoose S L hL`: `S` with the Lagrangian subspace `L`.
* `DefectTQFT.MappingCylinder.reread M`: a cobordism between the surfaces with other Lagrangians.
* `DefectTQFT.MappingCylinder.reweight M n`: a cobordism with the weight `n`.

## Main results

* `DefectTQFT.MappingCylinder.exists_cylinder`: cylinders exist.
* `DefectTQFT.MappingCylinder.gluing_cylinder`: composites of cylinders, with the weight.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory DGGPR Set

noncomputable section

universe v u

namespace DefectTQFT.MappingCylinder

variable {C : Type u} {R S T : DecoratedSurface C}

/-- The decorated surface `S` with the Lagrangian subspace `L`. -/
def rechoose (S : DecoratedSurface C)
    (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (hL : S.surface.IsLagrangianB L) : DecoratedSurface C :=
  { S with lagrangian := L, isLagrangian := hL }

variable (S T) in
/-- A diffeomorphism which preserves orientations pulls a Lagrangian subspace to one. -/
theorem isLagrangianB_comap (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f) :
    T.surface.IsLagrangianB
      (S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩)) :=
  ⟨T.toExtendedSurface.intersectionForm, T.toExtendedSurface.isIntersectionForm_intersectionForm,
    T.toExtendedSurface.isLagrangianB_intersectionForm_push (Y := S.toExtendedSurface)
      (ClosedOrientedManifold.IsotopyClass.mk ⟨f, hf⟩)⟩

/-- A diffeomorphism carrying orientation and marked points, as an isomorphism onto the target
with the pushed Lagrangian subspace. -/
def pushIso (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hm : MarkedPoint.map f '' S.marks = T.marks) :
    SurfaceIso S (rechoose T _ (isLagrangianB_comap S T f hf)) where
  toDiffeomorph := f
  preserves := hf
  image_marks := hm
  comap_lagrangian := rfl

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)} {hL : S.surface.IsLagrangianB L}
  {L' : Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1)}
  {hL' : T.surface.IsLagrangianB L'}

/-- A graph, between the surfaces with other Lagrangian subspaces. -/
def rereadGraph {W : BordismB S.surface T.surface} (G : CobordismGraph (S := S) (S' := T) W) :
    CobordismGraph (S := rechoose S L hL) (S' := rechoose T L' hL') W where
  bottom := G.bottom
  top := G.top
  diagram := G.diagram
  nhd := G.nhd
  chart := G.chart
  isOpen_nhd := G.isOpen_nhd
  support_subset_nhd := G.support_subset_nhd
  contMDiffOn_chart := G.contMDiffOn_chart
  injOn_chart := G.injOn_chart
  preservesAt_chart := G.preservesAt_chart
  bottom_end := G.bottom_end
  marks_bottom := G.marks_bottom
  top_end := G.top_end
  marks_top := G.marks_top

variable (L hL L' hL') in
/-- A decorated cobordism read between the surfaces with other Lagrangian subspaces, with the
same manifold, graph and weight. -/
def reread (M : DecoratedCobordism S T) :
    DecoratedCobordism (rechoose S L hL) (rechoose T L' hL') :=
  ⟨M.toBordismB, rereadGraph M.graph, M.weight⟩

/-- A decorated cobordism with the weight `n`. -/
def reweight (M : DecoratedCobordism S T) (n : ℤ) : DecoratedCobordism S T :=
  ⟨M.toBordismB, M.graph, n⟩

/-- **Mapping cylinders exist** for every diffeomorphism carrying orientation and marked points,
whatever the Lagrangian subspaces. -/
theorem exists_cylinder (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hm : MarkedPoint.map f '' S.marks = T.marks) :
    ∃ A : DecoratedCobordism S T, A.IsMappingCylinder f := by
  obtain ⟨A, -, hA⟩ := DecoratedCobordism.exists_isMappingCylinder (pushIso f hf hm)
  exact ⟨reread (T := rechoose T _ (isLagrangianB_comap S T f hf)) S.lagrangian S.isLagrangian
    T.lagrangian T.isLagrangian A, hA⟩

/-- The Lagrangian subspaces of the ends move through the two cylinders. -/
theorem cylinder_gluing_weight {A : DecoratedCobordism R S} {B : DecoratedCobordism S T}
    {f : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {h : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hA : A.IsMappingCylinder f) (hB : B.IsMappingCylinder h)
    {X : DecoratedCobordism R T} (hX : A.IsGluing B X) :
    X.weight = -S.toExtendedSurface.intersectionForm.maslovIndexB
      (R.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩)) S.lagrangian
      (T.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨h, h.continuous⟩)) := by
  obtain ⟨ψ, hψ, -, hwA⟩ := hA
  obtain ⟨χ, hχ, -, hwB⟩ := hB
  obtain ⟨-, -, -, -, -, -, β, hβ, hw⟩ := hX
  rw [hw, hwA, hwB, hψ.pushLagrangian_eq, hχ.pullLagrangian_eq,
    ← S.toExtendedSurface.isIntersectionForm_intersectionForm.eq hβ, add_zero, zero_sub]

/-- **Composites of mapping cylinders.**  A gluing of the cylinders of `f` and `h` is the cylinder
of the composite with the weight changed. -/
theorem gluing_cylinder {A : DecoratedCobordism R S} {B : DecoratedCobordism S T}
    {f : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {h : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : R.surface.orientation.Preserves S.surface.orientation f)
    (hh : S.surface.orientation.Preserves T.surface.orientation h)
    (hmf : MarkedPoint.map f '' R.marks = S.marks) (hmh : MarkedPoint.map h '' S.marks = T.marks)
    (hA : A.IsMappingCylinder f) (hB : B.IsMappingCylinder h)
    {X Y : DecoratedCobordism R T} (hX : A.IsGluing B X)
    (hY : Y.IsMappingCylinder (f.trans h)) : X.IsDiffeomorphic (reweight Y X.weight) := by
  let g := pushIso f hf hmf
  let S₀ := rechoose S _ (isLagrangianB_comap R S f hf)
  let g' : SurfaceIso S₀ (rechoose T _ (isLagrangianB_comap S₀ T h hh)) :=
    pushIso (S := S₀) h hh hmh
  let A₀ := reread R.lagrangian R.isLagrangian _ (isLagrangianB_comap R S f hf) A
  let B₀ := reread _ (isLagrangianB_comap R S f hf) _ (isLagrangianB_comap S₀ T h hh) B
  let Y₀ := reread R.lagrangian R.isLagrangian _ (isLagrangianB_comap S₀ T h hh) Y
  obtain ⟨j₁, j₂, hg, hsupp, hfig₁, hfig₂, β, hβ, hw⟩ := hX
  let X₀ := reweight (reread R.lagrangian R.isLagrangian _ (isLagrangianB_comap S₀ T h hh) X)
    (A.weight + B.weight - β.maslovIndexB (A₀.toBordismB.pushLagrangian R.lagrangian) S₀.lagrangian
      (B₀.toBordismB.pullLagrangian (rechoose T _ (isLagrangianB_comap S₀ T h hh)).lagrangian))
  have hX₀ : A₀.IsGluing B₀ X₀ := ⟨j₁, j₂, hg, hsupp, hfig₁, hfig₂, β, hβ, rfl⟩
  have hA₀ : A₀.IsMappingCylinder g.toDiffeomorph := hA
  have hB₀ : B₀.IsMappingCylinder g'.toDiffeomorph := hB
  have hY₀ : Y₀.IsMappingCylinder (g.trans g').toDiffeomorph := hY
  obtain ⟨ψ, hψ, hfig, -⟩ := hA₀.isDiffeomorphic_gluing hB₀ hX₀ hY₀
  exact ⟨ψ, hψ, hfig, rfl⟩

end DefectTQFT.MappingCylinder

end
