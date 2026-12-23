import Mathlib.Geometry.Manifold.Bordism
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Orientation

open Manifold Module Set Topology
open scoped ContDiff

noncomputable section

namespace SingularManifold

variable {X : Type*} [TopologicalSpace X] {k : WithTop ℕ∞}
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

structure Bordism.{u} (s t : SingularManifold.{u} X k I) where
  W : Type u
  [topologicalSpace : TopologicalSpace W]
  [chartedSpace : ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W]
  [isManifold : IsManifold (I.prod (𝓡∂ 1)) k W]
  [compactSpace : CompactSpace W]
  [t2Space : T2Space W]
  F : W → X
  continuous_F : Continuous F
  incl : s.M ⊕ t.M → W
  isSmoothEmbedding_incl : IsSmoothEmbedding I (I.prod (𝓡∂ 1)) k incl
  range_incl : range incl = (I.prod (𝓡∂ 1)).boundary W
  F_comp_incl : F ∘ incl = Sum.elim s.f t.f

attribute [instance] Bordism.topologicalSpace Bordism.chartedSpace Bordism.isManifold
  Bordism.compactSpace Bordism.t2Space

variable (X k I) in
def bordismRelations.{u} :
    AddSubgroup (FreeAbelianGroup {s : SingularManifold.{u} X k I // T2Space s.M}) :=
  AddSubgroup.closure
    ({x | ∃ s t : {s : SingularManifold.{u} X k I // T2Space s.M},
        Nonempty (Bordism s.1 t.1) ∧ x = .of s - .of t} ∪
      {x | ∃ r s t : {s : SingularManifold.{u} X k I // T2Space s.M},
        r.1 = s.1.sum t.1 ∧ x = .of r - .of s - .of t})

end SingularManifold

abbrev UnorientedBordismGroup.{u} (X : Type*) [TopologicalSpace X]
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless] : Type _ :=
  FreeAbelianGroup {s : SingularManifold.{u} X ∞ I // T2Space s.M} ⧸
    SingularManifold.bordismRelations X ∞ I

def UnorientedBordismGroup.mk.{u} {X : Type*} [TopologicalSpace X]
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    (s : SingularManifold.{u} X ∞ I) [T2Space s.M] :
    UnorientedBordismGroup.{u} X I :=
  QuotientAddGroup.mk (FreeAbelianGroup.of ⟨s, inferInstance⟩)
