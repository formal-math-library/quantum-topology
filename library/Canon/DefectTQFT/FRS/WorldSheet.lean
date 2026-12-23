/-
Oriented world sheets of the construction of correlators of Fuchs, Runkel and Schweigert.
-/
import Canon.DefectTQFT.FRS.BoundaryFields
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Oriented world sheets

An oriented world sheet is a compact oriented surface with finitely many field insertions, inside
and on the boundary, and a left module of the algebra `A` on every piece of the boundary between
insertions.

## Main definitions

* `DefectTQFT.FRS.IsPositivePair`: two tangent vectors of a surface form a positive basis.
* `DefectTQFT.FRS.IsBoundaryPositive`: a tangent vector of the boundary is positive.
* `DefectTQFT.FRS.WorldSheet`: oriented world sheets.
-/

open CategoryTheory MonoidalCategory MonObj
open scoped ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section Surface

open scoped Manifold

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) 1 X]

/-- The coordinates of a tangent vector at `p` in the preferred chart at `p`. -/
def tangentCoord {p : X} (v : TangentSpace (𝓡∂ 2) p) : EuclideanSpace ℝ (Fin 2) := v

/-- The tangent vectors `u`, `v` at the point `p` of the oriented surface with boundary `X` form,
in this order, a positive basis. -/
def IsPositivePair (o : Manifold.Orientation (𝓡∂ 2) X) (p : X)
    (u v : TangentSpace (𝓡∂ 2) p) : Prop :=
  ∃ b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (TangentSpace (𝓡∂ 2) p),
    (∀ i, b i = ![u, v] (Fin.cast finrank_euclideanSpace_fin i)) ∧ b.orientation = o.toFun p

/-- The tangent vector `v` at the boundary point `p` of the oriented surface `X` is tangent to the
boundary and positive for the boundary orientation given by the inward normal: every inward
vector followed by `v` is a positive basis.  In the preferred chart at `p` the boundary is the
line where the coordinate `0` vanishes, and inward vectors have that coordinate positive.

See more: ffrs-tft-construction-rcft p.52
Convention: `o` is the reverse of the source's 2-orientation (see `DefectTQFT.FRS.WorldSheet`); then this is the source's `or(∂X)`: for the source's orientation the surface lies to the left of a positive vector, as on the disc of its two-point function; `p` is meant on the boundary, and at an inner point, outside the source's domain, the same chart condition is a default. -/
def IsBoundaryPositive (o : Manifold.Orientation (𝓡∂ 2) X) (p : X)
    (v : TangentSpace (𝓡∂ 2) p) : Prop :=
  tangentCoord v 0 = 0 ∧
    ∀ n : TangentSpace (𝓡∂ 2) p, 0 < tangentCoord n 0 → IsPositivePair o p n v

end Surface

open scoped Manifold

variable (k : Type w) [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

/-- An oriented world sheet for the algebra `A`: a compact oriented surface, possibly with
boundary, with

* finitely many bulk insertions, at distinct interior points, each with a non-zero tangent vector
  giving the germ of its arc and a bimodule morphism `φ : U ⊗⁺ A ⊗⁻ V ⟶ A`;
* finitely many boundary insertions, at distinct boundary points, each with a non-zero tangent
  vector of the boundary giving the germ of its arc, two left modules `M`, `N` and a module
  morphism `ψ : M ⊗ U ⟶ N`;
* a left module on every segment of the boundary, that is a locally constant function on the
  boundary without its insertion points.  Next to an insertion the segment after it, for the
  boundary orientation, carries `M` and the one before it carries `N`; so the modules of two
  adjacent insertions agree on the segment between them.

See more: ffrs-tft-construction-rcft p.52
Convention: smooth, with the reverse of the source's `or₂(X)` (ends have outward normals); germs are tangent vectors; `M` follows an insertion for `IsBoundaryPositive`; any monoid in a linear braided category and any `U`, `V`, for a special symmetric Frobenius algebra in a modular category and simples. -/
structure WorldSheet (A : C) [MonObj A] where
  /-- The points of the surface. -/
  carrier : Type
  /-- The topology of the surface. -/
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  /-- The charts of the surface. -/
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) carrier]
  [isManifold : IsManifold (𝓡∂ 2) ∞ carrier]
  /-- The orientation of the surface. -/
  orientation : Manifold.Orientation (𝓡∂ 2) carrier
  /-- The bulk insertions. -/
  Bulk : Type
  /-- There are finitely many bulk insertions. -/
  [fintypeBulk : Fintype Bulk]
  /-- The point of a bulk insertion. -/
  bulkPt : Bulk → carrier
  /-- Bulk insertions are inside. -/
  bulkPt_interior : ∀ b, bulkPt b ∈ (𝓡∂ 2).interior carrier
  /-- Distinct bulk insertions are at distinct points. -/
  bulkPt_injective : Function.Injective bulkPt
  /-- The direction of the arc germ of a bulk insertion. -/
  bulkVec : ∀ b, TangentSpace (𝓡∂ 2) (bulkPt b)
  /-- The germ is not constant. -/
  bulkVec_ne_zero : ∀ b, bulkVec b ≠ 0
  /-- The object `U` of a bulk insertion. -/
  bulkLeft : Bulk → C
  /-- The object `V` of a bulk insertion. -/
  bulkRight : Bulk → C
  /-- The bulk field. -/
  bulkField : ∀ b, (bulkLeft b ⊗ A) ⊗ bulkRight b ⟶ A
  /-- It is a morphism of bimodules `U ⊗⁺ A ⊗⁻ V ⟶ A`. -/
  bulkField_mem : ∀ b, bulkField b ∈ bulkFields k A (bulkLeft b) (bulkRight b)
  /-- The boundary insertions. -/
  Bdry : Type
  /-- There are finitely many boundary insertions. -/
  [fintypeBdry : Fintype Bdry]
  /-- The point of a boundary insertion. -/
  bdryPt : Bdry → carrier
  /-- Boundary insertions are on the boundary. -/
  bdryPt_boundary : ∀ b, bdryPt b ∈ (𝓡∂ 2).boundary carrier
  /-- Distinct boundary insertions are at distinct points. -/
  bdryPt_injective : Function.Injective bdryPt
  /-- The direction of the arc germ of a boundary insertion. -/
  bdryVec : ∀ b, TangentSpace (𝓡∂ 2) (bdryPt b)
  /-- The germ is not constant. -/
  bdryVec_ne_zero : ∀ b, bdryVec b ≠ 0
  /-- The germ lies in the boundary. -/
  bdryVec_tangent : ∀ b, tangentCoord (bdryVec b) 0 = 0
  /-- The object `U` of a boundary insertion. -/
  bdryColour : Bdry → C
  /-- The module `M` of a boundary insertion. -/
  bdrySource : Bdry → Mod C A
  /-- The module `N` of a boundary insertion. -/
  bdryTarget : Bdry → Mod C A
  /-- The boundary field. -/
  bdryField : ∀ b, (bdrySource b).X ⊗ bdryColour b ⟶ (bdryTarget b).X
  /-- It is a morphism of left modules. -/
  bdryField_mem : ∀ b, bdryField b ∈ boundaryFields k (bdrySource b) (bdryTarget b) (bdryColour b)
  /-- The module of the segment through a boundary point that is no insertion point. -/
  segmentLabel : ↥((𝓡∂ 2).boundary carrier \ Set.range bdryPt) → Mod C A
  /-- The label is constant on segments. -/
  isLocallyConstant_segmentLabel : IsLocallyConstant segmentLabel
  /-- After an insertion the segment carries `M`, before it `N`. -/
  segmentLabel_near : ∀ b, ∀ v : TangentSpace (𝓡∂ 2) (bdryPt b),
    IsBoundaryPositive orientation (bdryPt b) v →
      ∃ O ∈ 𝓝 (bdryPt b), ∀ x : ↥((𝓡∂ 2).boundary carrier \ Set.range bdryPt), x.1 ∈ O →
        (0 < (extChartAt (𝓡∂ 2) (bdryPt b) x.1 1 - extChartAt (𝓡∂ 2) (bdryPt b) (bdryPt b) 1) *
            tangentCoord v 1 → segmentLabel x = bdrySource b) ∧
        ((extChartAt (𝓡∂ 2) (bdryPt b) x.1 1 - extChartAt (𝓡∂ 2) (bdryPt b) (bdryPt b) 1) *
            tangentCoord v 1 < 0 → segmentLabel x = bdryTarget b)

namespace WorldSheet

variable {k} {A : C} [MonObj A] (X : WorldSheet k A)

instance : TopologicalSpace X.carrier := X.topologicalSpace

instance : T2Space X.carrier := X.t2Space

instance : CompactSpace X.carrier := X.compactSpace

instance : ChartedSpace (EuclideanHalfSpace 2) X.carrier := X.chartedSpace

instance : IsManifold (𝓡∂ 2) ∞ X.carrier := X.isManifold

instance : Fintype X.Bulk := X.fintypeBulk

instance : Fintype X.Bdry := X.fintypeBdry

end WorldSheet

end DefectTQFT.FRS

end
