import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamChart
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferSections

/-!
# Charts adapted to a smooth morphism

A chart of a morphism `f : X ⟶ Y` of relative dimension `d` is an affine open of `X` over an
affine open of `Y`, with coordinates of which the first are those pulled back from `Y`. The others
are coordinates of the fibres, and their derivations present the transfer bimodules.

## Main definitions

* `ClassicalLanglands.SixOperations.FibreChart`: the charts.
* `ClassicalLanglands.SixOperations.FibreChart.ops`: the derivations along the fibres.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands.SixOperations

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}

/-- An affine chart of `X` over one of `Y` with coordinates extending those of `Y` by `d`
others. -/
structure FibreChart (f : X ⟶ Y) (d : ℕ) where
  /-- The open of the source. -/
  source : X.left.Opens
  /-- The open of the target. -/
  target : Y.left.Opens
  isAffineOpen_source : IsAffineOpen source
  isAffineOpen_target : IsAffineOpen target
  source_le : source ≤ f.left ⁻¹ᵁ target
  /-- The number of coordinates of the target. -/
  dim : ℕ
  /-- The coordinates of the target. -/
  targetCoord : CoordinateSystem k Γ(Y.left, target) (Fin dim)
  /-- The coordinates of the source. -/
  sourceCoord : CoordinateSystem k Γ(X.left, source) (Fin (dim + d))
  coord_castAdd : ∀ i, sourceCoord.coord (Fin.castAdd d i) =
    pullbackSections f source_le (targetCoord.coord i)

namespace FibreChart

variable [CharZero k] {f : X ⟶ Y} {d : ℕ} (c : FibreChart f d)

open RelativeDeRham in
/-- The derivations along the fibres, as operators on the chart. -/
abbrev ops : Fin d → (differentialOperatorSheaf X).obj.obj (op c.source) :=
  chartOps X c.isAffineOpen_source c.sourceCoord (Fin.natAdd c.dim)

/-- The derivations along the fibres commute. -/
theorem commute_ops (l l' : Fin d) : Commute (c.ops l) (c.ops l') :=
  RelativeDeRham.commute_chartOps X c.isAffineOpen_source c.sourceCoord _ l l'

/-- The derivations along the fibres are regular on the right near every point of the chart. -/
theorem isLocallyRightRegular_ops :
    SheafRightQuotient.IsLocallyRightRegular (differentialOperatorSheaf X) c.ops :=
  RelativeDeRham.isLocallyRightRegular_op X c.isAffineOpen_source c.sourceCoord _
    (Fin.natAdd_injective _ _)

end FibreChart

end ClassicalLanglands.SixOperations

end
