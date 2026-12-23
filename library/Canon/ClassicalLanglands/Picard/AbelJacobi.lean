import Canon.ClassicalLanglands.Curve
import Canon.ClassicalLanglands.VectorBundle.DualDet
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiMapExists

/-!
# The Abel–Jacobi map of a curve

The diagonal of a smooth projective curve `X` is an effective divisor of `X × X`, and its line
bundle `O(Δ)`, a family of line bundles on `X` parametrised by `X`, is a morphism from `X` to its
Picard stack: it sends a point `x` to `O(x)`.

## Main definitions

* `FurtherTheory.abelJacobi X`: the Abel–Jacobi map `x ↦ O(x)`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open DerivedGeometry ClassicalLanglands

namespace FurtherTheory

variable {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
  [IsSmoothProjectiveCurve X.hom]

/-- The line bundle `O(Δ)` of the diagonal of `X × X`: the dual of its ideal sheaf. -/
def diagonalBundle : (X ⊗ X).left.LineBundle :=
  ⟨Scheme.Modules.dual (Scheme.Modules.idealModule (lift (𝟙 X) (𝟙 X)).left),
    (DetCohomology.isInvertible_idealModule_section
      (congrArg CommaMorphism.left (lift_snd (𝟙 X) (𝟙 X)))).dual⟩

/-- The Abel–Jacobi map of a smooth projective curve `X`, from `X` to its Picard stack: it sends a
point `x : Spec R ⟶ X` to the line bundle `O(x)` on `X_R`, the inverse image of `O(Δ)` along
`id × x`.

See more: standard notion (Milne, Jacobian Varieties, §2)
Convention: `O(x)` rather than its dual; it takes values in the Picard stack and not in the Jacobian, so no base point is chosen. -/
def abelJacobi : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory :=
  LanglandsStatement.toPicardPrestack (LanglandsStatement.pointOfBundle (diagonalBundle X))

end FurtherTheory

end
