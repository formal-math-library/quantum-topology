import Canon.ClassicalLanglands.Picard.IdealModule
import Canon.ClassicalLanglands.Picard.Maps
import Canon.Lemmas.CategoryTheory.GrothendieckOfElements

/-!
# Abel–Jacobi maps

A line bundle `L` on `X × X` is a family of line bundles on `X` parametrised by `X`, so it gives a
morphism from `X` to the Picard stack of `X`: a point `x` goes to the inverse image of `L` along
`id × x`.  For the line bundle `O(Δ)` of the diagonal this is the Abel–Jacobi map `x ↦ O(x)`.

## Main definitions

* `LanglandsStatement.toPicardPrestack`: the morphism from `X` to its Picard stack given by a family
  of line bundles parametrised by `X`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry
open scoped CategoryTheory.Bicategory

noncomputable section

variable {k : CommRingCat.{u}} {X : Over (Spec k)}

namespace LanglandsStatement

/-- Points of `X` are compatible with maps of algebras. -/
theorem op_point_comp {p q : ((Scheme.schemePoints k).obj X).Elements} (φ : p ⟶ q) :
    Quiver.Hom.op (X := (algSpec k).obj (op p.1)) (Y := X) p.2 ≫ (algSpec k).rightOp.map φ.1 =
      Quiver.Hom.op (X := (algSpec k).obj (op q.1)) (Y := X) q.2 :=
  congrArg Quiver.Hom.op φ.2

/-- A line bundle on `X × X`, as a point of the Picard stack over `X`. -/
def pointOfBundle (L : (X ⊗ X).left.LineBundle) : (picardStack X).obj ⟨op X⟩ :=
  ⟨L⟩

/-- A point of the Picard stack over `X` gives a line bundle over each point of `X`: its inverse
image along the point. -/
def bundlesOfPoints (c : (picardStack X).obj ⟨op X⟩) :
    ((Scheme.schemePoints k).obj X).Elements ⥤ Pseudofunctor.Grothendieck (picardPoints X) :=
  CategoryTheory.Pseudofunctor.Grothendieck.ofElements (algSpec k).rightOp (picardStack X) c
    (P := (Scheme.schemePoints k).obj X) (fun p ↦ p.2.op) (fun φ ↦ op_point_comp φ)

/-- A point `c` of the Picard stack over `X` as a morphism from `X`: it sends a point `x` to the
inverse image of `c` along `x`. -/
def toPicardPrestack (c : (picardStack X).obj ⟨op X⟩) :
    (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory where
  toFunctor := bundlesOfPoints c
  w := rfl

end LanglandsStatement

end
