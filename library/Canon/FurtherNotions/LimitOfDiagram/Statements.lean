import Canon.AlgebraicTopology.Quasicategory.LimitOfDiagram.FinalCone

/-!
# Limits are the final objects of the slice over the diagram

Statement that the definition of limits by the slice `A/F` over a diagram `F : I ⟶ A` agrees with
the one by which the library defines limits.
-/

universe u

open CategoryTheory Simplicial

namespace ComparisonTheorems.LimitOfDiagram

/-- For a diagram `F : I ⟶ A` in an ∞-category `A`, a cone over `F` is a final object of the slice
`A/F` exactly when it is a limit of `F` in the sense of `SSet.IsLimitOfDiagram`: in the ∞-category
of cones formed with the arrows `Δ¹ ⟶ Hom(I, A)`, its mapping space from every cone is
contractible.

Catalogue: qt-thm-w-std-bridge-2-45-is-limit-of-diagram
First proved or stated (we believe): Standard. -/
theorem isFinalObject_iff_isLimitOfDiagram {I A : SSet.{u}} [SSet.Quasicategory A] (F : I ⟶ A)
    (c : (sliceOverDiagram F) _⦋0⦌) :
    IsFinalObject c ↔ SSet.IsLimitOfDiagram F (toConeOver c) := sorry

end ComparisonTheorems.LimitOfDiagram
