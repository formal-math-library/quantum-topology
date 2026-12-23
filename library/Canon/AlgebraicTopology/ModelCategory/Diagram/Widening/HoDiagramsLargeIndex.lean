import Canon.AlgebraicTopology.ModelCategory.Diagram.Sanity

universe v u

open CategoryTheory HomotopicalAlgebra

namespace HomotopicalAlgebra.WideningProbe

/-- The localisation functor `(Type ⥤ M) ⥤ Ho(M^Type)`, for the large index category `Type` and
any `M` with weak equivalences; it is a localisation at the objectwise weak equivalences.
See more: Dugger, A primer on homotopy colimits, Remark 19.6.
Catalogue: ht-con-homotopy-category-of-diagrams-ho-m-i-without-a-model-structu. -/
theorem isLocalization_Q_largeIndex (M : Type u) [Category.{v} M]
    [CategoryWithWeakEquivalences M] :
    (DiagramHomotopyCategory.Q Type M).IsLocalization
      ((weakEquivalences M).functorCategory Type) :=
  DiagramHomotopyCategory.isLocalization_Q Type M

end HomotopicalAlgebra.WideningProbe
