import Canon.AlgebraicTopology.Quasicategory.Operad.Cartesian
import Canon.AlgebraicTopology.TQFT.Extended.ChiralHomology

universe u

namespace SSet

/-- A simplicial set is sifted in the sense of Ayala–Francis–Tanaka, Definition 1.15, exactly when
it is sifted in the sense used for good monoidal ∞-categories: both ask for a nonempty
quasi-category whose diagonal is final, so the two predicates agree by definition.
Catalogue: qt-def-sifted-category. -/
theorem isSiftedCategory_iff_isSifted (K : SSet.{u}) : IsSiftedCategory K ↔ IsSifted K :=
  Iff.rfl

end SSet
