import Canon.AlgebraicTopology.ModelCategory.Monoidal

universe v u

namespace HomotopicalAlgebra

open CategoryTheory MonoidalCategory

example (C : Type u) [Category.{v} C] [MonoidalCategory C] [ModelCategory C]
    [MonoidalModelCategory C] : IsLeftQuillenBifunctor (curriedTensor C) :=
  MonoidalModelCategory.isLeftQuillenBifunctor_tensor

example (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    [MonoidalClosed C] [ModelCategory C] [MonoidalModelCategory C] :
    IsLeftQuillenBifunctor (curriedTensor C) :=
  MonoidalModelCategory.isLeftQuillenBifunctor_tensor

end HomotopicalAlgebra
