import Canon.CategoryTheory.Presentable.DGCategory.Monoidal
import Canon.AlgebraicTopology.Quasicategory.Operad.OperadicColimit

open CategoryTheory Simplicial

namespace SSet

universe w u

/-- A *cocomplete symmetric monoidal* ∞-category: a symmetric monoidal ∞-category
`p : C^⊗ ⟶ N(Fin∗)` whose underlying ∞-category is cocomplete and whose tensor product commutes
with small colimits in each variable.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §B.1.2, unnumbered.
Catalogue: rt-def-cocomplete-symmetric-monoidal-category. -/
def IsCocompleteSymmetricMonoidal {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u}) : Prop :=
  IsSymmetricMonoidalInfinityCategory p ∧
    IsCompatibleWithColimits (𝟙 finPointedNerve.{u}) p {K | ∀ n, Small.{w} (K.obj n)}

end SSet
