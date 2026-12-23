import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

open MonoidalCategory in
/-- A functor `F : C₁ ⥤ C₂` between monoidal (in the source: braided) categories is a
*quasitensor equivalence* if it is an equivalence of categories and for all objects `M N` there
exists some isomorphism `F (M ⊗ N) ≅ F M ⊗ F N`; no naturality or coherence of these
isomorphisms is required, and nothing is asked of the unit or the braidings.

Regime: the source assumes `C₁` and `C₂` braided; here they are only monoidal and no braiding
enters the definition; recovered by taking `C₁` and `C₂` with `BraidedCategory` instances.
Readings: the equivalence required in the source is read as a bare equivalence of the
underlying categories (a parenthetical remark there waives the compatibilities); the order of
the factors, `F M ⊗ F N` and not `F N ⊗ F M`, is the source's, and is a real choice only for
non-braided categories.

See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, unnumbered (pdf p. 20).
Catalogue: rt-def-quasitensor-equivalence. -/
def Functor.IsQuasitensorEquivalence {C₁ : Type u₁} [Category.{v₁} C₁] [MonoidalCategory C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] [MonoidalCategory C₂] (F : C₁ ⥤ C₂) : Prop :=
  F.IsEquivalence ∧ ∀ M N : C₁, Nonempty (F.obj (M ⊗ N) ≅ F.obj M ⊗ F.obj N)

end CategoryTheory
