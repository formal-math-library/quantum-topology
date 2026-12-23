import Mathlib.AlgebraicTopology.ModelCategory.CategoryWithCofibrations
import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.Connected.PathConnected

/-!
# Homotopical categories

This file introduces three notions.

* `CategoryTheory.MorphismProperty.HasTwoOutOfSixProperty` says that a class of morphisms
  satisfies two out of six.
* `HomotopicalAlgebra.HomotopicalCategory` is a category whose weak equivalences include all
  identities, are stable under composition and satisfy two out of six.
* `CategoryTheory.EnrichedCategory.HomotopyCategory` is obtained from a category enriched in
  topological spaces by taking path components of the spaces of morphisms.
-/

universe w v u

open CategoryTheory
open MonoidalCategory MorphismProperty

namespace CategoryTheory

namespace MorphismProperty

/-- `W` has the two out of six property when, for every composable triple `p`, `q`, `r` with
both `p ≫ q` and `q ≫ r` in `W`, each of `p`, `q`, `r` and `p ≫ q ≫ r` is in `W` too. -/
class HasTwoOutOfSixProperty {A : Type u} [Category.{v} A]
    (W : MorphismProperty A) : Prop where
  /-- If the two partial composites of a composable triple are in `W`, then so are its members
  and its total composite. -/
  of_twoOutOfSix {a b c d : A}
    (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d)
    (left : W (p ≫ q))
    (right : W (q ≫ r)) :
    W p ∧ W q ∧ W r ∧ W (p ≫ q ≫ r)

end MorphismProperty

end CategoryTheory

namespace HomotopicalAlgebra

/-- A category is homotopical when it carries a class of weak equivalences which has every
identity as a member, is stable under composition, and satisfies two out of six. -/
class HomotopicalCategory (A : Type u) [Category.{v} A]
    extends CategoryWithWeakEquivalences A where
  /-- The class of weak equivalences contains identities and is stable under composition. -/
  isMultiplicative : IsMultiplicative weakEquivalences
  /-- Two out of six holds for the weak equivalences. -/
  twoOutOfSix : HasTwoOutOfSixProperty weakEquivalences

/-- In a homotopical category, the class of weak equivalences is multiplicative. -/
instance (A : Type u) [Category.{v} A] [hA : HomotopicalCategory A] :
    (weakEquivalences A).IsMultiplicative :=
  hA.isMultiplicative

/-- In a homotopical category, the class of weak equivalences satisfies two out of six. -/
instance (A : Type u) [Category.{v} A] [hA : HomotopicalCategory A] :
    (weakEquivalences A).HasTwoOutOfSixProperty :=
  hA.twoOutOfSix

end HomotopicalAlgebra

namespace CategoryTheory

namespace EnrichedCategory

/-- The objects of the homotopy category of a topologically enriched category `E`: they are
simply the objects of `E`. -/
def HomotopyCategory (E : Type u) : Type u := E

/-- The category structure on the homotopy category. Its morphisms are the path components of
the enriched morphism spaces, with identities and composition induced by the enrichment. -/
instance HomotopyCategory.category {E : Type u} [EnrichedCategory TopCat.{w} E] :
    Category.{w} (HomotopyCategory E) where
  Hom a b := ZerothHomotopy (EnrichedCategory.Hom (V := TopCat.{w}) (C := E) a b)
  id a := ZerothHomotopy.mk (eId TopCat.{w} (C := E) a PUnit.unit)
  comp {a b c} :=
    Quotient.map₂ (fun p q => eComp TopCat.{w} (C := E) a b c (p, q))
      fun _ _ hp _ _ hq =>
        (Joined.prod hp hq).map (eComp TopCat.{w} (C := E) a b c).hom.continuous
  id_comp {a b} := by
    rintro ⟨p⟩
    have key := ConcreteCategory.congr_hom
      (EnrichedCategory.id_comp (V := TopCat.{w}) (C := E) a b) p
    exact congrArg ZerothHomotopy.mk key
  comp_id {a b} := by
    rintro ⟨p⟩
    have key := ConcreteCategory.congr_hom
      (EnrichedCategory.comp_id (V := TopCat.{w}) (C := E) a b) p
    exact congrArg ZerothHomotopy.mk key
  assoc {a b c d} := by
    rintro ⟨p⟩ ⟨q⟩ ⟨r⟩
    refine congrArg ZerothHomotopy.mk <|
      ConcreteCategory.congr_hom
        (EnrichedCategory.assoc (V := TopCat.{w}) (C := E) a b c d) (p, (q, r))

end EnrichedCategory

end CategoryTheory
