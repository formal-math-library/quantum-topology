import Mathlib.CategoryTheory.Sites.Sieves

universe v u

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C]

namespace Presieve

/-- A family of morphisms into `X`, given as the presieve `R` of its arrows, is jointly
epimorphic (an epimorphic family) if two morphisms `g h : X ⟶ Z` which agree after composition
with every member `f : Y ⟶ X` of the family are equal. In a topos these are exactly the covering
families of the canonical topology, the covering families of SGA 4 and of the source. The empty
family is jointly epimorphic on `X` exactly when every two parallel maps out of `X` are equal.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, §10.3, unnumbered
(topos-theoretic digression), p. 79.
Catalogue: nt-def-quasicompact-object. -/
def IsJointlyEpimorphic {X : C} (R : Presieve X) : Prop :=
  ∀ ⦃Z : C⦄ (g h : X ⟶ Z), (∀ ⦃Y : C⦄ (f : Y ⟶ X), R f → f ≫ g = f ≫ h) → g = h

end Presieve

/-- An object `X` of a topos is quasicompact if every covering family of `X` (every jointly
epimorphic family `(X_i ⟶ X)`) admits a finite subfamily which is still covering. An initial
object is quasicompact, with the empty subfamily. The definition is stated for any category;
in a topos it is the source's (and SGA 4, VI.1.1's) notion.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, §10.3, unnumbered
(topos-theoretic digression), p. 79.
Catalogue: nt-def-quasicompact-object. -/
def IsQuasicompact (X : C) : Prop :=
  ∀ R : Presieve X, R.IsJointlyEpimorphic →
    ∃ R' ≤ R, R'.uncurry.Finite ∧ R'.IsJointlyEpimorphic

/-- An object `Z` is quasiseparated if, for every two quasicompact objects `X`, `Y`
with maps `f : X ⟶ Z`, `g : Y ⟶ Z`, the fibre product `X ×_Z Y` is quasicompact. The fibre product
is any pullback square `P ⟶ X`, `P ⟶ Y` over `f`, `g` (`IsPullback`), so that the condition is
invariant under the choice of fibre product; in a topos all of them exist.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, §10.3, unnumbered
(topos-theoretic digression), p. 79.
Catalogue: nt-def-quasiseparated-object. -/
def IsQuasiseparated (Z : C) : Prop :=
  ∀ ⦃X Y P : C⦄ (f : X ⟶ Z) (g : Y ⟶ Z) (fst : P ⟶ X) (snd : P ⟶ Y),
    IsQuasicompact X → IsQuasicompact Y → IsPullback fst snd f g → IsQuasicompact P

/-- An object of a topos is qcqs if it is both quasicompact and quasiseparated.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, §10.3, unnumbered
(topos-theoretic digression), p. 79.
Catalogue: nt-def-quasicompact-quasiseparated-object. -/
structure IsQcqs (X : C) : Prop where
  /-- A qcqs object is quasicompact. -/
  isQuasicompact : IsQuasicompact X
  /-- A qcqs object is quasiseparated. -/
  isQuasiseparated : IsQuasiseparated X

end CategoryTheory
