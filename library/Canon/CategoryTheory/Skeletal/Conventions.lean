import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Pseudofunctor
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.CategoryTheory.Bicategory.Grothendieck
import Mathlib.CategoryTheory.FintypeCat
import Mathlib.CategoryTheory.MorphismProperty.Concrete
import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem
import Mathlib.CategoryTheory.Skeletal
import Mathlib.CategoryTheory.Widesubcategory

universe v u

open CategoryTheory

namespace ModuleCat

/-- The category of (homologically graded, `ℤ`-indexed) chain complexes of left `k`-modules,
the dg category from which the ∞-category `Mod_k` of `k`-modules is obtained by inverting the
quasi-isomorphisms (`ModuleCat.Complexes.quasiIso`). Mathlib has no ∞-categorical localisation
or dg nerve, so `Mod_k` is presented by this pair; `Mod_ℤ` is the case `k = ℤ`.

See more: Ayala–Francis, Factorization homology of topological manifolds, §1, Notation.
Catalogue: qt-not-category-of-modules-over-a-ring. -/
abbrev Complexes (k : Type u) [Ring k] : Type (u + 1) :=
  ChainComplex (ModuleCat.{u} k) ℤ

/-- The quasi-isomorphisms of chain complexes of `k`-modules (maps inducing isomorphisms on all
homology modules): the weak equivalences whose inversion turns `ModuleCat.Complexes k` into the
∞-category `Mod_k`.

See more: Ayala–Francis, Factorization homology of topological manifolds, §1, Notation.
Catalogue: qt-not-category-of-modules-over-a-ring. -/
abbrev Complexes.quasiIso (k : Type u) [Ring k] : MorphismProperty (Complexes k) :=
  HomologicalComplex.quasiIso (ModuleCat.{u} k) (ComplexShape.down ℤ)

end ModuleCat

namespace CommRingCat

/-- The category `Ring+` of pairs `(A, M)` of a commutative ring `A` and an `A`-module `M`; a
morphism `(A, M) ⟶ (B, N)` is a ring map `f : A ⟶ B` with an `A`-linear map `M ⟶ f^* N`
(restriction of scalars). It is the contravariant Grothendieck construction of the
pseudofunctor `A ↦ ModuleCat A`, functorial by restriction of scalars.

See more: Lurie, Higher Algebra, p. 1278, prose.
Catalogue: qt-con-category-of-pairs-ring-module. -/
abbrev ModulePair :=
  Pseudofunctor.CoGrothendieck CommRingCat.moduleCatRestrictScalarsPseudofunctor.{u, u}

/-- The forgetful functor `G0 : Ring+ ⥤ Ring`, `(A, M) ↦ A`, `(f, f') ↦ f`; its fiber over `A`
is the category of `A`-modules.

See more: Lurie, Higher Algebra, p. 1278, prose.
Catalogue: qt-con-category-of-pairs-ring-module. -/
noncomputable abbrev ModulePair.forget : ModulePair.{u} ⥤ CommRingCat.{u} :=
  Pseudofunctor.CoGrothendieck.forget _

end CommRingCat

namespace FintypeCat

/-- The property of a finite set of having at most `n` elements.

See more: Lurie, Higher Algebra, Theorem 6.1.5.1, parenthetical.
Catalogue: qt-not-category-of-finite-sets-of-bounded-cardinality. -/
def cardLE (n : ℕ) : ObjectProperty FintypeCat.{u} :=
  fun X => Nat.card X ≤ n

/-- `Fin_{≤n}`: the full subcategory of finite sets with at most `n` elements (all maps between
them). The empty set is an object for every `n`; `Fin_{≤0}` has only empty sets.

See more: Lurie, Higher Algebra, Theorem 6.1.5.1, parenthetical.
Catalogue: qt-not-category-of-finite-sets-of-bounded-cardinality. -/
abbrev BoundedCard (n : ℕ) : Type (u + 1) :=
  (cardLE.{u} n).FullSubcategory

/-- `Fin^inj`: finite sets (the empty set included) and injective maps, as the wide subcategory
of `FintypeCat` on the injections.

See more: Ayala–Francis–Tanaka, Factorization homology of stratified spaces, p. 13, prose (proof
of Lemma 1.19).
Catalogue: qt-not-fininj-the-category-of-finite-sets-and-injections. -/
abbrev Inj : Type (u + 1) :=
  WideSubcategory (MorphismProperty.injective FintypeCat.{u})

end FintypeCat

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- An orthogonal factorization system `(E, M)` on `C`: every morphism factors as a morphism of
`E` followed by one of `M`; `E` is exactly the class of maps with the left lifting property
against `M`, and `M` exactly the class of maps with the right lifting property against `E`
(together: a weak factorization system); and the diagonal filler of every square with left side
in `E` and right side in `M` is unique: two maps `l₁ l₂ : B ⟶ X` agreeing after `i` and before
`p` are equal.

See more: Schommer-Pries, The classification of two-dimensional extended topological field
theories (thesis), Definition 2.61.
Catalogue: qt-def-orthogonal-factorization-system. -/
class IsOrthogonalFactorizationSystem (E M : MorphismProperty C) : Prop
    extends IsWeakFactorizationSystem E M where
  /-- Diagonal fillers of `E`-`M` squares are unique. -/
  lift_unique ⦃A B X Y : C⦄ (i : A ⟶ B) (p : X ⟶ Y) (hi : E i) (hp : M p)
    (l₁ l₂ : B ⟶ X) (h₁ : i ≫ l₁ = i ≫ l₂) (h₂ : l₁ ≫ p = l₂ ≫ p) : l₁ = l₂

end CategoryTheory.MorphismProperty
