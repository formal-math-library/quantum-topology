import Canon.CategoryTheory.Triangulated.Octahedron
import Canon.CategoryTheory.Triangulated.ExtensionClosure
import Canon.CategoryTheory.Triangulated.TStructure.Defs
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

namespace CategoryTheory

open Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]

namespace Pretriangulated

/-- In a pretriangulated category, `Y` is an *extension of `Z` by `X`* if there is a
distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧`. The order matters: `X` is the sub-object end and
`Z` the quotient end; for instance `0` is an extension of `X⟦1⟧` by `X`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 1.2.6.
Catalogue: rt-def-extension. -/
def IsExtension (X Y Z : C) : Prop :=
  ∃ (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang C

end Pretriangulated

namespace ObjectProperty

variable (P : ObjectProperty C)

/-- BBD's standing hypothesis 1.2.0 on a full subcategory `P` of a triangulated category: the
negative `Hom`s vanish, `Hom^i(X, Y) = Hom(X, Y⟦i⟧) = 0` (Mathlib's `ShiftedHom X Y i`) for all
`X, Y` in `P` and all `i < 0`. Degree `0` is not constrained. The empty subcategory satisfies it.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 1.2.0.
Catalogue: rt-def-standing-setup-1-2-subcategories-vanishing-negative-hom. -/
def NegShiftedHomVanishing : Prop :=
  ∀ ⦃X Y : C⦄, P X → P Y → ∀ n : ℤ, n < 0 → ∀ f : X ⟶ Y⟦n⟧, f = 0

/-- A morphism `f : X ⟶ Y` between objects of the full subcategory `P` is *`P`-admissible* if it
is the base of a diagram (1.2.2.1): for some cone `S` of `f` (a distinguished triangle
`X ⟶ Y ⟶ S ⟶ X⟦1⟧`), there is a distinguished triangle `N⟦1⟧ ⟶ S ⟶ K ⟶ N⟦1⟧⟦1⟧` with `N` and
`K` in `P` (under 1.2.0, `N` is then a kernel and `K` a cokernel of `f` in `P`, BBD 1.2.2). The
other edges of (1.2.2.1) are composites of these, and since cones are unique up to isomorphism
the choice of `S` does not matter.
Mathlib's `Triangulated.AbelianSubcategory.admissibleMorphism ι` is the same notion for a functor
`ι : A ⥤ C` (with every cone of `ι.map f` in place of some cone); for `ι = P.ι` it agrees with
this one (`isAdmissibleMorphism_iff_admissibleMorphism`, in the sanity module).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 1.2.3.
Catalogue: rt-def-admissible-morphism. -/
def IsAdmissibleMorphism {X Y : C} (f : X ⟶ Y) : Prop :=
  P X ∧ P Y ∧ ∃ S : C, IsCone f S ∧
    ∃ (N K : C) (α : N⟦(1 : ℤ)⟧ ⟶ S) (β : S ⟶ K) (γ : K ⟶ N⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧),
      Triangle.mk α β γ ∈ distTriang C ∧ P N ∧ P K

/-- A sequence `X ⟶ Y ⟶ Z` of objects of the full subcategory `P` is an admissible short exact
sequence if it is obtained from a distinguished triangle by deleting the degree-one arrow, i.e.
some `h : Z ⟶ X⟦1⟧` completes it to a distinguished triangle.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.2.3, unnumbered.
Catalogue: rt-def-admissible-short-exact-sequence. -/
def IsAdmissibleShortExact {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  P X ∧ P Y ∧ P Z ∧ ∃ h : Z ⟶ X⟦(1 : ℤ)⟧, Triangle.mk f g h ∈ distTriang C

/-- A full subcategory `P` of a triangulated category is admissible abelian if it satisfies
the following conditions:
* the vanishing condition of BBD 1.2.0: `Hom(X, Y⟦n⟧) = 0` for `X, Y` in `P` and `n < 0`;
* it is stable under finite direct sums, the standing hypothesis of 1.2.4: it contains a zero
  object and, up to isomorphism, the direct sum of any two of its objects;
* condition (ii) of 1.2.4: every morphism of `P` is `P`-admissible.
By BBD 1.2.4 this is equivalent to `P` being abelian with admissible short exact sequences.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Définition 1.2.5.
Catalogue: rt-def-admissible-abelian-subcategory. -/
structure IsAdmissibleAbelian : Prop where
  /-- BBD 1.2.0: `Hom(X, Y⟦n⟧) = 0` for `X, Y` in `P` and `n < 0`. -/
  negShiftedHomVanishing : P.NegShiftedHomVanishing
  /-- `P` contains a zero object (the empty direct sum). -/
  containsZero : P.ContainsZero
  /-- `P` contains, up to isomorphism, the direct sum of two of its objects. -/
  biprod_mem : ∀ ⦃X Y : C⦄, P X → P Y → P.isoClosure (X ⊞ Y)
  /-- BBD 1.2.4 (ii): every morphism of `P` is `P`-admissible. -/
  isAdmissibleMorphism : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), P X → P Y → P.IsAdmissibleMorphism f

end ObjectProperty

end CategoryTheory
