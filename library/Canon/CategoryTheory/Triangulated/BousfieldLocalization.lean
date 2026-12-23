import Mathlib.CategoryTheory.Triangulated.Orthogonal

namespace CategoryTheory

open Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]

namespace ObjectProperty

/-- Let `P` be a full subcategory of a (pre)triangulated category `C` (in the source a localizing
subcategory of a triangulated category with infinite sums). A morphism `a : A ⟶ L` is a
*`P`-localization* (Bousfield localization of `A` with respect to `P`) if it is a
`P`-equivalence, i.e. some (equivalently, for isomorphism-closed `P`, every) cone of `a` lies in
`P` (Mathlib's `P.trW a`), and its target `L` is `P`-local, i.e. every morphism from an object of
`P` to `L` is zero (Mathlib's `P.rightOrthogonal L`). Such an `a` need not exist for a given `A`.
See more: Schwede, *Symmetric spectra*, §9.4, Definition 9.14.
Catalogue: ht-def-bousfield-localization-in-a-triangulated-category. -/
structure IsBousfieldLocalization (P : ObjectProperty C) {A L : C} (a : A ⟶ L) : Prop where
  /-- `a` is a `P`-equivalence: some cone of `a` lies in `P`. -/
  mem_trW : P.trW a
  /-- the target `L` is `P`-local: every morphism from an object of `P` to `L` is zero. -/
  rightOrthogonal_target : P.rightOrthogonal L

end ObjectProperty

end CategoryTheory
