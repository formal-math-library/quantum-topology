import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# The Cauchy completion of a linear category

* `CategoryTheory.cauchyCompletion k C`: the idempotent completion `Karoubi (Mat_ C)` of the
  biproduct completion of a `k`-linear category `C`, a preadditive category.
* `CategoryTheory.cauchyCompletion.incl k C`: the canonical inclusion of `C`.
-/

noncomputable section

universe w v u

namespace CategoryTheory

open Idempotents

variable (k : Type w) [CommRing k]

/-- The Cauchy completion `Ĉ` of a `k`-linear category `C`: the category `Karoubi (Mat_ C)`, with
the category structure `cauchyCompletion.category`. An object is a finite family of objects of
`C` together with an idempotent square matrix `p` of morphisms between them. A morphism from
`p` to `p'` is a matrix `f` of morphisms of `C` that is unchanged by `p` and by `p'`, composition
is the product of matrices, and the identity of `p` is `p` itself.

For small `C` this is `enrichedCauchyCompletion (ModuleCat k) C`, the category of the profunctors
from the point to `C` that have a right adjoint, by
`CategoryTheory.CauchyCompletionSanity.exists_isEquivalence_enrichedCauchyCompletion`.

See more: standard textbooks
See more: bdsv-modular-categories-bordism p.11
Convention: an object is indexed by any finite type where the source takes tuples, an equivalent category; Mathlib's single equation `f = p ≫ f ≫ p'` stands for `f = p ≫ f = f ≫ p'`; `k` is any commutative ring, the source's being a field. -/
@[nolint unusedArguments]
def cauchyCompletion (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] :=
  Karoubi (Mat_ C)

namespace cauchyCompletion

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]

/-- The category structure of `Karoubi (Mat_ C)`: matrices of morphisms fixed by the
idempotents, with the product of matrices as composition. -/
instance category : Category.{v} (cauchyCompletion k C) := by
  unfold cauchyCompletion; infer_instance

/-- Morphisms of `Ĉ` are added entrywise. -/
instance preadditive : Preadditive (cauchyCompletion k C) := by
  unfold cauchyCompletion; infer_instance

/-- The inclusion `i : C ⥤ Ĉ`: an object `x` goes to the one-term family `(x)` with the identity
as idempotent, and a morphism to the matrix with that single entry.

See more: bdsv-modular-categories-bordism p.11
See more: bdsv-modular-categories-bordism p.11 -/
def incl : C ⥤ cauchyCompletion k C :=
  Mat_.embedding C ⋙ toKaroubi (Mat_ C)

/-- The inclusion `i` is additive. -/
instance : (incl k C).Additive where
  map_add := rfl

end cauchyCompletion

end CategoryTheory
