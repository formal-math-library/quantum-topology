/-
Semisimple linear categories with scalar endomorphisms of the simple objects.
-/
import Canon.TensorCat.Basic

/-!
# Split semisimple categories

The Deligne products of theories with surface defects are taken of semisimple linear categories
whose simple objects have only scalar endomorphisms and obey Schur's lemma, as modular fusion
categories over algebraically closed fields do.

## Main definitions

* `DefectTQFT.RTDefect.IsSplitSemisimple k C`: the property.
-/

open CategoryTheory TensorCat

namespace DefectTQFT.RTDefect

universe w v u

/-- The `k`-linear category `C` is semisimple, the endomorphisms of its simple objects are the
scalars, and a nonzero morphism between simple objects is invertible.  With kernels the last
condition is Schur's lemma; a category without them needs it, as its simple objects may have
nilpotent morphisms between them. -/
def IsSplitSemisimple (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] : Prop :=
  IsSemisimple C ∧ (∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) ∧
    ∀ (X Y : C) (f : X ⟶ Y), Simple X → Simple Y → f ≠ 0 → IsIso f

end DefectTQFT.RTDefect
