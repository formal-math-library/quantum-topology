/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.HomotopyFunctor

/-!
# The symmetric monoidal structure of an ordinary field theory

A fully extended field theory induces a functor of homotopy categories. A symmetric monoidal functor
from an ordinary bordism category followed by it is an ordinary field theory, whose symmetric
monoidal structure is composed of the two.

## Main definitions

* `HigherBord.IsInducedStructure`: the symmetric monoidal structure that a map of symmetric monoidal
  Segal spaces induces on a composite.
-/

universe u v w

open CategoryTheory HigherCat

namespace HigherBord

/-- Let `F` be a symmetric monoidal functor to the homotopy category of a symmetric monoidal Segal
space `A`, and let `f` be a map from `A` to another one, `B`. The symmetric monoidal structure `s`
of `F` followed by the functor of homotopy categories of `f` is **the one that `f` induces**: it is
composed of that of `F` and of the one that carries the tensor products and the unit read off `A` to
those read off `B`. There is exactly one (`HigherBord.existsUnique_isInducedStructure`), and for the
identity functor `F` it is the structure of a braided functor that `f` induces
(`HigherBord.isInducedStructure_id_iff_isInducedBraided`).

See more: calaque-scheimbauer-infinity-n-cobordisms p.72
See more: calaque-scheimbauer-infinity-n-cobordisms p.22
Convention: the tensor products of the homotopy categories are read off `A` and `B` by given comparisons, as these structures are determined up to isomorphism only. -/
def IsInducedStructure {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    [MonoidalCategory (hoCat (B.obj (1 : ℕ)))] [SymmetricCategory (hoCat (B.obj (1 : ℕ)))]
    (cA : InducedComparisons A) (cB : InducedComparisons B) (f : A ⟶ B) {C : Type v}
    [Category.{w} C] [MonoidalCategory C] [BraidedCategory C] (F : C ⥤ hoCat (A.obj (1 : ℕ)))
    [F.Braided] (s : (F ⋙ hoCat.map (f.app (1 : ℕ))).Braided) : Prop :=
  ∃ _ : (hoCat.map (f.app (1 : ℕ))).Braided,
    FurtherTheory.IsInducedMonoidal cA cB f ∧
      s = Functor.Braided.instComp F (hoCat.map (f.app (1 : ℕ)))

end HigherBord
