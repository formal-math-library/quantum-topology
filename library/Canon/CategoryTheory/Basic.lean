import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Opposites

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

/-- Two categories `C` and `D` are *equivalent* when there exist functors `F : C ⥤ D` and
`G : D ⥤ C` together with natural isomorphisms `F ⋙ G ≅ 𝟭 C` and `G ⋙ F ≅ 𝟭 D` (May's `GF ≅ Id_C` and
`FG ≅ Id_D`; Mathlib writes `F ⋙ G` for the composite of `F` followed by `G`). This is May's
relation on categories. Etingof–Gelaki–Nikshych–Ostrik and Milne define instead when a
*functor* `F : C ⥤ D` is an equivalence (for the former, `F` has a quasi-inverse; for Milne,
`F` is fully faithful with essential image all of `D`); that predicate is Mathlib's
`CategoryTheory.Functor.IsEquivalence`, and `Equivalent C D` holds exactly when some functor
`C ⥤ D` is an equivalence in their sense.

Universes: `C : Type u₁` with morphisms in `Type v₁`, `D : Type u₂` with morphisms in
`Type v₂`; the four levels are independent, and `F`, `G` and the two natural isomorphisms
introduce no further level.

Not claimed: any compatibility between the two natural isomorphisms (the triangle law
`functor_unitIso_comp` of Mathlib's `C ≌ D` is not asked of them); a choice of `F`, `G` or of
the isomorphisms (this is a `Prop`; the data is Mathlib's `C ≌ D`); a predicate on functors
(that is `CategoryTheory.Functor.IsEquivalence`, which this module does not redeclare).

See more: May, A concise course in algebraic topology, Ch. 2 §3, unnumbered (p. 14).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §1.1, unnumbered (p. 1).
See more: Milne, Introduction to Shimura varieties, p. 4, Notation and conventions, prose.
Catalogue: ht-def-equivalence-of-categories. -/
def Equivalent (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] : Prop :=
  ∃ (F : C ⥤ D) (G : D ⥤ C), Nonempty (F ⋙ G ≅ 𝟭 C) ∧ Nonempty (G ⋙ F ≅ 𝟭 D)

end CategoryTheory
