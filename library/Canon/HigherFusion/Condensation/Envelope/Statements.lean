import Canon.HigherCat.NCategory
import Canon.HigherFusion.Condensation.Envelope

/-!
# Statements: the condensation completion

Existence of the condensation completion, its universal property and its idempotence, for
complete n-fold Segal spaces; the first and the last for those that are n-categories.
-/

universe u

open CategoryTheory

namespace HigherFusion

open HigherCat

/-- **Existence of the condensation completion.** For every `n + 1 ≥ 1` and every locally
condensation complete (n+1)-category `C` there are an (n+1)-category `K` and a fully faithful
functor `ι : C ⟶ K` such that `K` is condensation complete, every object of `K` is a condensate
of the image of an object of `C`, and `ι` is the canonical functor into the category of
condensation monads in `C` and bimodules between them.

Catalogue: qt-thm-w-existence-of-the-condensation-karoubi-completion
First proved or stated (we believe): Douglas, Reutter (2018), Fusion 2-categories and a state-sum invariant for 4-manifolds (analogue for 2-categories, with separable monads); Gaiotto, Johnson-Freyd (2019), Condensations in higher categories (general n).
See more: gaiotto-johnson-freyd-condensations-higher-categories p.19
See more: douglas-reutter-fusion-2-categories-4-manifolds p.25
Convention: n-categories are the complete n-fold Segal spaces satisfying `IsNCategory`; a functor may be taken as a strict map of them; `C` and `K` are small in one universe. -/
theorem exists_condensationCompletion {n : ℕ} (C : InftyNCat.{u} (n + 1))
    (hC : IsNCategory C.obj) (hloc : IsLocallyCondensationComplete C.obj) :
    ∃ (K : InftyNCat.{u} (n + 1)) (ι : C ⟶ K),
      IsNCategory K.obj ∧ IsFullyFaithful ι.hom ∧ IsCondensationComplete K.obj ∧
        CondensatesExhaust ι.hom ∧
        IsCondensationEnvelope ((HigherCat.levelwiseWeakEquivalences (n + 1)).Q.map ι) := sorry

/-- **Universal property of the condensation completion.** For every locally condensation
complete (∞,n+1)-category `C` the completion `Kar(C)` exists, and for every condensation complete
(∞,n+1)-category `D` composition with its canonical functor `ι` is a bijection from the
equivalence classes of functors `Kar(C) ⟶ D` to those of functors `C ⟶ D`: every functor out of
`C` extends along `ι`, and two functors out of `Kar(C)` with equivalent restrictions are
equivalent.

Catalogue: qt-thm-w-universal-property-of-the-condensation-completio
First proved or stated (we believe): Douglas, Reutter (2018), Fusion 2-categories and a state-sum invariant for 4-manifolds (analogue for 2-categories, with separable monads); Gaiotto, Johnson-Freyd (2019), Condensations in higher categories (stated for n-categories); Décoppet (2020), Multifusion categories and finite semisimple 2-categories (proved for 2-categories).
See more: gaiotto-johnson-freyd-condensations-higher-categories p.19
See more: douglas-reutter-fusion-2-categories-4-manifolds p.104
Convention: functors up to equivalence are the morphisms of the homotopy category of complete (n+1)-fold Segal spaces, the isomorphism classes of functors. -/
theorem condensationCompletion_universalProperty {n : ℕ} (C : InftyNCat.{u} (n + 1))
    (hloc : IsLocallyCondensationComplete C.obj) :
    (∃ (K : InftyNCat.{u} (n + 1))
        (ι : (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj C ⟶
          (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K),
        IsCondensationEnvelope ι) ∧
      ∀ (K : InftyNCat.{u} (n + 1))
        (ι : (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj C ⟶
          (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K),
        IsCondensationEnvelope ι →
          ∀ D : InftyNCat.{u} (n + 1), IsCondensationComplete D.obj →
            Function.Bijective fun G : (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K ⟶
              (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj D => ι ≫ G := sorry

/-- **Idempotence of the condensation completion.** For every locally condensation complete
(n+1)-category `C` the completion `Kar(C)` exists with a fully faithful canonical functor from
`C`, and it is a condensation complete, so also locally condensation complete, (n+1)-category.
Its own completion then exists, and the canonical functor `Kar(C) ⟶ Kar(Kar(C))` is an
equivalence.

Catalogue: qt-thm-w-condensation-completion-is-idempotent
First proved or stated (we believe): Carqueville, Runkel (2016), Orbifold completion of defect bicategories (analogous result for separable Frobenius algebras); Douglas, Reutter (2018), Fusion 2-categories and a state-sum invariant for 4-manifolds (analogue for 2-categories, with separable monads); Gaiotto, Johnson-Freyd (2019), Condensations in higher categories (for n-categories).
See more: gaiotto-johnson-freyd-condensations-higher-categories p.19
Convention: n-categories are the complete n-fold Segal spaces satisfying `IsNCategory`; an equivalence is an isomorphism of the homotopy category of complete n-fold Segal spaces. -/
theorem condensationCompletion_idempotent {n : ℕ} (C : InftyNCat.{u} (n + 1))
    (hC : IsNCategory C.obj) (hloc : IsLocallyCondensationComplete C.obj) :
    (∃ (K : InftyNCat.{u} (n + 1)) (ι : C ⟶ K), IsFullyFaithful ι.hom ∧
        IsCondensationEnvelope ((HigherCat.levelwiseWeakEquivalences (n + 1)).Q.map ι)) ∧
      ∀ (K : InftyNCat.{u} (n + 1))
        (ι : (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj C ⟶
          (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K),
        IsCondensationEnvelope ι →
          IsNCategory K.obj ∧ IsCondensationComplete K.obj ∧
          IsLocallyCondensationComplete K.obj ∧
          (∃ (K' : InftyNCat.{u} (n + 1))
              (ι' : (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K ⟶
                (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K'),
              IsCondensationEnvelope ι') ∧
            ∀ (K' : InftyNCat.{u} (n + 1))
              (ι' : (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K ⟶
                (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K'),
              IsCondensationEnvelope ι' → IsIso ι' := sorry

end HigherFusion
