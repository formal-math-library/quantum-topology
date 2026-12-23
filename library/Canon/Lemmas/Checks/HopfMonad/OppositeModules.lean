/-
The opmonoidal structure of the opposite bimonad is the one given by its modules.
-/
import Canon.CategoryTheory.Monad.HopfMonad.Opposite
import Canon.Lemmas.Checks.HopfMonad.Antipodes
import Canon.Lemmas.Checks.HopfMonad.BimonadMorphism

/-!
# The modules of the opposite bimonad

The opposite of a bimonad `T` lives on the monoidal opposite category, and its monoidal category of
modules is the monoidal opposite of that of `T`. Here the opmonoidal structure of the opposite is
shown to be the only one with this property.

## Main statements

* `Checks.HopfMonad.eq_mopOplaxMonoidal_iff`: the tensor product of modules of the opposite is that
  of the modules of `T` with the factors exchanged, for exactly one opmonoidal structure.
-/

universe v u

namespace Checks.HopfMonad

open CategoryTheory MonoidalCategory Monad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {T : Monad C}
  [T.toFunctor.OplaxMonoidal] [T.IsBimonad]

/-- The opmonoidal structure `mopOplaxMonoidal` of the opposite of a bimonad `T` is the only one
for which the monoidal category of its modules is the monoidal opposite of that of the modules of
`T`: the tensor product of `M` and `N` is `N ⊗ M`, and the unit is the same. -/
theorem eq_mopOplaxMonoidal_iff (s : T.mop.toFunctor.OplaxMonoidal)
    (hs : @IsBimonad _ _ _ T.mop s) :
    s = mopOplaxMonoidal T ↔
      (∀ M N : T.Algebra,
        (@Algebra.monoidalCategory _ _ _ T.mop s hs).tensorObj (mopModule M) (mopModule N) =
          mopModule ((Algebra.monoidalCategory : MonoidalCategory T.Algebra).tensorObj N M)) ∧
      (@Algebra.monoidalCategory _ _ _ T.mop s hs).tensorUnit =
        mopModule (Algebra.monoidalCategory : MonoidalCategory T.Algebra).tensorUnit := by
  refine ⟨fun h => by subst h; exact ⟨fun _ _ => rfl, rfl⟩, fun h => ?_⟩
  have e (M : T.mop.Algebra) : (algebraFunctorOfMonadHom (𝟙 T.mop)).obj M = M :=
    algebra_eq_iff.2 (Category.id_comp _)
  have u (M : T.mop.Algebra) : ∃ N : T.Algebra, mopModule N = M :=
    ⟨⟨M.A.unmop, M.a.unmop, congrArg Quiver.Hom.unmop M.unit, congrArg Quiver.Hom.unmop M.assoc⟩,
      rfl⟩
  have H := (@isBimonadHom_iff _ _ _ T.mop T.mop s (mopOplaxMonoidal T) hs isBimonad_mop
    (𝟙 T.mop)).2 ⟨fun M N => by
      obtain ⟨M, rfl⟩ := u M
      obtain ⟨N, rfl⟩ := u N
      rw [e, e, e]
      exact (h.1 M N).symm, (e _).trans h.2.symm⟩
  have h₁ := @IsBimonadHom.app_δ _ _ _ _ _ s (mopOplaxMonoidal T) _ H
  have h₂ := @IsBimonadHom.app_counit _ _ _ _ _ s (mopOplaxMonoidal T) _ H
  refine Functor.OplaxMonoidal.ext (h₂.symm.trans (Category.id_comp _)) ?_
  funext X Y
  exact ((whisker_eq _ (id_tensorHom_id _ _)).trans (Category.comp_id _)).symm.trans
    ((h₁ X Y).symm.trans (Category.id_comp _))

end Checks.HopfMonad
