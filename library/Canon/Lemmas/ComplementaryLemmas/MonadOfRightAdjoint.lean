import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# The monad of a right adjoint

The monad of an adjunction depends only on the right adjoint functor, up to isomorphism.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory

namespace ComplementaryLemmas

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {L L' : C ⥤ D} {R : D ⥤ C}

/-- Two adjunctions with the same right adjoint have isomorphic monads. -/
def toMonadIso (h : L ⊣ R) (h' : L' ⊣ R) : h.toMonad ≅ h'.toMonad :=
  MonadIso.mk (Functor.isoWhiskerRight (h.leftAdjointUniq h') R)
    (fun X => Adjunction.unit_leftAdjointUniq_hom_app h h' X)
    fun X => by
      have e := Adjunction.leftAdjointUniq_hom_app_counit h h' (L'.obj X)
      have n := h.counit.naturality ((h.leftAdjointUniq h').hom.app X)
      exact (R.map_comp _ _).symm.trans ((congrArg R.map
        (n.symm.trans (congrArg (_ ≫ ·) e.symm))).trans ((R.map_comp _ _).trans
          ((congrArg (_ ≫ ·) (R.map_comp _ _)).trans (Category.assoc _ _ _).symm)))

end ComplementaryLemmas
