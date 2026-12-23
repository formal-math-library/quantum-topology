import Canon.HigherCat.InftyNCat
import Canon.HigherCat.GammaComplete.Sanity
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Category.ULift

/-!
# Commutative monoids as (∞,n)-categories, and the strict model

A commutative monoid gives a functor from Segal's category to complete n-fold Segal spaces, in
which the Segal morphisms are product projections.  The strict model is the nerve of the category
of complete n-fold Segal spaces, in the universe of that nerve.
-/

universe u

open CategoryTheory Limits Simplicial Opposite

namespace HigherCat

namespace StrictModel

/-- A commutative monoid as a `Γ`-object of complete n-fold Segal spaces. -/
def monoidObject (n : ℕ) (M : Type u) [AddCommMonoid M] : SegalGamma ⥤ InftyNCat.{u} n :=
  ObjectProperty.lift _ (monoidGamma n M)
    (GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma n M).2

/-- The Segal morphisms exhibit the values of the `Γ`-object of a monoid as products of complete
n-fold Segal spaces. -/
theorem nonempty_isLimit_monoidObject (n : ℕ) (M : Type u) [AddCommMonoid M] (m : ℕ) :
    Nonempty (IsLimit (Fan.mk
      ((AsSmall.up : InftyNCat.{u} n ⥤ AsSmall.{u + 1} (InftyNCat.{u} n)).obj ((monoidObject n M).obj m))
      fun β : ULift.{u + 1} (Fin m) =>
        (AsSmall.up : InftyNCat.{u} n ⥤ AsSmall.{u + 1} (InftyNCat.{u} n)).map ((monoidObject n M).map (SegalGamma.segalMorphism m β.down)))) := by
  let G : Type u ⥤ NUpleSimplicialSpace.{u} n := SimplicialObject.const (Type u) ⋙ Functor.const _
  have : PreservesLimitsOfShape (Discrete (ULift.{u + 1} (Fin m))) G := inferInstance
  have h₀ : IsLimit (Fan.mk ((gammaOfMonoid M).obj m) fun β : ULift.{u + 1} (Fin m) =>
      (gammaOfMonoid M).map (SegalGamma.segalMorphism m β.down)) :=
    Fan.IsLimit.mk _ (fun s => TypeCat.ofHom fun a β => (s.proj ⟨β⟩ a : Fin 1 → M) 0)
      (fun s β => by
        ext a
        funext j
        exact (gammaOfMonoid_map_segalMorphism M m β.down _ j).trans
          (congrArg (s.proj β a : Fin 1 → M) (Subsingleton.elim _ _)))
      (fun s g hg => by
        ext a
        funext β
        exact (gammaOfMonoid_map_segalMorphism M m β (g a) 0).symm.trans
          (congrArg (fun z : Fin 1 → M => z 0) (ConcreteCategory.congr_hom (hg ⟨β⟩) a)))
  have h₁ := isLimitFanMkObjOfIsLimit G _ _ h₀
  have h₂ : IsLimit (Fan.mk ((monoidObject n M).obj m) fun β : ULift.{u + 1} (Fin m) =>
      (monoidObject n M).map (SegalGamma.segalMorphism m β.down)) :=
    isLimitOfIsLimitFanMkObj (ObjectProperty.ι _) _ _ h₁
  exact ⟨isLimitFanMkObjOfIsLimit (AsSmall.equiv : InftyNCat.{u} n ≌ AsSmall.{u + 1} (InftyNCat.{u} n)).functor _ _ h₂⟩

/-- The category of complete n-fold Segal spaces, in the universe of its nerve. -/
abbrev Strict (n : ℕ) : Type (u + 1) := AsSmall.{u + 1} (InftyNCat.{u} n)

/-- The functor to `Strict n`. -/
abbrev toStrictFunctor (n : ℕ) : InftyNCat.{u} n ⥤ Strict.{u} n := AsSmall.up

/-- The functor back from `Strict n`. -/
abbrev unStrict (n : ℕ) : Strict.{u} n ⥤ InftyNCat.{u} n := AsSmall.down

/-- The strict model: the map to the nerve of the category of complete n-fold Segal spaces. -/
def toStrict (n : ℕ) : nerve (InftyNCat.{u} n) ⟶ nerve (Strict.{u} n) where
  app _ := ↾fun s => s ⋙ AsSmall.up
  naturality _ _ _ := rfl

end StrictModel

end HigherCat
