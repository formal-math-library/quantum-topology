import Canon.CobordismProgram.InvertibleTheories
import Canon.CobordismProgram.InvertibleTheories.Witnesses.PicardFactor
import Canon.HigherCat.InvertibleTheories

/-!
# Invertible theories factor through the maximal Picard subgroupoid

## Main statements

* `CobordismProgram.exists_iso_invertibleTheories_picardSubgroupoid`
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace

universe u

namespace CobordismProgram

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- A theory with values in a symmetric monoidal `(∞, n)`-category `C` is invertible when it factors
through the invertible objects and morphisms of `C`: composition with their inclusion is an
isomorphism from the space of symmetric monoidal functors into the maximal Picard subgroupoid onto
the space of invertible theories. -/
theorem exists_iso_invertibleTheories_picardSubgroupoid
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (hC : IsSymmetricMonoidalComplete C) :
    ∃ e : (symmMonoidalFun A (picardSubgroupoid C)).core ≅ (invertibleTheories A C : SSet.{u}),
      e.hom ≫ (invertibleTheories A C).ι =
        symmMonoidalFun.postcomp A (picardSubgroupoid.inclusion C) :=
  exists_iso_invertibleTheories hC _ fun _ _ => Iff.rfl

end CobordismProgram
