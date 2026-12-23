import Canon.ClassicalLanglands.QuasiCoherentFamily
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# Quasi-compact separated schemes over a base form a cartesian category

The quasi-compact separated schemes over a base are closed under finite products, so they form a
cartesian monoidal full subcategory, in which a group scheme is a group object.

## Main definitions

* `AlgebraicGeometry.Scheme.quasicompactSeparatedGrpObj`: a group scheme as a group object there.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GrpObj

noncomputable section

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u})

instance : (quasicompactSeparated S).IsClosedUnderIsomorphisms where
  of_iso {X Y} e h := by
    have := h.1
    have := h.2
    have hw : Y.hom = e.inv.left ≫ X.hom := (Over.w e.inv).symm
    have : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget S).map e.inv))
    exact ⟨hw ▸ inferInstanceAs (QuasiCompact (e.inv.left ≫ X.hom)),
      hw ▸ inferInstanceAs (IsSeparated (e.inv.left ≫ X.hom))⟩

variable {S} in
/-- The product of two quasi-compact separated schemes over the base is one. -/
theorem quasicompactSeparated_tensorObj {X Y : Over S} (hX : quasicompactSeparated S X)
    (hY : quasicompactSeparated S Y) : quasicompactSeparated S (X ⊗ Y) := by
  have := hX.1
  have := hX.2
  have := hY.1
  have := hY.2
  exact ⟨inferInstanceAs (QuasiCompact (Limits.pullback.fst X.hom Y.hom ≫ X.hom)),
    inferInstanceAs (IsSeparated (Limits.pullback.fst X.hom Y.hom ≫ X.hom))⟩

instance : (quasicompactSeparated S).IsClosedUnderLimitsOfShape (Discrete PEmpty.{1}) :=
  .mk' (by
    rintro _ ⟨F, -⟩
    exact (quasicompactSeparated S).prop_of_iso
      ((isTerminalTensorUnit (C := Over S)).uniqueUpToIso
        (isLimitChangeEmptyCone _ (limit.isLimit F) _ (Iso.refl _)))
      ⟨inferInstanceAs (QuasiCompact (𝟙 S)), inferInstanceAs (IsSeparated (𝟙 S))⟩)

instance : (quasicompactSeparated S).IsClosedUnderLimitsOfShape (Discrete WalkingPair) :=
  .mk' (by
    rintro _ ⟨F, hF⟩
    exact (quasicompactSeparated S).prop_of_iso
      ((tensorProductIsBinaryProduct (F.obj ⟨.left⟩) (F.obj ⟨.right⟩)).conePointUniqueUpToIso
        ((IsLimit.postcomposeHomEquiv (diagramIsoPair F) _).symm (limit.isLimit F)))
      (quasicompactSeparated_tensorObj (hF _) (hF _)))

variable {S}

/-- A quasi-compact separated group scheme as a group object of the quasi-compact separated
schemes. -/
abbrev quasicompactSeparatedGrpObj (X : (quasicompactSeparated S).FullSubcategory)
    [GrpObj X.obj] : GrpObj X where
  one := ObjectProperty.homMk η[X.obj]
  mul := ObjectProperty.homMk μ[X.obj]
  one_mul := ObjectProperty.hom_ext _ (MonObj.one_mul X.obj)
  mul_one := ObjectProperty.hom_ext _ (MonObj.mul_one X.obj)
  mul_assoc := ObjectProperty.hom_ext _ (MonObj.mul_assoc X.obj)
  inv := ObjectProperty.homMk ι[X.obj]
  left_inv := ObjectProperty.hom_ext _ (GrpObj.left_inv X.obj)
  right_inv := ObjectProperty.hom_ext _ (GrpObj.right_inv X.obj)

end AlgebraicGeometry.Scheme
