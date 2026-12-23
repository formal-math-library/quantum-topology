import Canon.CategoryTheory.Abelian.LocallyFinite.ProjectiveCover
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.Ring

namespace CategoryTheory.SubquotientSurjectiveWidening

open Limits

/-- `ℤ` is not an object of finite length in `ModuleCat ℤ`: its subobjects, which are the ideals
of `ℤ`, do not satisfy the descending chain condition. -/
theorem not_isFiniteLengthObject_int : ¬ IsFiniteLengthObject (ModuleCat.of ℤ ℤ) := fun h => by
  have := h.isArtinianObject
  have hw : WellFoundedLT (Subobject (ModuleCat.of ℤ ℤ)) := inferInstance
  have : IsArtinianRing ℤ :=
    (ModuleCat.subobjectModule (ModuleCat.of ℤ ℤ)).symm.toOrderEmbedding.wellFoundedLT
  exact Int.not_isField (IsArtinianRing.isField_of_isDomain ℤ)

/-- Restriction of scalars `ModuleCat ℚ ⥤ ModuleCat ℤ` satisfies the condition
`Functor.IsSubquotientSurjective`: a simple `ℤ`-module is a quotient of `ℤ`, a subobject of the
restricted `ℚ`. -/
theorem isSubquotientSurjective_restrict_rat :
    (ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)).IsSubquotientSurjective where
  exists_subquotient Y hY := by
    have hs : IsSimpleModule ℤ Y := (simple_iff_isSimpleModule' Y).mp hY
    obtain ⟨hnt, hsurj⟩ :=
      (isSimpleModule_iff_toSpanSingleton_surjective (R := ℤ) (M := Y)).mp hs
    obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    let V : ModuleCat.{0} ℤ := (ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)).obj
      (ModuleCat.of ℚ ℚ)
    let i : ModuleCat.of ℤ ℤ ⟶ V :=
      ModuleCat.ofHom (X := ModuleCat.of ℤ ℤ) (Y := V)
        { toFun := fun (n : ℤ) => ((n : ℚ) : ℚ)
          map_add' := fun (a b : ℤ) => by
            show ((a + b : ℤ) : ℚ) = (a : ℚ) + (b : ℚ)
            push_cast
            ring
          map_smul' := fun (r n : ℤ) => by
            show ((r * n : ℤ) : ℚ) = (r : ℚ) * (n : ℚ)
            push_cast
            ring }
    refine ⟨ModuleCat.of ℚ ℚ, ModuleCat.of ℤ ℤ, i,
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ Y y), ?_,
      (ModuleCat.epi_iff_surjective _).mpr (hsurj y hy)⟩
    refine (ModuleCat.mono_iff_injective _).mpr fun (a b : ℤ) h => ?_
    exact Int.cast_injective (α := ℚ) (show (a : ℚ) = (b : ℚ) from h)

/-- Restriction of scalars `ModuleCat ℚ ⥤ ModuleCat ℤ`, an additive functor, satisfies
`Functor.IsAdditiveSubquotientSurjective`, EGNO's condition without its local finiteness. -/
theorem isAdditiveSubquotientSurjective_restrict_rat :
    (ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)).IsAdditiveSubquotientSurjective :=
  ⟨isSubquotientSurjective_restrict_rat.exists_subquotient⟩

/-- The witness and the failed assumption at one instance: restriction `ModuleCat ℚ ⥤ ModuleCat ℤ`
satisfies `Functor.IsAdditiveSubquotientSurjective` and the auxiliary
`Functor.IsSubquotientSurjective`, EGNO's condition without its local finiteness, and its target has
an object, `ℤ`, that is not
of finite length. -/
theorem restrict_rat_outside :
    (ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)).IsAdditiveSubquotientSurjective ∧
      (ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)).IsSubquotientSurjective ∧
      ¬ IsFiniteLengthObject (ModuleCat.of ℤ ℤ) :=
  ⟨isAdditiveSubquotientSurjective_restrict_rat, isSubquotientSurjective_restrict_rat,
    not_isFiniteLengthObject_int⟩

end CategoryTheory.SubquotientSurjectiveWidening
