import Canon.AlgebraicTopology.KTheory.Waldhausen.Basic
import Canon.AlgebraicTopology.KTheory.Waldhausen.Basic.Sanity
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Data.Rat.Init

open CategoryTheory Limits ZeroObject HomotopicalAlgebra HomotopicalAlgebra.WaldhausenSanity

namespace HT.Witnesses.AlgebraicTopology.KTheory.Waldhausen.Basic

/-- On `ModuleCat ℚ`, the w-cofibrations are the monomorphisms. -/
abbrev monoCofRat : CategoryWithCofibrations (ModuleCat.{0} ℚ) :=
  ⟨MorphismProperty.monomorphisms _⟩

section model

attribute [local instance] monoCof monoCofRat isoWE

/-- `ModuleCat ℤ`, with the monomorphisms as w-cofibrations and the isomorphisms as weak
equivalences, is a Waldhausen category (the exact category of abelian groups). -/
theorem isWaldhausenCategory_monomorphisms : IsWaldhausenCategory (ModuleCat.{0} ℤ) :=
  isSaturatedWaldhausenCategory_monomorphisms.toIsWaldhausenCategory

/-- Restriction of scalars along `ℤ → ℚ`, from rational vector spaces to abelian groups, with
monomorphisms and isomorphisms on both sides, is an exact functor of Waldhausen categories. -/
theorem isWaldhausenExact_restrictScalars_int_rat :
    IsWaldhausenExact (ModuleCat.restrictScalars.{0} (algebraMap ℤ ℚ)) where
  map_cofibrations _ _ f (_ : Mono f) :=
    (inferInstance : Mono ((ModuleCat.restrictScalars (algebraMap ℤ ℚ)).map f))
  map_weakEquivalences _ _ f (_ : IsIso f) :=
    (inferInstance : IsIso ((ModuleCat.restrictScalars (algebraMap ℤ ℚ)).map f))
  isZero_obj_zero := Functor.map_isZero _ (isZero_zero _)
  isPushout_map sq _ := sq.map _

end model

end HT.Witnesses.AlgebraicTopology.KTheory.Waldhausen.Basic

