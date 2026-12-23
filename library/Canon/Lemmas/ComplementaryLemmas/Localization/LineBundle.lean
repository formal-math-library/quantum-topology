import Canon.Lemmas.ComplementaryLemmas.Localization.HomogeneousSpace
import Canon.Lemmas.ComplementaryLemmas.Localization.LineBundleSections

/-!
# Line bundles on a homogeneous space

The line bundle on `G/B` of a character of `B` is a module over twisted differential operators.

## Main results

* `ComplementaryLemmas.RegularFunctions.isTwisted_lineBundle_iff`: it is a module over the twisted
  differential operators that belong to the derivative of the character, and over no others.
-/

universe u

noncomputable section

open CategoryTheory HopfAlgebra
open scoped ModuleCat

namespace ComplementaryLemmas.RegularFunctions

variable {k G : Type u} [Field k] [Group G] {S : RegularFunctions k G} {B : Subgroup G}

/-- A nonzero module belongs to one form at most. -/
theorem eq_of_isTwisted {M : ModuleCat.{u} (S.EquivariantOperators B)} [Nontrivial M]
    {χ χ' : Module.Dual k (PointDerivation k (S.restrict B).Ring)} (h : S.isTwisted B χ M)
    (h' : S.isTwisted B χ' M) : χ = χ' := by
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  have e := IsAlgebraic.derivative_unique h h'
  refine LinearMap.ext fun η ↦ smul_left_injective k hx ?_
  exact add_left_cancel (LinearMap.congr_fun (congrFun e η) x)

variable (S) (ν : B →* kˣ)

/-- The line bundle of a character is a module over the twisted differential operators that belong
to the derivative of the character. -/
theorem isTwisted_lineBundle (hν : (fun b ↦ (ν b : k)) ∈ (S.restrict B).toSubalgebra) :
    S.isTwisted B (characterDerivative S ν hν) (lineBundle S ν) :=
  isAlgebraic_lineBundle S ν hν

/-- The line bundle of a character belongs to the derivative of the character only. -/
theorem isTwisted_lineBundle_iff (hν : (fun b ↦ (ν b : k)) ∈ (S.restrict B).toSubalgebra)
    {χ : Module.Dual k (PointDerivation k (S.restrict B).Ring)} :
    S.isTwisted B χ (lineBundle S ν) ↔ χ = characterDerivative S ν hν := by
  have : Nontrivial (lineBundle S ν) := inferInstanceAs (Nontrivial S.toSubalgebra)
  refine ⟨fun h ↦ eq_of_isTwisted h (isTwisted_lineBundle S ν hν), ?_⟩
  rintro rfl
  exact isTwisted_lineBundle S ν hν

end ComplementaryLemmas.RegularFunctions
