import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.SpectralSequence.Basic

/-!
# A spectral sequence with a single group

The spectral sequence of abelian groups, of any shape, that has the integers in one position of
every page, zero elsewhere, and no differentials.
-/

open CategoryTheory Limits ZeroObject

noncomputable section

namespace ComplementaryLemmas

variable {κ : Type*} [DecidableEq κ] (c : ℤ → ComplexShape κ) (r₀ : ℤ) (i : κ)

/-- The page with the integers in position `i` and zero elsewhere. -/
def singleGroupPage (r : ℤ) : HomologicalComplex (ModuleCat.{0} ℤ) (c r) where
  X j := if j = i then ModuleCat.of ℤ ℤ else 0
  d _ _ := 0

/-- The spectral sequence with the integers in position `i` of every page and zero elsewhere. -/
def singleGroup : SpectralSequence (ModuleCat.{0} ℤ) c r₀ where
  page r _ := singleGroupPage c i r
  iso r _ j _ _ :=
    (ShortComplex.LeftHomologyData.ofZeros ((singleGroupPage c i r).sc j) rfl rfl).homologyIso

/-- The group in position `i` is not zero. -/
theorem not_isZero_singleGroup (r : ℤ) (hr : r₀ ≤ r) :
    ¬ IsZero (((singleGroup c r₀ i).page r).X i) := by
  have h : ((singleGroup c r₀ i).page r).X i = ModuleCat.of ℤ ℤ := if_pos rfl
  rw [h]
  exact fun h => not_subsingleton ℤ (ModuleCat.subsingleton_of_isZero h)

/-- The groups in the other positions are zero. -/
theorem isZero_singleGroup (r : ℤ) (hr : r₀ ≤ r) {j : κ} (hj : j ≠ i) :
    IsZero (((singleGroup c r₀ i).page r).X j) := by
  have h : ((singleGroup c r₀ i).page r).X j = 0 := if_neg hj
  rw [h]
  exact isZero_zero _

end ComplementaryLemmas
