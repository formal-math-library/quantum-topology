/-
The twisting of the integers with the form `2 x y`.
-/
import Canon.Lemmas.ComplementaryLemmas.ThetaSections.Factor

/-!
# The level of the form `2 x y`

The circle group has the lattice of the integers in the line, and its first level is given by the
form `2 x y`. On a surface of genus one the symplectic form on the periods is then twice the area.

## Main definitions

* `ComplementaryLemmas.ChernSimons.integers`: the lattice of the integers.
* `ComplementaryLemmas.ChernSimons.integerLevel`: its twisting with the form `2 x y`.
-/

noncomputable section

open ChernSimons TwistedSkyscraper

namespace ComplementaryLemmas.ChernSimons

/-- The lattice of the integers in the line. -/
abbrev integers : Submodule ℤ ℝ :=
  Submodule.span ℤ (Set.range (Module.Basis.singleton Unit ℝ))

/-- Its elements are the integers. -/
theorem mem_integers (x : ℝ) : x ∈ integers ↔ ∃ n : ℤ, x = n := by
  rw [integers, Set.range_unique, Module.Basis.singleton_apply, Submodule.mem_span_singleton]
  simp [eq_comm]

/-- The twisting of the integers with the form `2 x y`. -/
def integerLevel : Twisting integers where
  form := (2 : ℝ) • LinearMap.mul ℝ ℝ
  isSymm := ⟨fun x y => by simp [mul_comm]⟩
  integral x hx y hy := by
    obtain ⟨a, rfl⟩ := (mem_integers x).1 hx
    obtain ⟨b, rfl⟩ := (mem_integers y).1 hy
    exact ⟨2 * a * b, by simp [mul_assoc]⟩
  even x hx := by
    obtain ⟨a, rfl⟩ := (mem_integers x).1 hx
    exact ⟨a * a, by simp⟩
  isLattice := ⟨inferInstance, inferInstance, IsZLattice.span_top⟩

/-- The value of its form at `1`. -/
theorem integerLevel_form : integerLevel.form 1 1 = (2 : ℕ) := by simp [integerLevel]

end ComplementaryLemmas.ChernSimons
