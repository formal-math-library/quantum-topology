/-
Homology cylinders as Lagrangian classes.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Stacking
import Canon.FiniteTypeFoundations.CylinderLie.Homology

/-!
# Homology cylinders are Lagrangian

The two ends of a homology cylinder agree on homology, so it is a Lagrangian cobordism.

## Main definitions

* `CylinderLie.lagClass`: a homology cylinder as a Lagrangian class.
-/

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

variable {g : ℕ}

/-- A homology cylinder is a Lagrangian cobordism. -/
theorem isLagrangian_of_isHomologyCylinder {M : Cobordism g g} (hM : M.IsHomologyCylinder) :
    M.IsLagrangian := by
  obtain ⟨ht, -, he⟩ := hM
  exact ⟨by rw [LinearMap.range_eq_top.2 ht.2]; exact sup_top_eq _, by rw [he]⟩

/-- The class of a homology cylinder as a Lagrangian class. -/
abbrev lagClass (x : Cylinder g) : LagrangianClass g g :=
  ⟨x.1, x.2.choose, x.2.choose_spec.1, isLagrangian_of_isHomologyCylinder x.2.choose_spec.2⟩

/-- The left-bracketed word of `n` letters has length `n`. -/
theorem length_word (n : ℕ) : (leftBracketedWord n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : leftBracketedWord (n + 1) = leftBracketedWord n * NonAssocWord.of () := by
      simp [leftBracketedWord, NonAssocWord.standard, List.replicate_succ']
    rw [h]
    cases hw : leftBracketedWord n with
    | none =>
      rw [hw] at ih
      exact (congrArg (· + 1) ih : (0 : ℕ) + 1 = n + 1)
    | some a =>
      rw [hw] at ih
      exact congrArg (· + 1) ih

end FiniteTypeFoundations.CylinderLie

end
