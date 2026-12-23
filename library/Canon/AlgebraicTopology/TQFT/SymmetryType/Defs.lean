/-
Symmetry types of quantum field theories.
-/
import Canon.AlgebraicTopology.TQFT.SymmetryType.LorentzianRealForm

/-!
# Symmetry types

A symmetry type in dimension `n` is a compact Lie group `H` with a homomorphism `ρ : H → O(n)`
whose image contains `SO(n)`, such that the pair comes from a symmetry group of a theory on
Minkowski spacetime by Wick rotation: the homomorphism `ρ` has a Lorentzian real form.

## Main definitions

* `SymmetryType n H`: the structure of a symmetry type in dimension `n` on the group `H`.
-/

open Matrix

/-- A **symmetry type** in dimension `n` on the topological group `H`: the group `H` is a compact
Lie group, and `ρ : H → O(n)` is a continuous homomorphism whose image contains `SO(n)` and which
has a Lorentzian real form (`SymmetryType.LorentzianRealForm`): it extends holomorphically to a
complex Lie group with `H` as a real form, and a second real form of that group is mapped into the
Wick rotation of the orthochronous Lorentz group, onto at least its identity component, with kernel
the kernel of `ρ`.  The compact Lie groups are those of Mathlib: `SymmetryType.exists_iff_lieGroup`.
In dimension `n ≥ 3` every one with a `ρ` whose image contains `SO(n)` has a Lorentzian real form:
`SymmetryType.exists_of_three_le`.

In dimension `n = 0`, which the sources exclude, the image of `ρ` contains `SO(0)` for every
`ρ`.

See more: standard textbooks
See more: freed-hopkins-reflection-positivity-invertible-phases p.10
Convention: a compact Lie group is a compact topological group with an injective continuous homomorphism to some GL(N, ℂ); the Lorentzian real form is taken among groups of complex matrices. -/
structure SymmetryType (n : ℕ) (H : Type*) [Group H] [TopologicalSpace H] where
  /-- The group operations of `H` are continuous. -/
  isTopologicalGroup : IsTopologicalGroup H
  /-- The group `H` is compact. -/
  compactSpace : CompactSpace H
  /-- The group `H` has a faithful continuous complex representation of finite dimension. -/
  exists_faithful : ∃ (N : ℕ) (f : H →* GL (Fin N) ℂ), Continuous f ∧ Function.Injective f
  /-- The homomorphism to the orthogonal group. -/
  ρ : H →* orthogonalGroup (Fin n) ℝ
  /-- The homomorphism `ρ` is continuous. -/
  continuous_ρ : Continuous ρ
  /-- The image of `ρ` contains the special orthogonal group. -/
  specialOrthogonal_le : ∀ A ∈ specialOrthogonalGroup (Fin n) ℝ, ∃ h, (ρ h : Matrix _ _ ℝ) = A
  /-- The homomorphism `ρ` has a Lorentzian real form. -/
  exists_lorentzianRealForm : Nonempty (SymmetryType.LorentzianRealForm ρ)
