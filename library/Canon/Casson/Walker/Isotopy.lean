/-
Isotopies of the space of SU(2)-representations of a group that respect its strata.
-/
import Canon.SU2Rep.RepSpace
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Isotopies compatible with the stratification

The space `Hom(Γ, SU(2))` of representations of a group `Γ` is stratified by the type of the
stabiliser under conjugation: irreducible, abelian and central representations.  When `Γ` is the
group of a closed surface, the irreducible part is a smooth manifold, but the whole space is
singular along the abelian representations.  Walker moves the representations of one handlebody
inside those of the Heegaard surface by isotopies of the whole space that respect the strata; they
may move irreducible representations that lie close to abelian ones.

## Main definitions

* `ComparisonTheorems.Walker.IsStratifiedIsotopy Φ`: the family `Φ t` of permutations of `Hom(Γ, SU(2))`
  is such an isotopy; it commutes with conjugation and fixes every reducible representation.
-/

open Matrix
open scoped ContDiff

namespace ComparisonTheorems.Walker

variable {Γ : Type*} [Group Γ]

/-- A family `φ t` of maps from `Hom(Γ, SU(2))` to itself, indexed by the real numbers, is smooth:
for every `γ` the entries of the matrix `φ t ρ γ` are a smooth function of `t` and of the entries of
the matrices `ρ (δ 0), …, ρ (δ (k - 1))` for finitely many elements `δ i` of `Γ`. -/
def IsSmoothFamily
    (φ : ℝ → (Γ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ) : Prop :=
  ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → Γ)
    (F : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
    ContDiff ℝ ∞ F ∧ ∀ t ρ, F (t, fun i p q => (ρ (δ i)).1 p q) = fun p q => (φ t ρ γ).1 p q

/-- A family `Φ t` of permutations of the space `Hom(Γ, SU(2))`, indexed by the real numbers, is an
isotopy compatible with the stratification by stabilisers:
* it starts at the identity, `Φ 0 = 1`;
* it is smooth, and so is the family of the inverse permutations (`IsSmoothFamily`);
* every `Φ t` commutes with conjugation by the elements of `SU(2)`, so a representation keeps its
  stabiliser;
* every `Φ t` fixes every reducible representation.

It moves irreducible representations only, but it need not be the identity near the reducible ones:
at these its derivative may turn the directions normal to the set of reducible representations. -/
def IsStratifiedIsotopy (Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)) : Prop :=
  Φ 0 = 1 ∧ IsSmoothFamily (fun t ρ => Φ t ρ) ∧ IsSmoothFamily (fun t ρ => (Φ t).symm ρ) ∧
    (∀ t g ρ, Φ t (SU2Rep.conj g ρ) = SU2Rep.conj g (Φ t ρ)) ∧
    ∀ t ρ, ¬SU2Rep.IsIrreducible ρ → Φ t ρ = ρ

end ComparisonTheorems.Walker
