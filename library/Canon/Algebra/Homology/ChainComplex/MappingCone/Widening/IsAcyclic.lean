import Canon.Algebra.Homology.ChainComplex.MappingCone
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Semi
import Mathlib.Algebra.Homology.SingleHomology

universe u v

namespace IsAcyclicWidening

open CategoryTheory Limits

/-- Agreement in Davis–Kirk's case: a chain complex `⋯ → C₂ → C₁ → C₀` of `R`-modules is
acyclic in the library's sense if and only if its homology module `H_i(C)` is zero (has only
one element) for every `i > 0`.
Regime: Davis–Kirk's standing case, complexes of modules over a ring; the library relaxes the
coefficients to any category with zero morphisms.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 2.21.
See more: Goerss–Schemmerhorn, Model Categories and Simplicial Methods, arXiv:math/0609537, §1.1. -/
theorem isAcyclic_iff_homology_subsingleton {R : Type u} [Ring R]
    (C : ChainComplex (ModuleCat.{v} R) ℕ) :
    C.IsAcyclic ↔ ∀ i : ℕ, 0 < i → Subsingleton (C.homology i) := by
  show (∀ i : ℕ, 0 < i → C.ExactAt i) ↔ _
  refine forall₂_congr fun i _ => ?_
  rw [HomologicalComplex.exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton]

/-- An instance outside Davis–Kirk's case: the complex `⋯ → 0 → 0 → ℕ` of commutative monoids
(`ℕ`-semimodules) is acyclic in the library's sense, while its entry `ℕ` has an element
without an additive inverse, so it is not a module over any ring.
Regime: the coefficients are relaxed from modules over a ring to a category with zero
morphisms.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 2.21.
See more: Goerss–Schemmerhorn, Model Categories and Simplicial Methods, arXiv:math/0609537, §1.1. -/
theorem isAcyclic_single₀_semimoduleCat_nat :
    ChainComplex.IsAcyclic
        ((ChainComplex.single₀ (SemimoduleCat.{0} ℕ)).obj (SemimoduleCat.of ℕ ℕ)) ∧
      ¬ ∀ x : ℕ, ∃ y : ℕ, x + y = 0 :=
  ⟨fun _ hi => HomologicalComplex.exactAt_single_obj _ _ _ _ (Nat.pos_iff_ne_zero.1 hi),
    fun h => by
      obtain ⟨y, hy⟩ := h 1
      omega⟩

end IsAcyclicWidening
