import Canon.AlgebraicTopology.Chromatic.Ambidexterity
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.Space.Sanity
import Mathlib.Data.Nat.Prime.Basic

universe u

open CategoryTheory Limits Simplicial CartesianMonoidalCategory

namespace SSet

open ExactFunctorSanity SpaceSanity

namespace PFiniteSanity

/-- A terminal simplicial set has exactly one component. -/
theorem card_π₀_of_isTerminal {Y : SSet.{u}} (hY : IsTerminal Y) : Nat.card (π₀ Y) = 1 := by
  have := subsingleton_of_isTerminal hY
  have : Subsingleton (π₀ Y) := ⟨fun a b => by
    obtain ⟨a, rfl⟩ := π₀.mk_surjective a
    obtain ⟨b, rfl⟩ := π₀.mk_surjective b
    rw [Subsingleton.elim a b]⟩
  have : Nonempty (π₀ Y) := ⟨π₀.mk (vertexOfIsTerminal hY)⟩
  exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩

/-- Every terminal simplicial set satisfies every level of the `p`-finite recursion. -/
theorem isPFiniteTypeAux_of_isTerminal (p : ℕ) :
    ∀ (k : ℕ) {X : SSet.{u}}, IsTerminal X → IsPFiniteTypeAux p k X
  | 0, _, hX => trivialFibrations_toUnit_of_isTerminal hX
  | k + 1, X, hX => by
    have := subsingleton_of_isTerminal hX
    simp only [IsPFiniteTypeAux]
    exact ⟨kanComplex_of_isTerminal hX, Finite.of_surjective _ π₀.mk_surjective,
      fun x => ⟨0, by rw [pow_zero]; exact card_π₀_of_isTerminal (isTerminalHomSpace hX x x)⟩,
      fun x y => isPFiniteTypeAux_of_isTerminal p k (isTerminalHomSpace hX x y)⟩

/-- A simplicial set with no vertex satisfies level `1` of the `p`-finite recursion. -/
theorem isPFiniteTypeAux_one_of_isEmpty (p : ℕ) {X : SSet.{u}} (h : IsEmpty (X _⦋0⦌)) :
    IsPFiniteTypeAux p 1 X := by
  simp only [IsPFiniteTypeAux]
  exact ⟨kanComplex_of_isEmpty h, Finite.of_surjective _ π₀.mk_surjective,
    fun x => isEmptyElim x, fun x => isEmptyElim x⟩

/-- The `p`-finite recursion implies the finite-`n`-type recursion at the same level. -/
theorem isFiniteTypeAux_of_isPFiniteTypeAux (p : ℕ) :
    ∀ (k : ℕ) {X : SSet.{u}}, IsPFiniteTypeAux p k X → IsFiniteTypeAux k X
  | 0, _, h => h
  | k + 1, X, h => by
    simp only [IsPFiniteTypeAux] at h
    simp only [IsFiniteTypeAux]
    exact ⟨h.1, h.2.1, fun x y => isFiniteTypeAux_of_isPFiniteTypeAux p k (h.2.2.2 x y)⟩

end PFiniteSanity

open PFiniteSanity

/-- Test (`K(π, 0)`): a finite discrete simplicial set is `p`-finite for every prime `p`. Its
loop spaces are terminal and its path spaces between distinct points are empty. No `p`-power
condition falls on `π₀`, so `T` may have any finite cardinality: `T = ZMod p` is `K(ℤ/p, 0)`;
`T = ZMod l` for a prime `l ≠ p` shows that the claim that `K(ℤ/l, m)` is not
`p`-finite fails at `m = 0`; `T` empty is the empty space.
Catalogue: ht-def-p-finite-space. -/
theorem isPFinite_const (p : ℕ) [Fact p.Prime] (T : Type u) [Finite T] :
    IsPFinite p ((Functor.const SimplexCategoryᵒᵖ).obj T) := by
  refine ⟨1, ?_⟩
  have : Finite ((discreteOf T) _⦋0⦌) := ‹Finite T›
  simp only [IsPFiniteTypeAux]
  refine ⟨kanComplex_discreteOf T, Finite.of_surjective _ π₀.mk_surjective,
    fun x => ⟨0, by rw [pow_zero]; exact card_π₀_of_isTerminal (isTerminalPathSpaceDiscreteOf x)⟩,
    fun x y => ?_⟩
  by_cases hxy : x = y
  · subst hxy
    exact isPFiniteTypeAux_of_isTerminal p 1 (isTerminalPathSpaceDiscreteOf x)
  · exact isPFiniteTypeAux_one_of_isEmpty p ⟨fun v => hxy (by
      obtain ⟨e, h1, h0⟩ := exists_edge_of_homSpace v
      exact h1.symm.trans h0)⟩

/-- Test (`K(ℤ, 0)`): the discrete simplicial set on `ℕ` is not `p`-finite. All its homotopy
groups vanish, but `π₀` is infinite.
Catalogue: ht-def-p-finite-space. -/
theorem not_isPFinite_discreteNat (p : ℕ) [Fact p.Prime] : ¬ IsPFinite p discreteNat.{u} := by
  rintro ⟨k, h⟩
  simp only [IsPFiniteTypeAux] at h
  have := infinite_π₀_discreteNat.{u}
  have := h.2.1
  exact not_finite (π₀ discreteNat.{u})

/-- Characterisation: if `X` is both `p`-finite and `l`-finite for distinct primes `p ≠ l`, then
`π₁(X, x)` is trivial at every vertex `x`, i.e. the loop space `P_{x,x}` has exactly one
component. The order of `π₁(X, x)` is both a power of `p` and a power of `l`.
Catalogue: ht-def-p-finite-space. -/
theorem IsPFinite.card_π₀_loops_eq_one {p l : ℕ} [hp : Fact p.Prime] [Fact l.Prime]
    (hpl : p ≠ l) {X : SSet.{u}} (hX : IsPFinite p X) (hX' : IsPFinite l X) (x : X _⦋0⦌) :
    Nat.card (π₀ (pathSpace X x x)) = 1 := by
  obtain ⟨k, h⟩ := hX
  obtain ⟨k', h'⟩ := hX'
  simp only [IsPFiniteTypeAux] at h h'
  obtain ⟨a, ha⟩ := h.2.2.1 x
  obtain ⟨b, hb⟩ := h'.2.2.1 x
  cases a with
  | zero => rw [ha, pow_zero]
  | succ a =>
    exfalso
    have hdvd : p ∣ l ^ b := by
      rw [← hb, ha]
      exact dvd_pow_self p (Nat.succ_ne_zero a)
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp.out Fact.out).1
      (Nat.Prime.dvd_of_dvd_pow hp.out hdvd))

/-- Agreement (Definition 4.4.1): a `p`-finite space is a finite `n`-type for some `n ≥ -1`; in
particular it is `π`-finite.
Catalogue: ht-def-p-finite-space. -/
theorem IsPFinite.exists_isFiniteNType {p : ℕ} [Fact p.Prime] {X : SSet.{u}}
    (hX : IsPFinite p X) : ∃ n : ℤ, IsFiniteNType n X := by
  obtain ⟨k, h⟩ := hX
  refine ⟨(k : ℤ) - 1, by omega, ?_⟩
  rw [show ((k : ℤ) - 1 + 2).toNat = k + 1 by omega]
  exact isFiniteTypeAux_of_isPFiniteTypeAux p (k + 1) h

end SSet
