/-
Cochains which are cocycles or coboundaries on a subset of a space, and the Leibniz rule evaluated
on a chain.
-/
import Canon.Lemmas.Duality.CompactSupport

/-!
# Cocycles and coboundaries on a subset

All cochains are rational singular cochains of a space `M`; a subset `W` of `M` enters only
through conditions of vanishing on the simplices lying in a set.  A cochain `ψ` of degree `j` is
a *cocycle on `W`* when `δ ψ` vanishes on `W`, and a *coboundary on `W`* when `ψ - δ β` vanishes
on `W` for some `β`; the quotient is the cohomology of the space `W`.  On these representatives
the cup pairing of an oriented manifold is defined (`AlgebraicTopology.Oriented.cupPairing`).

## Main definitions

* `AlgebraicTopology.cocyclesOn W j`, `AlgebraicTopology.coboundariesOn W j`: the rational
  cochains of `M` which are cocycles, respectively coboundaries, on the subset `W`.

## Main results

* `AlgebraicTopology.linearCombination_cochainCupAux_boundary`: the Leibniz rule, evaluated on a
  chain.
* `AlgebraicTopology.coboundariesOn_le_cocyclesOn`: coboundaries on `W` are cocycles on `W`.
-/

open CategoryTheory Simplicial Opposite

universe u v v' v'' w

noncomputable section

namespace AlgebraicTopology

section Evaluation

variable {X : Type u} [TopologicalSpace X] {A : Type v} [AddCommGroup A] {k : ℕ}

/-- The value of a sum of cochains on a chain. -/
theorem linearCombination_add_cochain (φ φ' : singularCochain X A k) (z : singularChain X k) :
    Finsupp.linearCombination ℤ (φ + φ') z =
      Finsupp.linearCombination ℤ φ z + Finsupp.linearCombination ℤ φ' z := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.add_apply, smul_add,
    Finset.sum_add_distrib]

/-- The value of the negative of a cochain on a chain. -/
theorem linearCombination_neg_cochain (φ : singularCochain X A k) (z : singularChain X k) :
    Finsupp.linearCombination ℤ (-φ) z = -Finsupp.linearCombination ℤ φ z := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.neg_apply, smul_neg,
    Finset.sum_neg_distrib]

/-- The value of a difference of cochains on a chain. -/
theorem linearCombination_sub_cochain (φ φ' : singularCochain X A k) (z : singularChain X k) :
    Finsupp.linearCombination ℤ (φ - φ') z =
      Finsupp.linearCombination ℤ φ z - Finsupp.linearCombination ℤ φ' z := by
  rw [sub_eq_add_neg, linearCombination_add_cochain, linearCombination_neg_cochain,
    ← sub_eq_add_neg]

/-- The value of a multiple of a cochain on a chain. -/
theorem linearCombination_smul_cochain {R : Type*} [Monoid R] [DistribMulAction R A]
    [SMulCommClass ℤ R A] (r : R) (φ : singularCochain X A k) (z : singularChain X k) :
    Finsupp.linearCombination ℤ (r • φ) z = r • Finsupp.linearCombination ℤ φ z := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun σ _ => smul_comm _ _ _

/-- The zero cochain takes the value zero on every chain. -/
theorem linearCombination_zero_cochain (z : singularChain X k) :
    Finsupp.linearCombination ℤ (0 : singularCochain X A k) z = 0 :=
  (isVanishingOn_zero k Set.univ).linearCombination_eq_zero
    ((mem_singularChainsIn_iff z).2 fun _ _ _ => Set.mem_univ _)

variable {R : Type w} [CommRing R] [Module R A]
  {B : Type v'} [AddCommGroup B] [Module R B] {C : Type v''} [AddCommGroup C] [Module R C]

/-- **The Leibniz rule on a chain.**  For a `p`-cochain `φ`, a `q`-cochain `ψ` and a chain `w` of
degree `N = p + q + 1`, the value of `φ ⌣ ψ` on the boundary of `w` is
`⟨δ φ ⌣ ψ, w⟩ + (-1) ^ p ⟨φ ⌣ δ ψ, w⟩`. -/
theorem linearCombination_cochainCupAux_boundary (m : A →ₗ[R] B →ₗ[R] C) {p q N : ℕ}
    (hN : N = p + q + 1) (φ : singularCochain X A p) (ψ : singularCochain X B q)
    (w : singularChain X N) :
    Finsupp.linearCombination ℤ (cochainCupAux m p q (N - 1) φ ψ)
        (singularChainBoundary X N w) =
      Finsupp.linearCombination ℤ
          (cochainCupAux m (p + 1) q N (singularCoboundary R X A p φ) ψ) w +
        (-1 : ℤ) ^ p • Finsupp.linearCombination ℤ
          (cochainCupAux m p (q + 1) N φ (singularCoboundary R X B q ψ)) w := by
  subst hN
  rw [← linearCombination_smul_cochain, ← linearCombination_add_cochain,
    ← singularCoboundary_cochainCupAux,
    linearCombination_singularCoboundary_eq (R := R) (p + q) _ w]
  rfl

end Evaluation

section Cocycles

variable {M : Type u} [TopologicalSpace M]

/-- The rational singular `j`-cochains of `M` that are **cocycles on the subset `W`**: their
coboundary vanishes on the singular simplices lying in `W`.  They restrict to the cocycles of the
space `W`. -/
def cocyclesOn (W : Set M) (j : ℕ) : Submodule ℚ (singularCochain M ℚ j) where
  carrier := {ψ | IsVanishingOn (singularCoboundary ℚ M ℚ j ψ) W}
  zero_mem' := by
    show IsVanishingOn (singularCoboundary ℚ M ℚ j 0) W
    rw [map_zero]
    exact isVanishingOn_zero _ W
  add_mem' {ψ ψ'} h h' := by
    show IsVanishingOn (singularCoboundary ℚ M ℚ j (ψ + ψ')) W
    rw [map_add]
    exact IsVanishingOn.add h h'
  smul_mem' r ψ h := by
    show IsVanishingOn (singularCoboundary ℚ M ℚ j (r • ψ)) W
    rw [map_smul]
    exact IsVanishingOn.smul r h

/-- A cochain is a cocycle on `W` exactly if its coboundary vanishes on `W`. -/
theorem mem_cocyclesOn {W : Set M} {j : ℕ} {ψ : singularCochain M ℚ j} :
    ψ ∈ cocyclesOn W j ↔ IsVanishingOn (singularCoboundary ℚ M ℚ j ψ) W :=
  Iff.rfl

/-- A cocycle on `W` is a cocycle on every smaller set. -/
theorem cocyclesOn_anti {W W' : Set M} (h : W' ⊆ W) (j : ℕ) : cocyclesOn W j ≤ cocyclesOn W' j :=
  fun _ hψ => IsVanishingOn.mono hψ h

/-- The rational singular `j`-cochains of `M` that are **coboundaries on the subset `W`**: in
degree `i + 1` the cochains which agree on the simplices lying in `W` with the coboundary of an
`i`-cochain, in degree `0` the cochains which vanish on `W`.  They restrict to the coboundaries
of the space `W`. -/
def coboundariesOn (W : Set M) (j : ℕ) : Submodule ℚ (singularCochain M ℚ j) :=
  match j with
  | 0 =>
    { carrier := {ψ | IsVanishingOn ψ W}
      zero_mem' := isVanishingOn_zero _ W
      add_mem' := fun h h' => IsVanishingOn.add h h'
      smul_mem' := fun r _ h => IsVanishingOn.smul r h }
  | i + 1 =>
    { carrier := {ψ | ∃ β : singularCochain M ℚ i,
        IsVanishingOn (ψ - singularCoboundary ℚ M ℚ i β) W}
      zero_mem' := ⟨0, by rw [map_zero, sub_zero]; exact isVanishingOn_zero _ W⟩
      add_mem' := by
        rintro ψ ψ' ⟨β, h⟩ ⟨β', h'⟩
        refine ⟨β + β', ?_⟩
        rw [map_add, add_sub_add_comm]
        exact h.add h'
      smul_mem' := by
        rintro r ψ ⟨β, h⟩
        refine ⟨r • β, ?_⟩
        rw [map_smul, ← smul_sub]
        exact h.smul r }

/-- A `0`-cochain is a coboundary on `W` exactly if it vanishes on `W`. -/
theorem mem_coboundariesOn_zero {W : Set M} {ψ : singularCochain M ℚ 0} :
    ψ ∈ coboundariesOn W 0 ↔ IsVanishingOn ψ W :=
  Iff.rfl

/-- A cochain of positive degree is a coboundary on `W` exactly if it agrees on `W` with the
coboundary of a cochain. -/
theorem mem_coboundariesOn_succ {W : Set M} {i : ℕ} {ψ : singularCochain M ℚ (i + 1)} :
    ψ ∈ coboundariesOn W (i + 1) ↔
      ∃ β : singularCochain M ℚ i, IsVanishingOn (ψ - singularCoboundary ℚ M ℚ i β) W :=
  Iff.rfl

/-- A cochain that vanishes on `W` is a coboundary on `W`. -/
theorem mem_coboundariesOn_of_isVanishingOn {W : Set M} {j : ℕ} {ψ : singularCochain M ℚ j}
    (h : IsVanishingOn ψ W) : ψ ∈ coboundariesOn W j := by
  cases j with
  | zero => exact h
  | succ i => exact ⟨0, by rwa [map_zero, sub_zero]⟩

/-- The coboundary of a cochain is a coboundary on every set. -/
theorem singularCoboundary_mem_coboundariesOn (W : Set M) {i : ℕ} (β : singularCochain M ℚ i) :
    singularCoboundary ℚ M ℚ i β ∈ coboundariesOn W (i + 1) :=
  ⟨β, by rw [sub_self]; exact isVanishingOn_zero _ W⟩

/-- Coboundaries on `W` are cocycles on `W`. -/
theorem coboundariesOn_le_cocyclesOn (W : Set M) (j : ℕ) : coboundariesOn W j ≤ cocyclesOn W j := by
  cases j with
  | zero => exact fun ψ hψ => IsVanishingOn.singularCoboundary ℚ hψ
  | succ i =>
    rintro ψ ⟨β, hβ⟩
    have h := IsVanishingOn.singularCoboundary ℚ hβ
    rwa [map_sub, singularCoboundary_singularCoboundary, sub_zero] at h

end Cocycles

end AlgebraicTopology
