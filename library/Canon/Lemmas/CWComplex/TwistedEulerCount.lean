/-
The twisted cellular chain complex of a finite CW complex with non-zero Euler characteristic is
not acyclic.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.AlgebraicTopology.ReidemeisterTorsion
import Canon.Lemmas.CWComplex.CellularBasis
import Canon.Lemmas.CWComplex.EulerPoincare
import Canon.Lemmas.SingularHomology.EulerCover
import Canon.Lemmas.Torsion.EulerCount

/-!
# The dimension count for the twisted cellular chain complex

Let `X` be a finite CW complex and `p : E → X` a regular covering with group `G`.  For every
ring homomorphism `φ : ℤ[G] → F` to a field, the chain space of degree `n` of `F ⊗_φ C_*(E)`
has as dimension the number of `n`-cells of `X`, so the alternating sum of the dimensions is the
Euler characteristic of `X`.  An acyclic complex has alternating sum `0`.

## Main result

* `Topology.CWComplex.not_acyclic_twistedCellularChainComplex_of_eulerCharacteristic_ne_zero`:
  if `χ(X) ≠ 0`, the complex `F ⊗_φ C_*(E)` is not acyclic.
-/

universe u v w

namespace Topology.CWComplex

open Topology.RelCWComplex

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)] [Finite (Set.univ : Set X)] {p : E → X} {G : Type w} [Group G]
  [MulAction G E] {F : Type v} [Field F]

/-- **A complex with non-zero Euler characteristic has no acyclic twisted chain complex.** If
the Euler characteristic of the finite CW complex `X` is not zero, the complex `F ⊗_φ C_*(E)` of
a regular covering `p : E → X` is not acyclic, for any ring homomorphism `φ : ℤ[G] → F` to a
field: the alternating sum of the dimensions of its chain spaces is the alternating number of
cells of `X`, the Euler characteristic of `X`. -/
theorem not_acyclic_twistedCellularChainComplex_of_eulerCharacteristic_ne_zero
    (f : FundamentalFamily p) (hp : IsQuotientCoveringMap p G) (φ : MonoidAlgebra ℤ G →+* F)
    (hχ : AlgebraicTopology.eulerCharacteristic X ≠ 0) :
    ¬ (twistedCellularChainComplex hp φ).Acyclic := by
  intro hC
  have := hp.toContinuousConstSMul
  have hcell : ∀ n, _root_.Finite (cell (Set.univ : Set X) n) := fun n =>
    FiniteType.finite_cell n
  obtain ⟨c, -⟩ := RelCWComplex.exists_basis_extendScalars hp φ f (fun _ _ => 1)
    (fun n => (Finite.equivFin (cell (Set.univ : Set X) n)).symm)
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1
    (FiniteDimensional.eventually_isEmpty_cell (C := (Set.univ : Set X)) (D := ∅))
  have hfin : ∀ i, Module.Finite F ((twistedCellularChainComplex hp φ).X i) := fun i =>
    Module.Finite.of_basis (c i)
  have hrank : ∀ i, Module.finrank F ((twistedCellularChainComplex hp φ).X i) =
      Nat.card (cell (Set.univ : Set X) i) := fun i =>
    (Module.finrank_eq_card_basis (c i)).trans (Fintype.card_fin _)
  have hsub : ∀ i, m < i → Subsingleton ((twistedCellularChainComplex hp φ).X i) := by
    intro i hi
    have := hm i hi.le
    have : IsEmpty (Fin (Nat.card (cell (Set.univ : Set X) i))) := by
      rw [Nat.card_of_isEmpty]
      infer_instance
    exact (c i).repr.injective.subsingleton
  have hsum := Torsion.sum_neg_one_pow_finrank_of_acyclic hC hfin m hsub
  apply hχ
  have h1 : AlgebraicTopology.eulerCharacteristic X =
      ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Nat.card (cell (Set.univ : Set X) n) : ℤ) :=
    (AlgebraicTopology.eulerCharacteristic_eq_finsum_finrank X).trans
      finsum_finrank_singularHomology_univ
  rw [h1, finsum_eq_sum_of_support_subset (s := Finset.range (m + 1)), ← hsum]
  · exact Finset.sum_congr rfl fun i _ => by rw [hrank]
  · intro n hn
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hnm
    have := hm n (by omega)
    refine hn ?_
    beta_reduce
    rw [Nat.card_of_isEmpty, Nat.cast_zero, mul_zero]

end Topology.CWComplex
