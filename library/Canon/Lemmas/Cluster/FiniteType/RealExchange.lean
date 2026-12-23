import Canon.Lemmas.Cluster.ExchangeType
import Mathlib.Data.Real.Basic

/-!
# Exchanges of positive real tuples

The exchange relation with all coefficients `1` acts on pairs of an integer square matrix and a
tuple of positive real numbers. A matrix has finite exchange orbits when from every positive tuple
only finitely many tuples arise. This property passes to mutated matrices.
-/

namespace Cluster.FiniteType

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exchange at `k`: the entry at `k` becomes the sum of the two monomials in the column `k`
of the matrix divided by the old entry. -/
noncomputable def realExchange (B : Matrix ι ι ℤ) (z : ι → ℝ) (k : ι) : ι → ℝ :=
  Function.update z k ((∏ i, z i ^ (B i k).toNat + ∏ i, z i ^ (-B i k).toNat) / z k)

/-- One step of the exchange of tuples together with their matrices. -/
def RealStep (p q : (ι → ℝ) × Matrix ι ι ℤ) : Prop :=
  ∃ k, q = (realExchange p.2 p.1 k, matrixMutation id p.2 k)

/-- The tuples that arise by exchanges from `z` with the matrix `B`. -/
def realOrbit (B : Matrix ι ι ℤ) (z : ι → ℝ) : Set (ι → ℝ) :=
  Prod.fst '' {p | Relation.ReflTransGen RealStep (z, B) p}

/-- From every tuple of positive reals only finitely many tuples arise by exchanges. -/
def FiniteRealOrbits (B : Matrix ι ι ℤ) : Prop :=
  ∀ z : ι → ℝ, (∀ i, 0 < z i) → (realOrbit B z).Finite

/-- The entries other than `k` do not change in the exchange at `k`. -/
theorem realExchange_of_ne (B : Matrix ι ι ℤ) (z : ι → ℝ) {k i : ι} (h : i ≠ k) :
    realExchange B z k i = z i :=
  Function.update_of_ne h _ _

/-- The new entry in the exchange at `k`. -/
theorem realExchange_self (B : Matrix ι ι ℤ) (z : ι → ℝ) (k : ι) :
    realExchange B z k k =
      (∏ i, z i ^ (B i k).toNat + ∏ i, z i ^ (-B i k).toNat) / z k :=
  Function.update_self k _ _

/-- Exchanges keep tuples positive. -/
theorem realExchange_pos (B : Matrix ι ι ℤ) {z : ι → ℝ} (hz : ∀ i, 0 < z i) (k i : ι) :
    0 < realExchange B z k i := by
  rcases eq_or_ne i k with rfl | h
  · rw [realExchange_self]
    exact div_pos (add_pos (Finset.prod_pos fun j _ => pow_pos (hz j) _)
      (Finset.prod_pos fun j _ => pow_pos (hz j) _)) (hz i)
  · rw [realExchange_of_ne B z h]
    exact hz i

/-- The exchange at `k` is undone by the exchange at `k` of the mutated matrix. -/
theorem realExchange_realExchange (B : Matrix ι ι ℤ) {z : ι → ℝ} (hz : ∀ i, 0 < z i) {k : ι}
    (hk : B k k = 0) :
    realExchange (matrixMutation id B k) (realExchange B z k) k = z := by
  funext i
  rcases eq_or_ne i k with rfl | h
  · have hB : ∀ j, matrixMutation id B i j i = -B j i := fun j =>
      matrixMutation_of_eq id B i j i (Or.inr rfl)
    have hprod : ∀ e : ι → ℕ, e i = 0 →
        ∏ j, realExchange B z i j ^ e j = ∏ j, z j ^ e j := by
      intro e he
      refine Finset.prod_congr rfl fun j _ => ?_
      rcases eq_or_ne j i with rfl | hj
      · rw [he, pow_zero, pow_zero]
      · rw [realExchange_of_ne B z hj]
    rw [realExchange_self]
    simp only [hB, neg_neg]
    rw [hprod _ (by simp [hk]), hprod _ (by simp [hk]), realExchange_self,
      add_comm (∏ j, z j ^ (-B j i).toNat)]
    have hpos : 0 < ∏ j, z j ^ (B j i).toNat + ∏ j, z j ^ (-B j i).toNat :=
      add_pos (Finset.prod_pos fun j _ => pow_pos (hz j) _)
        (Finset.prod_pos fun j _ => pow_pos (hz j) _)
    field_simp
  · rw [realExchange_of_ne _ _ h, realExchange_of_ne _ _ h]

/-- Finiteness of the orbits passes to a mutated matrix. -/
theorem FiniteRealOrbits.mutate {B : Matrix ι ι ℤ} (h : FiniteRealOrbits B) {k : ι}
    (hk : B k k = 0) : FiniteRealOrbits (matrixMutation id B k) := by
  intro z hz
  have hk' : matrixMutation id B k k k = 0 := by
    rw [matrixMutation_of_eq id B k k k (Or.inl rfl), hk, neg_zero]
  have hback := realExchange_realExchange (matrixMutation id B k) hz hk'
  rw [matrixMutation_matrixMutation] at hback
  refine (h _ (realExchange_pos (matrixMutation id B k) hz k)).subset ?_
  rintro w ⟨p, hp, rfl⟩
  exact ⟨p, Relation.ReflTransGen.head
    (Exists.intro k (by simp only [hback])) hp, rfl⟩

end Cluster.FiniteType
