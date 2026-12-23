import Canon.ColoredJones.KnotFunction
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.QHolonomic.FigureEightSeq

/-!
# From Habiro's sum for a braid word to the coloured Jones function

Lemma-level file: no notion of the library is defined here.  If the polynomial
`ColoredJones.normalized N m w` of a braid word, cut open along its first strand, is Habiro's sum
`∑ k < N, ∏ i < k, (T ^ (4 N) + T ^ (-4 N) - T ^ (4 (i + 1)) - T ^ (-4 (i + 1)))` for every
`N`, then the function `ColoredJones.wordFunction R m w` of the word is the sequence
`QHolonomic.figureEightSeq t` in the variable `t = T`: the quantum integer and Habiro's sum are
both invariant under `T ↦ T⁻¹`, the substitution made by `ColoredJones.wordFunction`.
-/

open LaurentPolynomial

namespace ColoredJones

/-- The integer powers of a unit of the ring of Laurent polynomials with value `T ^ c` are the
monomials `T ^ (c m)`. -/
theorem val_zpow_eq_T {R : Type*} [CommRing R] (x : R[T;T⁻¹]ˣ) (c : ℤ)
    (hx : (x : R[T;T⁻¹]) = T c) (m : ℤ) : ((x ^ m : R[T;T⁻¹]ˣ) : R[T;T⁻¹]) = T (c * m) := by
  have h : ∀ n : ℕ, ((x ^ n : R[T;T⁻¹]ˣ) : R[T;T⁻¹]) = T (c * (n : ℤ)) := by
    intro n
    rw [Units.val_pow_eq_pow_val, hx, T_pow, mul_comm]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast, h]
  · rw [zpow_neg, zpow_natCast]
    have h1 : ((x ^ n : R[T;T⁻¹]ˣ) : R[T;T⁻¹]) * T (c * -(n : ℤ)) = 1 := by
      rw [h, ← T_add]
      simp
    exact Units.inv_eq_of_mul_eq_one_right h1

/-- A braid word on at least one strand whose polynomial `ColoredJones.normalized N m w` is
Habiro's sum for every `N` has the function `QHolonomic.figureEightSeq t`, where `t` is the
variable `T`. -/
theorem wordFunction_eq_figureEightSeq {R : Type*} [CommRing R] {m : ℕ}
    (w : List (Fin (m - 1) × Bool)) (hm : m ≠ 0)
    (hw : ∀ N : ℕ, normalized N m w = ∑ k ∈ Finset.range N, ∏ i ∈ Finset.range k,
      (T (4 * (N : ℤ)) + T (-(4 * (N : ℤ))) - T (4 * ((i : ℤ) + 1)) -
        T (-(4 * ((i : ℤ) + 1))) : ℤ[T;T⁻¹]))
    (t : R[T;T⁻¹]ˣ) (ht : (t : R[T;T⁻¹]) = T 1) :
    wordFunction R m w = QHolonomic.figureEightSeq t := by
  funext n
  have hu : ∀ a : ℤ, eval₂ (Int.castRingHom R[T;T⁻¹]) (isUnit_T (-1)).unit (T a : ℤ[T;T⁻¹]) =
      T (-a) := by
    intro a
    rw [eval₂_T, val_zpow_eq_T _ (-1) (IsUnit.unit_spec _)]
    congr 1
    ring
  have hv : ∀ a : ℤ, ((v ^ a : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T (2 * a) :=
    fun a => val_zpow_eq_T v 2 rfl a
  have ht' : ∀ a : ℤ, ((t ^ a : R[T;T⁻¹]ˣ) : R[T;T⁻¹]) = T a := by
    intro a
    rw [val_zpow_eq_T t 1 ht, one_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [wordFunction, QHolonomic.figureEightSeq]
  have hN : n.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hn
  rw [wordFunction, unnormalized_of_ne_zero _ hm, hw, map_mul, QuantumGroup.qInt, Int.sign_natCast_of_ne_zero hN,
    Int.natAbs_natCast, QHolonomic.figureEightSeq, zsmul_eq_mul]
  simp only [Int.cast_one, one_mul, map_sum, map_prod, map_sub, map_add, hu, hv, ht']
  congr 2
  · rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    congr 1
    have : ((n.natAbs - 1 - j : ℕ) : ℤ) = (n.natAbs : ℤ) - 1 - j := by omega
    rw [this]
    ring
  · refine Finset.sum_congr rfl fun k _ => Finset.prod_congr rfl fun i _ => ?_
    rw [neg_neg, neg_neg]
    ring

end ColoredJones
