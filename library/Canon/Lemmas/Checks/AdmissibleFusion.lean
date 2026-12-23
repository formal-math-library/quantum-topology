/-
Admissible triples of colours and the fusion rules of quantum `sl₂` at a root of unity.
-/
import Canon.Lemmas.RingTheory.ChebyshevQuotient
import Canon.TuraevViro.Admissible

/-!
# Admissible triples are the fusion rules at a level

Two forms of the definition of an admissible triple of colours at the level `r`:

* the triple counts the strands at the three legs of a trivalent vertex of a spin network whose
  legs are joined in pairs by `a`, `b` and `c` arcs, with `a + b + c ≤ r - 2`
  (`Checks.AdmissibleFusion.admissible_iff_exists_arcs`);
* in the quotient of `ℤ[X]` by the Chebyshev polynomial `S_{r-1}`, with the basis of the classes of
  `S_0, …, S_{r-2}`, the coefficient of `S_k` in the product of `S_i` and `S_j` is `1` if the triple
  is admissible, and `0` if it is not (`Checks.AdmissibleFusion.exists_basis_repr_mul`).
-/

open Polynomial.Chebyshev

namespace Checks.AdmissibleFusion

/-- The triple `(i, j, k)` is admissible at the level `r` exactly when the legs of a trivalent
vertex with `i`, `j` and `k` strands can be joined in pairs by `a`, `b` and `c` arcs, and these are
at most `r - 2` arcs in all. -/
theorem admissible_iff_exists_arcs (r i j k : ℕ) :
    TuraevViro.Admissible r i j k ↔
      ∃ a b c : ℕ, i = a + b ∧ j = b + c ∧ k = c + a ∧ a + b + c + 2 ≤ r := by
  constructor
  · rintro ⟨-, -, -, h₁, h₂, h₃, ⟨s, hs⟩, h₄⟩
    exact ⟨s - j, s - k, s - i, by omega, by omega, by omega, by omega⟩
  · rintro ⟨a, b, c, rfl, rfl, rfl, h⟩
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, ⟨a + b + c, by ring⟩,
      by omega⟩

/-- **The fusion rules.** In the quotient of `ℤ[X]` by the Chebyshev polynomial `S_{n+1}` the
product of the classes of `S_i` and `S_j` is the sum of the classes of the `S_k` for which the
triple `(i, j, k)` is admissible at the level `n + 2`. -/
theorem mk_S_mul_mk_S_eq_sum {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    AdjoinRoot.mk (S ℤ ((n : ℤ) + 1)) (S ℤ (i : ℤ)) *
        AdjoinRoot.mk (S ℤ ((n : ℤ) + 1)) (S ℤ (j : ℤ)) =
      ∑ k ∈ Finset.range (n + 1) with TuraevViro.Admissible (n + 2) i j k,
        AdjoinRoot.mk (S ℤ ((n : ℤ) + 1)) (S ℤ (k : ℤ)) := by
  rw [mk_S_mul_mk_S n hi hj]
  refine Finset.sum_nbij (fun l => i + j - 2 * l) ?_ ?_ ?_ fun _ _ => rfl
  · intro l hl
    have := Finset.mem_Icc.1 hl
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega, by omega, by omega,
      by omega, by omega, by omega, ⟨i + j - l, by omega⟩, by omega⟩
  · intro l hl l' hl' h
    have := Finset.mem_Icc.1 (Finset.mem_coe.1 hl)
    have := Finset.mem_Icc.1 (Finset.mem_coe.1 hl')
    simp only at h
    omega
  · intro k hk
    obtain ⟨-, -, -, -, h₁, h₂, h₃, ⟨s, hs⟩, h₄⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hk)
    exact ⟨s - k, Finset.mem_coe.2 (Finset.mem_Icc.2 (by omega)), by simp only; omega⟩

/-- **Admissible triples are the fusion coefficients.** The classes of `S_0, …, S_n` are a basis
of the quotient of `ℤ[X]` by the Chebyshev polynomial `S_{n+1}`, and the coefficient of `S_k` in
the product of `S_i` and `S_j` is `1` if the triple `(i, j, k)` is admissible at the level `n + 2`
and `0` otherwise. -/
theorem exists_basis_repr_mul (n : ℕ) :
    ∃ b : Module.Basis (Fin (n + 1)) ℤ (AdjoinRoot (S ℤ ((n : ℤ) + 1))),
      (∀ i, b i = AdjoinRoot.mk _ (S ℤ ((i : ℕ) : ℤ))) ∧
      ∀ i j k, b.repr (b i * b j) k = if TuraevViro.Admissible (n + 2) i j k then 1 else 0 := by
  obtain ⟨b, hb⟩ := exists_basis_mk_S n
  refine ⟨b, hb, fun i j k => ?_⟩
  have h : b i * b j =
      ∑ k : Fin (n + 1), if TuraevViro.Admissible (n + 2) i j k then b k else 0 := by
    rw [hb, hb, mk_S_mul_mk_S_eq_sum (by omega) (by omega), Finset.sum_filter,
      ← Fin.sum_univ_eq_sum_range (fun k : ℕ => if TuraevViro.Admissible (n + 2) i j k then
        AdjoinRoot.mk (S ℤ ((n : ℤ) + 1)) (S ℤ (k : ℤ)) else 0)]
    exact Finset.sum_congr rfl fun k _ => by rw [hb]
  rw [h, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single k]
  · split_ifs <;> simp
  · intro l _ hl
    split_ifs <;> simp [Finsupp.single_eq_of_ne, hl.symm]
  · simp

end Checks.AdmissibleFusion
