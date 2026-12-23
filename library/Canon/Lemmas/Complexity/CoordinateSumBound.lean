import Canon.Lemmas.Complexity.CoordinateBound

/-!
# The word of a sum of products of elements of a fixed finite set

Let `K` be a ring that is a rational vector space with a finite basis `b`, and `F` a finite set
of elements of `K`. A sum of at most `2 ^ m` products of at most `L` elements of `F` is written
in the basis `b` by a word whose length is at most linear in `L + m`
(`Complexity.exists_polynomial_length_coordinateCode_sum_prod_le`): the values of a state sum,
of a sum over the sets of edges of a graph or of a sum over colourings have this form.
-/

namespace Complexity

open Computability

variable {n : ℕ} {K : Type*} [Ring K] [Algebra ℚ K]

/-- **The word of a sum of products.** For a finite set `F` of elements of a ring with a finite
basis `b` over `ℚ` there is a polynomial `B` of degree one such that every sum, over a finite
set of at most `2 ^ m` indices, of products of lists of at most `L` elements of `F` is written
in the basis `b` by a word of length at most `B (L + m)`. -/
theorem exists_polynomial_length_coordinateCode_sum_prod_le (b : Module.Basis (Fin n) ℚ K)
    (F : Finset K) :
    ∃ B : Polynomial ℕ, ∀ {ι : Type*} (S : Finset ι) (l : ι → List K) (L m : ℕ),
      S.card ≤ 2 ^ m → (∀ i ∈ S, (l i).length ≤ L ∧ ∀ y ∈ l i, y ∈ F) →
      (coordinateCode b (∑ i ∈ S, (l i).prod)).length ≤ B.eval (L + m) := by
  classical
  obtain ⟨M, A, hM, hF⟩ := exists_coordBounded b
    ((Finset.univ.image fun p : Fin n × Fin n => b p.1 * b p.2) ∪ insert 1 F)
  have hG : ∀ j l, CoordBounded b M 1 A (b j * b l) := fun j l =>
    hF _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(j, l), Finset.mem_univ _, rfl⟩))
  have h1 : CoordBounded b M 1 A 1 :=
    hF 1 (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  have hF' : ∀ y ∈ F, CoordBounded b M 1 A y := fun y hy =>
    hF y (Finset.mem_union_right _ (Finset.mem_insert_of_mem hy))
  refine ⟨Polynomial.C (2 * n * (1 + n * n * (A * A) + 2 * M)) * Polynomial.X +
    Polynomial.C (2 * n * (A + M + 4)), fun {ι} S l L m hS hl => ?_⟩
  -- every product is the product of a list of exactly `L` elements
  have hterm : ∀ i ∈ S, CoordBounded b M (2 * L + 1) ((n * n * (A * A)) ^ L * A) (l i).prod := by
    intro i hi
    obtain ⟨hlen, hmem⟩ := hl i hi
    have hw := CoordBounded.list_prod hG h1 (l i ++ List.replicate (L - (l i).length) 1)
      (by
        intro f hf
        rcases List.mem_append.1 hf with hf | hf
        · exact hF' f (hmem f hf)
        · rw [(List.mem_replicate.1 hf).2]
          exact h1)
    have hlen' : (l i ++ List.replicate (L - (l i).length) (1 : K)).length = L := by
      rw [List.length_append, List.length_replicate]
      omega
    rw [hlen'] at hw
    simpa only [List.prod_append, List.prod_replicate, one_pow, mul_one] using hw
  have h := (CoordBounded.sum hterm).mono
    (Nat.mul_le_mul_right ((n * n * (A * A)) ^ L * A) hS)
  generalize n * n * (A * A) = C at h ⊢
  have hC : C ^ L ≤ 2 ^ (C * L) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have hA : 2 ^ m * (C ^ L * A) < 2 ^ (m + C * L + A + M * (2 * L + 1) + 1) := by
    calc 2 ^ m * (C ^ L * A) ≤ 2 ^ m * (2 ^ (C * L) * 2 ^ A) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hC Nat.lt_two_pow_self.le)
      _ = 2 ^ (m + C * L + A) := by rw [pow_add, pow_add, mul_assoc]
      _ < _ := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hk : M ^ (2 * L + 1) < 2 ^ (m + C * L + A + M * (2 * L + 1) + 1) := by
    calc M ^ (2 * L + 1) ≤ 2 ^ (M * (2 * L + 1)) := by
          rw [pow_mul]
          exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ < _ := Nat.pow_lt_pow_right (by norm_num) (by omega)
  refine (h.length_coordinateCode_le hM hA hk).trans ?_
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_C, mul_assoc (2 * n), ← mul_add]
  refine Nat.mul_le_mul_left _ ?_
  have e : m + C * L + A + M * (2 * L + 1) + 1 + 3 + (L + C * m + 2 * (M * m)) =
      (1 + C + 2 * M) * (L + m) + (A + M + 4) := by
    ring
  omega

end Complexity
