/-
The levels of refined Chern–Simons theory and the norms of the Macdonald polynomials.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Level
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.NormBoxes
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The levels and the norms

At level `k` the parameters are `q = e^(2πic/(k + βN))` and `t = q^β`.  The norms of the Macdonald
polynomials show the level: it is the largest width `μ_1 - μ_N` up to which they are not zero.

## Main results

* `DAHA.TypeA.isRefinedLevel_iff_exp`: the parameters of a level.
* `DAHA.TypeA.isRefinedLevel_iff_macdonaldNormRatio`: the level from the norms.
-/

noncomputable section

open Finset

namespace DAHA.TypeA

variable {n k β : ℕ} {r v : ℂˣ}

/-- **The parameters of a level** are `q = e^(2πic/(k + βN))` with `c` prime to `k + βN` and
`t = q^β`. -/
theorem isRefinedLevel_iff_exp (hk : 0 < k) (hβ : 0 < β) :
    IsRefinedLevel n k β r v ↔ v = r ^ β ∧ ∃ c : ℕ, c.Coprime (k + β * (n + 1)) ∧
      (r : ℂ) ^ 2 = Complex.exp (2 * Real.pi * Complex.I * (c / (k + β * (n + 1)))) := by
  have h0 : k + β * (n + 1) ≠ 0 := by omega
  constructor
  · intro h
    obtain ⟨c, -, hc, he⟩ := (Complex.isPrimitiveRoot_iff _ _ h0).1 h.primitive
    exact ⟨h.root_eq, c, hc, by rw [← he]; push_cast; rfl⟩
  · rintro ⟨hv, c, hc, he⟩
    refine ⟨hk, hβ, ?_, hv⟩
    rw [he]
    exact_mod_cast Complex.isPrimitiveRoot_exp_of_coprime c _ h0 hc

/-- A diagram with one row. -/
theorem exists_rowLen_eq (d : ℕ) :
    ∃ μ : YoungDiagram, μ.rowLen 0 = d ∧ ∀ j, 0 < j → μ.rowLen j = 0 := by
  have hd : [d].SortedGE := by simp [List.sortedGE_iff_pairwise]
  refine ⟨YoungDiagram.ofRowLens [d] hd, YoungDiagram.rowLen_ofRowLens (hw := hd) 0, fun j hj => ?_⟩
  by_contra h
  have := YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h)
  rw [YoungDiagram.mem_ofRowLens] at this
  obtain ⟨h1, -⟩ := this
  simp at h1
  omega

/-- **The level is the largest width for which the norms are not zero**: for `N ≥ 2` the order of
`q` is `k + β N` if and only if the norms of the partitions with `μ_1 - μ_N ≤ k` are not zero and
those of the partitions with `μ_1 - μ_N = k + 1` are. -/
theorem isRefinedLevel_iff_macdonaldNormRatio (hn : 0 < n) (hk : 0 < k) (hβ : 0 < β) :
    IsRefinedLevel n k β r (r ^ β) ↔
      (∀ μ : YoungDiagram, μ.rowLen 0 ≤ μ.rowLen n + k →
          macdonaldNormRatio n β (r ^ 2) μ ≠ (0 : ℂ)) ∧
        ∀ μ : YoungDiagram, μ.rowLen 0 = μ.rowLen n + k + 1 →
          macdonaldNormRatio n β (r ^ 2) μ = (0 : ℂ) := by
  have hzero : ∀ (μ : YoungDiagram) (d : ℕ) (x : Fin (n + 1) × Fin (n + 1)) (m : ℕ),
      x ∈ indexPairs n → m < β →
      (pairExponent β μ x.1 x.2 + m = d ∨ pairExponent β μ x.1 x.2 - m = d) → (r ^ 2) ^ d = 1 →
      macdonaldNormRatio n β (r ^ 2) μ = (0 : ℂ) := fun μ d x m hx hm hd he => by
    rw [macdonaldNormRatio_eq]
    rcases hd with hd | hd
    · have h0 : ∏ x ∈ indexPairs n, upperFactors (r ^ 2) β (pairExponent β μ x.1 x.2) = (0 : ℂ) :=
        prod_eq_zero hx (prod_eq_zero (i := m) (mem_range.2 hm) (by simp [hd, he]))
      rw [h0, zero_mul, zero_div]
    · have h0 : ∏ x ∈ indexPairs n, lowerFactors (r ^ 2) β (pairExponent β μ x.1 x.2) = (0 : ℂ) :=
        prod_eq_zero hx (prod_eq_zero (i := m) (mem_range.2 hm) (by simp [hd, he]))
      rw [h0, zero_mul, div_zero]
  have hmem : ∀ b : Fin (n + 1), 0 < (b : ℕ) → ((0 : Fin (n + 1)), b) ∈ indexPairs n := fun b hb =>
    mem_filter.2 ⟨mem_univ _, Fin.lt_def.2 hb⟩
  constructor
  · intro h
    refine ⟨fun μ hμ => macdonaldNormRatio_ne_zero h.isPrimitiveRoot_sq h.lt_order (by omega),
      fun μ hμ => ?_⟩
    refine hzero μ (k + β * (n + 1)) (0, Fin.last n) (β - 1) (hmem _ hn)
      (by omega) (Or.inl ?_) h.isPrimitiveRoot_sq.pow_eq_one
    simp only [pairExponent, hμ, Fin.val_last, Fin.val_zero]
    push_cast [Nat.cast_sub (show 1 ≤ β by omega)]
    ring
  · rintro ⟨h1, h2⟩
    have hne : ∀ d : ℕ, 0 < d → d < k + β * (n + 1) → (r ^ 2) ^ d ≠ 1 := fun d h0 hd he => by
      rcases Nat.lt_or_ge d (β * (n + 1)) with h3 | h3
      · refine h1 ⊥ (by simp [rowLen_bot]) ?_
        rcases Nat.lt_or_ge d β with h4 | h4
        · refine hzero ⊥ d (0, ⟨1, by omega⟩) (β - d) (hmem _ one_pos) (by omega)
            (Or.inr ?_) he
          simp [pairExponent, rowLen_bot, Nat.cast_sub h4.le]
        · refine hzero ⊥ d (0, ⟨d / β, Nat.div_lt_of_lt_mul h3⟩) (d % β)
            (hmem _ (Nat.div_pos h4 hβ)) (Nat.mod_lt _ hβ) (Or.inl ?_) he
          simp only [pairExponent, rowLen_bot, Fin.val_zero]
          have := Nat.div_add_mod d β
          push_cast
          zify at this
          linarith
      · obtain ⟨μ, hμ, hμ'⟩ := exists_rowLen_eq (d - β * (n + 1) + 1)
        refine h1 μ (by omega) (hzero μ d (0, Fin.last n) (β - 1)
          (hmem _ hn) (by omega) (Or.inl ?_) he)
        simp only [pairExponent, Fin.val_last, Fin.val_zero, hμ, hμ' n hn]
        push_cast [Nat.cast_sub (show 1 ≤ β by omega), Nat.cast_sub h3]
        ring
    obtain ⟨μ, hμ, hμ'⟩ := exists_rowLen_eq (k + 1)
    have h3 : (r ^ 2) ^ (k + β * (n + 1)) = 1 := by
      by_contra h3
      refine macdonaldNormRatio_ne_zero_of_pow_ne_one (K := ℂ) (n := n) (β := β) (μ := μ)
        (fun d h0 hd => ?_) (h2 μ (by rw [hμ, hμ' n hn]; omega))
      rcases eq_or_ne d (k + β * (n + 1)) with rfl | h4
      · exact h3
      · exact hne d h0 (by omega)
    have h4 := IsPrimitiveRoot.mk_of_lt (r ^ 2) (show 0 < k + β * (n + 1) by omega) h3 hne
    exact ⟨hk, hβ, by simpa using IsPrimitiveRoot.coe_units_iff.2 h4, rfl⟩

end DAHA.TypeA

end
