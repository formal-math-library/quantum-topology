import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.PeriodCocycle
import Mathlib.GroupTheory.DoubleCoset

/-!
# Closed symbols and their pairing

A closed symbol for a subgroup `H` of `SL(2, ℤ)` is a function `m` on the cosets `H s` that
satisfies the relations of Manin, `m (s S) = -m s` and `m s + m (s R) + m (s R²) = 0` for `R = S T`.
The pairing of two symbols is the sum of `a s * (b (s R) - b (s R²))` over the cosets.  It is
alternating, takes values in `6 ℤ` on integral closed symbols, and every homomorphism `H → ℤ` that
vanishes on the elements that fix a cusp is the pairing with an integral closed symbol.

## Main results

* `ComplementaryLemmas.Haberland.isClosedSymbol_cuspPeriod`
* `ComplementaryLemmas.Haberland.exists_isClosedSymbol`
* `ComplementaryLemmas.Haberland.IsClosedSymbol.exists_symbolPairing_eq`
-/

open Complex ModularGroup
open UpperHalfPlane hiding I
open Matrix.SpecialLinearGroup
open scoped Real MatrixGroups ModularForm

noncomputable section

namespace ComplementaryLemmas.Haberland

/-- A closed symbol for `H` is a function on the cosets `H s` of `SL(2, ℤ)` that satisfies the
relations of Manin. -/
structure IsClosedSymbol {V : Type*} [AddCommGroup V] (H : Subgroup SL(2, ℤ))
    (m : SL(2, ℤ) → V) : Prop where
  mul_left : ∀ h ∈ H, ∀ s, m (h * s) = m s
  mul_S : ∀ s, m (s * S) = -m s
  add_add : ∀ s, m s + m (s * (S * T)) + m (s * (S * T) ^ 2) = 0

/-- The image of a closed symbol under a homomorphism is closed. -/
theorem IsClosedSymbol.map {V W : Type*} [AddCommGroup V] [AddCommGroup W] {H : Subgroup SL(2, ℤ)}
    {m : SL(2, ℤ) → V} (hm : IsClosedSymbol H m) (φ : V →+ W) : IsClosedSymbol H fun s ↦ φ (m s) :=
  ⟨fun h hh s ↦ by rw [hm.mul_left h hh], fun s ↦ by rw [hm.mul_S, map_neg], fun s ↦ by
    rw [← map_add, ← map_add, hm.add_add, map_zero]⟩

/-- The periods `P_f(s)` of a cusp form of weight two are a closed symbol. -/
theorem isClosedSymbol_cuspPeriod {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) : IsClosedSymbol (Γ.comap (mapGL ℝ)) (cuspPeriod f) :=
  ⟨fun _ hh s ↦ cuspPeriod_mul_left f hh s, cuspPeriod_mul_S f, cuspPeriod_add_add f⟩

variable {H : Subgroup SL(2, ℤ)} {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- A closed symbol takes the same value at `s` and `-s`. -/
theorem IsClosedSymbol.neg {m : SL(2, ℤ) → V} (hm : IsClosedSymbol H m) (s : SL(2, ℤ)) :
    m (-s) = m s := by
  have h := hm.mul_S (s * S)
  rwa [mul_assoc, S_mul_S, mul_neg, mul_one, hm.mul_S, neg_neg] at h

/-- A function that is invariant under `R` takes the same value at `s` and `-s`. -/
theorem apply_neg_of_apply_mul {α : Type*} {B : SL(2, ℤ) → α} (hB : ∀ s, B (s * (S * T)) = B s)
    (s : SL(2, ℤ)) : B (-s) = B s := by
  have h : s * (S * T) * (S * T) * (S * T) = -s := by
    rw [mul_assoc, mul_assoc, ← sq, ← pow_succ', S_mul_T_pow_three, mul_neg, mul_one]
  rw [← h, hB, hB, hB]

/-- The pairing of two functions on the cosets `H s`: the sum of `a s • (b (s R) - b (s R²))`. -/
def symbolPairing (H : Subgroup SL(2, ℤ)) (a : SL(2, ℤ) → K) (b : SL(2, ℤ) → V) : V :=
  ∑ᶠ q : SL(2, ℤ) ⧸ H, a q.out⁻¹ • (b (q.out⁻¹ * (S * T)) - b (q.out⁻¹ * (S * T) ^ 2))

variable [Fintype (SL(2, ℤ) ⧸ H)]

/-- A sum over the cosets `H s` does not change when the argument is multiplied on the right. -/
theorem sum_coset_mul_right {v : SL(2, ℤ) → V} (hv : ∀ h ∈ H, ∀ s, v (h * s) = v s)
    (γ : SL(2, ℤ)) :
    ∑ q : SL(2, ℤ) ⧸ H, v (q.out⁻¹ * γ) = ∑ q : SL(2, ℤ) ⧸ H, v q.out⁻¹ := by
  rw [← finsum_eq_sum_of_fintype, ← finsum_eq_sum_of_fintype, finsum_coset_mul_right H hv]

/-- Multiplication by `R` in one factor of a sum over the cosets is multiplication by `R²` in the
other, and conversely. -/
theorem sum_smul_mul {m : SL(2, ℤ) → K} {t : SL(2, ℤ) → V} (hm : ∀ h ∈ H, ∀ s, m (h * s) = m s)
    (hm' : ∀ s, m (-s) = m s) (ht : ∀ h ∈ H, ∀ s, t (h * s) = t s) :
    ∑ q : SL(2, ℤ) ⧸ H, m q.out⁻¹ • t (q.out⁻¹ * (S * T)) =
        ∑ q : SL(2, ℤ) ⧸ H, m (q.out⁻¹ * (S * T) ^ 2) • t q.out⁻¹ ∧
      ∑ q : SL(2, ℤ) ⧸ H, m q.out⁻¹ • t (q.out⁻¹ * (S * T) ^ 2) =
        ∑ q : SL(2, ℤ) ⧸ H, m (q.out⁻¹ * (S * T)) • t q.out⁻¹ := by
  have h1 := sum_coset_mul_right (H := H) (v := fun s ↦ m (s * (S * T) ^ 2) • t s)
    (fun h hh s ↦ by rw [mul_assoc, hm h hh, ht h hh]) (S * T)
  have h2 := sum_coset_mul_right (H := H) (v := fun s ↦ m (s * (S * T)) • t s)
    (fun h hh s ↦ by rw [mul_assoc, hm h hh, ht h hh]) ((S * T) ^ 2)
  have h3 (s : SL(2, ℤ)) : m (s * (S * T) * (S * T) ^ 2) = m s := by
    rw [mul_assoc, ← pow_succ', S_mul_T_pow_three, mul_neg, mul_one, hm']
  have h4 (s : SL(2, ℤ)) : m (s * (S * T) ^ 2 * (S * T)) = m s := by
    rw [mul_assoc, ← pow_succ, S_mul_T_pow_three, mul_neg, mul_one, hm']
  simp only [h3] at h1
  simp only [h4] at h2
  exact ⟨h1, h2⟩

/-- Multiplication by `1 + R + R²` moves to the other factor of a sum over the cosets. -/
theorem sum_smul_add_add {m : SL(2, ℤ) → K} {t : SL(2, ℤ) → V}
    (hm : ∀ h ∈ H, ∀ s, m (h * s) = m s) (hm' : ∀ s, m (-s) = m s)
    (ht : ∀ h ∈ H, ∀ s, t (h * s) = t s) :
    ∑ q : SL(2, ℤ) ⧸ H, m q.out⁻¹ •
        (t q.out⁻¹ + t (q.out⁻¹ * (S * T)) + t (q.out⁻¹ * (S * T) ^ 2)) =
      ∑ q : SL(2, ℤ) ⧸ H,
        (m q.out⁻¹ + m (q.out⁻¹ * (S * T)) + m (q.out⁻¹ * (S * T) ^ 2)) • t q.out⁻¹ := by
  obtain ⟨h1, h2⟩ := sum_smul_mul hm hm' ht
  simp only [smul_add, add_smul, Finset.sum_add_distrib, h1, h2]
  abel

/-- The pairing of symbols is alternating. -/
theorem IsClosedSymbol.symbolPairing_comm {a b : SL(2, ℤ) → K} (ha : IsClosedSymbol H a)
    (hb : IsClosedSymbol H b) : symbolPairing H a b = -symbolPairing H b a := by
  obtain ⟨h1, h2⟩ := sum_smul_mul ha.mul_left ha.neg hb.mul_left
  simp only [symbolPairing, finsum_eq_sum_of_fintype, smul_sub, Finset.sum_sub_distrib, h1, h2,
    neg_sub]
  simp only [smul_eq_mul, mul_comm]

/-- The pairing of a closed symbol with a symbol of the form `A (s R) - A s`. -/
theorem IsClosedSymbol.symbolPairing_eq {m : SL(2, ℤ) → K} (hm : IsClosedSymbol H m)
    {A P : SL(2, ℤ) → V} (hA : ∀ h ∈ H, ∀ s, A (h * s) = A s) (hA' : ∀ s, A (-s) = A s)
    (hP : ∀ s, P s = A (s * (S * T)) - A s) :
    symbolPairing H m P =
      3 • ∑ q : SL(2, ℤ) ⧸ H, m q.out⁻¹ • (A (q.out⁻¹ * S) - A (q.out⁻¹ * (S * T))) := by
  have h1 := sum_smul_add_add hm.mul_left hm.neg hA
  have h2 := sum_coset_mul_right (v := fun s ↦ m s • A s)
    (fun h hh s ↦ by rw [hm.mul_left h hh, hA h hh]) S
  have h4 (s : SL(2, ℤ)) : s * (S * T) ^ 2 * (S * T) = -s := by
    rw [mul_assoc, ← pow_succ, S_mul_T_pow_three, mul_neg, mul_one]
  have h5 (s : SL(2, ℤ)) : s * (S * T) * (S * T) = s * (S * T) ^ 2 := by rw [mul_assoc, ← sq]
  simp only [hm.add_add, zero_smul, Finset.sum_const_zero, smul_add, Finset.sum_add_distrib] at h1
  simp only [hm.mul_S, _root_.neg_smul, Finset.sum_neg_distrib] at h2
  rw [symbolPairing, finsum_eq_sum_of_fintype]
  simp only [hP, hA', h4, h5, smul_sub, Finset.sum_sub_distrib]
  linear_combination (norm := module) (2 : ℤ) • h1 + (3 : ℤ) • h2

/-- The pairing of a closed symbol `m` with the symbol `B s - B (s S)`, for a function `B` that is
invariant under `T`, in terms of the sum of `B` over the orbits of `R`. -/
theorem IsClosedSymbol.symbolPairing_sub {m : SL(2, ℤ) → K} (hm : IsClosedSymbol H m)
    {B C : SL(2, ℤ) → V} (hB : ∀ h ∈ H, ∀ s t, B (h * s) - B (h * t) = B s - B t)
    (hT : ∀ s, B (s * T) = B s) (hB' : ∀ s, B (-s) = B s)
    (hC : ∀ s, C s = B s + B (s * (S * T)) + B (s * (S * T) ^ 2)) :
    symbolPairing H m (fun s ↦ B s - B (s * S)) =
      ∑ q : SL(2, ℤ) ⧸ H, m q.out⁻¹ • (C (q.out⁻¹ * S) - C q.out⁻¹) := by
  have hS (s : SL(2, ℤ)) : B (s * S) = B (s * (S * T)) := by rw [← mul_assoc, hT]
  have hSS (s : SL(2, ℤ)) : s * S * S = -s := by rw [mul_assoc, S_mul_S, mul_neg, mul_one]
  have h4 (s : SL(2, ℤ)) : s * (S * T) ^ 2 * (S * T) = -s := by
    rw [mul_assoc, ← pow_succ, S_mul_T_pow_three, mul_neg, mul_one]
  have h5 (s : SL(2, ℤ)) : s * (S * T) * (S * T) = s * (S * T) ^ 2 := by rw [mul_assoc, ← sq]
  have h2 := sum_coset_mul_right (v := fun s ↦ m s • (B (s * (S * T) ^ 2) - B s))
    (fun h hh s ↦ by rw [hm.mul_left h hh, mul_assoc, hB h hh]) S
  simp only [hm.mul_S, _root_.neg_smul, Finset.sum_neg_distrib] at h2
  have h6 (s : SL(2, ℤ)) : C (s * S) - C s =
      B (s * S * (S * T) ^ 2) - B (s * S) + (B (s * (S * T)) - B (s * (S * T) ^ 2)) := by
    rw [hC, hC, ← hS (s * S), hSS, hB', hS]
    abel
  rw [symbolPairing, finsum_eq_sum_of_fintype]
  simp only [hS, h4, h5, hB', h6, smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib] at h2 ⊢
  linear_combination (norm := module) h2

/-- If `E (s S) = -E s`, then pairing with `c s - c (s S)` is twice the pairing with `c`. -/
theorem sum_sub_smul {c : SL(2, ℤ) → K} {E : SL(2, ℤ) → V} (hc : ∀ h ∈ H, ∀ s, c (h * s) = c s)
    (hE : ∀ h ∈ H, ∀ s, E (h * s) = E s) (hE' : ∀ s, E (s * S) = -E s) :
    ∑ q : SL(2, ℤ) ⧸ H, (c q.out⁻¹ - c (q.out⁻¹ * S)) • E q.out⁻¹ =
      2 • ∑ q : SL(2, ℤ) ⧸ H, c q.out⁻¹ • E q.out⁻¹ := by
  have h1 := sum_coset_mul_right (H := H) (v := fun s ↦ c s • E s)
    (fun h hh s ↦ by rw [hc h hh, hE h hh]) S
  simp only [hE', smul_neg, Finset.sum_neg_distrib] at h1
  simp only [sub_smul, Finset.sum_sub_distrib]
  linear_combination (norm := module) h1

/-- Pairing `c` with the differences `t (s S) - t s` is pairing `c (s S) - c s` with `t`. -/
theorem sum_smul_sub {c : SL(2, ℤ) → K} {t : SL(2, ℤ) → V} (hc : ∀ h ∈ H, ∀ s, c (h * s) = c s)
    (hc' : ∀ s, c (-s) = c s) (ht : ∀ h ∈ H, ∀ s, t (h * s) = t s) :
    ∑ q : SL(2, ℤ) ⧸ H, c q.out⁻¹ • (t (q.out⁻¹ * S) - t q.out⁻¹) =
      -∑ q : SL(2, ℤ) ⧸ H, (c q.out⁻¹ - c (q.out⁻¹ * S)) • t q.out⁻¹ := by
  have h1 := sum_coset_mul_right (H := H) (v := fun s ↦ c (s * S) • t s)
    (fun h hh s ↦ by rw [mul_assoc, hc h hh, ht h hh]) S
  have h2 (s : SL(2, ℤ)) : c (s * S * S) = c s := by
    rw [mul_assoc, S_mul_S, mul_neg, mul_one, hc']
  simp only [h2] at h1
  simp only [sub_smul, smul_sub, Finset.sum_sub_distrib, h1]
  abel

/-- The pairing of a closed symbol with the symbol `h s - h (s S)` vanishes, if `h` is a function on
the cusps. -/
theorem IsClosedSymbol.symbolPairing_boundary {m : SL(2, ℤ) → K} (hm : IsClosedSymbol H m)
    {h : SL(2, ℤ) → V} (hH : ∀ g ∈ H, ∀ s, h (g * s) = h s) (hT : ∀ s, h (s * T) = h s)
    (hneg : ∀ s, h (-s) = h s) : symbolPairing H m (fun s ↦ h s - h (s * S)) = 0 := by
  obtain ⟨C, hC⟩ : ∃ C : SL(2, ℤ) → V,
    ∀ s, C s = h s + h (s * (S * T)) + h (s * (S * T) ^ 2) := ⟨_, fun s ↦ rfl⟩
  rw [hm.symbolPairing_sub (fun g hg s t ↦ by rw [hH g hg, hH g hg]) hT hneg hC,
    sum_smul_sub hm.mul_left hm.neg fun g hg s ↦ by simp only [hC, mul_assoc, hH g hg]]
  simp only [hm.mul_S, sub_neg_eq_add, add_smul, Finset.sum_add_distrib, hC]
  rw [sum_smul_add_add hm.mul_left hm.neg hH]
  simp only [hm.add_add, zero_smul, Finset.sum_const_zero, add_zero, neg_zero]

/-- An integral closed symbol is of the form `A (s R) - A s`, for an integral function `A` on the
cosets. -/
theorem IsClosedSymbol.exists_apply_mul_sub {b : SL(2, ℤ) → ℤ} (hb : IsClosedSymbol H b)
    (hH : -1 ∈ H) : ∃ A : SL(2, ℤ) → ℤ, (∀ h ∈ H, ∀ s, A (h * s) = A s) ∧
      ∀ s, b s = A (s * (S * T)) - A s := by
  classical
  -- a numbering of the cosets
  obtain ⟨i, hi, hi'⟩ : ∃ i : SL(2, ℤ) → ℕ, (∀ h ∈ H, ∀ s, i (h * s) = i s) ∧
      ∀ s t, i s = i t → ∃ h ∈ H, t = h * s := by
    refine ⟨fun s ↦ Fintype.equivFin (SL(2, ℤ) ⧸ H) (QuotientGroup.mk s⁻¹), fun h hh s ↦ ?_,
      fun s t h ↦ ?_⟩
    · simp only [mul_inv_rev, QuotientGroup.mk_mul_of_mem _ (H.inv_mem hh)]
    · have h1 := QuotientGroup.eq.1 ((Fintype.equivFin _).injective (Fin.ext h))
      rw [inv_inv] at h1
      exact ⟨_, H.inv_mem h1, by group⟩
  have hneg (s : SL(2, ℤ)) : i (-s) = i s := by rw [← hi _ hH s, neg_one_mul]
  -- the cosets with the smallest number in their orbit under `R`
  obtain ⟨c, hc⟩ : ∃ c : SL(2, ℤ) → ℤ, ∀ s, c s =
      if i s < i (s * (S * T)) ∧ i s < i (s * (S * T) ^ 2) then 1 else 0 := ⟨_, fun s ↦ rfl⟩
  have hc1 : ∀ h ∈ H, ∀ s, c (h * s) = c s := fun h hh s ↦ by simp only [hc, mul_assoc, hi h hh]
  have h3 (s : SL(2, ℤ)) : s * (S * T) * (S * T) ^ 2 = -s := by
    rw [mul_assoc, ← pow_succ', S_mul_T_pow_three, mul_neg, mul_one]
  have h5 (s : SL(2, ℤ)) : s * (S * T) * (S * T) = s * (S * T) ^ 2 := by rw [mul_assoc, ← sq]
  refine ⟨fun s ↦ -(c (s * (S * T)) * b s + c (s * (S * T) ^ 2) * (b s + b (s * (S * T)))),
    fun h hh s ↦ by simp only [mul_assoc, hc1 h hh, hb.mul_left h hh], fun s ↦ ?_⟩
  have h6 (s : SL(2, ℤ)) : s * (S * T) ^ 2 * (S * T) = -s := by
    rw [mul_assoc, ← pow_succ, S_mul_T_pow_three, mul_neg, mul_one]
  have h7 (s : SL(2, ℤ)) : s * (S * T) ^ 2 * (S * T) ^ 2 = -(s * (S * T)) := by
    rw [← h5 (s * (S * T) ^ 2), h6, neg_mul]
  have hc2 : c (-s) = c s := by rw [← hc1 _ hH s, neg_one_mul]
  simp only [h3, h5, hc2]
  have hb0 := hb.add_add s
  by_cases h : i s = i (s * (S * T))
  · obtain ⟨g, hg, h8⟩ := hi' _ _ h
    have h9 : b (s * (S * T) ^ 2) = b s := by
      rw [← h5, h8, mul_assoc, h8, hb.mul_left g hg, hb.mul_left g hg]
    rw [h9, h8, hb.mul_left g hg] at hb0
    rw [h9, h8, hb.mul_left g hg, show b s = 0 by linarith]
    ring
  · have h8 : i (s * (S * T)) ≠ i (s * (S * T) ^ 2) := fun h8 ↦ h <| by
      obtain ⟨g, hg, h9⟩ := hi' _ _ h8
      rw [← h5, ← mul_assoc g, mul_left_inj] at h9
      rw [h9, hi g hg]
    have h9 : i s ≠ i (s * (S * T) ^ 2) := fun h8 ↦ h <| by
      obtain ⟨g, hg, h9⟩ := hi' _ _ h8
      rw [← hneg, ← h6, h9, mul_assoc, hi g hg]
    have h10 : c s + c (s * (S * T)) + c (s * (S * T) ^ 2) = 1 := by
      simp only [hc, h3, h5, h6, h7, hneg]
      split_ifs <;> omega
    linear_combination -b s * h10 + c s * hb0

omit [Fintype (SL(2, ℤ) ⧸ H)] in
/-- An integral closed symbol is of the form `c s - c (s S)`, for an integral function `c` on the
cosets. -/
theorem IsClosedSymbol.exists_sub_apply_mul {a : SL(2, ℤ) → ℤ} (ha : IsClosedSymbol H a) :
    ∃ c : SL(2, ℤ) → ℤ, (∀ h ∈ H, ∀ s, c (h * s) = c s) ∧ (∀ s, c (-s) = c s) ∧
      ∀ s, a s = c s - c (s * S) :=
  ⟨fun s ↦ max (a s) 0, fun h hh s ↦ by simp only [ha.mul_left h hh], fun s ↦ by simp only [ha.neg],
    fun s ↦ by simp only [ha.mul_S, max_zero_sub_max_neg_zero_eq_self]⟩

/-- The pairing of two integral closed symbols is a multiple of `6`. -/
theorem IsClosedSymbol.exists_symbolPairing_eq {a b : SL(2, ℤ) → ℤ} (ha : IsClosedSymbol H a)
    (hb : IsClosedSymbol H b) (hH : -1 ∈ H) : ∃ n, symbolPairing H a b = 6 * n := by
  obtain ⟨A, hA, hA'⟩ := hb.exists_apply_mul_sub hH
  obtain ⟨c, hc, -, hc'⟩ := ha.exists_sub_apply_mul
  have hneg (s : SL(2, ℤ)) : A (-s) = A s := by rw [← hA _ hH s, neg_one_mul]
  rw [ha.symbolPairing_eq hA hneg hA']
  simp only [hc']
  rw [sum_sub_smul (E := fun s ↦ A (s * S) - A (s * (S * T))) hc
    (fun h hh s ↦ by simp only [mul_assoc, hA h hh]) fun s ↦ ?_]
  · exact ⟨∑ q : SL(2, ℤ) ⧸ H, c q.out⁻¹ • (A (q.out⁻¹ * S) - A (q.out⁻¹ * (S * T))), by
      simp only [nsmul_eq_mul]
      push_cast
      ring⟩
  · have h1 := hb.mul_S s
    have h2 : s * S * S = -s := by rw [mul_assoc, S_mul_S, mul_neg, mul_one]
    rw [hA', hA'] at h1
    rw [← mul_assoc (s * S) S T, h2] at h1 ⊢
    rw [hneg]
    linear_combination -h1

/-- Let `B` be a function that is invariant under `R` from the right and whose differences
`B (s S) - B s` depend only on the coset `H s`.  Then `B g - B 1` is a sum of these differences,
with multiplicities that do not depend on `B`. -/
theorem exists_sub_eq_sum_smul (g : SL(2, ℤ)) : ∃ c : SL(2, ℤ) ⧸ H → ℤ,
    ∀ {W : Type} [AddCommGroup W] {B : SL(2, ℤ) → W}, (∀ s, B (s * (S * T)) = B s) →
      (∀ h ∈ H, ∀ s, B (h * s * S) - B (h * s) = B (s * S) - B s) →
      B g - B 1 = ∑ q, c q • (B (q.out⁻¹ * S) - B q.out⁻¹) := by
  classical
  -- one more summand
  have step (c : SL(2, ℤ) ⧸ H → ℤ) (u : SL(2, ℤ)) (n : ℤ) {W : Type} [AddCommGroup W]
      {B : SL(2, ℤ) → W} (hB : ∀ h ∈ H, ∀ s, B (h * s * S) - B (h * s) = B (s * S) - B s) :
      ∑ q : SL(2, ℤ) ⧸ H, (c + Pi.single (QuotientGroup.mk u⁻¹) n : _ → ℤ) q •
          (B (q.out⁻¹ * S) - B q.out⁻¹) =
        ∑ q : SL(2, ℤ) ⧸ H, c q • (B (q.out⁻¹ * S) - B q.out⁻¹) + n • (B (u * S) - B u) := by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H u⁻¹
    simp only [Pi.add_apply, Pi.single_apply, add_smul, ite_smul, zero_smul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, hh, mul_inv_rev,
      inv_inv, hB _ (H.inv_mem h.2)]
  induction (show g ∈ Subgroup.closure {S, T} by simp [SpecialLinearGroup.SL2Z_generators])
    using Subgroup.closure_induction_right with
  | one => exact ⟨0, fun _ _ ↦ by simp⟩
  | mul_right x _ y hy ih =>
    obtain ⟨c, hc⟩ := ih
    obtain rfl | rfl := hy
    · refine ⟨c + Pi.single (QuotientGroup.mk x⁻¹) 1, fun h1 h2 ↦ ?_⟩
      rw [step c x 1 h2, ← hc h1 h2, one_smul]
      abel
    · refine ⟨c + Pi.single (QuotientGroup.mk (x * S⁻¹)⁻¹) (-1), fun h1 h2 ↦ ?_⟩
      rw [step c (x * S⁻¹) (-1) h2, ← hc h1 h2, neg_one_zsmul, inv_mul_cancel_right,
        ← h1 (x * S⁻¹), mul_assoc, inv_mul_cancel_left]
      abel
  | mul_inv_cancel x _ y hy ih =>
    obtain ⟨c, hc⟩ := ih
    obtain rfl | rfl := hy
    · refine ⟨c + Pi.single (QuotientGroup.mk (x * S⁻¹)⁻¹) (-1), fun h1 h2 ↦ ?_⟩
      rw [step c (x * S⁻¹) (-1) h2, ← hc h1 h2, neg_one_zsmul, inv_mul_cancel_right]
      abel
    · refine ⟨c + Pi.single (QuotientGroup.mk (x * (S * T)⁻¹)⁻¹) 1, fun h1 h2 ↦ ?_⟩
      rw [step c (x * (S * T)⁻¹) 1 h2, ← hc h1 h2, one_smul, ← h1 (x * (S * T)⁻¹),
        inv_mul_cancel_right, mul_inv_rev, mul_assoc, inv_mul_cancel_right]
      abel

/-- An element `g` of `H` gives an integral closed symbol `m`, such that `2 (B g - B 1)` is the
pairing of `m` with the differences `B (s S) - B s`. -/
theorem exists_isClosedSymbol (hH : -1 ∈ H) {g : SL(2, ℤ)} (hg : g ∈ H) :
    ∃ m : SL(2, ℤ) → ℤ, IsClosedSymbol H m ∧
      ∀ {W : Type} [AddCommGroup W] {B : SL(2, ℤ) → W}, (∀ s, B (s * (S * T)) = B s) →
        (∀ h ∈ H, ∀ s, B (h * s * S) - B (h * s) = B (s * S) - B s) →
        ∑ q : SL(2, ℤ) ⧸ H, m q.out⁻¹ • (B (q.out⁻¹ * S) - B q.out⁻¹) = 2 • (B g - B 1) := by
  obtain ⟨c', hc'⟩ := exists_sub_eq_sum_smul (H := H) g
  -- the multiplicities as a function on `SL(2, ℤ)`
  obtain ⟨c, hc⟩ : ∃ c : SL(2, ℤ) → ℤ, ∀ s, c s = c' (QuotientGroup.mk s⁻¹) := ⟨_, fun s ↦ rfl⟩
  have hc1 : ∀ h ∈ H, ∀ s, c (h * s) = c s := fun h hh s ↦ by
    rw [hc, hc, mul_inv_rev, QuotientGroup.mk_mul_of_mem _ (H.inv_mem hh)]
  have hc2 (q : SL(2, ℤ) ⧸ H) : c' q = c q.out⁻¹ := by rw [hc, inv_inv, QuotientGroup.out_eq']
  have hc3 (s : SL(2, ℤ)) : c (-s) = c s := by rw [← hc1 _ hH s, neg_one_mul]
  simp only [hc2] at hc'
  set m : SL(2, ℤ) → ℤ := fun s ↦ c s - c (s * S) with hm
  have hm1 : ∀ h ∈ H, ∀ s, m (h * s) = m s := fun h hh s ↦ by
    simp only [hm, mul_assoc, hc1 h hh]
  have hm2 (s : SL(2, ℤ)) : m (-s) = m s := by simp only [hm, neg_mul, hc3]
  -- the sum over an orbit of `R`
  set u : SL(2, ℤ) → ℤ := fun s ↦ m s + m (s * (S * T)) + m (s * (S * T) ^ 2) with hu
  have hu1 : ∀ h ∈ H, ∀ s, u (h * s) = u s := fun h hh s ↦ by
    simp only [hu, mul_assoc, hm1 h hh]
  have hu2 (s : SL(2, ℤ)) : u (-s) = u s := by simp only [hu, neg_mul, hm2]
  have hR (s : SL(2, ℤ)) : s * (S * T) * (S * T) ^ 2 = -s := by
    rw [mul_assoc, ← pow_succ', S_mul_T_pow_three, mul_neg, mul_one]
  obtain ⟨t, ht⟩ : ∃ t : SL(2, ℤ) → ℤ,
    ∀ s, t s = u s + u (s * (S * T)) + u (s * (S * T) ^ 2) := ⟨_, fun s ↦ rfl⟩
  have ht1 : ∀ h ∈ H, ∀ s, t (h * s) = t s := fun h hh s ↦ by simp only [ht, mul_assoc, hu1 h hh]
  have h1 := hc' (B := t) (fun s ↦ by
    rw [ht, ht, hR, hu2, mul_assoc, ← sq]
    ring) fun h hh s ↦ by rw [mul_assoc, ht1 h hh, ht1 h hh]
  rw [sum_smul_sub hc1 hc3 ht1, ← mul_one g, ht1 g hg, sub_self, eq_comm, neg_eq_zero] at h1
  simp only [ht] at h1
  have h2 := (sum_smul_add_add hm1 hm2 hu1).symm.trans h1
  rw [Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ mul_self_nonneg (u q.out⁻¹)] at h2
  have hu0 (s : SL(2, ℤ)) : u s = 0 := by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H s⁻¹
    have h3 : u (QuotientGroup.mk s⁻¹ : SL(2, ℤ) ⧸ H).out⁻¹ = 0 :=
      mul_self_eq_zero.1 (h2 _ (Finset.mem_univ _))
    rwa [hh, mul_inv_rev, inv_inv, hu1 _ (H.inv_mem h.2)] at h3
  refine ⟨m, ⟨hm1, fun s ↦ ?_, hu0⟩, fun {W} _ {B} h3 h4 ↦ ?_⟩
  · simp only [hm]
    rw [mul_assoc, S_mul_S, mul_neg, mul_one, hc3, neg_sub]
  · rw [hc' h3 h4]
    refine sum_sub_smul (E := fun s ↦ B (s * S) - B s) hc1 h4 fun s ↦ ?_
    rw [mul_assoc, S_mul_S, mul_neg, mul_one, apply_neg_of_apply_mul h3, neg_sub]

/-- An integral closed symbol is orthogonal to every function on the cosets that is invariant under
`R`. -/
theorem IsClosedSymbol.sum_smul_eq_zero {m : SL(2, ℤ) → ℤ} (hm : IsClosedSymbol H m)
    {t : SL(2, ℤ) → V} (ht : ∀ h ∈ H, ∀ s, t (h * s) = t s) (ht' : ∀ s, t (s * (S * T)) = t s) :
    ∑ q : SL(2, ℤ) ⧸ H, m q.out⁻¹ • t q.out⁻¹ = 0 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun q _ ↦ Finset.mem_image_of_mem (fun q : SL(2, ℤ) ⧸ H ↦ t q.out⁻¹) (Finset.mem_univ q))]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  have h1 := sum_smul_add_add (H := H) (t := fun s ↦ if t s = b then (1 : ℤ) else 0) hm.mul_left
    hm.neg (fun h hh s ↦ by rw [ht h hh])
  have h2 (s : SL(2, ℤ)) : t (s * (S * T) ^ 2) = t s := by rw [sq, ← mul_assoc, ht', ht']
  simp only [hm.add_add, zero_smul, Finset.sum_const_zero, ht', h2, smul_add,
    Finset.sum_add_distrib] at h1
  have h3 : ∑ q : SL(2, ℤ) ⧸ H with t q.out⁻¹ = b, m q.out⁻¹ = 0 := by
    simp only [smul_eq_mul, mul_ite, mul_one, mul_zero] at h1
    rw [Finset.sum_filter]
    linarith
  rw [Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.1 hq).2], ← Finset.sum_smul, h3,
    zero_smul]

/-- If `B` is invariant under `H` modulo `Λ`, then the pairing of an integral closed symbol with the
differences `B (s S) - B s` is twice an element of `Λ`. -/
theorem IsClosedSymbol.exists_sum_smul_eq {m : SL(2, ℤ) → ℤ} (hm : IsClosedSymbol H m)
    (Λ : AddSubgroup V) {B : SL(2, ℤ) → V} (hB : ∀ s, B (s * (S * T)) = B s)
    (hB1 : ∀ h ∈ H, ∀ s, B (h * s) - B s ∈ Λ)
    (hB2 : ∀ h ∈ H, ∀ s, B (h * s * S) - B (h * s) = B (s * S) - B s) :
    ∃ b ∈ Λ, ∑ q : SL(2, ℤ) ⧸ H, m q.out⁻¹ • (B (q.out⁻¹ * S) - B q.out⁻¹) = 2 • b := by
  obtain ⟨c, hc1, hc3, hc2⟩ := hm.exists_sub_apply_mul
  refine ⟨∑ q : SL(2, ℤ) ⧸ H, c q.out⁻¹ • (B (q.out⁻¹ * S) - B q.out⁻¹), ?_, ?_⟩
  · obtain ⟨t, ht⟩ : ∃ t : SL(2, ℤ) → V ⧸ Λ, ∀ s, t s = B s := ⟨_, fun s ↦ rfl⟩
    have ht1 : ∀ h ∈ H, ∀ s, t (h * s) = t s := fun h hh s ↦ by
      rw [ht, ht, QuotientAddGroup.eq_iff_sub_mem]
      exact hB1 h hh s
    have h1 := sum_smul_sub hc1 hc3 ht1
    simp only [← hc2] at h1
    rw [hm.sum_smul_eq_zero ht1 fun s ↦ by rw [ht, ht, hB], neg_zero] at h1
    rw [← QuotientAddGroup.eq_zero_iff, ← h1]
    simp [ht]
  · simp only [hc2]
    refine sum_sub_smul (E := fun s ↦ B (s * S) - B s) hc1 hB2 fun s ↦ ?_
    rw [mul_assoc, S_mul_S, mul_neg, mul_one, apply_neg_of_apply_mul hB, neg_sub]

omit [Fintype (SL(2, ℤ) ⧸ H)]

/-- If the differences of a function `B` on the cusps are invariant under `H`, then
`B s - B (s S)` is a closed symbol. -/
theorem isClosedSymbol_sub {B : SL(2, ℤ) → V}
    (hB : ∀ h ∈ H, ∀ s t, B (h * s) - B (h * t) = B s - B t) (hT : ∀ s, B (s * T) = B s)
    (hneg : ∀ s, B (-s) = B s) : IsClosedSymbol H fun s ↦ B s - B (s * S) where
  mul_left h hh s := by rw [mul_assoc, hB h hh]
  mul_S s := by rw [mul_assoc, S_mul_S, mul_neg, mul_one, hneg, neg_sub]
  add_add s := by
    have hS (s : SL(2, ℤ)) : B (s * S) = B (s * (S * T)) := by rw [← mul_assoc, hT]
    have h4 (s : SL(2, ℤ)) : s * (S * T) ^ 2 * (S * T) = -s := by
      rw [mul_assoc, ← pow_succ, S_mul_T_pow_three, mul_neg, mul_one]
    have h5 (s : SL(2, ℤ)) : s * (S * T) * (S * T) = s * (S * T) ^ 2 := by rw [mul_assoc, ← sq]
    rw [hS, hS, hS, h4, h5, hneg]
    abel

/-- A homomorphism `l` from `H` to the integers that vanishes on the elements that fix a cusp is the
difference of the values of a function on the cusps. -/
theorem exists_apply_mul_eq_add {l : SL(2, ℤ) → ℤ}
    (hl : ∀ g ∈ H, ∀ h ∈ H, l (g * h) = l g + l h)
    (hl' : ∀ g ∈ H, ∀ s, ∀ n : ℤ, g * s = s * T ^ n → l g = 0) :
    ∃ B : SL(2, ℤ) → ℤ, (∀ g ∈ H, ∀ s, B (g * s) = l g + B s) ∧ ∀ s, B (s * T) = B s := by
  -- representatives of the cusps
  choose h k hh hk hr using DoubleCoset.mk_out_eq_mul H (Subgroup.zpowers T)
  have key : ∀ g ∈ H, ∀ s, ∀ n : ℤ, l (h s) = l (h (g * s * T ^ n)) + l g := fun g hg s n ↦ by
    have h1 : DoubleCoset.mk H (Subgroup.zpowers T) s =
        DoubleCoset.mk H (Subgroup.zpowers T) (g * s * T ^ n) :=
      (DoubleCoset.eq H _ _ _).2 ⟨g, hg, _, ⟨n, rfl⟩, rfl⟩
    have h2 := (hr s).symm.trans ((congrArg Quotient.out h1).trans (hr (g * s * T ^ n)))
    obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.1 (hk s)
    obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.1 (hk (g * s * T ^ n))
    have h3 : (h s)⁻¹ * (h (g * s * T ^ n) * g) * s = s * T ^ (a - b - n) := calc
      _ = (h s)⁻¹ * (h (g * s * T ^ n) * (g * s * T ^ n) * T ^ b) * T ^ (-b - n) := by group
      _ = (h s)⁻¹ * (h s * s * T ^ a) * T ^ (-b - n) := by rw [ha, hb, h2]
      _ = _ := by group
    have h4 := H.mul_mem (hh (g * s * T ^ n)) hg
    rw [← hl _ (hh _) _ hg, ← mul_inv_cancel_left (h s) (h (g * s * T ^ n) * g),
      hl _ (hh s) _ (H.mul_mem (H.inv_mem (hh s)) h4),
      hl' _ (H.mul_mem (H.inv_mem (hh s)) h4) s _ h3, add_zero]
  have h0 : l 1 = 0 := by simpa using hl 1 H.one_mem 1 H.one_mem
  refine ⟨fun s ↦ -l (h s), fun g hg s ↦ ?_, fun s ↦ ?_⟩
  · have h1 := key g hg s 0
    rw [zpow_zero, mul_one] at h1
    linear_combination h1
  · have h1 := key 1 H.one_mem s 1
    rw [zpow_one, one_mul, h0, add_zero] at h1
    exact congrArg Neg.neg h1.symm

end ComplementaryLemmas.Haberland
