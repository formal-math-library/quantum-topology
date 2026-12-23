/-
The sum of the squared sine products over the weights of a level of `sl_(n+1)`.
-/
import Canon.Lemmas.RootSystem.TypeADet
import Canon.Lemmas.RootSystem.TypeAHighest
import Canon.Lemmas.RootSystem.TypeALevelWeights
import Canon.Lemmas.Tilting.TypeA.VectorObject
import Canon.Lemmas.Verlinde.KacPeterson

/-!
# The level weights of `sl_(n+1)` and the products of sines over pairs `i < j`

In type `A_n` the positive roots are the vectors `e_i - e_j`, `i < j ≤ n`, and such a root pairs
with a weight by the sum of the coordinates `l` with `i ≤ l < j`.  So the unitarity of the first
row of the `S`-matrix of Kac and Peterson gives the sum of the squares of the products of sines
over the weights of a level, and with it the global dimension.

## Main results

* `Export.positiveRoots_typeA`: the positive roots of type `A_n`.
* `Export.sum_levelWeights_sinProduct_sq`: the sum of the squares of the products of sines.
-/

noncomputable section

open Finset QuantumGroup QuantumGroup.CartanDatum

namespace Export

/-- The sum of the coordinates `x l` of a weight with `i ≤ l < j`: its pairing with `e_i - e_j`. -/
def pairForm {n : ℕ} (x : Fin n → ℤ) (p : Fin (n + 1) × Fin (n + 1)) : ℤ :=
  ∑ l ∈ univ.filter (fun l : Fin n => (p.1 : ℕ) ≤ l ∧ (l : ℕ) < p.2), x l

/-- The pairs `i < j` of indices of `sl_(n+1)`. -/
def orderedPairs (n : ℕ) : Finset (Fin (n + 1) × Fin (n + 1)) :=
  univ.filter fun p => p.1 < p.2

/-- The pairing of `e_a - e_b` with a weight is the sum of the coordinates between them. -/
theorem form_typeAPair {n : ℕ} (x : Fin n → ℤ) {p : Fin (n + 1) × Fin (n + 1)}
    (hp : p ∈ orderedPairs n) :
    (typeA n).form (typeAPair n p.1 p.2) x = pairForm x p := by
  have hlt : (p.1 : ℕ) < p.2 := (mem_filter.1 hp).2
  rw [pairForm, Finset.sum_filter, CartanDatum.form]
  refine Finset.sum_congr rfl fun l _ => ?_
  show typeAPair n p.1 p.2 l * (((1 : ℕ) : ℤ) * x l) = _
  simp only [typeAPair, Nat.cast_one, one_mul]
  by_cases h1 : (p.1 : ℕ) ≤ l <;> by_cases h2 : (p.2 : ℕ) ≤ l
  · rw [if_pos h1, if_pos h2, if_neg (by omega)]; ring
  · rw [if_pos h1, if_neg h2, if_pos (by omega)]; ring
  · omega
  · rw [if_neg h1, if_neg h2, if_neg (by omega)]; ring

/-- The vectors `e_a - e_b`, `a < b ≤ n`, are roots of type `A_n`. -/
theorem typeAPair_mem_roots {n : ℕ} : ∀ a b : ℕ, a < b → b ≤ n →
    typeAPair n a b ∈ (typeA n).roots
  | 0, b + 1, _, hb => typeAPair_zero_mem_roots b hb
  | a + 1, b, hab, hb => by
    have hmem := (typeA n).rootReflection_mem_roots (⟨a, by omega⟩ : Fin n)
      (typeAPair_mem_roots a b (by omega) hb)
    rw [typeA_rootReflection_typeAPair (by omega) hb] at hmem
    rwa [show typeASwap a a = a + 1 by simp [typeASwap],
      show typeASwap a b = b by unfold typeASwap; split_ifs <;> omega] at hmem

/-- The positive roots of type `A_n` are the vectors `e_i - e_j` with `i < j ≤ n`. -/
theorem positiveRoots_typeA (n : ℕ) :
    (typeA n).positiveRoots =
      ↑((orderedPairs n).image fun p => typeAPair n (p.1 : ℕ) (p.2 : ℕ)) := by
  ext β
  rw [coe_image, Set.mem_image]
  constructor
  · rintro ⟨hβ, h0⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := typeA_exists_typeAPair_of_mem_roots hβ
    refine ⟨(⟨a, by omega⟩, ⟨b, by omega⟩), mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
    show a < b
    rcases lt_trichotomy a b with h | h | h
    · exact h
    · exact absurd (funext fun k => by simp [typeAPair, h]) (ne_zero_of_mem_roots hβ)
    · have := h0 (⟨b, by omega⟩ : Fin n)
      simp [typeAPair, not_le.2 h] at this
  · rintro ⟨p, hp, rfl⟩
    have hlt : (p.1 : ℕ) < p.2 := (mem_filter.1 hp).2
    refine ⟨typeAPair_mem_roots _ _ hlt (by have := p.2.2; omega), fun l => ?_⟩
    simp only [typeAPair, Pi.zero_apply]
    split_ifs <;> omega

/-- Distinct pairs give distinct roots. -/
theorem typeAPair_injOn (n : ℕ) :
    Set.InjOn (fun p : Fin (n + 1) × Fin (n + 1) => typeAPair n (p.1 : ℕ) (p.2 : ℕ))
      ↑(orderedPairs n) := by
  rintro ⟨a, b⟩ hp ⟨c, d⟩ hq h
  have hab : (a : ℕ) < b := (mem_filter.1 hp).2
  have hcd : (c : ℕ) < d := (mem_filter.1 hq).2
  have hb := b.2
  have hd := d.2
  have key : ∀ l : ℕ, l < n → ((a : ℕ) ≤ l ∧ l < b ↔ (c : ℕ) ≤ l ∧ l < d) := fun l hl => by
    have := congrFun h ⟨l, hl⟩
    simp only [typeAPair] at this
    split_ifs at this <;> omega
  have h1 := key a (by omega)
  have h2 := key c (by omega)
  have h3 := key (b - 1) (by omega)
  have h4 := key (d - 1) (by omega)
  exact Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))

/-- The product of sines of type `A_n` as a product over the pairs `i < j`. -/
theorem sinWeylProduct_typeA (n ℓ : ℕ) (y : Fin n → ℤ) :
    (typeA n).sinWeylProduct ℓ y =
      ∏ p ∈ orderedPairs n, Real.sin (Real.pi * pairForm y p / ℓ) := by
  rw [sinWeylProduct, positiveRoots_typeA, finprod_mem_coe_finset,
    prod_image (typeAPair_injOn n)]
  exact prod_congr rfl fun p hp => by rw [form_typeAPair y hp]

/-- The coordinates of the dominant weights of `sl_(n+1)` of level at most `k`. -/
def levelCoords (n k : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ => range (k + 1)).filter fun a => ∑ i, a i ≤ k

/-- The integer coordinates of the weights of a level are those of `levelCoords`. -/
theorem levelWeights_typeA {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Verlinde.levelWeights (typeA n) k =
      (levelCoords n k).image fun a i => (a i : ℤ) := by
  ext x
  rw [← mem_coe, Verlinde.LevelWeights.coe_eq, mem_levelWeights_typeA_iff hn, mem_image]
  constructor
  · rintro ⟨hx, hs⟩
    have hnat : ∀ i, ((x i).toNat : ℤ) = x i := fun i => Int.toNat_of_nonneg (hx i)
    have hsum : ∑ i, (x i).toNat ≤ k := by
      rw [← Nat.cast_le (α := ℤ), Nat.cast_sum, sum_congr rfl fun i _ => hnat i]
      exact hs
    refine ⟨fun i => (x i).toNat, mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, hsum⟩,
      funext hnat⟩
    exact mem_range.2 (Nat.lt_succ_of_le ((single_le_sum (f := fun i => (x i).toNat)
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hsum))
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun i => Int.natCast_nonneg _, ?_⟩
    show ∑ i, ((a i : ℕ) : ℤ) ≤ k
    exact_mod_cast (mem_filter.1 ha).2

/-- The squares of the products `∏ 2 sin (π (λ + ρ, α) / (k + n + 1))` over the positive roots
of `sl_(n+1)` sum over the weights `λ` of level at most `k` to `(n + 1) (k + n + 1) ^ n`. -/
theorem sum_levelWeights_sinProduct_sq (n k : ℕ) :
    ∑ a ∈ levelCoords n k, (∏ p ∈ orderedPairs n, 2 * Real.sin (Real.pi *
        pairForm (fun l => (a l : ℤ) + 1) p / (k + (n + 1) : ℕ))) ^ 2 =
      ((n + 1 : ℕ) : ℝ) * ((k + (n + 1) : ℕ) : ℝ) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show orderedPairs 0 = ∅ by decide, show levelCoords 0 k = univ from
      eq_univ_of_forall fun a => mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => i.elim0, by simp⟩]
    simp
  have hC := isSimple_typeA hn
  have hlac : (typeA n).lacingNumber = 1 := typeA_lacingNumber hn
  have hsum := Verlinde.sum_projectorTrace hC k
  simp only [Verlinde.projectorTrace_eq_sinWeylProduct hC, hlac, one_mul,
    typeA_dualCoxeterNumber, ← Finset.sum_div, TypeAVector.det_cartan_typeA] at hsum
  have hd : ∀ i, (((k + (n + 1)) / (typeA n).d i : ℕ) : ℝ) = ((k + (n + 1) : ℕ) : ℝ) := fun i => by
    rw [show (typeA n).d i = 1 from rfl, Nat.div_one]
  simp only [hd, prod_const, card_univ, Fintype.card_fin] at hsum
  have hcard : hC.1.finite_positiveRoots.toFinset.card = (orderedPairs n).card := by
    rw [show hC.1.finite_positiveRoots.toFinset =
      (orderedPairs n).image fun p => typeAPair n (p.1 : ℕ) (p.2 : ℕ) from
        Finset.coe_injective ((Set.Finite.coe_toFinset _).trans (positiveRoots_typeA n)),
      card_image_of_injOn (typeAPair_injOn n)]
  rw [hcard, levelWeights_typeA hn,
    sum_image (fun a _ b _ h => funext fun i => by exact_mod_cast congrFun h i)] at hsum
  have hN : ((n + 1 : ℕ) : ℝ) * ((k + (n + 1) : ℕ) : ℝ) ^ n ≠ 0 := by positivity
  rw [show (((n : ℤ) + 1 : ℤ) : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, div_eq_one_iff_eq hN]
    at hsum
  refine Eq.trans (sum_congr rfl fun a _ => ?_) hsum
  rw [prod_mul_distrib, prod_const, sinWeylProduct_typeA]
  rfl

/-- The product of sines at `ρ` is positive. -/
theorem sinProduct_rho_pos (n k : ℕ) :
    0 < ∏ p ∈ orderedPairs n, 2 * Real.sin (Real.pi *
      pairForm (fun _ : Fin n => (1 : ℤ)) p / (k + (n + 1) : ℕ)) := by
  refine prod_pos fun p hp => mul_pos two_pos ?_
  have hlt : (p.1 : ℕ) < p.2 := (mem_filter.1 hp).2
  have h2 := p.2.2
  have h0 : 0 < pairForm (fun _ : Fin n => (1 : ℤ)) p :=
    sum_pos (fun _ _ => one_pos)
      ⟨⟨p.1, by omega⟩, mem_filter.2 ⟨mem_univ _, le_rfl, hlt⟩⟩
  have h1 : pairForm (fun _ : Fin n => (1 : ℤ)) p < ((k + (n + 1) : ℕ) : ℤ) := by
    have : (univ.filter fun l : Fin n => (p.1 : ℕ) ≤ l ∧ (l : ℕ) < p.2).card ≤ n :=
      (card_filter_le _ _).trans (by simp)
    simp only [pairForm, sum_const, nsmul_eq_mul, mul_one]
    push_cast
    omega
  have hr : (0 : ℝ) < (k + (n + 1) : ℕ) := by positivity
  have h0' : (0 : ℝ) < pairForm (fun _ : Fin n => (1 : ℤ)) p := by exact_mod_cast h0
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos h0') hr) ?_
  rw [div_lt_iff₀ hr]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast h1) Real.pi_pos

/-- The quotients of products of sines `d_λ` over the weights of level at most `k` of
`sl_(n+1)` have squares summing to `(n + 1) (k + n + 1) ^ n / (∏ 2 sin (π (ρ, α) / (k + n + 1)))²`,
the inverse square of the vacuum entry of the S-matrix of Kac and Peterson. -/
theorem sum_levelWeights_sinQuotient_sq (n k : ℕ) :
    ∑ a ∈ levelCoords n k,
        ((∏ p ∈ orderedPairs n, 2 * Real.sin (Real.pi *
            pairForm (fun l => (a l : ℤ) + 1) p / (k + (n + 1) : ℕ))) /
          ∏ p ∈ orderedPairs n, 2 * Real.sin (Real.pi *
            pairForm (fun _ : Fin n => (1 : ℤ)) p / (k + (n + 1) : ℕ))) ^ 2 =
      ((Real.sqrt (n + 1 : ℕ) * Real.sqrt (k + (n + 1) : ℕ) ^ n) /
        ∏ p ∈ orderedPairs n, 2 * Real.sin (Real.pi *
          pairForm (fun _ : Fin n => (1 : ℤ)) p / (k + (n + 1) : ℕ))) ^ 2 := by
  simp only [div_pow, ← Finset.sum_div, sum_levelWeights_sinProduct_sq]
  congr 1
  rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _)]

end Export
