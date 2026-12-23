import Canon.Lemmas.ComplementaryLemmas.LatticeBoson.Pairing

/-!
# The adjoints of the fields of a lattice

For a state `a` of weight `h` the adjoint of the mode `a₍ₙ₎` under the pairing of opposite momenta
is `(-1) ^ h ∑ (L₁ʲ a / j!)₍₂ₕ₋₂₋ₙ₋ⱼ₎`. This holds for the vertex operators, and it is inherited
by derivatives and by products with the current.
-/

open MvPolynomial VertexOperator VertexOperator.Local BosonFock

noncomputable section

namespace ComplementaryLemmas.LatticeBoson

/-- The sequence with a zero in front. -/
def shift (c : ℕ → FockSum) : ℕ → FockSum
  | 0 => 0
  | j + 1 => c j

theorem shift_zero (c : ℕ → FockSum) : shift c 0 = 0 := rfl

theorem shift_succ (c : ℕ → FockSum) (j : ℕ) : shift c (j + 1) = c j := rfl

theorem shift_eq_zero {c : ℕ → FockSum} {K : ℕ} (hK : ∀ j, K ≤ j → c j = 0) {j : ℕ}
    (hj : K + 1 ≤ j) : shift c j = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact hK j (by omega)

variable (N : ℕ) [NeZero N]

/-- The state `a` has weight `h`, and its modes have the adjoints which the conformal symmetry
prescribes; `c j` is `L₁ʲ a / j!`. -/
def HasAdjoint (h : ℕ) (a : FockSum) : Prop :=
  ∃ (K : ℕ) (c : ℕ → FockSum), c 0 = a ∧ (∀ j, K ≤ j → c j = 0) ∧
    (∀ j : ℕ, ncoeff (stateField N conformal) 1 (c j) = (h - j : ℂ) • c j) ∧
    (∀ j : ℕ, ncoeff (stateField N conformal) 2 (c j) = (j + 1 : ℂ) • c (j + 1)) ∧
    ∀ n u v, form N (ncoeff (stateField N a) n u) v = (-1) ^ h * ∑ j ∈ Finset.range K,
      form N u (ncoeff (stateField N (c j)) (2 * h - 2 - n - j) v)

variable {N}

theorem ncoeff_conformal_translationSum (n : ℤ) (v : FockSum) :
    ncoeff (stateField N conformal) n (translationSum (root N) v) =
      translationSum (root N) (ncoeff (stateField N conformal) n v) +
        n • ncoeff (stateField N conformal) (n - 1) v := by
  rw [(stateField_mem_localFields N conformal).2.1 n v, sub_add_cancel]

/-- The adjoints of the modes of a derivative. -/
theorem HasAdjoint.translation {h : ℕ} {a : FockSum} (ha : HasAdjoint N h a) :
    HasAdjoint N (h + 1) (translationSum (root N) a) := by
  obtain ⟨K, c, rfl, hK, h0, h1, hB⟩ := ha
  refine ⟨K + 1, fun j => translationSum (root N) (c j) + (2 * h + 1 - j : ℂ) • shift c j, ?_,
    fun j hj => ?_, fun j => ?_, fun j => ?_, fun n u v => ?_⟩ <;> dsimp only
  · rw [shift_zero, smul_zero, add_zero]
  · rw [hK j (by omega), shift_eq_zero hK hj, map_zero, smul_zero, add_zero]
  · rw [map_add, ncoeff_conformal_translationSum, h0, map_smul, map_smul, sub_self,
      ncoeff_conformal_zero, one_smul, smul_add]
    cases j with
    | zero =>
      rw [shift_zero, map_zero, smul_zero, smul_zero, add_zero, add_zero]
      push_cast
      module
    | succ j =>
      rw [shift_succ, h0]
      push_cast
      module
  · rw [map_add, ncoeff_conformal_translationSum, h1, map_smul, map_smul, shift_succ,
      show (2 : ℤ) - 1 = 1 by norm_num, h0]
    cases j with
    | zero =>
      rw [shift_zero, map_zero, smul_zero, add_zero]
      push_cast
      module
    | succ j =>
      rw [shift_succ, h1]
      push_cast
      module
  · have hF : ∀ j : ℕ, form N u (ncoeff (stateField N (translationSum (root N) (c j) +
        (2 * h + 1 - j : ℂ) • shift c j)) (2 * (h + 1 : ℕ) - 2 - n - j) v) =
        -(2 * h - n - j : ℂ) * form N u (ncoeff (stateField N (c j)) (2 * h - 1 - n - j) v) +
          (2 * h + 1 - j : ℂ) *
            form N u (ncoeff (stateField N (shift c j)) (2 * h - n - j) v) := fun j => by
      rw [map_add, map_add, Pi.add_apply, LinearMap.add_apply, map_add,
        ncoeff_stateField_translationSum, LinearMap.smul_apply, map_zsmul, zsmul_eq_mul, map_smul,
        map_smul, Pi.smul_apply, LinearMap.smul_apply, map_smul, smul_eq_mul,
        show 2 * ((h + 1 : ℕ) : ℤ) - 2 - n - j = 2 * h - n - j by push_cast; ring,
        show 2 * (h : ℤ) - n - j - 1 = 2 * h - 1 - n - j by ring]
      push_cast
      ring
    simp only [hF]
    rw [Finset.sum_add_distrib, Finset.sum_range_succ, hK K le_rfl, Finset.sum_range_succ' _ K,
      shift_zero, ncoeff_stateField_translationSum, LinearMap.smul_apply, map_zsmul,
      LinearMap.smul_apply, hB]
    simp only [map_zero, Pi.zero_apply, LinearMap.zero_apply, mul_zero, add_zero, shift_succ]
    rw [← Finset.sum_add_distrib, zsmul_eq_mul, mul_left_comm, Finset.mul_sum, pow_succ, mul_assoc,
      neg_one_mul, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 2 * (h : ℤ) - 2 - (n - 1) - j = 2 * h - 1 - n - j by ring,
      show 2 * (h : ℤ) - n - (j + 1 : ℕ) = 2 * h - 1 - n - j by push_cast; ring]
    push_cast
    ring

theorem stateField_currentMode (n : ℤ) (a : FockSum) :
    stateField N (currentMode (root N) n a) =
      product (currentField (root N)) (stateField N a) n := by
  rw [← ncoeff_currentField, ← stateField_current, stateField_ncoeff]

/-- The sum that becomes the adjoint of a product with the current. -/
theorem ncoeff_current_product (c v : FockSum) (m : ℤ) {L : ℕ}
    (hL : ∀ i : ℕ, L ≤ i → ncoeff (stateField N c) (m - 1 + i) v = 0)
    (hL' : ∀ i : ℕ, L ≤ i → currentMode (root N) i v = 0) :
    ncoeff (stateField N (currentMode (root N) (-1) c)) m v +
        ncoeff (stateField N (currentMode (root N) 0 c)) (m - 1) v =
      ∑ i ∈ Finset.range L, (currentMode (root N) (-i) (ncoeff (stateField N c) (m - 1 + i) v) +
        ncoeff (stateField N c) (m - 2 - i) (currentMode (root N) (1 + i) v)) := by
  let p : ℕ → FockSum := fun i => currentMode (root N) (-i) (ncoeff (stateField N c) (m - 1 + i) v)
  let q : ℕ → FockSum := fun i => ncoeff (stateField N c) (m - 1 - i) (currentMode (root N) i v)
  have hp : ∀ i : ℕ,
      currentMode (root N) (-1 - i) (ncoeff (stateField N c) (m + i) v) = p (i + 1) := fun i => by
      simp only [p]
      push_cast
      rw [show -((i : ℤ) + 1) = -1 - i by ring, show m - 1 + ((i : ℤ) + 1) = m + i by ring]
  have hq : ∀ i : ℕ, ncoeff (stateField N c) (m - 2 - i) (currentMode (root N) (1 + i) v) =
      q (i + 1) := fun i => by
      simp only [q]
      push_cast
      rw [add_comm 1 (i : ℤ), show m - 1 - ((i : ℤ) + 1) = m - 2 - i by ring]
  have h0 : ncoeff (stateField N (currentMode (root N) 0 c)) (m - 1) v = p 0 - q 0 := by
    have h := currentMode_zero_stateField N c v (m - 1)
    simp only [p, q, Nat.cast_zero, neg_zero, add_zero, sub_zero]
    rw [h, add_sub_cancel_left]
  have hpL : p L = 0 := by simp only [p, hL L le_rfl, map_zero]
  have hqL : q L = 0 := by simp only [q, hL' L le_rfl, map_zero]
  have hp1 := Finset.sum_range_succ p L
  have hq1 := Finset.sum_range_succ q L
  rw [Finset.sum_range_succ', hpL, add_zero] at hp1
  rw [Finset.sum_range_succ', hqL, add_zero] at hq1
  have hp2 : ∑ᶠ i : ℕ, p (i + 1) = ∑ i ∈ Finset.range L, p (i + 1) :=
    finsum_eq_sum_range fun i hi => by simp only [p, hL (i + 1) (by omega), map_zero]
  have hq2 : ∑ᶠ i : ℕ, q i = ∑ i ∈ Finset.range L, q i :=
    finsum_eq_sum_range fun i hi => by simp only [q, hL' i hi, map_zero]
  rw [stateField_currentMode, ncoeff_product_neg_one, h0]
  simp only [ncoeff_currentField, hp, hq]
  rw [hp2, hq2, Finset.sum_add_distrib, ← hp1, ← hq1]
  abel

/-- The adjoints of the modes of a product with the current. -/
theorem HasAdjoint.current {h : ℕ} {a : FockSum} (ha : HasAdjoint N h a) :
    HasAdjoint N (h + 1) (currentMode (root N) (-1) a) := by
  obtain ⟨K, c, rfl, hK, h0, h1, hB⟩ := ha
  refine ⟨K + 1, fun j => currentMode (root N) (-1) (c j) + currentMode (root N) 0 (shift c j), ?_,
    fun j hj => ?_, fun j => ?_, fun j => ?_, fun n u v => ?_⟩ <;> dsimp only
  · rw [shift_zero, map_zero, add_zero]
  · rw [hK j (by omega), shift_eq_zero hK hj, map_zero, map_zero, add_zero]
  · rw [map_add, ncoeff_conformal_currentMode, ncoeff_conformal_currentMode, h0, zero_smul,
      sub_zero]
    cases j with
    | zero =>
      rw [shift_zero, map_zero, map_zero, map_smul, show (1 : ℤ) + -1 - 1 = -1 by norm_num]
      push_cast
      module
    | succ j =>
      rw [shift_succ, h0, map_smul, map_smul, show (1 : ℤ) + -1 - 1 = -1 by norm_num]
      push_cast
      module
  · rw [map_add, ncoeff_conformal_currentMode, ncoeff_conformal_currentMode, h1, shift_succ,
      zero_smul, sub_zero, map_smul, show (2 : ℤ) + -1 - 1 = 0 by norm_num]
    cases j with
    | zero =>
      rw [shift_zero, map_zero, map_zero]
      push_cast
      module
    | succ j =>
      rw [shift_succ, h1, map_smul]
      push_cast
      module
  · have hJ : ∀ w : FockSum, ∀ᶠ i : ℕ in Filter.atTop, currentMode (root N) i w = 0 := fun w => by
      simpa [ncoeff_currentField] using eventually_ncoeff_eq_zero (currentField (root N)) 0 w
    have hev : ∀ᶠ i : ℕ in Filter.atTop, ncoeff (stateField N (c 0)) (n + i) u = 0 ∧
        currentMode (root N) i u = 0 ∧ currentMode (root N) i v = 0 ∧ ∀ j ∈ Finset.range K,
          ncoeff (stateField N (c j)) (2 * h - n - j - 1 + i) v = 0 :=
      (eventually_ncoeff_eq_zero _ _ _).and ((hJ u).and ((hJ v).and
        ((Filter.eventually_all_finset _).2 fun j _ => eventually_ncoeff_eq_zero _ _ _)))
    obtain ⟨L, hL⟩ := Filter.eventually_atTop.1 hev
    have hright : ∑ j ∈ Finset.range (K + 1), form N u (ncoeff (stateField N
        (currentMode (root N) (-1) (c j) + currentMode (root N) 0 (shift c j)))
          (2 * (h + 1 : ℕ) - 2 - n - j) v) =
        ∑ j ∈ Finset.range K, ∑ i ∈ Finset.range L,
          (form N u (currentMode (root N) (-i)
              (ncoeff (stateField N (c j)) (2 * h - n - j - 1 + i) v)) +
            form N u (ncoeff (stateField N (c j)) (2 * h - n - j - 2 - i)
              (currentMode (root N) (1 + i) v))) := by
      simp only [map_add, Pi.add_apply, LinearMap.add_apply]
      rw [Finset.sum_add_distrib, Finset.sum_range_succ, hK K le_rfl, Finset.sum_range_succ' _ K,
        shift_zero]
      simp only [map_zero, Pi.zero_apply, LinearMap.zero_apply, add_zero, shift_succ]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [show 2 * ((h + 1 : ℕ) : ℤ) - 2 - n - j = 2 * h - n - j by push_cast; ring,
        show 2 * ((h + 1 : ℕ) : ℤ) - 2 - n - (j + 1 : ℕ) = 2 * h - n - j - 1 by push_cast; ring,
        ← map_add, ncoeff_current_product (c j) v _ (L := L) (fun i hi => (hL i hi).2.2.2 j hj)
          fun i hi => (hL i hi).2.2.1, map_sum]
      simp only [map_add]
    have hleft : form N (ncoeff (stateField N (currentMode (root N) (-1) (c 0))) n u) v =
        (-1) ^ (h + 1) * ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range K,
          (form N u (currentMode (root N) (-i)
              (ncoeff (stateField N (c j)) (2 * h - n - j - 1 + i) v)) +
            form N u (ncoeff (stateField N (c j)) (2 * h - n - j - 2 - i)
              (currentMode (root N) (1 + i) v))) := by
      rw [stateField_currentMode, ncoeff_product_neg_one,
        finsum_eq_sum_range (L := L) fun i hi => by rw [(hL i hi).1, map_zero],
        finsum_eq_sum_range (L := L) fun i hi => by
          rw [ncoeff_currentField, (hL i hi).2.1, map_zero],
        ← Finset.sum_add_distrib, map_sum, LinearMap.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_add, LinearMap.add_apply, ncoeff_currentField, ncoeff_currentField, form_currentMode,
        hB, hB, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [form_currentMode, show -(-1 - (i : ℤ)) = 1 + i by ring,
        show 2 * (h : ℤ) - 2 - (n + i) - j = 2 * h - n - j - 2 - i by ring,
        show 2 * (h : ℤ) - 2 - (n - 1 - i) - j = 2 * h - n - j - 1 + i by ring]
      ring
    rw [hleft, hright, Finset.sum_comm]

end ComplementaryLemmas.LatticeBoson
