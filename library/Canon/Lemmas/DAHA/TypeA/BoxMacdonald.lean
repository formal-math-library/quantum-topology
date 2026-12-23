/-
The Macdonald polynomial of one box.
-/
import Canon.Lemmas.DAHA.TypeA.Evaluation
import Canon.Lemmas.DAHA.TypeA.MacdonaldYInverse

/-!
# The Macdonald polynomial `P_(ω_1) = X_1 + ⋯ + X_N`

## Main definitions

* `DAHA.TypeA.variableSum`: the sum of the variables.

## Main results

* `DAHA.TypeA.isMacdonaldPolynomial_box_iff`: it is the only Macdonald polynomial of one box.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ}

variable (K n) in
/-- The sum of the variables. -/
def variableSum : Laurent K n := ∑ j : Fin (n + 1), mon (eps j)

/-- The sum of the variables is symmetric. -/
theorem simpleSwap_variableSum (i : Fin n) : simpleSwap i (variableSum K n) = variableSum K n := by
  rw [variableSum, map_sum]
  simp only [simpleSwap_mon, swapExponent_eps]
  exact Equiv.sum_comp (Equiv.swap i.castSucc i.succ) fun j => mon (eps j)

/-- The coefficients of the sum of the variables. -/
theorem coeff_variableSum (a : Exponent n) :
    (variableSum K n).coeff a = if ∃ j, a = eps j then 1 else 0 := by
  classical
  simp only [variableSum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, mon,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [Finset.sum_eq_single j (fun k _ hk => if_neg fun h' => hk ?_) (by simp), if_pos rfl]
    by_contra hne
    simpa [eps, hne, Ne.symm hne] using congrFun h' k
  · exact Finset.sum_eq_zero fun j _ => if_neg fun h' => h ⟨j, h'.symm⟩

/-- The operator `T_(k+1)` carries `v X_(k+1)` to `X_(k+2)`. -/
theorem demazureLusztig_smul_eps (v : Kˣ) (i : Fin n) :
    demazureLusztig v i ((v : K) • (mon (eps i.castSucc) : Laurent K n)) = mon (eps i.succ) := by
  have h := demazureLusztig_eps v i (1 : Laurent K n)
  rw [demazureLusztig_apply_one, mul_smul_comm, mul_one, mul_one] at h
  exact h

/-- The inverse operators `Y_(k+1)⁻¹` on the sum of the variables, for `e = 1`. -/
theorem polynomialRep_yInv_variableSum (q v : Kˣ) {k : ℕ} (hk : k < n + 1) :
    scaledRep n q 1 v (((y k)⁻¹ : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) (variableSum K n) =
      ((v ^ (2 * (k : ℤ) - n) : Kˣ) : K) • variableSum K n +
        (((q : K) - 1) * ((v ^ n : Kˣ) : K)) • mon (eps ⟨k, hk⟩) := by
  obtain ⟨-, hup, hut⟩ := polynomialRep_units n q 1 v
  set ρ := Units.map (scaledRep n q 1 v : ScaledAlgebra n q 1 v →* Module.End K (Laurent K n))
  show (ρ (y k)⁻¹).val (variableSum K n) = _
  have hT : ∀ {i : ℕ} (hi : i < n) (f : Laurent K n),
      (heckeUnit (n := n) v i).val f = demazureLusztig v ⟨i, hi⟩ f := fun hi f =>
    heckeUnit_apply v hi f
  have hTe : ∀ i : Fin n, demazureLusztig v i (variableSum K n) = (v : K) • variableSum K n :=
    fun i => by
      have h := demazureLusztig_mul v i (simpleSwap_variableSum i) (1 : Laurent K n)
      rw [mul_one, demazureLusztig_apply_one, mul_smul_comm, mul_one] at h
      exact h
  induction k with
  | zero =>
    have hπ : (shiftUnit q 1)⁻¹.val (variableSum K n) =
        variableSum K n + ((q : K) - 1) • mon (eps (Fin.last n)) := by
      show (scaledShift q 1).symm _ = _
      rw [AlgEquiv.symm_apply_eq, variableSum, map_add, map_smul, map_sum]
      simp only [shift_mon, rotate_eps, shiftScalar_eps]
      rw [← Equiv.sum_comp (finRotate (n + 1)) fun j => mon (eps j),
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp [(Fin.castSucc_lt_last _).ne, add_assoc, smul_smul, ← add_smul, sub_mul]
    have hD : ∀ k, ∀ hk : k < n + 1,
        ((Words.down (heckeUnit (n := n) v) k)⁻¹).val (variableSum K n) =
            ((v ^ (-(k : ℤ)) : Kˣ) : K) • variableSum K n ∧
          ((Words.down (heckeUnit (n := n) v) k)⁻¹).val (mon (eps ⟨k, hk⟩)) =
            ((v ^ k : Kˣ) : K) • mon (eps 0) := by
      intro k hk
      induction k with
      | zero => simp [Words.down]
      | succ k ih =>
        obtain ⟨h1, h2⟩ := ih (by omega)
        have e1 : ((heckeUnit (n := n) v k)⁻¹).val (variableSum K n) =
            (↑v⁻¹ : K) • variableSum K n := by
          have h : (heckeUnit (n := n) v k).val ((↑v⁻¹ : K) • variableSum K n) =
              variableSum K n := by
            rw [map_smul, hT (by omega), hTe, smul_smul, Units.inv_mul, one_smul]
          conv_lhs => rw [← h, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]
        have e2 : ((heckeUnit (n := n) v k)⁻¹).val (mon (eps ⟨k + 1, hk⟩)) =
            (v : K) • mon (eps ⟨k, by omega⟩) := by
          have h : (heckeUnit (n := n) v k).val ((v : K) • mon (eps ⟨k, by omega⟩)) =
              mon (eps ⟨k + 1, hk⟩) := by
            rw [hT (by omega)]
            exact demazureLusztig_smul_eps v ⟨k, by omega⟩
          conv_lhs => rw [← h, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]
        simp only [Words.down, mul_inv_rev, Units.val_mul, Module.End.mul_apply, e1, e2, map_smul,
          h1, h2, smul_smul]
        constructor
        · rw [← Units.val_mul, ← zpow_neg_one, ← zpow_add]
          congr 3
          push_cast
          ring
        · rw [← Units.val_mul, ← pow_succ']
    obtain ⟨h1, h2⟩ := hD n (Nat.lt_succ_self n)
    rw [y, mul_inv_rev, map_mul, map_inv, map_inv, Words.map_down, hup, Units.val_mul,
      Module.End.mul_apply, hπ, show (ρ ∘ tUnit) = heckeUnit v from funext hut, map_add, map_smul,
      h1, show (Fin.last n) = (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) from rfl, h2, smul_smul]
    simp
  | succ k ih =>
    rw [y, mul_inv_rev, mul_inv_rev, inv_inv, map_mul, map_mul, show ρ (tUnit k) = _ from hut k,
      Units.val_mul, Units.val_mul, Module.End.mul_apply, Module.End.mul_apply,
      hT (by omega) (variableSum K n), hTe, map_smul, ih (by omega), smul_add, smul_smul,
      smul_smul, map_add, map_smul, map_smul, hT (by omega) (variableSum K n), hTe,
      hT (by omega), smul_smul]
    congr 1
    · congr 1
      rw [← Units.val_mul, ← Units.val_mul,
        show 2 * ((k + 1 : ℕ) : ℤ) - n = 1 + (2 * k - n) + 1 by push_cast; ring, zpow_add,
        zpow_add, zpow_one]
    · have h := demazureLusztig_smul_eps v (⟨k, by omega⟩ : Fin n)
      rw [map_smul] at h
      rw [mul_comm (v : K), mul_smul]
      exact congrArg _ h

/-- The eigenvalue equation of the sum of the variables. -/
theorem macdonaldOperator_variableSum (q v : Kˣ) (μ : YoungDiagram) (h0 : μ.rowLen 0 = 1)
    (hpos : ∀ j, 0 < j → μ.rowLen j = 0) :
    macdonaldOperator n q v (variableSum K n) =
      macdonaldEigenvalue n q v μ • variableSum K n := by
  rw [macdonaldOperator_eq, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_range fun i => scaledRep n q 1 v _ (variableSum K n),
    Finset.sum_congr rfl fun (i : Fin (n + 1)) _ =>
      polynomialRep_yInv_variableSum q v i.2,
    Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_smul]
  simp only [Fin.eta]
  rw [← variableSum, smul_add,
    smul_smul, smul_smul, ← add_smul]
  congr 1
  rw [macdonaldEigenvalue, Finset.mul_sum, Fin.sum_univ_succ (f := fun j : Fin (n + 1) =>
    (((q ^ μ.rowLen j * v ^ (2 * (n - (j : ℕ)))) : Kˣ) : K))]
  simp only [Fin.val_zero, h0, pow_one, Fin.val_succ, hpos _ (Nat.succ_pos _), pow_zero, one_mul,
    Nat.sub_zero]
  have hsum : ∀ j : Fin (n + 1), ((v ^ n : Kˣ) : K) * ((v ^ (2 * (j : ℤ) - n) : Kˣ) : K) =
      ((v ^ (2 * (j : ℕ)) : Kˣ) : K) := fun j => by
    rw [← Units.val_mul, ← zpow_natCast, ← zpow_add, ← zpow_natCast v (2 * _)]
    congr 2
    push_cast
    ring
  simp only [hsum]
  rw [← Equiv.sum_comp Fin.revPerm fun j : Fin (n + 1) => ((v ^ (2 * (j : ℕ)) : Kˣ) : K),
    Fin.sum_univ_succ]
  simp [Fin.val_rev, two_mul, pow_add]
  ring

/-- The sum of the variables is the only Macdonald polynomial of one box. -/
theorem isMacdonaldPolynomial_box_iff (q v : Kˣ) (μ : YoungDiagram) (hcol : μ.colLen 0 = 1)
    (h0 : μ.rowLen 0 = 1) (hpos : ∀ j, 0 < j → μ.rowLen j = 0) (P : Laurent K n) :
    IsMacdonaldPolynomial q v μ P ↔ P = variableSum K n := by
  have hsum : ∀ k, 0 < k → partialSum μ k = 1 := fun k hk => by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp [partialSum, Finset.sum_range_succ', h0, hpos _ (Nat.succ_pos _)]
  have hμ : partitionExponent n μ = eps 0 := funext fun j => by
    rcases eq_or_ne j 0 with rfl | hj
    · simp [partitionExponent, h0, eps]
    · simp [partitionExponent, eps, hj, hpos _ (Fin.pos_iff_ne_zero.2 hj)]
  have heps : ∀ a : Exponent n, ((∀ j, 0 ≤ a j) ∧ IsDominated a μ) → ∃ j, a = eps j := by
    rintro a ⟨hnn, -, hs⟩
    rw [hsum _ n.succ_pos] at hs
    obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
      by_contra hne
      push Not at hne
      simp [hne] at hs
    refine ⟨j, funext fun k => ?_⟩
    have h1 := Finset.single_le_sum (f := a) (fun i _ => hnn i) (Finset.mem_univ j)
    rw [hs] at h1
    rcases eq_or_ne k j with rfl | hk
    · have := hnn k
      simp [eps]
      omega
    · have h2 := Finset.add_le_sum (f := a) (fun i _ => hnn i) (Finset.mem_univ k)
        (Finset.mem_univ j) hk
      rw [hs] at h2
      have := hnn j
      have := hnn k
      simp [eps, hk]
      omega
  have hdom : ∀ j : Fin (n + 1), (∀ k, 0 ≤ eps j k) ∧ IsDominated (eps j) μ := fun j => by
    refine ⟨fun k => ?_, fun s => ?_, ?_⟩
    · by_cases hk : k = j <;> simp [eps, hk]
    · rcases s.eq_empty_or_nonempty with rfl | hs
      · simp [partialSum]
      · rw [hsum _ hs.card_pos]
        simp [eps]
        split_ifs <;> simp
    · simp [eps, hsum _ n.succ_pos]
  constructor
  · intro hP
    have hstep : ∀ j : Fin (n + 1), P.coeff (eps j) = 1 := fun j => by
      induction j using Fin.induction with
      | zero => rw [← hμ]; exact hP.monic
      | succ i ih =>
        rw [← ih]
        have h := congrArg (fun f : Laurent K n => f.coeff (eps i.castSucc)) (hP.symmetric i)
        simp only [simpleSwap, AddMonoidAlgebra.coeff_domCongr] at h
        rw [← h]
        congr 1
        refine ((swapExponent_eps i i.castSucc).trans ?_).symm
        rw [Equiv.swap_apply_left]
    ext a
    rw [coeff_variableSum]
    split_ifs with h
    · obtain ⟨j, rfl⟩ := h; exact hstep j
    · by_contra hne; exact h (heps a (hP.triangular a hne))
  · rintro rfl
    refine ⟨hcol ▸ Nat.le_add_left 1 n, fun ν _ hd _ => ?_, simpleSwap_variableSum, ?_,
      fun a ha => ?_, macdonaldOperator_variableSum q v μ h0 hpos⟩
    · obtain ⟨j, hj⟩ := heps _ ⟨fun k => Int.natCast_nonneg _, hd⟩
      have hj0 : j = 0 := by
        by_contra hne
        have h1 := congrFun hj j
        have h2 := congrFun hj 0
        have := ν.rowLen_anti 0 (j : ℕ) (Nat.zero_le _)
        simp [eps, Ne.symm hne] at h1 h2
        omega
      rw [show partitionExponent n ν = eps j from hj, hj0, hμ]
    · rw [coeff_variableSum, hμ, if_pos ⟨0, rfl⟩]
    · rw [coeff_variableSum] at ha
      split_ifs at ha with h
      · obtain ⟨j, rfl⟩ := h; exact hdom j
      · exact absurd rfl ha

end DAHA.TypeA
