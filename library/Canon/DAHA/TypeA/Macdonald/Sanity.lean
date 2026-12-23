import Canon.DAHA.TypeA.Macdonald
import Canon.Lemmas.DAHA.TypeA.BoxMacdonald
import Canon.Lemmas.DAHA.TypeA.DeltaOperator
import Canon.Lemmas.DAHA.TypeA.DeltaSum
import Canon.Lemmas.DAHA.TypeA.Stable.MacdonaldExpansion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Algebra.Rat

/-!
# Tests for the symmetric Macdonald polynomials

`P_∅ = 1`, `P_(k) = X^k` in one variable, `P_(1) = X_1 + X_2` in two variables with eigenvalue
`q t + 1`, `P_(2) = X_1² + X_2² + (1 + q)(1 - t)/(1 - q t) X_1 X_2`, `X_1² + X_2²` is not
`P_(2)`, and below `(2, 1, 1)` in three variables lie only its rearrangements.  In every rank
`δ_1` is `v^n (Y_1⁻¹ + ⋯ + Y_N⁻¹)`, at `q = 1` there is no `P_(2)`, and there is at most one `P_λ`.
-/

namespace DAHA.TypeA.MacdonaldSanity

variable {K : Type*} [Field K] {n : ℕ}

/-- In every rank `δ_1` is `v^n` times the sum of the inverses of Cherednik's `Y_i`. -/
theorem macdonaldOperator_yInv (n : ℕ) (q v : Kˣ) :
    macdonaldOperator n q v = ((v ^ n : Kˣ) : K) •
      ∑ i ∈ Finset.range (n + 1), polynomialRep n q v
        (((y i)⁻¹ : (Algebra n q v)ˣ) : Algebra n q v) := by
  rw [macdonaldOperator, ← map_sum, ← map_sum]
  exact congrArg (fun a => ((v ^ n : Kˣ) : K) • polynomialRep n q v a) sum_deltaWord_eq

/-- The operators fix the constants up to `t^(1/2)`. -/
theorem demazureLusztig_one (v : Kˣ) (i : Fin n) :
    demazureLusztig v i (1 : Laurent K n) = (v : K) • 1 := by
  refine mul_left_cancel₀ (mon_sub_one_ne_zero (K := K) (root_ne_zero i)) ?_
  rw [demazureLusztig_spec]
  simp [smul_sub]

/-- An eigenvector of a unit is an eigenvector of the inverse. -/
theorem inv_eigen {U : (Module.End K (Laurent K n))ˣ} {f : Laurent K n} {c : Kˣ}
    (h : U.val f = (c : K) • f) : (↑U⁻¹ : Module.End K (Laurent K n)) f = (↑c⁻¹ : K) • f := by
  have h' := congrArg (↑U⁻¹ : Module.End K (Laurent K n)) h
  rw [← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply, map_smul] at h'
  conv_rhs => rw [h', smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- The constant `1` is an eigenvector of `Y_(i+1)⁻¹`, with eigenvalue `t^((2 i - n) / 2)`. -/
theorem y_inv_one (q v : Kˣ) (i : ℕ) (hi : i ≤ n) :
    polynomialRep n q v (((y i)⁻¹ : (Algebra n q v)ˣ) : Algebra n q v) 1 =
      ((v ^ (2 * (i : ℤ) - n) : Kˣ) : K) • 1 := by
  obtain ⟨-, hp, ht⟩ := polynomialRep_units n q 1 v
  let Φ := Units.map (polynomialRep n q v : Algebra n q v →* Module.End K (Laurent K n))
  have down : ∀ k ≤ n, (Φ (Words.down tUnit k)).val (1 : Laurent K n) =
      ((v ^ k : Kˣ) : K) • 1 := by
    intro k hk
    induction k with
    | zero => simp [Words.down, Φ]
    | succ k ih =>
      rw [Words.down, map_mul, Units.val_mul, Module.End.mul_apply, ih (by omega), map_smul,
        show Φ (tUnit k) = heckeUnit v k from ht k, heckeUnit_apply v (by omega),
        demazureLusztig_one, smul_smul, pow_succ, Units.val_mul]
  have hy : (Φ (y i)).val (1 : Laurent K n) = ((v ^ ((n : ℤ) - 2 * i) : Kˣ) : K) • 1 := by
    induction i with
    | zero =>
      rw [y, map_mul, Units.val_mul, Module.End.mul_apply, down n le_rfl, map_smul,
        show Φ piUnit = shiftUnit q 1 from hp, shiftUnit_apply, map_one]
      simp
    | succ i ih =>
      have hT : (↑(Φ (tUnit i))⁻¹ : Module.End K (Laurent K n)) 1 =
          (↑v⁻¹ : K) • (1 : Laurent K n) := inv_eigen (by
        rw [show Φ (tUnit i) = heckeUnit v i from ht i, heckeUnit_apply v (by omega),
          demazureLusztig_one])
      rw [y, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Module.End.mul_apply,
        Module.End.mul_apply, hT, map_smul, ih (by omega), smul_smul, map_smul, hT, smul_smul,
        ← Units.val_mul, ← Units.val_mul]
      congr 2
      rw [show (n : ℤ) - 2 * ((i + 1 : ℕ) : ℤ) = -1 + ((n : ℤ) - 2 * i) + -1 by push_cast; ring,
        zpow_add, zpow_add, zpow_neg_one]
  have h := inv_eigen hy
  rw [← zpow_neg, neg_sub] at h
  refine Eq.trans ?_ h
  rw [← map_inv]
  rfl

/-- `P_∅ = 1`: so Macdonald polynomials exist. -/
theorem isMacdonald_empty (q v : Kˣ) :
    IsMacdonaldPolynomial q v (⊥ : YoungDiagram) (1 : Laurent K n) := by
  have h0 : ∀ j, (⊥ : YoungDiagram).rowLen j = 0 := fun j => by
    by_contra h
    exact YoungDiagram.notMem_bot (j, 0) (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h))
  refine ⟨?_, fun ν _ hd _ => funext fun k => ?_, fun i => map_one _, ?_,
    fun a ha => ?_, ?_⟩
  · by_contra h
    exact YoungDiagram.notMem_bot (0, 0)
      (YoungDiagram.mem_iff_lt_colLen.2 (Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_not_le h)))
  · have := hd.1 {k}
    simp [partialSum, h0, partitionExponent] at this ⊢
    omega
  · rw [show partitionExponent n ⊥ = 0 from funext fun j => by simp [partitionExponent, h0]]
    simp [AddMonoidAlgebra.one_def]
  · have : a = 0 := by
      by_contra h
      simp [AddMonoidAlgebra.one_def, Ne.symm h] at ha
    subst this
    simp [IsDominated, partialSum, h0]
  · simp only [macdonaldOperator_yInv, LinearMap.smul_apply, LinearMap.sum_apply]
    rw [Finset.sum_congr rfl fun i hi => y_inv_one q v i (by simp at hi; omega),
      ← Finset.sum_smul, smul_smul, Finset.mul_sum, macdonaldEigenvalue, Finset.sum_range]
    congr 1
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [← Units.val_mul, Fin.revPerm_apply, Fin.val_rev, h0, pow_zero, one_mul]
    congr 1
    rw [← zpow_natCast v n, ← zpow_add, ← zpow_natCast v]
    congr 1
    omega

/-- The monomials `X_1` and `X_2` under the shift and the operator in two variables. -/
theorem two_variable_values (q v : Kˣ) :
    scaledShift q 1 (mon ![0, 1] : Laurent K 1) = (↑q⁻¹ : K) • mon ![1, 0] ∧
      scaledShift q 1 (mon ![1, 0] : Laurent K 1) = mon ![0, 1] ∧
      demazureLusztig v (0 : Fin 1) (mon ![1, 0] : Laurent K 1) = (↑v⁻¹ : K) • mon ![0, 1] ∧
      demazureLusztig v (0 : Fin 1) (mon ![0, 1] : Laurent K 1) =
        (v : K) • mon ![1, 0] + ((v : K) - ↑v⁻¹) • mon ![0, 1] := by
  have hr1 : rotate 1 ![0, 1] = ![1, 0] := by funext j; fin_cases j <;> rfl
  have hr2 : rotate 1 ![1, 0] = ![0, 1] := by funext j; fin_cases j <;> rfl
  have hz : root (0 : Fin 1) = ![1, -1] := by funext j; fin_cases j <;> simp [root, eps]
  have s1 : simpleSwap (0 : Fin 1) (mon ![1, 0] : Laurent K 1) = mon ![0, 1] := by
    rw [simpleSwap_mon]; congr 1; funext j; fin_cases j <;> simp [swapExponent]
  have s2 : simpleSwap (0 : Fin 1) (mon ![0, 1] : Laurent K 1) = mon ![1, 0] := by
    rw [simpleSwap_mon]; congr 1; funext j; fin_cases j <;> simp [swapExponent]
  have m : ∀ a, (mon (root (0 : Fin 1)) * mon a : Laurent K 1) = mon ![a 0 + 1, a 1 - 1] :=
    fun a => by
      rw [mon_mul, hz]; congr 1; funext j; fin_cases j <;> simp [add_comm, sub_eq_add_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [shift_mon, hr1]; simp [shiftScalar]
  · rw [shift_mon, hr2]; simp [shiftScalar]
  all_goals
    refine mul_left_cancel₀ (mon_sub_one_ne_zero (K := K) (root_ne_zero 0)) ?_
    rw [demazureLusztig_spec]
    simp only [s1, s2, sub_mul, one_mul, mul_add, mul_smul_comm, m, smul_sub]
    simp <;> module

/-- `Y_1⁻¹ = T⁻¹ π⁻¹` in two variables. -/
theorem y_zero_inv_apply (q v : Kˣ) (f : Laurent K 1) :
    polynomialRep 1 q v (((y 0)⁻¹ : (Algebra 1 q v)ˣ) : Algebra 1 q v) f =
      (↑(heckeUnit (n := 1) v 0)⁻¹ : Module.End K (Laurent K 1))
        ((↑(shiftUnit (n := 1) q 1)⁻¹ : Module.End K (Laurent K 1)) f) := by
  obtain ⟨-, hp, ht⟩ := polynomialRep_units 1 q 1 v
  rw [show (y 0 : (Algebra 1 q v)ˣ) = piUnit * tUnit 0 by simp [y, Words.down],
    mul_inv_rev, Units.val_mul, map_mul, Module.End.mul_apply, ← ht 0, ← hp, ← map_inv, ← map_inv]
  rfl

/-- `Y_2⁻¹ = T Y_1⁻¹ T` in two variables. -/
theorem y_one_inv_apply (q v : Kˣ) (f : Laurent K 1) :
    polynomialRep 1 q v (((y 1)⁻¹ : (Algebra 1 q v)ˣ) : Algebra 1 q v) f =
      (heckeUnit (n := 1) v 0).val
        (polynomialRep 1 q v (((y 0)⁻¹ : (Algebra 1 q v)ˣ) : Algebra 1 q v)
          ((heckeUnit (n := 1) v 0).val f)) := by
  obtain ⟨-, -, ht⟩ := polynomialRep_units 1 q 1 v
  rw [show ((y 1)⁻¹ : (Algebra 1 q v)ˣ) = tUnit 0 * (y 0)⁻¹ * tUnit 0 by
    simp [y, mul_assoc], Units.val_mul, Units.val_mul, map_mul, map_mul,
    Module.End.mul_apply, Module.End.mul_apply, ← ht 0]
  rfl

/-- The partition `(1)`. -/
def box : YoungDiagram := YoungDiagram.ofRowLens [1] (by simp [List.sortedGE_iff_pairwise])

/-- The rows of the partition `(1)`. -/
theorem box_rowLen (j : ℕ) : box.rowLen j = if j = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    exact YoungDiagram.rowLen_ofRowLens ⟨0, by simp⟩
  · by_contra h'
    have hm : (j, 0) ∈ box := YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h')
    obtain ⟨hj, -⟩ := YoungDiagram.mem_ofRowLens.1 hm
    simp at hj
    omega

/-- `P_(1) = X_1 + X_2` in two variables. -/
theorem isMacdonald_one_two_variables (q v : Kˣ) :
    IsMacdonaldPolynomial q v box (mon ![1, 0] + mon ![0, 1] : Laurent K 1) := by
  obtain ⟨hs1, hs2, hT1, hT2⟩ := two_variable_values q v
  obtain ⟨T, hT⟩ : ∃ T, T = heckeUnit (K := K) (n := 1) v 0 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = shiftUnit (K := K) (n := 1) q 1 := ⟨_, rfl⟩
  have T1 : T.val (mon ![1, 0]) = (↑v⁻¹ : K) • mon ![0, 1] := by
    rw [hT, heckeUnit_apply v Nat.one_pos]; exact hT1
  have T2 : T.val (mon ![0, 1]) =
      (v : K) • mon ![1, 0] + ((v : K) - ↑v⁻¹) • mon ![0, 1] := by
    rw [hT, heckeUnit_apply v Nat.one_pos]; exact hT2
  have hvv : (v : K) * (↑v⁻¹ : K) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hqq : (q : K) * (↑q⁻¹ : K) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have U2 : (↑T⁻¹ : Module.End K (Laurent K 1)) (mon ![0, 1]) = (v : K) • mon ![1, 0] := by
    have h := congrArg (↑T⁻¹ : Module.End K (Laurent K 1)) T1
    rw [← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply, map_smul] at h
    conv_rhs => rw [h, smul_smul, hvv, one_smul]
  have U1 : (↑T⁻¹ : Module.End K (Laurent K 1)) (mon ![1, 0]) =
      (↑v⁻¹ : K) • mon ![0, 1] - ((v : K) - ↑v⁻¹) • mon ![1, 0] := by
    have h := congrArg (↑T⁻¹ : Module.End K (Laurent K 1)) T2
    rw [← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply, map_add, map_smul, map_smul,
      U2] at h
    calc (↑T⁻¹ : Module.End K (Laurent K 1)) (mon ![1, 0])
        = (↑v⁻¹ : K) • ((v : K) • (↑T⁻¹ : Module.End K (Laurent K 1)) (mon ![1, 0])) := by
          rw [smul_smul, mul_comm, hvv, one_smul]
      _ = _ := by
          rw [eq_sub_of_add_eq h.symm, smul_sub, smul_smul, smul_smul]
          match_scalars <;> field_simp
  have R1 : (↑P⁻¹ : Module.End K (Laurent K 1)) (mon ![1, 0]) = (q : K) • mon ![0, 1] := by
    have h := congrArg (↑P⁻¹ : Module.End K (Laurent K 1)) hs1
    rw [← shiftUnit_apply, ← hP, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply,
      map_smul] at h
    conv_rhs => rw [h, smul_smul, hqq, one_smul]
  have R2 : (↑P⁻¹ : Module.End K (Laurent K 1)) (mon ![0, 1]) = mon ![1, 0] := by
    have h := congrArg (↑P⁻¹ : Module.End K (Laurent K 1)) hs2
    rw [← shiftUnit_apply, ← hP, ← Module.End.mul_apply, Units.inv_mul,
      Module.End.one_apply] at h
    exact h.symm
  refine ⟨?_, fun ν _ hd _ => funext fun k => ?_, fun i => ?_, ?_, fun a ha => ?_, ?_⟩
  · by_contra h
    have hm : (2, 0) ∈ box := YoungDiagram.mem_iff_lt_colLen.2 (by omega)
    rw [YoungDiagram.mem_iff_lt_rowLen, box_rowLen] at hm
    simp at hm
  · have hk := hd.1 {k}
    have ht := hd.2
    have hm := ν.rowLen_anti 0 1 zero_le_one
    simp [Fin.sum_univ_two, partialSum, partitionExponent, box_rowLen] at hk ht
    fin_cases k <;> simp [partitionExponent, box_rowLen] at hk ⊢ <;> omega
  · obtain rfl := Subsingleton.elim i 0
    rw [map_add, simpleSwap_mon, simpleSwap_mon, add_comm]
    congr 2 <;> funext j <;> fin_cases j <;> simp [swapExponent]
  · rw [show partitionExponent 1 box = ![1, 0] from funext fun j => by
      fin_cases j <;> simp [partitionExponent, box_rowLen]]
    simp [mon]
  · have : a = ![1, 0] ∨ a = ![0, 1] := by
      by_contra h
      obtain ⟨h1, h2⟩ := not_or.1 h
      simp [mon, Ne.symm h1, Ne.symm h2] at ha
    rcases this with rfl | rfl <;>
    · refine ⟨fun j => by fin_cases j <;> simp, fun s => ?_, ?_⟩
      · have h4 : ∀ s : Finset (Fin 2), s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = Finset.univ := by decide
        rcases h4 s with rfl | rfl | rfl | rfl <;>
          simp [partialSum, box_rowLen]
      · simp [partialSum, box_rowLen, Fin.sum_univ_two]
  · have e0 := y_zero_inv_apply q v
    have e1 := y_one_inv_apply q v
    simp only [← hT, ← hP] at e0 e1
    simp only [macdonaldOperator_yInv, LinearMap.smul_apply, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, LinearMap.add_apply, map_add, map_sub, map_smul, e1, e0,
      R1, R2, U1, U2, T1, T2]
    simp only [macdonaldEigenvalue, box_rowLen]
    simp
    match_scalars <;> field_simp <;> ring

/-- In one variable a Macdonald polynomial is `X^k`: `P_(k) = X^k`, eigenvalue `q^k`. -/
theorem one_variable_eigen (q v : Kˣ) (k : ℕ) :
    macdonaldOperator 0 q v (mon ![(k : ℤ)] : Laurent K 0) = ((q : K) ^ k) • mon ![(k : ℤ)] := by
  obtain ⟨-, hp, -⟩ := polynomialRep_units 0 q 1 v
  have h : (shiftUnit q 1 : (Module.End K (Laurent K 0))ˣ).val (mon ![(k : ℤ)]) =
      ((q ^ (-(k : ℤ)) : Kˣ) : K) • mon ![(k : ℤ)] := by
    rw [shiftUnit_apply, shift_mon, show rotate 0 ![(k : ℤ)] = ![(k : ℤ)] from
      funext fun j => by fin_cases j; rfl]
    simp [shiftScalar]
  have h' := inv_eigen h
  simp only [macdonaldOperator_yInv, pow_zero, Units.val_one, one_smul, zero_add,
    Finset.sum_range_one, y, Words.down, mul_one]
  rw [← hp, ← map_inv] at h'
  refine h'.trans ?_
  simp

/-- `X_1` alone is not symmetric, so it is no Macdonald polynomial. -/
theorem not_isMacdonald_X1 (q v : Kˣ) (μ : YoungDiagram) :
    ¬ IsMacdonaldPolynomial q v μ (mon ![1, 0] : Laurent K 1) := by
  intro h
  have h' := h.symmetric 0
  rw [simpleSwap_mon] at h'
  have h'' := congrFun (AddMonoidAlgebra.single_left_injective one_ne_zero h') 0
  simp [swapExponent] at h''

/-- The eigenvalue of `P_(1)` in two variables is `q t + 1`, not `q + t`. -/
theorem eigenvalue_box (q v : Kˣ) :
    macdonaldEigenvalue 1 q v box = (q : K) * (v : K) ^ 2 + 1 := by
  simp [macdonaldEigenvalue, box_rowLen, Fin.sum_univ_two]

/-- `1` is not the Macdonald polynomial of `(1)`. -/
theorem not_isMacdonald_one (q v : Kˣ) : ¬ IsMacdonaldPolynomial q v box (1 : Laurent K 1) := by
  intro h
  have h' := h.monic
  have h0 : partitionExponent 1 box 0 = 1 := by simp [partitionExponent, box_rowLen]
  have hne : partitionExponent 1 box ≠ 0 := fun e => by simp [e] at h0
  simp [AddMonoidAlgebra.one_def, hne] at h'

/-- The partition `(1, 1)`. -/
def twoRows : YoungDiagram :=
  YoungDiagram.ofRowLens [1, 1] (by simp [List.sortedGE_iff_pairwise])

/-- In one variable there is no Macdonald polynomial of `(1, 1)`, although `X` has its degree. -/
theorem not_isMacdonald_twoRows (q v : Kˣ) :
    ¬ IsMacdonaldPolynomial q v twoRows (mon ![1] : Laurent K 0) := by
  intro h
  have hm : (1, 0) ∈ twoRows := YoungDiagram.mem_ofRowLens.2 ⟨by simp, by simp⟩
  have h1 := YoungDiagram.mem_iff_lt_colLen.1 hm
  have h2 := h.length_le
  omega

/-- The partition `(2)`. -/
def twoBox : YoungDiagram := YoungDiagram.ofRowLens [2] (by simp [List.sortedGE_iff_pairwise])

/-- The rows of the partition `(2)`. -/
theorem twoBox_rowLen (j : ℕ) : twoBox.rowLen j = if j = 0 then 2 else 0 := by
  split_ifs with h
  · subst h
    exact YoungDiagram.rowLen_ofRowLens ⟨0, by simp⟩
  · by_contra h'
    have hm : (j, 0) ∈ twoBox := YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h')
    obtain ⟨hj, -⟩ := YoungDiagram.mem_ofRowLens.1 hm
    simp at hj
    omega

/-- The Demazure–Lusztig operator on the monomials of degree `2` in two variables. -/
theorem demazureLusztig_degree_two (v : Kˣ) :
    demazureLusztig v (0 : Fin 1) (mon ![2, 0] : Laurent K 1) =
        (↑v⁻¹ : K) • mon ![0, 2] - ((v : K) - ↑v⁻¹) • mon ![1, 1] ∧
      demazureLusztig v (0 : Fin 1) (mon ![0, 2] : Laurent K 1) =
        (v : K) • mon ![2, 0] + ((v : K) - ↑v⁻¹) • (mon ![1, 1] + mon ![0, 2]) ∧
      demazureLusztig v (0 : Fin 1) (mon ![1, 1] : Laurent K 1) = (v : K) • mon ![1, 1] := by
  have hz : root (0 : Fin 1) = ![1, -1] := by funext j; fin_cases j <;> simp [root, eps]
  have sw : ∀ a b : ℤ, simpleSwap (0 : Fin 1) (mon ![a, b] : Laurent K 1) = mon ![b, a] :=
    fun a b => by
      rw [simpleSwap_mon]; congr 1; funext j; fin_cases j <;> simp [swapExponent]
  have m : ∀ a, (mon (root (0 : Fin 1)) * mon a : Laurent K 1) = mon ![a 0 + 1, a 1 - 1] :=
    fun a => by
      rw [mon_mul, hz]; congr 1; funext j; fin_cases j <;> simp [add_comm, sub_eq_add_neg]
  refine ⟨?_, ?_, ?_⟩
  all_goals
    refine mul_left_cancel₀ (mon_sub_one_ne_zero (K := K) (root_ne_zero 0)) ?_
    rw [demazureLusztig_spec]
    simp only [sw, sub_mul, one_mul, mul_add, mul_sub, mul_smul_comm, m, smul_sub, smul_add]
    simp <;> module

/-- Macdonald's operator on a symmetric polynomial of degree `2` in two variables. -/
theorem macdonaldOperator_degree_two (q v : Kˣ) (a : K) :
    macdonaldOperator 1 q v (mon ![2, 0] + mon ![0, 2] + a • mon ![1, 1] : Laurent K 1) =
      ((q : K) ^ 2 * (v : K) ^ 2 + 1) • (mon ![2, 0] + mon ![0, 2]) +
        (((v : K) ^ 2 - 1) * ((q : K) ^ 2 - 1) + a * q * ((v : K) ^ 2 + 1)) • mon ![1, 1] := by
  obtain ⟨hT1, hT2, hT3⟩ := demazureLusztig_degree_two v
  have hvv : (v : K) * (↑v⁻¹ : K) = 1 := v.mul_inv
  obtain ⟨T, hT⟩ : ∃ T, T = heckeUnit (K := K) (n := 1) v 0 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = shiftUnit (K := K) (n := 1) q 1 := ⟨_, rfl⟩
  have T1 : T.val (mon ![2, 0]) =
      (↑v⁻¹ : K) • mon ![0, 2] - ((v : K) - ↑v⁻¹) • mon ![1, 1] := by
    rw [hT, heckeUnit_apply v Nat.one_pos]; exact hT1
  have T2 : T.val (mon ![0, 2]) =
      (v : K) • mon ![2, 0] + ((v : K) - ↑v⁻¹) • (mon ![1, 1] + mon ![0, 2]) := by
    rw [hT, heckeUnit_apply v Nat.one_pos]; exact hT2
  have T3 : T.val (mon ![1, 1]) = (v : K) • mon ![1, 1] := by
    rw [hT, heckeUnit_apply v Nat.one_pos]; exact hT3
  have hU : ∀ f g, T.val f = g → (↑T⁻¹ : Module.End K (Laurent K 1)) g = f := fun f g h => by
    rw [← h, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]
  have U3 : (↑T⁻¹ : Module.End K (Laurent K 1)) (mon ![1, 1]) =
      (↑v⁻¹ : K) • mon ![1, 1] := by
    refine hU _ _ ?_
    rw [map_smul, T3, smul_smul, mul_comm, hvv, one_smul]
  have U2 : (↑T⁻¹ : Module.End K (Laurent K 1)) (mon ![0, 2]) =
      (v : K) • mon ![2, 0] + ((v : K) - ↑v⁻¹) • mon ![1, 1] := by
    refine hU _ _ ?_
    rw [map_add, map_smul, map_smul, T1, T3]
    match_scalars <;> field_simp; ring
  have U1 : (↑T⁻¹ : Module.End K (Laurent K 1)) (mon ![2, 0]) =
      (↑v⁻¹ : K) • mon ![0, 2] - ((v : K) - ↑v⁻¹) • (mon ![1, 1] + mon ![2, 0]) := by
    refine hU _ _ ?_
    rw [map_sub, map_smul, map_smul, map_add, T1, T2, T3]
    match_scalars <;> field_simp <;> ring
  have hP' : ∀ b c : ℕ, (↑P⁻¹ : Module.End K (Laurent K 1)) (mon ![(b : ℤ), (c : ℤ)]) =
      ((q ^ b : Kˣ) : K) • mon ![(c : ℤ), (b : ℤ)] := fun b c => by
    have hs : P.val (mon ![(c : ℤ), (b : ℤ)]) =
        ((q ^ b : Kˣ)⁻¹ : Kˣ).val • mon ![(b : ℤ), (c : ℤ)] := by
      rw [hP, shiftUnit_apply, shift_mon,
        show rotate 1 ![(c : ℤ), (b : ℤ)] = ![(b : ℤ), (c : ℤ)] from
          funext fun j => by fin_cases j <;> rfl]
      simp [shiftScalar]
    have h := congrArg (↑P⁻¹ : Module.End K (Laurent K 1)) hs
    rw [← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply, map_smul] at h
    conv_rhs => rw [h, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  have R1 : (↑P⁻¹ : Module.End K (Laurent K 1)) (mon ![2, 0]) =
      ((q : K) ^ 2) • mon ![0, 2] := by simpa using hP' 2 0
  have R2 : (↑P⁻¹ : Module.End K (Laurent K 1)) (mon ![0, 2]) = mon ![2, 0] := by
    simpa using hP' 0 2
  have R3 : (↑P⁻¹ : Module.End K (Laurent K 1)) (mon ![1, 1]) = (q : K) • mon ![1, 1] := by
    simpa using hP' 1 1
  have e0 := y_zero_inv_apply q v
  have e1 := y_one_inv_apply q v
  simp only [← hT, ← hP] at e0 e1
  simp only [macdonaldOperator_yInv, LinearMap.smul_apply, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, LinearMap.add_apply, map_add, map_sub, map_smul, smul_add,
    e1, e0, R1, R2, R3, U1, U2, U3, T1, T2, T3]
  simp
  match_scalars <;> field_simp <;> ring

/-- The eigenvalue of `P_(2)` in two variables is `q² t + 1`. -/
theorem eigenvalue_twoBox (q v : Kˣ) :
    macdonaldEigenvalue 1 q v twoBox = (q : K) ^ 2 * (v : K) ^ 2 + 1 := by
  simp [macdonaldEigenvalue, twoBox_rowLen, Fin.sum_univ_two]

/-- `P_(2) = X_1² + X_2² + (1 + q)(1 - t)/(1 - q t) X_1 X_2` in two variables. -/
theorem isMacdonald_two_two_variables (q v : Kˣ) (h : 1 - (q : K) * (v : K) ^ 2 ≠ 0)
    (hq : (q : K) ≠ 1) :
    IsMacdonaldPolynomial q v twoBox (mon ![2, 0] + mon ![0, 2] +
      ((1 + (q : K)) * (1 - (v : K) ^ 2) / (1 - (q : K) * (v : K) ^ 2)) • mon ![1, 1] :
        Laurent K 1) := by
  refine ⟨?_, fun ν _ hd hev => funext fun k => ?_, fun i => ?_, ?_, fun a ha => ?_,
    ?_⟩
  · by_contra h'
    have hm : (2, 0) ∈ twoBox := YoungDiagram.mem_iff_lt_colLen.2 (by omega)
    rw [YoungDiagram.mem_iff_lt_rowLen, twoBox_rowLen] at hm
    simp at hm
  · have hk := hd.1 {k}
    have ht := hd.2
    have hm := ν.rowLen_anti 0 1 zero_le_one
    simp [Fin.sum_univ_two, partialSum, partitionExponent, twoBox_rowLen] at hk ht
    by_cases h0 : ν.rowLen 0 = 2
    · fin_cases k <;> simp [partitionExponent, twoBox_rowLen] at hk ⊢ <;> omega
    · have h1 : ν.rowLen 0 = 1 ∧ ν.rowLen 1 = 1 := by
        have := hd.1 {0}
        simp [partialSum, partitionExponent, twoBox_rowLen] at this
        omega
      rw [eigenvalue_twoBox] at hev
      simp [macdonaldEigenvalue, Fin.sum_univ_two, h1.1, h1.2] at hev
      refine absurd ?_ (mul_ne_zero (sub_ne_zero.2 hq) h)
      linear_combination hev
  · obtain rfl := Subsingleton.elim i 0
    rw [map_add, map_add, map_smul, simpleSwap_mon, simpleSwap_mon, simpleSwap_mon,
      add_comm (mon (swapExponent (0 : Fin 1) ![2, 0]))]
    congr 2 <;> congr 1
    all_goals funext j; fin_cases j <;> simp [swapExponent]
  · rw [show partitionExponent 1 twoBox = ![2, 0] from funext fun j => by
      fin_cases j <;> simp [partitionExponent, twoBox_rowLen]]
    simp [mon]
  · have : a = ![2, 0] ∨ a = ![0, 2] ∨ a = ![1, 1] := by
      by_contra h'
      simp only [not_or] at h'
      simp [mon, Ne.symm h'.1, Ne.symm h'.2.1, Ne.symm h'.2.2] at ha
    rcases this with rfl | rfl | rfl <;>
    · refine ⟨fun j => by fin_cases j <;> simp, fun s => ?_, ?_⟩
      · have h4 : ∀ s : Finset (Fin 2), s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = Finset.univ := by decide
        rcases h4 s with rfl | rfl | rfl | rfl <;>
          simp [partialSum, twoBox_rowLen]
      · simp [partialSum, twoBox_rowLen, Fin.sum_univ_two]
  · rw [macdonaldOperator_degree_two, eigenvalue_twoBox]
    have ha := div_mul_cancel₀ ((1 + (q : K)) * (1 - (v : K) ^ 2)) h
    generalize (1 + (q : K)) * (1 - (v : K) ^ 2) / (1 - (q : K) * (v : K) ^ 2) = a at ha ⊢
    match_scalars
    · ring
    · ring
    · linear_combination ((q : K) - 1) * ha

/-- `X_1² + X_2²` is not `P_(2)` unless `t = 1` or `q² = 1`: `X_1 X_2` is missing. -/
theorem not_isMacdonald_sum_sq (q v : Kˣ) (hv : (v : K) ^ 2 ≠ 1) (hq : (q : K) ^ 2 ≠ 1) :
    ¬ IsMacdonaldPolynomial q v twoBox (mon ![2, 0] + mon ![0, 2] : Laurent K 1) := by
  intro h
  have h' := h.eigen
  rw [← add_zero (mon ![2, 0] + mon ![0, 2] : Laurent K 1),
    ← zero_smul K (mon ![1, 1] : Laurent K 1), macdonaldOperator_degree_two] at h'
  have h'' := congrArg (fun P : Laurent K 1 => P.coeff ![1, 1]) h'
  simp [mon, sub_eq_zero, hv, hq] at h''

/-- The partition `(2, 1, 1)`. -/
def twoOneOne : YoungDiagram :=
  YoungDiagram.ofRowLens [2, 1, 1] (by simp [List.sortedGE_iff_pairwise])

/-- In three variables the exponents dominated by `(2, 1, 1)` are its rearrangements: `(2, 2, 0)`
has the same total and no part above `2`, but two of its parts add up to more than `3`. -/
theorem isDominated_twoOneOne_iff (a : Exponent 2) :
    IsDominated a twoOneOne ↔ (∀ j, 1 ≤ a j) ∧ a 0 + a 1 + a 2 = 4 := by
  have l0 : twoOneOne.rowLen 0 = 2 := YoungDiagram.rowLen_ofRowLens ⟨0, by simp⟩
  have l1 : twoOneOne.rowLen 1 = 1 := YoungDiagram.rowLen_ofRowLens ⟨1, by simp⟩
  have l2 : twoOneOne.rowLen 2 = 1 := YoungDiagram.rowLen_ofRowLens ⟨2, by simp⟩
  have total : partialSum twoOneOne 3 = 4 := by
    simp [partialSum, Finset.sum_range_succ, l0, l1, l2]
  constructor
  · rintro ⟨hs, ht⟩
    rw [Fin.sum_univ_three, total] at ht
    have h01 := hs {0, 1}
    have h02 := hs {0, 2}
    have h12 := hs {1, 2}
    simp [partialSum, Finset.sum_range_succ, l0, l1] at h01 h02 h12
    exact ⟨fun j => by fin_cases j <;> simp <;> omega, ht⟩
  · rintro ⟨hj, ht⟩
    refine ⟨fun s => ?_, by rwa [Fin.sum_univ_three, total]⟩
    have h0 := hj 0
    have h1 := hj 1
    have h2 := hj 2
    have h8 : ∀ s : Finset (Fin 3), s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {0, 1} ∨
        s = {0, 2} ∨ s = {1, 2} ∨ s = {0, 1, 2} := by decide
    rcases h8 s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [partialSum, Finset.sum_range_succ, l0, l1, l2] <;> omega

/-- At `q = 1` the eigenvalues of `(2)` and `(1, 1)` agree, so there is no `P_(2)`: a combination
of the monomial symmetric polynomials is not taken for one. -/
theorem not_isMacdonald_twoBox_degenerate (v : Kˣ) (P : Laurent K 1) :
    ¬ IsMacdonaldPolynomial 1 v twoBox P := by
  intro h
  have hm : ∀ j, j < 2 → twoRows.rowLen j = 1 := fun j hj => by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact YoungDiagram.rowLen_ofRowLens ⟨0, by simp⟩
    · exact YoungDiagram.rowLen_ofRowLens ⟨1, by simp⟩
  have hl : twoRows.colLen 0 ≤ 2 := by
    by_contra hc
    obtain ⟨hj, -⟩ := YoungDiagram.mem_ofRowLens.1
      (YoungDiagram.mem_iff_lt_colLen.2 (show 2 < twoRows.colLen 0 by omega) : (2, 0) ∈ twoRows)
    simp at hj
  have hd : IsDominated (partitionExponent 1 twoRows) twoBox := by
    refine ⟨fun s => ?_, ?_⟩
    · have h4 : ∀ s : Finset (Fin 2), s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = Finset.univ := by decide
      rcases h4 s with rfl | rfl | rfl | rfl <;>
        simp [partialSum, partitionExponent, twoBox_rowLen, hm]
    · simp [partialSum, partitionExponent, Fin.sum_univ_two, twoBox_rowLen,
        hm]
  have he : macdonaldEigenvalue 1 1 v twoRows = macdonaldEigenvalue 1 1 v twoBox := by
    simp [macdonaldEigenvalue, Fin.sum_univ_two, twoBox_rowLen]
  have h2 := congrFun (h.generic twoRows hl hd he) 0
  simp [partitionExponent, twoBox_rowLen, hm] at h2

/-- In every rank the operator keeps symmetric polynomials symmetric. -/
theorem macdonaldOperator_symmetric (q v : Kˣ) {f : Laurent K n}
    (hf : ∀ i, simpleSwap i f = f) (i : Fin n) :
    simpleSwap i (macdonaldOperator n q v f) = macdonaldOperator n q v f :=
  simpleSwap_macdonaldOperator hf i

/-- On symmetric polynomials `δ_1 = ∑_j ∏_(l ≠ j) (t X_j - X_l) / (X_j - X_l) ∂_j`. -/
theorem macdonaldOperator_difference (q v : Kˣ) {f : Laurent K n}
    (hf : ∀ i, simpleSwap i f = f) :
    incl K n (macdonaldOperator n q v f) =
      ∑ j : Fin (n + 1), (∏ l ∈ Finset.univ.erase j,
        (const ((v : K) ^ 2) * rationalVar K n j - rationalVar K n l) /
          (rationalVar K n j - rationalVar K n l)) * incl K n (scaleCoord q j f) :=
  incl_macdonaldOperator hf

/-- In three variables `X_1 + X_2 + X_3` has the eigenvalue `q t² + t + 1`. -/
theorem macdonaldOperator_three_variables (q v : Kˣ) :
    macdonaldOperator 2 q v
        (mon ![1, 0, 0] + mon ![0, 1, 0] + mon ![0, 0, 1] : Laurent K 2) =
      ((q : K) * (v : K) ^ 4 + (v : K) ^ 2 + 1) •
        (mon ![1, 0, 0] + mon ![0, 1, 0] + mon ![0, 0, 1]) := by
  have hs : (mon ![1, 0, 0] + mon ![0, 1, 0] + mon ![0, 0, 1] : Laurent K 2) =
      variableSum K 2 := by
    rw [variableSum]
    refine Eq.trans ?_ (Fin.sum_univ_three _).symm
    congr 3 <;> funext j <;> fin_cases j <;> simp [eps]
  rw [hs, macdonaldOperator_variableSum q v box (by simp [box_rowLen])
    fun j hj => by simp [box_rowLen, hj.ne']]
  congr 1
  simp [macdonaldEigenvalue, box_rowLen, Fin.sum_univ_three]

/-- The defining properties fix `P_λ` wherever it exists, also for dependent `q` and `t`: two
polynomials with them are equal. -/
theorem isMacdonaldPolynomial_unique {q v : Kˣ} {μ : YoungDiagram} {P P' : Laurent K n}
    (hP : IsMacdonaldPolynomial q v μ P) (hP' : IsMacdonaldPolynomial q v μ P') : P = P' := by
  classical
  by_contra hne
  have hf : ∀ i, simpleSwap i (P - P') = P - P' := fun i => by
    rw [map_sub, hP.symmetric, hP'.symmetric]
  have he : macdonaldOperator n q v (P - P') = macdonaldEigenvalue n q v μ • (P - P') := by
    rw [map_sub, hP.eigen, hP'.eigen, smul_sub]
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (P - P').coeff.support (potential 0)
    (Finsupp.support_nonempty_iff.2 fun h => hne (sub_eq_zero.1 (AddMonoidAlgebra.ext h)))
  have ha' := Finsupp.mem_support_iff.1 ha
  have heig := eigenvalue_of_extreme hf he ha' fun c hc => hmax c (Finsupp.mem_support_iff.2 hc)
  have htri : (∀ j, 0 ≤ a j) ∧ IsDominated a μ := by
    by_cases h : P.coeff a = 0
    · exact hP'.triangular a fun h' => ha' (by simp [h, h'])
    · exact hP.triangular a h
  obtain ⟨ν, σ, hl, hν, -⟩ := exists_partitionExponent_eq_comp htri.1
  have hd : IsDominated (partitionExponent n ν) μ := by
    rw [hν]
    refine ⟨fun s => ?_, (Equiv.sum_comp σ a).trans htri.2.2⟩
    have := htri.2.1 (s.map σ.toEmbedding)
    rwa [Finset.sum_map, Finset.card_map] at this
  have hsort : partitionExponent n ν ∘ Fin.revPerm = a ∘ Tuple.sort a := by
    have hm : Monotone (a ∘ (Fin.revPerm.trans σ)) := fun i j hij => by
      have := congrFun hν
      simp only [Function.comp_apply, Equiv.trans_apply] at this ⊢
      rw [← this, ← this]
      exact Int.ofNat_le.2 (ν.rowLen_anti _ _ (Fin.rev_le_rev.2 hij))
    rw [hν]
    exact Tuple.comp_sort_eq_comp_iff_monotone.2 hm
  have hνμ := hP.generic ν hl hd (by rw [macdonaldEigenvalue_eq, heig, hsort])
  refine ha' ?_
  rw [← coeff_comp_perm hf a σ, ← hν, hνμ]
  simp [hP.monic, hP'.monic]

end DAHA.TypeA.MacdonaldSanity
