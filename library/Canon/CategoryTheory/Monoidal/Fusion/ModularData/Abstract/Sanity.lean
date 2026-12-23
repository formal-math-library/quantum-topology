import Canon.CategoryTheory.Monoidal.Fusion.ModularData.Abstract
import Canon.CategoryTheory.Monoidal.Fusion.ModularData.Abstract.Widening.Agreement
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

namespace ModularDataAbstractSanity

open Matrix Complex ModularDataAbstractAgreement

section LabelSets

/-- The semion label set: two labels `0` (the vacuum) and `1` (the semion `s`), with the identity
as involution. -/
def semionLabels : LabelSet (Fin 2) := ⟨0, id, fun _ => rfl, rfl⟩

/-- The label set of `ℤ/3`: the labels are the residues, `0` is distinguished and the involution
is negation, which exchanges `1` and `2`. -/
def cyclicLabels : LabelSet (ZMod 3) := ⟨0, Neg.neg, neg_neg, neg_zero⟩

/-- Example: both semion labels are self-dual. -/
theorem semionLabels_isSelfDual (i : Fin 2) : semionLabels.IsSelfDual i := rfl

/-- Example and non-example: in the label set of `ℤ/3` the label `0` is self-dual and the label
`1` is not, its dual being `2`. -/
theorem cyclicLabels_isSelfDual :
    cyclicLabels.IsSelfDual 0 ∧ ¬cyclicLabels.IsSelfDual 1 ∧ cyclicLabels.dual 1 = 2 := by
  refine ⟨rfl, ?_, rfl⟩
  unfold LabelSet.IsSelfDual cyclicLabels
  decide

/-- Non-example: a label set has a distinguished label, so there is none on an empty type (no
label set has rank `0`). -/
theorem isEmpty_labelSet (L : Type) [Finite L] [IsEmpty L] : IsEmpty (LabelSet L) :=
  ⟨fun Λ => isEmptyElim Λ.unit⟩

/-- Property: the distinguished label of a label set is self-dual. -/
theorem isSelfDual_unit {L : Type} [Finite L] (Λ : LabelSet L) : Λ.IsSelfDual Λ.unit :=
  Λ.dual_unit

/-- Property: the involution of a label set is a bijection of the labels, equal to its inverse. -/
theorem dual_bijective {L : Type} [Finite L] (Λ : LabelSet L) :
    Function.Bijective Λ.dual ∧ ∀ i, Λ.dual (Λ.dual i) = i :=
  ⟨Λ.dual_involutive.bijective, Λ.dual_involutive⟩

/-- Property: a label set of rank two has only self-dual labels: the involution fixes the
distinguished label, hence also the other one. -/
theorem isSelfDual_of_fin_two (Λ : LabelSet (Fin 2)) (i : Fin 2) : Λ.IsSelfDual i := by
  have h0 := Λ.dual_unit
  have hinj := Λ.dual_involutive.injective
  unfold LabelSet.IsSelfDual
  by_cases hi : i = Λ.unit
  · rw [hi, h0]
  · by_contra h
    have h1 : Λ.dual i = Λ.unit := by
      generalize Λ.dual i = a at h ⊢
      generalize Λ.unit = b at hi ⊢
      omega
    exact hi (hinj (h1.trans h0.symm))

/-- Value: the charge conjugation matrix of the semion label set is the identity matrix. -/
theorem chargeConjugation_semionLabels : semionLabels.chargeConjugation ℂ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LabelSet.chargeConjugation, semionLabels]

/-- Value: for `ℤ/3` the charge conjugation matrix is the permutation matrix of negation: its
entries at `(1, 2)`, `(2, 1)` and `(0, 0)` are `1`, and those at `(1, 1)` and `(0, 1)` are `0`. -/
theorem chargeConjugation_cyclicLabels :
    cyclicLabels.chargeConjugation ℤ 1 2 = 1 ∧ cyclicLabels.chargeConjugation ℤ 2 1 = 1 ∧
      cyclicLabels.chargeConjugation ℤ 0 0 = 1 ∧ cyclicLabels.chargeConjugation ℤ 1 1 = 0 ∧
        cyclicLabels.chargeConjugation ℤ 0 1 = 0 := by
  simp only [LabelSet.chargeConjugation, cyclicLabels, of_apply]
  decide

/-- Property: the charge conjugation matrix is an involution, `C² = 1`. -/
theorem chargeConjugation_mul_self {L : Type} [Fintype L] [DecidableEq L] (Λ : LabelSet L) :
    Λ.chargeConjugation ℤ * Λ.chargeConjugation ℤ = 1 := by
  ext i k
  simp only [mul_apply, LabelSet.chargeConjugation, of_apply, one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (Λ.dual k)]
  · simp only [if_true]
    by_cases h : i = k
    · simp [h, Λ.dual_involutive k]
    · rw [if_neg h, if_neg]
      rw [Λ.dual_involutive k]; exact h
  · intro j _ hj
    rw [if_neg hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Property: the charge conjugation matrix is the identity exactly when every label is
self-dual. -/
theorem chargeConjugation_eq_one_iff {L : Type} [Fintype L] [DecidableEq L] (Λ : LabelSet L) :
    Λ.chargeConjugation ℤ = 1 ↔ ∀ i, Λ.IsSelfDual i := by
  constructor
  · intro h i
    have hi := congrFun (congrFun h (Λ.dual i)) i
    simp only [LabelSet.chargeConjugation, of_apply, if_true, one_apply] at hi
    by_contra hne
    rw [if_neg (show ¬Λ.dual i = i from hne)] at hi
    exact one_ne_zero hi
  · intro h
    ext i j
    simp only [LabelSet.chargeConjugation, of_apply, one_apply, show Λ.dual j = j from h j]

end LabelSets

section FusionRules

/-- `√2` as a complex number. -/
def rootTwo : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

/-- `√2 · √2 = 2` in `ℂ`. -/
theorem rootTwo_mul_self : rootTwo * rootTwo = 2 := by
  rw [rootTwo, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- `√2 ≠ 0` in `ℂ`. -/
theorem rootTwo_ne_zero : rootTwo ≠ 0 := by
  intro h
  have := rootTwo_mul_self
  rw [h] at this
  norm_num at this

/-- `√2` is fixed by complex conjugation. -/
theorem star_rootTwo : star rootTwo = rootTwo := Complex.conj_ofReal _

/-- The matrix `[[1, 1], [1, -1]]`. -/
def hadamard : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]

/-- The square of `[[1, 1], [1, -1]]` is twice the identity. -/
theorem hadamard_mul_self : hadamard * hadamard = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hadamard, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- `[[1, 1], [1, -1]]` is its own conjugate transpose. -/
theorem star_hadamard : star hadamard = hadamard := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hadamard, Matrix.star_apply]

/-- The squares of the first column of `[[1, 1], [1, -1]]` add up to `2`. -/
theorem sum_hadamard_sq : (∑ i, hadamard i 0 ^ 2) = 2 := by
  simp [hadamard, Fin.sum_univ_two]; norm_num

/-- The semion fusion rule: labels `0, 1` with `1 ⊗ 1 = 0`, so `N₀ = 1`, `N₁ = [[0, 1], [1, 0]]`,
and `S̃ = [[1, 1], [1, -1]]`. -/
def semionRule : ModularFusionRule semionLabels where
  N := ![1, !![0, 1; 1, 0]]
  sTilde := hadamard
  sTilde_unit_unit := rfl
  sTilde_dual i j := by
    fin_cases i <;> fin_cases j <;> simp [hadamard, semionLabels]
  sTilde_ne_zero i := by
    fin_cases i <;> simp [hadamard, semionLabels]
  isSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hadamard]
  unitary := by
    have h2 : ((Real.sqrt (∑ i, hadamard i semionLabels.unit ^ 2).re : ℝ) : ℂ) = rootTwo := by
      show ((Real.sqrt (∑ i, hadamard i 0 ^ 2).re : ℝ) : ℂ) = rootTwo
      rw [sum_hadamard_sq]; simp [rootTwo]
    rw [h2, Matrix.mem_unitaryGroup_iff, star_smul, star_hadamard, star_inv₀, star_rootTwo,
      Matrix.smul_mul, Matrix.mul_smul, hadamard_mul_self, smul_smul, smul_smul]
    have : rootTwo⁻¹ * rootTwo⁻¹ * 2 = 1 := by
      rw [← mul_inv, rootTwo_mul_self]; norm_num
    rw [this, one_smul]
  verlinde i := by
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [hadamard, semionLabels, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]

/-- Value: in the semion rule the fusion matrix of the semion squares to the identity
(`s ⊗ s = 1`), and the fusion matrix of the vacuum is the identity. -/
theorem semionRule_N : semionRule.N 1 * semionRule.N 1 = 1 ∧ semionRule.N 0 = 1 := by
  refine ⟨?_, rfl⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [semionRule, Matrix.mul_apply, Fin.sum_univ_two]

/-- Value: both labels of the semion rule have quantum dimension `1`, its global quantum
dimension is `2` and its total quantum order is `√2`. -/
theorem semionRule_quantumDim :
    (∀ i, semionRule.quantumDim i = 1) ∧ semionRule.globalQuantumDim = 2 ∧
      semionRule.totalQuantumOrder = Real.sqrt 2 := by
  have h1 : ∀ i, semionRule.quantumDim i = 1 := by
    intro i
    fin_cases i <;> simp [ModularFusionRule.quantumDim, semionRule, hadamard, semionLabels]
  have h2 : semionRule.globalQuantumDim = 2 := by
    simp only [ModularFusionRule.globalQuantumDim, h1, Fin.sum_univ_two]; norm_num
  refine ⟨h1, h2, ?_⟩
  rw [ModularFusionRule.totalQuantumOrder, h2]
  norm_num

/-- Non-example: no modular fusion rule on two labels has the all-ones matrix as `S̃`, whose
multiples are never unitary: the rows would have to be orthogonal. -/
theorem not_exists_sTilde_ones :
    ¬∃ F : ModularFusionRule semionLabels, F.sTilde = Matrix.of fun _ _ => 1 := by
  rintro ⟨F, hF⟩
  have hU := Matrix.mem_unitaryGroup_iff.mp F.unitary
  rw [hF] at hU
  have h00 := congrFun (congrFun hU 0) 0
  have h01 := congrFun (congrFun hU 0) 1
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.smul_apply, Matrix.of_apply,
    Fin.sum_univ_two, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.smul_apply, Matrix.of_apply,
    Fin.sum_univ_two, smul_eq_mul, mul_one] at h01
  rw [Matrix.one_apply_ne (by decide)] at h01
  rw [h01] at h00
  exact zero_ne_one h00

/-- Property: the distinguished label of a modular fusion rule has quantum dimension `1`. -/
theorem quantumDim_unit {L : Type} [Fintype L] [DecidableEq L] {Λ : LabelSet L}
    (F : ModularFusionRule Λ) : F.quantumDim Λ.unit = 1 :=
  F.sTilde_unit_unit

/-- Property: quantum dimensions are real and nonzero. -/
theorem quantumDim_im_ne_zero {L : Type} [Fintype L] [DecidableEq L] {Λ : LabelSet L}
    (F : ModularFusionRule Λ) (i : L) : (F.quantumDim i).im = 0 ∧ F.quantumDim i ≠ 0 := by
  refine ⟨?_, F.sTilde_ne_zero i⟩
  have h := F.sTilde_dual i Λ.unit
  rw [Λ.dual_unit] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-- Property: the total quantum order `D` is at least `1`, so it is nonzero, and `D²` is the
global quantum dimension `∑ dᵢ²`. -/
theorem totalQuantumOrder_sq {L : Type} [Fintype L] [DecidableEq L] {Λ : LabelSet L}
    (F : ModularFusionRule Λ) :
    1 ≤ F.totalQuantumOrder ∧ (F.totalQuantumOrder : ℂ) ^ 2 = ∑ i, F.quantumDim i ^ 2 := by
  refine ⟨?_, (totalQuantumOrder_cast_sq F).1⟩
  rw [ModularFusionRule.totalQuantumOrder, Real.one_le_sqrt]
  exact (globalQuantumDim_im_eq_zero_and_one_le_re F).2

/-- Property: with `D` the total quantum order, the matrix `S̃ / D` is unitary and symmetric. -/
theorem inv_totalQuantumOrder_smul_sTilde_mem {L : Type} [Fintype L] [DecidableEq L]
    {Λ : LabelSet L} (F : ModularFusionRule Λ) :
    (F.totalQuantumOrder : ℂ)⁻¹ • F.sTilde ∈ unitaryGroup L ℂ ∧
      ((F.totalQuantumOrder : ℂ)⁻¹ • F.sTilde).IsSymm :=
  (inv_totalQuantumOrder_smul_sTilde F).2

/-- Property: multiplying `S̃` by the charge conjugation matrix conjugates its entries,
`S̃ C = conj S̃`. -/
theorem sTilde_mul_chargeConjugation {L : Type} [Fintype L] [DecidableEq L] {Λ : LabelSet L}
    (F : ModularFusionRule Λ) : F.sTilde * Λ.chargeConjugation ℂ = F.sTilde.map star := by
  ext i j
  simp only [mul_apply, LabelSet.chargeConjugation, of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, map_apply]
  exact F.sTilde_dual i j

/-- Property: the fusion matrix of the distinguished label is the identity, `N₀ = 1`. -/
theorem N_unit {L : Type} [Fintype L] [DecidableEq L] {Λ : LabelSet L}
    (F : ModularFusionRule Λ) : F.N Λ.unit = 1 := by
  have hv := F.verlinde Λ.unit
  have hdiag : (diagonal fun a => F.sTilde Λ.unit a / F.sTilde Λ.unit a) =
      (1 : Matrix L L ℂ) := by
    rw [← diagonal_one]
    congr 1
    funext a
    have : F.sTilde Λ.unit a ≠ 0 := by
      rw [F.isSymm.apply a Λ.unit]
      exact F.sTilde_ne_zero a
    exact div_self this
  rw [hdiag, mul_one] at hv
  obtain ⟨hU, -⟩ := inv_totalQuantumOrder_smul_sTilde_mem F
  have hinv : F.sTilde *
      ((F.totalQuantumOrder : ℂ)⁻¹ • star ((F.totalQuantumOrder : ℂ)⁻¹ • F.sTilde)) = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hU
    rw [Matrix.smul_mul] at h
    rw [Matrix.mul_smul]
    exact h
  have h1 : (F.N Λ.unit).map ((↑) : ℚ → ℂ) = 1 := by
    have := congrArg
      (· * ((F.totalQuantumOrder : ℂ)⁻¹ • star ((F.totalQuantumOrder : ℂ)⁻¹ • F.sTilde))) hv
    simp only [Matrix.mul_assoc, hinv, mul_one] at this
    exact this
  ext i j
  have := congrFun (congrFun h1 i) j
  rw [map_apply, one_apply] at this
  rw [one_apply]
  split_ifs at this ⊢ with h <;> exact_mod_cast this

end FusionRules

section Symbols

/-- The diagonal matrix `diag(1, i)`. -/
def semionT : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, I]

/-- The cube of `[[1, 1], [1, -1]] · diag(1, i)` is `(2 + 2i)` times the identity. -/
theorem hadamard_semionT_cube :
    (hadamard * semionT) ^ 3 = (2 + 2 * I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h : hadamard * semionT = !![1, I; 1, -I] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamard, semionT, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h, pow_succ, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [I_sq] <;> ring

/-- The semion modular symbol: the semion fusion rule with `S = (1/√2) [[1, 1], [1, -1]]` and
`T = diag(1, i)`. -/
def semion : ModularSymbol semionLabels where
  toModularFusionRule := semionRule
  S := rootTwo⁻¹ • hadamard
  T := semionT
  sTilde_eq := by
    show hadamard = ((rootTwo⁻¹ • hadamard) 0 0)⁻¹ • rootTwo⁻¹ • hadamard
    have : ((rootTwo⁻¹ • hadamard) 0 0)⁻¹ = rootTwo := by simp [hadamard]
    rw [this, smul_smul, mul_inv_cancel₀ rootTwo_ne_zero, one_smul]
  N_nat i j k := by
    exact ⟨(![1, !![0, 1; 1, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℕ) i j k, by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [semionRule]⟩
  isDiag_T := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [semionT] at hij ⊢
  T_unit := rfl
  modular_rel := by
    show (rootTwo⁻¹ • hadamard * semionT) ^ 3 =
      ((∑ i, semionT i i * hadamard i 0 ^ 2) * (rootTwo⁻¹ • hadamard) 0 0) •
        (rootTwo⁻¹ • hadamard) ^ 2
    have h1 : (∑ i, semionT i i * hadamard i 0 ^ 2) = 1 + I := by
      simp [semionT, hadamard, Fin.sum_univ_two]
    have h2 : (rootTwo⁻¹ • hadamard) 0 0 = rootTwo⁻¹ := by simp [hadamard]
    have h3 : (rootTwo⁻¹ • hadamard) ^ 2 = 1 := by
      rw [pow_two, Matrix.smul_mul, Matrix.mul_smul, hadamard_mul_self, smul_smul, smul_smul,
        ← mul_inv, rootTwo_mul_self]
      norm_num
    rw [h1, h2, h3, Matrix.smul_mul, smul_pow, hadamard_semionT_cube, smul_smul]
    congr 1
    have hr := rootTwo_mul_self
    have hne := rootTwo_ne_zero
    field_simp
    linear_combination (-(1 : ℂ) - I) * hr
  S_sq := by
    rw [pow_two, Matrix.smul_mul, Matrix.mul_smul, hadamard_mul_self, smul_smul, smul_smul,
      ← mul_inv, rootTwo_mul_self]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LabelSet.chargeConjugation, semionLabels]
  norm_T i := by
    fin_cases i <;> simp [semionT]
  T_dual i := rfl

/-- Value: in the semion symbol `s₀₀ = 1/√2`, the inverse of the total quantum order. -/
theorem semion_S_unit_unit :
    semion.S 0 0 = ((semion.totalQuantumOrder : ℝ) : ℂ)⁻¹ := by
  show (rootTwo⁻¹ • hadamard) 0 0 = ((semionRule.totalQuantumOrder : ℝ) : ℂ)⁻¹
  rw [semionRule_quantumDim.2.2]
  simp [hadamard, rootTwo]

/-- Non-example: no modular symbol on two labels has trivial twists `T = 1`: the relation
`(ST)³ = (D₊ s₀₀) S²` would make `S` a scalar matrix, but its first column has no zero. -/
theorem not_exists_modularSymbol_T_one : ¬∃ M : ModularSymbol semionLabels, M.T = 1 := by
  rintro ⟨M, hT⟩
  have hrel := M.modular_rel
  have hS3 : M.S ^ 3 = M.S := by
    rw [pow_succ, M.S_sq, chargeConjugation_semionLabels, one_mul]
  rw [hT, mul_one, hS3, M.S_sq, chargeConjugation_semionLabels] at hrel
  have h10 : M.S 1 0 = 0 := by
    rw [hrel]; simp
  apply M.sTilde_ne_zero 1
  show M.sTilde 1 0 = 0
  rw [M.sTilde_eq, Matrix.smul_apply, h10, smul_zero]

/-- Property: in a modular symbol `S = s₀₀ • S̃` is symmetric and unitary, and `s₀₀` is `1/D` or
`-1/D` for the total quantum order `D`. -/
theorem modularSymbol_S {L : Type} [Fintype L] [DecidableEq L] {Λ : LabelSet L}
    (M : ModularSymbol Λ) :
    M.S.IsSymm ∧ M.S ∈ unitaryGroup L ℂ ∧
      (M.S Λ.unit Λ.unit = (M.totalQuantumOrder : ℂ)⁻¹ ∨
        M.S Λ.unit Λ.unit = -(M.totalQuantumOrder : ℂ)⁻¹) := by
  refine ⟨?_, ModularSymbol.S_mem_unitaryGroup M, ModularSymbol.S_unit_unit_eq M⟩
  rw [ModularSymbol.S_eq_smul_sTilde M]
  exact M.isSymm.smul _

/-- Value: the twists of the semion symbol are `θ₀ = 1` and `θ₁ = i`. -/
theorem twist_semion : semion.twist 0 = 1 ∧ semion.twist 1 = I := ⟨rfl, rfl⟩

/-- Example: some modular symbol on two labels has a label of twist `i`. -/
theorem exists_twist_eq_I :
    ∃ (Λ : LabelSet (Fin 2)) (M : ModularSymbol Λ) (i : Fin 2), M.twist i = I :=
  ⟨semionLabels, semion, 1, rfl⟩

/-- Property: the distinguished label has twist `1`. -/
theorem twist_unit {L : Type} [Fintype L] [DecidableEq L] {Λ : LabelSet L}
    (M : ModularSymbol Λ) : M.twist Λ.unit = 1 :=
  M.T_unit

/-- Property: every twist is a complex number of absolute value `1`, and a label and its dual
have the same twist. -/
theorem norm_twist {L : Type} [Fintype L] [DecidableEq L] {Λ : LabelSet L}
    (M : ModularSymbol Λ) (i : L) : ‖M.twist i‖ = 1 ∧ M.twist (Λ.dual i) = M.twist i :=
  ⟨M.norm_T i, M.T_dual i⟩

/-- Property: the matrix `T` of a modular symbol is the diagonal matrix of the twists. -/
theorem T_eq_diagonal_twist {L : Type} [Fintype L] [DecidableEq L] {Λ : LabelSet L}
    (M : ModularSymbol Λ) : M.T = Matrix.diagonal M.twist := by
  ext i j
  by_cases h : i = j
  · subst h
    rw [Matrix.diagonal_apply_eq]
    rfl
  · rw [Matrix.diagonal_apply_ne _ h]
    exact M.isDiag_T h

/-- Property: the relation `(ST)³ = (D₊ s₀₀) S²` of a modular symbol, with `D₊ = ∑ θᵢ dᵢ²`
written through the twists and the quantum dimensions. -/
theorem modular_rel_twist {L : Type} [Fintype L] [DecidableEq L] {Λ : LabelSet L}
    (M : ModularSymbol Λ) :
    (M.S * M.T) ^ 3 =
      ((∑ i, M.twist i * M.quantumDim i ^ 2) * M.S Λ.unit Λ.unit) • M.S ^ 2 :=
  M.modular_rel

end Symbols

end ModularDataAbstractSanity

end
