import Canon.AlgebraicGeometry.Group.Reductive.CompletelyReducible
import Canon.Algebra.Lie.TraceForm
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace CompletelyReducibleSanity

local notation "GL₂" => GL (Fin 2) ℂ
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- `cross v u = v₀ u₁ - v₁ u₀`, zero iff `u ∈ ℂ v` when `v ≠ 0`. -/
def cross (v u : Fin 2 → ℂ) : ℂ := v 0 * u 1 - v 1 * u 0

/-- The unit `2 ∈ ℂˣ`. -/
def two : ℂˣ := Units.mk0 2 two_ne_zero

/-- `SL₂(ℂ)` inside `GL₂(ℂ)`. -/
def SL2 : Subgroup GL₂ := (Matrix.GeneralLinearGroup.det : GL₂ →* ℂˣ).ker

/-- The diagonal torus of `GL₂(ℂ)`. -/
def torus : Subgroup GL₂ := (Units.map (diagonalRingHom (Fin 2) ℂ).toMonoidHom).range

/-- `u = [[1, 1], [0, 1]]`. -/
def ug : GL₂ := mkOfDetNeZero !![1, 1; 0, 1] (by simp [det_fin_two_of])
/-- `ℓ = [[1, 0], [1, 1]]`. -/
def lg : GL₂ := mkOfDetNeZero !![1, 0; 1, 1] (by simp [det_fin_two_of])
/-- `diag(2, 1)`. -/
def dg : GL₂ := mkOfDetNeZero !![2, 0; 0, 1] (by simp [det_fin_two_of])
/-- `[[2, 1], [1, 2]]`. -/
def sg : GL₂ := mkOfDetNeZero !![2, 1; 1, 2] (by norm_num [det_fin_two_of])
/-- `diag(i, -i)`. -/
def dI : GL₂ := mkOfDetNeZero !![Complex.I, 0; 0, -Complex.I] (by simp [det_fin_two_of])
/-- `[[0, 1], [-1, 0]]`. -/
def wR : GL₂ := mkOfDetNeZero !![0, 1; -1, 0] (by simp [det_fin_two_of])

/-- The cocharacter `t ↦ diag(t, t⁻¹)` of `GL₂`. -/
def stdCochar : Cocharacter (⊤ : Subgroup GL₂) := ⟨1, ![1, -1], fun _ => Subgroup.mem_top _⟩

lemma mem_SL2 {x : GL₂} : x ∈ SL2 ↔ (x : M₂).det = 1 := by
  rw [SL2, MonoidHom.mem_ker, Units.ext_iff, val_det_apply, Units.val_one]

lemma mulVec_two (A : M₂) (v : Fin 2 → ℂ) :
    A *ᵥ v = ![A 0 0 * v 0 + A 0 1 * v 1, A 1 0 * v 0 + A 1 1 * v 1] := by
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

lemma two_zpow_inj {a b : ℤ} (h : ((two ^ a : ℂˣ) : ℂ) = ((two ^ b : ℂˣ) : ℂ)) : a = b := by
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val] at h
  have h2 : ((two : ℂˣ) : ℂ) = ((2 : ℝ) : ℂ) := by simp [two]
  rw [h2, ← Complex.ofReal_zpow, ← Complex.ofReal_zpow, Complex.ofReal_inj] at h
  exact zpow_right_injective₀ (by norm_num) (by norm_num) h

lemma blockTriangular_fin_two_iff (M : M₂) (b : Fin 2 → ℤ) :
    M.BlockTriangular b ↔ (b 1 < b 0 → M 0 1 = 0) ∧ (b 0 < b 1 → M 1 0 = 0) := by
  refine ⟨fun h => ⟨fun hb => h hb, fun hb => h hb⟩, fun ⟨h01, h10⟩ i j hij => ?_⟩
  fin_cases i <;> fin_cases j
  · exact absurd hij (lt_irrefl _)
  · exact h01 hij
  · exact h10 hij
  · exact absurd hij (lt_irrefl _)

/-- `cross (g e₁) (x g e₁) = -det g · (g⁻¹ x g)₀₁`. -/
lemma cross_col_one (g : GL₂) (x : M₂) :
    cross (fun i => (g : M₂) i 1) (x *ᵥ fun i => (g : M₂) i 1) =
      -((g : M₂).det * (((g⁻¹ : GL₂) : M₂) * x * g) 0 1) := by
  have hY : (g : M₂) * (((g⁻¹ : GL₂) : M₂) * x * g) = x * g := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  set Y := ((g⁻¹ : GL₂) : M₂) * x * g
  have e01 := congrFun (congrFun hY 0) 1
  have e11 := congrFun (congrFun hY 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e01 e11
  rw [det_fin_two, cross, mulVec_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination -((g : M₂) 0 1) * e11 + (g : M₂) 1 1 * e01

/-- `cross (g e₀) (x g e₀) = det g · (g⁻¹ x g)₁₀`. -/
lemma cross_col_zero (g : GL₂) (x : M₂) :
    cross (fun i => (g : M₂) i 0) (x *ᵥ fun i => (g : M₂) i 0) =
      (g : M₂).det * (((g⁻¹ : GL₂) : M₂) * x * g) 1 0 := by
  have hY : (g : M₂) * (((g⁻¹ : GL₂) : M₂) * x * g) = x * g := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  set Y := ((g⁻¹ : GL₂) : M₂) * x * g
  have e00 := congrFun (congrFun hY 0) 0
  have e10 := congrFun (congrFun hY 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e00 e10
  rw [det_fin_two, cross, mulVec_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination -((g : M₂) 0 0) * e10 + (g : M₂) 1 0 * e00

/-- For weights `a₀ < a₁`, `P_λ` is the stabiliser of the line `ℂ g e₁`. -/
theorem mem_parabolic_of_lt {G : Subgroup GL₂} (c : Cocharacter G) (h : c.weight 0 < c.weight 1)
    (x : G) : x ∈ c.parabolic ↔
      cross (fun i => (c.conj : M₂) i 1) (((x : GL₂) : M₂) *ᵥ fun i => (c.conj : M₂) i 1) = 0 := by
  have hdet : (c.conj : M₂).det ≠ 0 := c.conj.det_ne_zero
  rw [Cocharacter.mem_parabolic, blockTriangular_fin_two_iff, cross_col_one]
  simp only [Pi.neg_apply, neg_lt_neg_iff, Units.val_mul]
  constructor
  · rintro ⟨h01, -⟩
    rw [h01 h, mul_zero, neg_zero]
  · intro hx
    refine ⟨fun _ => ?_, fun h' => absurd h (not_lt.2 h'.le)⟩
    simpa [hdet] using hx

/-- For weights `a₁ < a₀`, `P_λ` is the stabiliser of the line `ℂ g e₀`. -/
theorem mem_parabolic_of_gt {G : Subgroup GL₂} (c : Cocharacter G) (h : c.weight 1 < c.weight 0)
    (x : G) : x ∈ c.parabolic ↔
      cross (fun i => (c.conj : M₂) i 0) (((x : GL₂) : M₂) *ᵥ fun i => (c.conj : M₂) i 0) = 0 := by
  have hdet : (c.conj : M₂).det ≠ 0 := c.conj.det_ne_zero
  rw [Cocharacter.mem_parabolic, blockTriangular_fin_two_iff, cross_col_zero]
  simp only [Pi.neg_apply, neg_lt_neg_iff, Units.val_mul]
  constructor
  · rintro ⟨-, h10⟩
    rw [h10 h, mul_zero]
  · intro hx
    refine ⟨fun h' => absurd h (not_lt.2 h'.le), fun _ => ?_⟩
    simpa [hdet] using hx

/-- In `GL₂`, `P_λ` is everything or the stabiliser of a line. -/
theorem parabolic_cases {G : Subgroup GL₂} (c : Cocharacter G) :
    c.parabolic = ⊤ ∨ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      ∀ x : G, x ∈ c.parabolic ↔ cross v (((x : GL₂) : M₂) *ᵥ v) = 0 := by
  have hdet : (c.conj : M₂).det ≠ 0 := c.conj.det_ne_zero
  rcases lt_trichotomy (c.weight 0) (c.weight 1) with h | h | h
  · refine Or.inr ⟨_, fun hv => hdet ?_, mem_parabolic_of_lt c h⟩
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    simp only [Pi.zero_apply] at h0 h1
    simp [det_fin_two, h0, h1]
  · refine Or.inl (eq_top_iff.2 fun x _ => ?_)
    rw [Cocharacter.mem_parabolic, blockTriangular_fin_two_iff]
    simp [h]
  · refine Or.inr ⟨_, fun hv => hdet ?_, mem_parabolic_of_gt c h⟩
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    simp only [Pi.zero_apply] at h0 h1
    simp [det_fin_two, h0, h1]

/-- Every line `ℂ v` of `ℂ²` is the fixed line of a parabolic `P_λ` of any `G ⊇ SL₂`, with
`λ(t) = g diag(t⁻¹, t) g⁻¹` for `g = [w | v]`. -/
theorem exists_lineCochar {G : Subgroup GL₂} (hG : SL2 ≤ G) (w v : Fin 2 → ℂ)
    (h : cross w v ≠ 0) : ∃ c : Cocharacter G, ((c.conj : GL₂) : M₂) = !![w 0, v 0; w 1, v 1] ∧
      ∀ x : G, x ∈ c.parabolic ↔ cross v (((x : GL₂) : M₂) *ᵥ v) = 0 := by
  have hd : (!![w 0, v 0; w 1, v 1] : M₂).det ≠ 0 := by
    rw [det_fin_two_of]; intro h'; apply h; simp only [cross]; linear_combination h'
  let c : Cocharacter G := ⟨mkOfDetNeZero _ hd, ![-1, 1], fun t => hG (by
    rw [mem_SL2, Units.val_mul, Units.val_mul, det_mul, det_mul, mul_right_comm, ← det_mul,
      Units.mul_inv, det_one, one_mul, coe_diagonalPow, det_diagonal, Fin.prod_univ_two,
      ← Units.val_mul, ← zpow_add]
    simp)⟩
  have hc : ((c.conj : GL₂) : M₂) = !![w 0, v 0; w 1, v 1] := rfl
  refine ⟨c, hc, fun x => ?_⟩
  have hcol : (fun i => ((c.conj : GL₂) : M₂) i 1) = v := by
    funext i; fin_cases i <;> simp [hc]
  rw [mem_parabolic_of_lt c (by show (![-1, 1] : Fin 2 → ℤ) 0 < ![-1, 1] 1; norm_num) x, hcol]

/-- If `x` commutes with `λ(2)` then `x ∈ P_λ` (`L_λ ≤ P_λ`, tested at `t = 2`). -/
theorem mem_parabolic_of_commute {G : Subgroup GL₂} (c : Cocharacter G) (x : G)
    (hx : (x : GL₂) * (c.conj * diagonalPow c.weight two * c.conj⁻¹) =
      (c.conj * diagonalPow c.weight two * c.conj⁻¹) * x) : x ∈ c.parabolic := by
  have hyD : (c.conj⁻¹ * (x : GL₂) * c.conj) * diagonalPow c.weight two =
      diagonalPow c.weight two * (c.conj⁻¹ * (x : GL₂) * c.conj) := by
    have := congrArg (fun z => c.conj⁻¹ * z * c.conj) hx
    simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using this
  rw [Cocharacter.mem_parabolic]
  intro i j hij
  have hE := congrArg (fun z : GL₂ => (z : M₂) i j) hyD
  simp only [Units.val_mul, coe_diagonalPow, mul_diagonal, diagonal_mul] at hE
  have hne : ((two ^ c.weight i : ℂˣ) : ℂ) ≠ ((two ^ c.weight j : ℂˣ) : ℂ) := by
    intro h; have := two_zpow_inj h; simp [this] at hij
  have h2 : (((c.conj⁻¹ : GL₂) : M₂) * ((x : GL₂) : M₂) * (c.conj : M₂)) i j *
      (((two ^ c.weight j : ℂˣ) : ℂ) - ((two ^ c.weight i : ℂˣ) : ℂ)) = 0 := by
    linear_combination hE
  simp only [Units.val_mul]
  exact (mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 hne.symm)

/-- If `x g = g diag(e)` then `x ∈ L_λ`. -/
theorem mem_levi_of_conj_diagonal {G : Subgroup GL₂} (c : Cocharacter G) (x : G)
    (e : Fin 2 → ℂ) (hx : ((x : GL₂) : M₂) * c.conj = c.conj * diagonal e) : x ∈ c.levi := by
  rw [Cocharacter.levi, Subgroup.mem_centralizer_iff]
  rintro _ ⟨t, rfl⟩
  apply Subtype.ext
  apply Units.ext
  have hx' : ((x : GL₂) : M₂) = c.conj * diagonal e * ((c.conj⁻¹ : GL₂) : M₂) := by
    rw [← hx, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  simp only [Subgroup.coe_mul, Units.val_mul, hx', coe_diagonalPow]
  simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 2; funext i; exact mul_comm _ _

lemma diagonalPow_zero {n k : Type*} [Fintype n] [DecidableEq n] [Field k] (t : kˣ) :
    diagonalPow (0 : n → ℤ) t = 1 := by
  ext i j; simp [diagonal_apply, one_apply]

/-- `P_λ` of `λ(t) = diag(t, t⁻¹)` is the upper triangular Borel: it contains `u` and not `ℓ`. -/
theorem parabolic_stdCochar :
    (⟨ug, Subgroup.mem_top _⟩ : (⊤ : Subgroup GL₂)) ∈ stdCochar.parabolic ∧
      (⟨lg, Subgroup.mem_top _⟩ : (⊤ : Subgroup GL₂)) ∉ stdCochar.parabolic := by
  simp only [Cocharacter.mem_parabolic, blockTriangular_fin_two_iff]
  refine ⟨⟨fun h => absurd h (by simp [stdCochar]), fun _ => by simp [stdCochar, ug]⟩, ?_⟩
  rintro ⟨-, h⟩
  simpa [stdCochar, lg] using h (by simp [stdCochar])

/-- The cocharacter `t ↦ diag(t, t⁻¹)` of `SL₂(ℂ)`: the one-parameter group in the centre of the
diagonal Levi `ℂˣ` of the Borel of `SL₂(ℂ)` (Sikora, Proposition 11 (2) and the proof of
Theorem 30). -/
def stdCocharSL2 : Cocharacter SL2 :=
  ⟨1, ![1, -1], fun t => by
    rw [inv_one, mul_one, one_mul, mem_SL2, coe_diagonalPow, det_diagonal, Fin.prod_univ_two]
    show ((t ^ (1 : ℤ) : ℂˣ) : ℂ) * ((t ^ (-1 : ℤ) : ℂˣ) : ℂ) = 1
    rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]⟩

lemma ug_mem : ug ∈ SL2 := by
  rw [mem_SL2]; simp [ug, det_fin_two_of]
lemma lg_mem : lg ∈ SL2 := by
  rw [mem_SL2]; simp [lg, det_fin_two_of]

/-- `P_λ` of `stdCocharSL2` is the Borel of `SL₂`: it contains `u` and not `ℓ`, so it is a proper
parabolic. -/
theorem parabolic_stdCocharSL2 :
    (⟨ug, ug_mem⟩ : SL2) ∈ stdCocharSL2.parabolic ∧
      (⟨lg, lg_mem⟩ : SL2) ∉ stdCocharSL2.parabolic := by
  simp only [Cocharacter.mem_parabolic, blockTriangular_fin_two_iff]
  refine ⟨⟨fun h => absurd h (by simp [stdCocharSL2]), fun _ => by simp [stdCocharSL2, ug]⟩, ?_⟩
  rintro ⟨-, h⟩
  simpa [stdCocharSL2, lg] using h (by simp [stdCocharSL2])

/-- Sikora's `H = {A ∈ SL₂(ℂ) | A Aᵀ = ±1}` (written `A Aᵀ = ε·1` with `ε² = 1`). -/
def oracleH : Subgroup SL2 where
  carrier := {A | ∃ ε : ℂ, ε * ε = 1 ∧ ((A : GL₂) : M₂) * ((A : GL₂) : M₂)ᵀ = ε • 1}
  one_mem' := ⟨1, one_mul 1, by simp⟩
  mul_mem' := by
    rintro A B ⟨ε, hε, hA⟩ ⟨δ, hδ, hB⟩
    refine ⟨ε * δ, by linear_combination (ε * ε) * hδ + hε, ?_⟩
    simp only [Subgroup.coe_mul, Units.val_mul, transpose_mul]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((B : GL₂) : M₂), hB, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, hA, smul_smul, mul_comm δ ε]
  inv_mem' := by
    rintro A ⟨ε, hε, hA⟩
    refine ⟨ε, hε, ?_⟩
    have hBA : (((A⁻¹ : SL2) : GL₂) : M₂) * ((A : GL₂) : M₂) = 1 := by
      simp
    have h1 : ((A : GL₂) : M₂)ᵀ = ε • (((A⁻¹ : SL2) : GL₂) : M₂) := by
      calc ((A : GL₂) : M₂)ᵀ
          = ((((A⁻¹ : SL2) : GL₂) : M₂) * ((A : GL₂) : M₂)) * ((A : GL₂) : M₂)ᵀ := by
            rw [hBA, Matrix.one_mul]
        _ = ε • (((A⁻¹ : SL2) : GL₂) : M₂) := by
            rw [Matrix.mul_assoc, hA, Matrix.mul_smul, Matrix.mul_one]
    have h2 : (((A⁻¹ : SL2) : GL₂) : M₂) = ε • ((A : GL₂) : M₂)ᵀ := by
      rw [h1, smul_smul, hε, one_smul]
    rw [h2, transpose_smul, transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, h1,
      Matrix.smul_mul, hBA, smul_smul, smul_smul]
    congr 1; linear_combination ε * hε

lemma dI_mem : dI ∈ SL2 := by
  rw [mem_SL2]; simp [dI, det_fin_two_of]
lemma wR_mem : wR ∈ SL2 := by
  rw [mem_SL2]; simp [wR, det_fin_two_of]

/-- Test (Sikora, Proposition 11 (2)): `H = {A | A Aᵀ = ±1}` is irreducible in `SL₂(ℂ)`. -/
theorem testH_isIrreducible : IsIrreducibleSubgroup oracleH := by
  intro c hH
  rcases parabolic_cases c with h | ⟨v, hv, hP⟩
  · exact h
  exfalso
  have hd := (hP ⟨dI, dI_mem⟩).1 (hH ⟨-1, by norm_num, by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [dI]⟩)
  have hw := (hP ⟨wR, wR_mem⟩).1 (hH ⟨1, by norm_num, by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [wR]⟩)
  have hdI : ((dI : GL₂) : M₂) = !![Complex.I, 0; 0, -Complex.I] := rfl
  have hwR : ((wR : GL₂) : M₂) = !![0, 1; -1, 0] := rfl
  simp only [hdI, hwR, cross, mulVec_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hd hw
  have h01 : v 0 * v 1 * (-2 * Complex.I) = 0 := by linear_combination hd
  have h01' := (mul_eq_zero.1 h01).resolve_right (by simp [Complex.I_ne_zero])
  apply hv
  rcases mul_eq_zero.1 h01' with h0 | h1
  · have h1 : v 1 * v 1 = 0 := by linear_combination -hw - v 0 * h0
    funext i; fin_cases i <;> simp [h0, mul_self_eq_zero.1 h1]
  · have h0 : v 0 * v 0 = 0 := by linear_combination -hw - v 1 * h1
    funext i; fin_cases i <;> simp [h1, mul_self_eq_zero.1 h0]

/-- Non-instance: `⟨[[2, 1], [1, 2]]⟩` fixes the line `ℂ (1, 1)`, so it is reducible in `GL₂`
(the parabolic is not a standard one). -/
theorem not_isIrreducible_zpowers_sg :
    ¬ IsIrreducibleSubgroup (Subgroup.zpowers (⟨sg, Subgroup.mem_top _⟩ : (⊤ : Subgroup GL₂))) := by
  intro hirr
  obtain ⟨c, -, hcP⟩ := exists_lineCochar (G := ⊤) le_top ![1, 0] ![1, 1] (by simp [cross])
  have htop := hirr c (by
    rw [Subgroup.zpowers_le, hcP]
    simp [cross, sg]; norm_num)
  have hl := (hcP ⟨lg, Subgroup.mem_top _⟩).1 (by rw [htop]; trivial)
  norm_num [cross, lg, mulVec_two] at hl

/-- Degenerate case: a torus has no proper parabolic, so its trivial subgroup is irreducible. -/
theorem bot_isIrreducible_torus : IsIrreducibleSubgroup (⊥ : Subgroup torus) := by
  intro c _
  refine eq_top_iff.2 fun x _ => mem_parabolic_of_commute c x ?_
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.1 x.2
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.1 (c.mem two)
  rw [← ha, ← hb, ← map_mul, ← map_mul, mul_comm]

/-- Every irreducible subgroup is completely reducible. -/
theorem isCompletelyReducible_of_isIrreducible {n k : Type*} [Fintype n] [DecidableEq n]
    [Field k] [IsAlgClosed k] {G : Subgroup (GL n k)} {H : Subgroup G}
    (hH : IsIrreducibleSubgroup H) : IsCompletelyReducibleSubgroup H := by
  intro c hc
  refine ⟨⟨1, 0, fun t => by simp [diagonalPow_zero, G.one_mem]⟩, ?_, fun h _ => ?_⟩
  · rw [hH c hc, eq_top_iff]
    intro x _
    rw [Cocharacter.mem_parabolic]
    intro i j hij
    simp at hij
  · rw [Cocharacter.levi, Subgroup.mem_centralizer_iff]
    rintro _ ⟨t, rfl⟩
    apply Subtype.ext
    simp [diagonalPow_zero]

/-- Non-instance: the unipotent `⟨u⟩ ≤ GL₂` lies in the Borel `P_λ` but in none of its Levi
subgroups. -/
theorem not_isCompletelyReducible_unipotent :
    ¬ IsCompletelyReducibleSubgroup
      (Subgroup.zpowers (⟨ug, Subgroup.mem_top _⟩ : (⊤ : Subgroup GL₂))) := by
  intro hcr
  obtain ⟨μ, hμP, hμL⟩ := hcr stdCochar (Subgroup.zpowers_le.2 parabolic_stdCochar.1)
  rw [Subgroup.zpowers_le] at hμL
  by_cases hw : μ.weight 0 = μ.weight 1
  · apply parabolic_stdCochar.2
    rw [← hμP, Cocharacter.mem_parabolic, blockTriangular_fin_two_iff]
    simp [hw]
  · apply hw
    rw [Cocharacter.levi, Subgroup.mem_centralizer_iff] at hμL
    have hM := congrArg (fun q : (⊤ : Subgroup GL₂) => ((q : GL₂) : M₂)) (hμL _ ⟨two, rfl⟩)
    have hu : ((ug : GL₂) : M₂) = !![1, 1; 0, 1] := rfl
    simp only [Subgroup.coe_mul, Units.val_mul, coe_diagonalPow, hu] at hM
    set X : M₂ := (μ.conj : M₂) * diagonal (fun i => ((two ^ μ.weight i : ℂˣ) : ℂ)) *
      ((μ.conj⁻¹ : GL₂) : M₂) with hX
    have htr : X 0 0 + X 1 1 = ((two ^ μ.weight 0 : ℂˣ) : ℂ) + ((two ^ μ.weight 1 : ℂˣ) : ℂ) := by
      rw [← trace_fin_two, hX, trace_mul_cycle, Units.inv_mul, Matrix.one_mul, trace_diagonal,
        Fin.sum_univ_two]
    have hdt : X 0 0 * X 1 1 - X 0 1 * X 1 0 =
        ((two ^ μ.weight 0 : ℂˣ) : ℂ) * ((two ^ μ.weight 1 : ℂˣ) : ℂ) := by
      rw [← det_fin_two, hX, det_mul, det_mul, mul_right_comm, ← det_mul, Units.mul_inv, det_one,
        one_mul, det_diagonal, Fin.prod_univ_two]
    have e00 := congrFun (congrFun hM 0) 0
    have e01 := congrFun (congrFun hM 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at e00 e01
    have hsq : (((two ^ μ.weight 0 : ℂˣ) : ℂ) - ((two ^ μ.weight 1 : ℂˣ) : ℂ)) ^ 2 = 0 := by
      linear_combination (X 0 0 - X 1 1) * e01 - 4 * X 0 1 * e00 -
        (X 0 0 + X 1 1 + ((two ^ μ.weight 0 : ℂˣ) : ℂ) + ((two ^ μ.weight 1 : ℂˣ) : ℂ)) * htr +
        4 * hdt
    exact two_zpow_inj (sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hsq))

/-- A positive instance with a non-standard Levi: `⟨diag(2, 1)⟩ ≤ GL₂` is completely reducible
(for `P_λ` the stabiliser of `ℂ v`, the Levi `L_μ` is the one through the other eigenline). -/
theorem isCompletelyReducible_zpowers_dg :
    IsCompletelyReducibleSubgroup
      (Subgroup.zpowers (⟨dg, Subgroup.mem_top _⟩ : (⊤ : Subgroup GL₂))) := by
  intro c hc
  rw [Subgroup.zpowers_le] at hc
  have hd : ((dg : GL₂) : M₂) = !![2, 0; 0, 1] := rfl
  rcases parabolic_cases c with htop | ⟨v, hv, hP⟩
  · refine ⟨⟨1, 0, fun _ => Subgroup.mem_top _⟩, ?_, ?_⟩
    · rw [htop, eq_top_iff]
      intro x _
      rw [Cocharacter.mem_parabolic, blockTriangular_fin_two_iff]
      simp
    · rw [Subgroup.zpowers_le, Cocharacter.levi, Subgroup.mem_centralizer_iff]
      rintro _ ⟨t, rfl⟩
      apply Subtype.ext
      simp [diagonalPow_zero]
  have hcv := (hP _).1 hc
  simp only [hd, cross, mulVec_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hcv
  have h01 : v 0 * v 1 = 0 := by linear_combination -hcv
  rcases mul_eq_zero.1 h01 with h0 | h1
  · have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> simp [h0, h1])
    obtain ⟨μ, hμc, hμP⟩ := exists_lineCochar (G := ⊤) le_top ![1, 0] v (by simpa [cross] using h1)
    refine ⟨μ, Subgroup.ext fun x => (hμP x).trans (hP x).symm, ?_⟩
    rw [Subgroup.zpowers_le]
    apply mem_levi_of_conj_diagonal μ _ ![2, 1]
    rw [hμc, hd]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h0]
  · have h0 : v 0 ≠ 0 := fun h0 => hv (funext fun i => by fin_cases i <;> simp [h0, h1])
    obtain ⟨μ, hμc, hμP⟩ := exists_lineCochar (G := ⊤) le_top ![0, 1] v (by simpa [cross] using h0)
    refine ⟨μ, Subgroup.ext fun x => (hμP x).trans (hP x).symm, ?_⟩
    rw [Subgroup.zpowers_le]
    apply mem_levi_of_conj_diagonal μ _ ![1, 2]
    rw [hμc, hd]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1]
    all_goals ring

/-- The substitution `xᵢ ↦ aᵢ + bᵢ s` into `k[s]`. -/
def lineSubst {k σ : Type*} [Field k] (a b : σ → k) : σ → Polynomial k :=
  fun i => Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X

/-- Taylor expansion of `p` along the line `a + s b`: its values, and its `s`-coefficient
`∑ᵢ ∂p/∂xᵢ(a) bᵢ`. -/
theorem taylor_line {k σ : Type*} [Field k] [Fintype σ] [DecidableEq σ] (a b : σ → k)
    (p : MvPolynomial σ k) :
    (∀ s, (MvPolynomial.aeval (lineSubst a b) p).eval s =
        MvPolynomial.eval (fun i => a i + s * b i) p) ∧
      (MvPolynomial.aeval (lineSubst a b) p).coeff 1 =
        ∑ i, MvPolynomial.eval a (MvPolynomial.pderiv i p) * b i := by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨fun s => by simp, by simp⟩
  | add p q hp hq =>
    refine ⟨fun s => ?_, ?_⟩
    · simp only [map_add, Polynomial.eval_add, hp.1 s, hq.1 s]
    · simp only [map_add, Polynomial.coeff_add, hp.2, hq.2, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have e : MvPolynomial.aeval (lineSubst a b) (p * MvPolynomial.X i) =
        MvPolynomial.aeval (lineSubst a b) p * Polynomial.C (a i) +
          MvPolynomial.aeval (lineSubst a b) p * Polynomial.C (b i) * Polynomial.X := by
      simp only [map_mul, MvPolynomial.aeval_X, lineSubst]; ring
    have hs : ∑ j, MvPolynomial.eval a p *
        MvPolynomial.eval a (MvPolynomial.pderiv j (MvPolynomial.X i)) * b j =
          MvPolynomial.eval a p * b i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hj)]
      · intro h; exact absurd (Finset.mem_univ i) h
    refine ⟨fun s => ?_, ?_⟩
    · rw [e]; simp [hp.1 s]; ring
    · rw [e, Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X,
        Polynomial.coeff_mul_C, hp.2, Polynomial.coeff_zero_eq_eval_zero, hp.1 0]
      simp only [zero_mul, add_zero, MvPolynomial.pderiv_mul, map_add, map_mul,
        MvPolynomial.eval_X, add_mul, Finset.sum_add_distrib, hs]
      rw [Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring

/-- A line `s ↦ 1 + s X` inside `G` has tangent vector `X ∈ 𝔤`. -/
theorem mem_lieAlgebra_of_line {n k : Type*} [Fintype n] [DecidableEq n] [Field k]
    [IsAlgClosed k] {G : Subgroup (GL n k)} (X : Matrix n n k)
    (hX : ∀ s : k, ∃ g ∈ G, (g : Matrix n n k) = 1 + s • X) : X ∈ lieAlgebra G := by
  rw [mem_lieAlgebra]
  intro p hp
  obtain ⟨hev, hco⟩ :=
    taylor_line (fun ij : n × n => (1 : Matrix n n k) ij.1 ij.2) (fun ij => X ij.1 ij.2) p
  have hq0 : MvPolynomial.aeval (lineSubst (fun ij : n × n => (1 : Matrix n n k) ij.1 ij.2)
      (fun ij => X ij.1 ij.2)) p = 0 := Polynomial.funext fun s => by
    obtain ⟨g, hg, hgs⟩ := hX s
    have hfun : (fun ij : n × n => (1 + s • X) ij.1 ij.2) =
        fun ij => (1 : Matrix n n k) ij.1 ij.2 + s * X ij.1 ij.2 := by
      funext ij; simp
    have := hp g hg
    rw [hgs, hfun] at this
    rw [hev s, Polynomial.eval_zero]
    exact this
  rw [show (0 : k) = (0 : Polynomial k).coeff 1 from (Polynomial.coeff_zero 1).symm, ← hq0]
  exact hco.symm

/-- The Lie algebra of `GL₂` is all of `𝔤𝔩₂`. -/
theorem lieAlgebra_top : lieAlgebra (⊤ : Subgroup GL₂) = ⊤ := by
  refine eq_top_iff.2 fun X _ => ?_
  rw [mem_lieAlgebra]
  intro p hp
  have : p = 0 := MvPolynomial.eq_of_eval_eq_on_gl fun g => by
    rw [hp g (Subgroup.mem_top g), map_zero]
  simp [this]

lemma E01_mem : (!![0, 1; 0, 0] : M₂) ∈ lieAlgebra SL2 :=
  mem_lieAlgebra_of_line _ fun s => ⟨mkOfDetNeZero (1 + s • !![0, 1; 0, 0])
    (by simp [one_fin_two, det_fin_two_of]), by rw [mem_SL2]; simp [one_fin_two, det_fin_two_of],
    rfl⟩

lemma E10_mem : (!![0, 0; 1, 0] : M₂) ∈ lieAlgebra SL2 :=
  mem_lieAlgebra_of_line _ fun s => ⟨mkOfDetNeZero (1 + s • !![0, 0; 1, 0])
    (by simp [one_fin_two, det_fin_two_of]), by rw [mem_SL2]; simp [one_fin_two, det_fin_two_of],
    rfl⟩

/-- Test (Sikora, §3, p. 7): `H = {A | A Aᵀ = ±1}` is not Ad-irreducible in `SL₂(ℂ)`: it
preserves the line `ℂ M ⊆ 𝔰𝔩₂`, `M = [[0, -1], [1, 0]]`. -/
theorem not_isAdIrreducible_testH : ¬ IsAdIrreducibleSubgroup oracleH := by
  intro h
  have hM : (!![0, -1; 1, 0] : M₂) ∈ lieAlgebra SL2 := by
    have := (lieAlgebra SL2).sub_mem E10_mem E01_mem
    convert this using 1
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rcases h (Submodule.span ℂ {(!![0, -1; 1, 0] : M₂)})
      ((Submodule.span_le).2 (Set.singleton_subset_iff.2 hM)) (by
    rintro A ⟨ε, hε, hA⟩ X hX
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hX
    have hdet : (((A : SL2) : GL₂) : M₂).det = 1 := mem_SL2.1 A.2
    have hinv : (((A : GL₂)⁻¹ : GL₂) : M₂) = ε • (((A : SL2) : GL₂) : M₂)ᵀ := by
      rw [coe_units_inv]
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.mul_smul, hA, smul_smul, hε, one_smul]
    have hsymp : (((A : SL2) : GL₂) : M₂) * !![0, -1; 1, 0] * (((A : SL2) : GL₂) : M₂)ᵀ =
        !![0, -1; 1, 0] := by
      rw [det_fin_two] at hdet
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination -hdet | linear_combination hdet
    refine Submodule.mem_span_singleton.2 ⟨a * ε, ?_⟩
    rw [hinv, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, hsymp, smul_smul, mul_comm a ε]) with h0 | h1
  · have := Submodule.mem_span_singleton_self (R := ℂ) (!![0, -1; 1, 0] : M₂)
    rw [h0, Submodule.mem_bot] at this
    have := congrFun (congrFun this 1) 0
    simp at this
  · have := E01_mem
    rw [← h1] at this
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 this
    have e10 := congrFun (congrFun ha 1) 0
    have e01 := congrFun (congrFun ha 0) 1
    simp at e10 e01
    simp [e10] at e01

/-- Non-instance: `GL₂` is not Ad-irreducible in itself; its centre's Lie algebra `ℂ·1` is a proper
stable line of `𝔤𝔩₂`. -/
theorem not_isAdIrreducible_gl2 : ¬ IsAdIrreducibleSubgroup (⊤ : Subgroup (⊤ : Subgroup GL₂)) := by
  intro h
  rcases h (Submodule.span ℂ {(1 : M₂)}) (by rw [lieAlgebra_top]; exact le_top) (by
    intro g _ X hX
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hX
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Units.mul_inv]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1)) with h0 | h1
  · have := Submodule.mem_span_singleton_self (R := ℂ) (1 : M₂)
    rw [h0, Submodule.mem_bot] at this
    exact one_ne_zero this
  · have hE : (!![0, 1; 0, 0] : M₂) ∈ Submodule.span ℂ {(1 : M₂)} := by
      rw [h1, lieAlgebra_top]; trivial
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hE
    have := congrFun (congrFun ha 0) 1
    simp at this

/-- Non-instance: the upper triangular Borel of `GL₂` is not completely Ad-reducible: the stable
line `ℂ E₀₁` has no stable complement. -/
theorem not_isCompletelyAdReducible_borel : ¬ IsCompletelyAdReducibleSubgroup stdCochar.parabolic := by
  intro h
  have key : ∀ g ∈ stdCochar.parabolic, ((g : GL₂) : M₂) 1 0 = 0 := by
    intro g hg
    rw [Cocharacter.mem_parabolic, blockTriangular_fin_two_iff] at hg
    simpa [stdCochar] using hg.2 (by simp [stdCochar])
  have hinvW : ∀ g ∈ stdCochar.parabolic, ∀ X ∈ Submodule.span ℂ {(!![0, 1; 0, 0] : M₂)},
      ((g : GL₂) : M₂) * X * (((g : GL₂)⁻¹ : GL₂) : M₂) ∈
        Submodule.span ℂ {(!![0, 1; 0, 0] : M₂)} := by
    intro g hg X hX
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hX
    have h10 := key g hg
    have h10' : (((g : GL₂)⁻¹ : GL₂) : M₂) 1 0 = 0 := by
      simpa using key _ (Subgroup.inv_mem _ hg)
    refine Submodule.mem_span_singleton.2 ⟨a * (((g : GL₂) : M₂) 0 0 *
      (((g : GL₂)⁻¹ : GL₂) : M₂) 1 1), ?_⟩
    generalize (((g : GL₂)⁻¹ : GL₂) : M₂) = Gi at h10' ⊢
    generalize ((g : GL₂) : M₂) = Gm at h10 ⊢
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h10, h10']
    all_goals ring
  obtain ⟨W', -, hinv, hdis, hsup⟩ := h _ (by rw [lieAlgebra_top]; exact le_top) hinvW
  have hE : (!![0, 0; 1, 0] : M₂) ∈ Submodule.span ℂ {(!![0, 1; 0, 0] : M₂)} ⊔ W' := by
    rw [hsup, lieAlgebra_top]; trivial
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hE
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have hu := parabolic_stdCochar.1
  have hz1 := W'.sub_mem (hinv _ hu z hz) hz
  have hz2 := W'.sub_mem (hinv _ hu _ hz1) hz1
  have hzdef : z = !![0, 0; 1, 0] - a • !![0, 1; 0, 0] := by rw [← hyz]; abel
  have hui : ((ug⁻¹ : GL₂) : M₂) = !![1, -1; 0, 1] := by
    rw [coe_units_inv]
    refine Matrix.inv_eq_left_inv ?_
    rw [show ((ug : GL₂) : M₂) = !![1, 1; 0, 1] from rfl]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hmem : (!![0, -2; 0, 0] : M₂) ∈ W' := by
    convert hz2 using 1
    simp only [hui, hzdef, show ((ug : GL₂) : M₂) = !![1, 1; 0, 1] from rfl]
    ext i j; fin_cases i <;> fin_cases j <;> simp
    all_goals ring
  have hmemW : (!![0, -2; 0, 0] : M₂) ∈ Submodule.span ℂ {(!![0, 1; 0, 0] : M₂)} :=
    Submodule.mem_span_singleton.2 ⟨-2, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  have h0 : (!![0, -2; 0, 0] : M₂) ∈ (⊥ : Submodule ℂ M₂) := by
    rw [← hdis]; exact Submodule.mem_inf.2 ⟨hmemW, hmem⟩
  rw [Submodule.mem_bot] at h0
  have := congrFun (congrFun h0 0) 1
  simp at this

/-- The trivial subgroup of `GL₂` is completely Ad-reducible: every subspace of `𝔤𝔩₂` has a
complement. -/
theorem bot_isCompletelyAdReducible :
    IsCompletelyAdReducibleSubgroup (⊥ : Subgroup (⊤ : Subgroup GL₂)) := by
  intro W _ _
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  refine ⟨W', by rw [lieAlgebra_top]; exact le_top, fun g hg X hX => ?_, hW'.inf_eq_bot,
    by rw [hW'.sup_eq_top, lieAlgebra_top]⟩
  rw [Subgroup.mem_bot] at hg
  subst hg
  simpa using hX

/-- Test (Sikora, Example 18, `n = 2`): `GL₂(ℂ)` has property CI. -/
theorem hasPropertyCI_gl2 : HasPropertyCI (⊤ : Subgroup GL₂) := by
  intro H hH
  refine le_antisymm (fun z hz => ?_) (Subgroup.center_le_centralizer _)
  set Z : M₂ := ((z : GL₂) : M₂) with hZ
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' Z)
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hZv : Z *ᵥ v = μ • v := by rw [← Matrix.toLin'_apply]; exact hv.apply_eq_smul
  have hv0 : v ≠ 0 := hv.2
  by_cases hN : Z = μ • 1
  · rw [Subgroup.mem_center_iff]
    intro g; apply Subtype.ext; apply Units.ext
    change ((g : GL₂) : M₂) * ((z : GL₂) : M₂) = ((z : GL₂) : M₂) * ((g : GL₂) : M₂)
    rw [← hZ, hN, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  exfalso
  have hline : ∀ h ∈ H, cross v (((h : GL₂) : M₂) *ᵥ v) = 0 := by
    intro h hh
    have hc := Subgroup.mem_centralizer_iff.1 hz h hh
    have hcM : ((h : GL₂) : M₂) * Z = Z * ((h : GL₂) : M₂) := by
      have := congrArg (fun q : (⊤ : Subgroup GL₂) => ((q : GL₂) : M₂)) hc
      simpa using this
    have hZu : Z *ᵥ (((h : GL₂) : M₂) *ᵥ v) = μ • (((h : GL₂) : M₂) *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, ← hcM, ← Matrix.mulVec_mulVec, hZv, Matrix.mulVec_smul]
    by_contra hcr
    apply hN
    set u := ((h : GL₂) : M₂) *ᵥ v
    have e0 := congrFun hZv 0
    have e1 := congrFun hZv 1
    have f0 := congrFun hZu 0
    have f1 := congrFun hZu 1
    simp only [mulVec_two, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1 f0 f1
    have a00 : Z 0 0 = μ := sub_eq_zero.1 ((mul_eq_zero.1 (show (Z 0 0 - μ) * cross v u = 0 by
      simp only [cross]; linear_combination u 1 * e0 - v 1 * f0)).resolve_right hcr)
    have a01 : Z 0 1 = 0 := (mul_eq_zero.1 (show Z 0 1 * cross v u = 0 by
      simp only [cross]; linear_combination v 0 * f0 - u 0 * e0)).resolve_right hcr
    have a10 : Z 1 0 = 0 := (mul_eq_zero.1 (show Z 1 0 * cross v u = 0 by
      simp only [cross]; linear_combination u 1 * e1 - v 1 * f1)).resolve_right hcr
    have a11 : Z 1 1 = μ := sub_eq_zero.1 ((mul_eq_zero.1 (show (Z 1 1 - μ) * cross v u = 0 by
      simp only [cross]; linear_combination v 0 * f1 - u 0 * e1)).resolve_right hcr)
    ext i j; fin_cases i <;> fin_cases j <;> simp [a00, a01, a10, a11]
  obtain ⟨w, hw⟩ : ∃ w : Fin 2 → ℂ, cross w v ≠ 0 := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 => hv0 (funext fun i => by fin_cases i <;> simp [h0, h1])
      exact ⟨![1, 0], by simpa [cross] using h1⟩
    · exact ⟨![0, 1], by simpa [cross] using h0⟩
  obtain ⟨c, -, hcP⟩ := exists_lineCochar (G := ⊤) le_top w v hw
  have htop := hH c (fun h hh => (hcP h).2 (hline h hh))
  obtain ⟨x, hx⟩ : ∃ x : GL₂, cross v ((x : M₂) *ᵥ v) ≠ 0 := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 => hv0 (funext fun i => by fin_cases i <;> simp [h0, h1])
      refine ⟨ug, fun hc => h1 ?_⟩
      simp only [cross, mulVec_two, show ((ug : GL₂) : M₂) = !![1, 1; 0, 1] from rfl,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h0] at hc
      exact mul_self_eq_zero.1 (by linear_combination -hc)
    · refine ⟨lg, fun hc => h0 ?_⟩
      simp only [cross, mulVec_two, show ((lg : GL₂) : M₂) = !![1, 0; 1, 1] from rfl,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      exact mul_self_eq_zero.1 (by linear_combination hc)
  exact hx ((hcP ⟨x, Subgroup.mem_top x⟩).1 (by rw [htop]; trivial))

/-- An abelian `G` (the torus) has property CI: every centralizer is `G = Z(G)`. -/
theorem hasPropertyCI_torus : HasPropertyCI torus := by
  intro H _
  have hcomm : ∀ a b : torus, a * b = b * a := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨a', rfl⟩ := MonoidHom.mem_range.1 ha
    obtain ⟨b', rfl⟩ := MonoidHom.mem_range.1 hb
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    rw [← map_mul, mul_comm, map_mul]
  ext z
  exact ⟨fun _ => Subgroup.mem_center_iff.2 fun g => hcomm g z,
    fun _ => Subgroup.mem_centralizer_iff.2 fun h _ => hcomm h z⟩

section AdInvariant

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The trace form `B(X, Y) = tr(XY)` on `𝔤𝔩₂(ℂ) = Lie(GL₂(ℂ))`.
Catalogue: qt-def-ad-invariant-bilinear-form-on-a-lie-algebra. -/
def trForm : LinearMap.BilinForm ℂ M₂ :=
  LinearMap.mk₂ ℂ (fun X Y => Matrix.trace (X * Y))
    (fun X X' Y => by rw [Matrix.add_mul, trace_add])
    (fun a X Y => by rw [Matrix.smul_mul, trace_smul])
    (fun X Y Y' => by rw [Matrix.mul_add, trace_add])
    (fun a X Y => by rw [Matrix.mul_smul, trace_smul])

/-- Agreement of bracket invariance with the source's Ad-invariant bilinear form on this instance: the trace form of `𝔤𝔩₂(ℂ) = lieAlgebra GL₂(ℂ)` is symmetric and invariant, and it satisfies `B(Ad(g) x, Ad(g) y) = B(x, y)` for every `g ∈ GL₂(ℂ)`
and `x, y ∈ 𝔤`.
Catalogue: qt-def-ad-invariant-bilinear-form-on-a-lie-algebra. -/
theorem lieInvariant_agreement :
    (trForm.IsSymm ∧ LinearMap.BilinForm.lieInvariant M₂ trForm) ∧
      ∀ g : GL₂, ∀ x ∈ lieAlgebra (⊤ : Subgroup GL₂), ∀ y ∈ lieAlgebra (⊤ : Subgroup GL₂),
        trForm ((g : M₂) * x * ((g⁻¹ : GL₂) : M₂)) ((g : M₂) * y * ((g⁻¹ : GL₂) : M₂)) =
          trForm x y := by
  refine ⟨⟨LinearMap.BilinForm.isSymm_def.2 fun x y => ?_, fun x y z => ?_⟩, fun g x _ y _ => ?_⟩
  · simp only [trForm, LinearMap.mk₂_apply]
    exact trace_mul_comm x y
  · have h : Matrix.trace (y * (z * x)) = Matrix.trace (x * y * z) := by
      rw [← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    simp only [trForm, LinearMap.mk₂_apply, Ring.lie_def, Matrix.sub_mul, Matrix.mul_sub,
      trace_sub]
    rw [h, Matrix.mul_assoc y x z]
    ring
  · simp only [trForm, LinearMap.mk₂_apply, Matrix.mul_assoc, Units.inv_mul_cancel_left]
    rw [trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

end AdInvariant

end CompletelyReducibleSanity

namespace QT.Witnesses.AlgebraicGeometry.Group.Reductive.CompletelyReducible

end QT.Witnesses.AlgebraicGeometry.Group.Reductive.CompletelyReducible

