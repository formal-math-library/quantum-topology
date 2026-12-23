import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix

open Matrix Kronecker

local notation "Op[" n "]" => Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ

namespace Computability
structure ComputingProblem where
  outLength : ℕ → ℕ
  toFun : ∀ n, (Fin n → Fin 2) → Fin (outLength n) → Fin 2

namespace ComputingProblem
def IsDecision (f : ComputingProblem) : Prop := ∀ n, f.outLength n = 1

def IsReversible (f : ComputingProblem) : Prop := ∀ n, Function.Bijective (f.toFun n)

end ComputingProblem
end Computability

namespace QuantumComputing
abbrev Gate := Σ k : ℕ+, unitaryGroup (Fin k → Fin 2) ℂ

abbrev GateSet := Set Gate

def unitaryReindex {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (U : unitaryGroup ι ℂ) : unitaryGroup κ ℂ :=
  ⟨reindex e e (U : Matrix ι ι ℂ), by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, reindex_apply, conjTranspose_submatrix,
      submatrix_mul_equiv, ← star_eq_conjTranspose, Unitary.mul_star_self_of_mem U.2,
      submatrix_one_equiv]⟩

noncomputable def hadamard : unitaryGroup (Fin 1 → Fin 2) ℂ :=
  unitaryReindex (Equiv.funUnique (Fin 1) (Fin 2)).symm
    ⟨!![(((√2)⁻¹ : ℝ) : ℂ), (((√2)⁻¹ : ℝ) : ℂ); (((√2)⁻¹ : ℝ) : ℂ), -(((√2)⁻¹ : ℝ) : ℂ)], by
      have key : ∀ r : ℂ, starRingEnd ℂ r = r → r * r + r * r = 1 →
          !![r, r; r, -r] * star !![r, r; r, -r] = 1 := by
        intro r hs h; rw [star_eq_conjTranspose]; ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, mul_apply, of_apply, cons_val',
            cons_val_fin_one, cons_val_zero, cons_val_one, conjTranspose_apply, RCLike.star_def,
            Fin.sum_univ_two, hs, h, map_neg, mul_neg, neg_mul, neg_neg, add_neg_cancel, ne_eq,
            zero_ne_one, one_ne_zero, not_false_eq_true, one_apply_eq, one_apply_ne]
      have hr : (√2 : ℝ)⁻¹ * (√2)⁻¹ + (√2)⁻¹ * (√2)⁻¹ = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
      exact mem_unitaryGroup_iff.2 (key _ (Complex.conj_ofReal _) (by exact_mod_cast hr))⟩

noncomputable def tGate : unitaryGroup (Fin 1 → Fin 2) ℂ :=
  unitaryReindex (Equiv.funUnique (Fin 1) (Fin 2)).symm
    ⟨diagonal ![1, Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)], by
      have hz : Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
          star (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.norm_exp_ofReal_mul_I]; norm_num
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
        diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i; fin_cases i <;>
        [simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Fin.zero_eta, Fin.isValue,
          cons_val_zero, Pi.star_apply, star_one, mul_one];
        simpa only [Complex.ofReal_div, Complex.ofReal_ofNat, Fin.mk_one, Fin.isValue,
          cons_val_one, cons_val_fin_one, Pi.star_apply, RCLike.star_def] using hz]⟩

def cnot : unitaryGroup (Fin 2 → Fin 2) ℂ :=
  unitaryReindex ((piFinTwoEquiv fun _ => Fin 2).trans finProdFinEquiv).symm
    ⟨!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0], by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose]; ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Nat.reduceMul, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
          Fin.reduceEq, mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_zero,
          cons_val_one, cons_val, conjTranspose_apply, RCLike.star_def, Fin.sum_univ_four,
          map_one, map_zero, mul_one, mul_zero, add_zero, zero_add, ne_eq, zero_ne_one,
          one_ne_zero, not_false_eq_true, one_apply_eq, one_apply_ne]⟩

noncomputable def standardGateSet : GateSet := {⟨1, hadamard⟩, ⟨1, tGate⟩, ⟨2, cnot⟩}

structure GatePlacement (S : GateSet) (n : ℕ) where
  gate : S
  offset : ℕ
  after : ℕ
  fits : offset + (gate.1.1 : ℕ) + after = n

def GatePlacement.split {S : GateSet} {n : ℕ} (P : GatePlacement S n) (x : Fin n → Fin 2) :
    ((Fin P.offset → Fin 2) × (Fin P.gate.1.1 → Fin 2)) ×
      (Fin P.after → Fin 2) :=
  ((fun i => x ⟨i, by have := i.isLt; have := P.fits; omega⟩,
    fun j => x ⟨P.offset + j, by have := j.isLt; have := P.fits; omega⟩),
    fun l => x ⟨P.offset + P.gate.1.1 + l, by have := l.isLt; have := P.fits; omega⟩)

def GatePlacement.toMatrix {S : GateSet} {n : ℕ} (P : GatePlacement S n) : Op[n] :=
  (((1 : Op[P.offset]) ⊗ₖ (P.gate.1.2 : Op[P.gate.1.1])) ⊗ₖ
    (1 : Op[P.after])).submatrix P.split P.split

abbrev Circuit (S : GateSet) (n : ℕ) := List (GatePlacement S n)

def Circuit.eval {S : GateSet} {n : ℕ} (c : Circuit S n) : Op[n] :=
  c.foldr (fun P U => U * P.toMatrix) 1

def GateSet.IsUniversal (S : GateSet) : Prop :=
  ∀ n : ℕ, (specialUnitaryGroup (Fin n → Fin 2) ℂ : Set Op[n]) ⊆
    closure (Set.range (Circuit.eval (S := S) (n := n)))

def IsSupportedOn {m : ℕ} (T : Finset (Fin m)) (O : Op[m]) : Prop :=
  ∃ A : Matrix (T → Fin 2) (T → Fin 2) ℂ, ∀ x y,
    O x y = if ∀ i ∉ T, x i = y i then A (fun i => x i) (fun i => y i) else 0

def IsLocal {m : ℕ} (k : ℕ) (O : Op[m]) : Prop :=
  ∃ T : Finset (Fin m), T.card ≤ k ∧ IsSupportedOn T O

structure ErrorCorrectingCode (n m k : ℕ) where
  encoding : Matrix (Fin m → Fin 2) (Fin n → Fin 2) ℂ
  isometry : encodingᴴ * encoding = 1
  locality_pos : 0 < k
  detects : ∀ O, IsLocal k O → ∃ c : ℂ, encodingᴴ * O * encoding = c • (1 : Op[n])

def ErrorCorrectingCode.codeSubspace {n m k : ℕ} (C : ErrorCorrectingCode n m k) :
    Submodule ℂ ((Fin m → Fin 2) → ℂ) :=
  LinearMap.range C.encoding.mulVecLin

end QuantumComputing
