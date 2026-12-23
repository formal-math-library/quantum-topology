import Canon.AlgebraicTopology.Homology.BorelMoore
import Mathlib.Data.Fin.VecNotation

noncomputable section

namespace HodgeDecompositionExamples

open Complex

/-- A family of submodules with one summand `⊤` at `q` and `⊥` elsewhere is an internal
direct sum. -/
theorem isInternal_of_single_top {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
    (A : Fin n → Submodule ℂ M) (q : Fin n) (hA : ∀ p, A p = if p = q then ⊤ else ⊥) :
    DirectSum.IsInternal A := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_
    (eq_top_iff.2 (le_iSup_of_le q (by rw [hA, if_pos rfl])))
  refine iSupIndep_def.2 fun p => ?_
  by_cases hp : p = q
  · have h : ⨆ (j) (_ : j ≠ p), A j = ⊥ :=
      iSup₂_eq_bot.2 fun j hj => by rw [hA, if_neg fun h => hj (h.trans hp.symm)]
    rw [h]
    exact disjoint_bot_right
  · rw [hA, if_neg hp]
    exact disjoint_bot_left

/-- The Betti numbers of an elliptic curve: `1, 2, 1`, then `0`. -/
def ellBetti : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | _ + 3 => 0

/-- The graded space `Hⁱ(E; ℂ) = ℂ^{bᵢ}` of an elliptic curve `E`. -/
abbrev EllGraded (i : ℕ) : Type := Fin (ellBetti i) → ℂ

/-- The summands: `H^{0,0} = H⁰`; in degree `1`, `H^{1,0}` is the line through `(1, i)` (the
periods of `dz` for `τ = i`) and `H^{0,1}` the line through `(1, -i)` (those of `dz̄`);
`H^{1,1} = H²`; above degree `2` the spaces are zero. -/
def ellSummand : (i : ℕ) → Fin (i + 1) → Submodule ℂ (EllGraded i)
  | 0, p => if p = 0 then ⊤ else ⊥
  | 1, p => if p = 1 then ℂ ∙ (![1, I] : Fin 2 → ℂ) else ℂ ∙ (![1, -I] : Fin 2 → ℂ)
  | 2, p => if p = 1 then ⊤ else ⊥
  | _ + 3, p => if p = 0 then ⊤ else ⊥

/-- The lines through `(1, -i)` and `(1, i)` are complementary in `ℂ²`. -/
theorem isCompl_span_conj_pair :
    IsCompl (ℂ ∙ (![1, -I] : Fin 2 → ℂ)) (ℂ ∙ (![1, I] : Fin 2 → ℂ)) := by
  have hv : (![1, I] : Fin 2 → ℂ) ≠ 0 := fun h => by simpa using congrFun h 0
  constructor
  · rw [Submodule.disjoint_span_singleton' hv, Submodule.mem_span_singleton]
    rintro ⟨a, ha⟩
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      mul_one] at h0 h1
    exact I_ne_zero (by linear_combination (-1 / 2 : ℂ) * h1 + (-I / 2) * h0)
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro x
    rw [Submodule.mem_sup]
    refine ⟨((x 0 + I * x 1) / 2) • ![1, -I], Submodule.mem_span_singleton.2 ⟨_, rfl⟩,
      ((x 0 - I * x 1) / 2) • ![1, I], Submodule.mem_span_singleton.2 ⟨_, rfl⟩, ?_⟩
    refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        smul_eq_mul]
      linear_combination (-x 1) * I_mul_I

/-- The Hodge decomposition `ellH` of the elliptic curve `E = ℂ/(ℤ + ℤi)`: `H⁰ = H^{0,0} = ℂ`,
`H¹ = H^{1,0} ⊕ H^{0,1}` the lines through `(1, i)` and `(1, -i)` in the period coordinates,
`H² = H^{1,1} = ℂ`, and `Hⁱ = 0` for `i > 2`. -/
def ellH : HodgeDecomposition EllGraded where
  summand := ellSummand
  isInternal i := by
    match i with
    | 0 => exact isInternal_of_single_top _ 0 fun _ => rfl
    | 1 =>
      refine (DirectSum.isInternal_submodule_iff_isCompl _ (show (0 : Fin 2) ≠ 1 by decide)
        (by ext x; fin_cases x <;> simp)).2 ?_
      exact isCompl_span_conj_pair
    | 2 => exact isInternal_of_single_top _ 1 fun _ => rfl
    | _ + 3 => exact isInternal_of_single_top _ 0 fun _ => rfl

/-- In `ellH`, `H^{1,0}` is the line through `(1, i)`, the periods of `dz`. -/
theorem ellH_hodgeSummand_one_zero :
    ellH.hodgeSummand 1 0 = ℂ ∙ (![1, I] : Fin 2 → ℂ) :=
  rfl

/-- In `ellH`, `H^{0,1}` is the line through `(1, -i)`, the periods of `dz̄`. -/
theorem ellH_hodgeSummand_zero_one :
    ellH.hodgeSummand 0 1 = ℂ ∙ (![1, -I] : Fin 2 → ℂ) :=
  rfl

/-- A lopsided member on `Hⁱ = ℂ`: in each degree the summand `p = 0` is all of `ℂ`, the
others are `0`. -/
def lopsided : HodgeDecomposition (fun _ : ℕ => ℂ) where
  summand _ p := if p = 0 then ⊤ else ⊥
  isInternal _ := isInternal_of_single_top _ 0 fun _ => rfl

/-- In the lopsided member `H^{0,1} = ℂ`. -/
theorem lopsided_hodgeSummand_zero_one : lopsided.hodgeSummand 0 1 = ⊤ :=
  rfl

/-- In the lopsided member `H^{1,0} = 0`: no Hodge symmetry holds in it. -/
theorem lopsided_hodgeSummand_one_zero : lopsided.hodgeSummand 1 0 = ⊥ :=
  rfl

end HodgeDecompositionExamples
