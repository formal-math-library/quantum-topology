/-
The states which circuits of a given depth prepare.
-/
import Canon.Lemmas.Quantum.ReducedState
import Canon.Quantum.CircuitDepth
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# States prepared by circuits

## Main results

* `Checks.PreparedStates.isPreparableInDepth_iff_sum`: the states which circuits of a given depth
  prepare, by their matrix entries.
* `Checks.PreparedStates.isPreparableInDepth_pure_iff`: a pure state can be prepared in depth `d`
  exactly when some circuit of this depth yields it on the register, next to some state of the
  ancillas.
* `Checks.PreparedStates.circuitDepth_le_iff`: the circuit depth is the least such depth.
-/

open Quantum Matrix
open scoped ComplexConjugate ComplexOrder

namespace Checks.PreparedStates

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d d' : ℕ}

/-- A circuit has every larger depth as well: the identity is a layer. -/
theorem isTwoQubitCircuit_mono {U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} (h : d ≤ d')
    (hU : IsTwoQubitCircuit d U) : IsTwoQubitCircuit d' U := by
  induction h with
  | refl => exact hU
  | step _ ih =>
    obtain ⟨L, hL, hU⟩ := ih
    refine ⟨Fin.cons 1 L, Fin.cases ⟨0, nofun, nofun, nofun, nofun, nofun, rfl⟩ hL, ?_⟩
    rw [hU, List.ofFn_succ]
    simp

/-- **The circuit depth** is the least depth in which a state can be prepared. -/
theorem circuitDepth_le_iff {ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} :
    circuitDepth ρ ≤ d ↔ IsPreparableInDepth d ρ := by
  refine ⟨fun h => ?_, fun h => iInf₂_le d h⟩
  by_contra hd
  refine (ENat.natCast_lt_natCast.2 d.lt_succ_self).not_ge ((le_iInf₂ fun d' hd' => ?_).trans h)
  refine ENat.natCast_le_natCast.2 (Nat.succ_le_of_lt (lt_of_not_ge fun hle => hd ?_))
  obtain ⟨a, U, hU, hρ⟩ := hd'
  exact ⟨a, U, isTwoQubitCircuit_mono hle hU, hρ⟩

section Amplitudes

variable {a : ℕ} (Ψ : QubitSpace (ι ⊕ Fin a))

/-- The amplitudes of a state of the register and the ancillas, as a matrix with a row for every
configuration of the register. -/
def table : Matrix (ι → ZMod 2) (Fin a → ZMod 2) ℂ :=
  Matrix.of fun x z => Ψ.ofLp (Sum.elim x z)

/-- The state of the register alone is the Gram matrix of the rows of amplitudes. -/
theorem reducedState_register :
    (reducedState (L := fun _ => ZMod 2) (Finset.univ.map Function.Embedding.inl) Ψ).submatrix
      (fun x q => Sum.elim x 0 q.1) (fun x q => Sum.elim x 0 q.1) = table Ψ * (table Ψ)ᴴ := by
  ext x y
  let A : Finset (ι ⊕ Fin a) := Finset.univ.map Function.Embedding.inl
  let e : (Fin a → ZMod 2) ≃ ({q // q ∉ A} → ZMod 2) :=
    { toFun := fun z q => Sum.elim 0 z q.1
      invFun := fun w j => w ⟨.inr j, by simp [A]⟩
      left_inv := fun _ => rfl
      right_inv := fun w => funext fun q => by
        obtain ⟨i | j, hq⟩ := q
        · exact absurd (Finset.mem_map_of_mem _ (Finset.mem_univ i)) hq
        · rfl }
  have he : ∀ (u : ι → ZMod 2) z, (Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ => ZMod 2).symm
      (fun q => Sum.elim u 0 q.1, e z) = Sum.elim u z := fun u z => funext fun q => by
    rcases q with i | j
    · simp [Equiv.piEquivPiSubtypeProd, A]
    · simp [Equiv.piEquivPiSubtypeProd, A]
      rfl
  rw [Matrix.submatrix_apply, reducedState_eq_sum, Matrix.mul_apply, ← e.sum_comp]
  exact Finset.sum_congr rfl fun z _ => by rw [he, he]; rfl

/-- The trace of the state of the register is the square of the norm. -/
theorem trace_table_mul : (table Ψ * (table Ψ)ᴴ).trace = (‖Ψ‖ : ℂ) ^ 2 := by
  refine Eq.trans ?_ (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) Ψ)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    ← (Equiv.sumArrowEquivProdArrow ι (Fin a) (ZMod 2)).symm.sum_comp, Fintype.sum_prod_type]
  rfl

end Amplitudes

/-- **Preparation in depth `d`.**  Some circuit of depth `d` carries `|0…0⟩` to a state whose
partial trace over the ancillas is `ρ`. -/
theorem isPreparableInDepth_iff_sum {ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} :
    IsPreparableInDepth d ρ ↔
      ∃ (a : ℕ) (U : unitary (QubitSpace (ι ⊕ Fin a) →L[ℂ] QubitSpace (ι ⊕ Fin a))),
        IsTwoQubitCircuit d U ∧ ∀ x y, ρ x y = ∑ z,
          (U.1 (EuclideanSpace.single 0 1)).ofLp (Sum.elim x z) *
            star ((U.1 (EuclideanSpace.single 0 1)).ofLp (Sum.elim y z)) := by
  refine exists_congr fun a => exists_congr fun U => and_congr_right fun _ => ?_
  rw [reducedState_register]
  exact Matrix.ext_iff.symm

/-- **Pure states.**  A unit vector `ψ` can be prepared in depth `d` exactly when some circuit of
depth `d` carries `|0…0⟩` to the product of `ψ` with a state of the ancillas. -/
theorem isPreparableInDepth_pure_iff {ψ : QubitSpace ι} (hψ : ‖ψ‖ = 1) :
    IsPreparableInDepth d (vecMulVec ψ.ofLp (star ψ.ofLp)) ↔
      ∃ (a : ℕ) (U : unitary (QubitSpace (ι ⊕ Fin a) →L[ℂ] QubitSpace (ι ⊕ Fin a)))
        (φ : QubitSpace (Fin a)), IsTwoQubitCircuit d U ∧ ∀ x z,
          (U.1 (EuclideanSpace.single 0 1)).ofLp (Sum.elim x z) = ψ.ofLp x * φ.ofLp z := by
  have hψ' : star ψ.ofLp ⬝ᵥ ψ.ofLp = 1 := by
    have := EuclideanSpace.inner_eq_star_dotProduct ψ ψ
    rw [inner_self_eq_norm_sq_to_K, hψ] at this
    simpa [dotProduct_comm] using this.symm
  unfold IsPreparableInDepth
  refine exists_congr fun a => exists_congr fun U => ?_
  rw [exists_and_left]
  refine and_congr_right fun _ => ?_
  rw [reducedState_register]
  set M := table (U.1 (EuclideanSpace.single 0 1)) with hM
  set P := vecMulVec ψ.ofLp (star ψ.ofLp) with hP
  have hPP : P * P = P := by
    rw [hP, vecMulVec_mul_vecMulVec, hψ', one_smul]
  have hPH : Pᴴ = P := by
    rw [hP, conjTranspose_vecMulVec, star_star]
  constructor
  · intro h
    have h0 : M - P * M = 0 := by
      rw [← self_mul_conjTranspose_eq_zero, conjTranspose_sub, conjTranspose_mul, hPH,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc P M, ← Matrix.mul_assoc M,
        ← Matrix.mul_assoc (P * M), Matrix.mul_assoc P M, ← h, hPP, hPP, sub_self]
    refine ⟨WithLp.toLp 2 (star ψ.ofLp ᵥ* M), fun x z => ?_⟩
    have h1 := congrFun₂ (sub_eq_zero.1 h0) x z
    rw [hP, vecMulVec_mul] at h1
    exact h1
  · rintro ⟨φ, hφ⟩
    have hMφ : M = vecMulVec ψ.ofLp φ.ofLp := Matrix.ext hφ
    have h : M * Mᴴ = (φ.ofLp ⬝ᵥ star φ.ofLp) • P := by
      rw [hMφ, conjTranspose_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_smul]
    have h1 : (M * Mᴴ).trace = 1 := by
      rw [hM, trace_table_mul, ContinuousLinearMap.norm_map_of_mem_unitary U.2]
      simp
    rw [h, trace_smul, hP, trace_vecMulVec, dotProduct_comm ψ.ofLp, hψ', smul_eq_mul, mul_one] at h1
    rw [h, h1, one_smul]

end Checks.PreparedStates
