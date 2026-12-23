import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Insulators as charge-conserving systems of Majorana modes

On `n ⊕ n` particles and holes let `C` be conjugation followed by the exchange of the summands and
`Q = diag(i, -i)` the charge.  A gapped family with particle-hole symmetry `C` that commutes with
`Q` is the double `diag(H(k), -H(-k)*)` of a gapped family `H` without it, which has time reversal
`U` exactly if the double has `diag(U, U*)`, an antiunitary commuting with `C` and anticommuting
with `Q`.  So the classes A, AI and AII are class D with the further generators `Q` and `T`, and
likewise AIII with a chiral generator `S` doubled to `diag(S, S*)`.

## Main results

* `AltlandZirnbauer.chargeConserving_iff`: the doubles.
* `AltlandZirnbauer.double_time_iff`: time reversal of a double.
* `AltlandZirnbauer.double_chiral_iff`: the chiral symmetry of a double.
-/

namespace AltlandZirnbauer

open Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [InvolutiveNeg K]

/-- The double of a family. -/
def chargeDouble (H : K → Matrix n n ℂ) (k : K) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks (H k) 0 0 (-(H (-k)).map (starRingEnd ℂ))

/-- The gapped families with particle-hole symmetry that commute with the charge are the doubles
of the gapped families. -/
theorem chargeConserving_iff (X : K → Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    (∀ k, (X k)ᴴ = X k ∧ IsUnit (X k) ∧
      fromBlocks 0 1 1 0 * (X k).map (starRingEnd ℂ) = -(X (-k) * fromBlocks 0 1 1 0) ∧
      X k * fromBlocks (Complex.I • 1) 0 0 (-Complex.I • 1) =
        fromBlocks (Complex.I • 1) 0 0 (-Complex.I • 1) * X k) ↔
      ∃ H : K → Matrix n n ℂ, (∀ k, (H k)ᴴ = H k ∧ IsUnit (H k)) ∧ X = chargeDouble H := by
  refine ⟨fun h => ?_, ?_⟩
  · have hd : ∀ k, (X k).toBlocks₁₂ = 0 ∧ (X k).toBlocks₂₁ = 0 := fun k => by
      have e := (h k).2.2.2
      rw [← fromBlocks_toBlocks (X k), fromBlocks_multiply, fromBlocks_multiply,
        fromBlocks_inj] at e
      have hI : ∀ z : ℂ, Complex.I * z = -(Complex.I * z) → z = 0 := fun z hz =>
        (mul_eq_zero.1 (CharZero.eq_neg_self_iff.1 hz)).resolve_left Complex.I_ne_zero
      constructor
      · ext i j
        have e₁ := congrFun₂ e.2.1 i j
        simp at e₁
        exact hI _ e₁.symm
      · ext i j
        have e₁ := congrFun₂ e.2.2.1 i j
        simp at e₁
        exact hI _ e₁
    have hX : ∀ k, X k = fromBlocks (X k).toBlocks₁₁ 0 0 (X k).toBlocks₂₂ := fun k => by
      conv_lhs => rw [← fromBlocks_toBlocks (X k)]
      rw [(hd k).1, (hd k).2]
    have h22 : ∀ k, (X k).toBlocks₂₂ = -((X (-k)).toBlocks₁₁).map (starRingEnd ℂ) := fun k => by
      have e := (h (-k)).2.2.1
      rw [neg_neg, hX k, hX (-k), fromBlocks_map, fromBlocks_multiply, fromBlocks_multiply,
        fromBlocks_neg, fromBlocks_inj] at e
      have e₁ := e.2.2.1
      simp only [one_mul, mul_one, zero_mul, add_zero, zero_add] at e₁
      rw [e₁, neg_neg]
    refine ⟨fun k => (X k).toBlocks₁₁, fun k => ⟨?_, ?_⟩, funext fun k => ?_⟩
    · have e := (h k).1
      rw [hX k, fromBlocks_conjTranspose, fromBlocks_inj] at e
      exact e.1
    · have e := (h k).2.1
      rw [hX k, isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁, IsUnit.mul_iff] at e
      exact (isUnit_iff_isUnit_det _).2 e.1
    · conv_lhs => rw [hX k, h22 k]
      rfl
  · rintro ⟨H, hH, rfl⟩ k
    have hmap : ∀ A : Matrix n n ℂ, (-A).map (starRingEnd ℂ) = -A.map (starRingEnd ℂ) :=
      fun A => Matrix.map_neg _ (map_neg _) A
    have hinv : ∀ A : Matrix n n ℂ, (A.map (starRingEnd ℂ)).map (starRingEnd ℂ) = A := fun A => by
      ext i j; simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [chargeDouble, fromBlocks_conjTranspose, (hH k).1, conjTranspose_neg,
        conjTranspose_zero,
        show ((H (-k)).map (starRingEnd ℂ))ᴴ = ((H (-k))ᴴ).map (starRingEnd ℂ) from rfl,
            (hH (-k)).1]
    · rw [isUnit_iff_isUnit_det, chargeDouble, det_fromBlocks_zero₂₁, IsUnit.mul_iff,
        ← isUnit_iff_isUnit_det, ← isUnit_iff_isUnit_det, IsUnit.neg_iff]
      exact ⟨(hH k).2, (hH (-k)).2.map (starRingEnd ℂ).mapMatrix⟩
    · simp [chargeDouble, fromBlocks_map, fromBlocks_multiply, fromBlocks_neg, hmap, hinv]
    · simp [chargeDouble, fromBlocks_multiply]

/-- A family has time reversal `U` exactly if its double has `diag(U, U*)`, which squares as `U`
does, commutes with `C` and anticommutes with the charge. -/
theorem double_time_iff (H : K → Matrix n n ℂ) (U : Matrix n n ℂ) {a : ℂ}
    (hU : U * U.map (starRingEnd ℂ) = a • 1) (ha : starRingEnd ℂ a = a) :
    let M := fromBlocks U 0 0 (U.map (starRingEnd ℂ))
    M * M.map (starRingEnd ℂ) = a • 1 ∧
      M * (fromBlocks 0 1 1 0 : Matrix (n ⊕ n) (n ⊕ n) ℂ) =
        fromBlocks 0 1 1 0 * M.map (starRingEnd ℂ) ∧
      M * (fromBlocks (Complex.I • 1) 0 0 (-Complex.I • 1) : Matrix (n ⊕ n) (n ⊕ n) ℂ).map
          (starRingEnd ℂ) = -(fromBlocks (Complex.I • 1) 0 0 (-Complex.I • 1) * M) ∧
      ((∀ k, M * (chargeDouble H k).map (starRingEnd ℂ) = chargeDouble H (-k) * M) ↔
        ∀ k, U * (H k).map (starRingEnd ℂ) = H (-k) * U) := by
  intro M
  have hinv : ∀ A : Matrix n n ℂ, (A.map (starRingEnd ℂ)).map (starRingEnd ℂ) = A := fun A => by
    ext i j; simp
  have hmap : ∀ A : Matrix n n ℂ, (-A).map (starRingEnd ℂ) = -A.map (starRingEnd ℂ) :=
    fun A => Matrix.map_neg _ (map_neg _) A
  have hsm : ∀ c : ℂ, (c • (1 : Matrix n n ℂ)).map (starRingEnd ℂ) = starRingEnd ℂ c • 1 :=
    fun c => by ext i j; rcases eq_or_ne i j with rfl | h <;> simp [*]
  have hU' : U.map (starRingEnd ℂ) * U = a • 1 := by
    have e := congrArg (fun A : Matrix n n ℂ => A.map (starRingEnd ℂ)) hU
    simpa [Matrix.map_mul, hinv, hsm, ha] using e
  refine ⟨?_, ?_, ?_, ⟨fun h k => ?_, fun h k => ?_⟩⟩
  · simp [M, fromBlocks_map, fromBlocks_multiply, hinv, hU, hU']
    rw [← fromBlocks_one, fromBlocks_smul, smul_zero]
  · simp [M, fromBlocks_map, fromBlocks_multiply, hinv]
  · simp [M, fromBlocks_map, fromBlocks_multiply, fromBlocks_neg, hmap, hsm]
  · have e := h k
    simp only [M, chargeDouble, fromBlocks_map, fromBlocks_multiply, fromBlocks_inj] at e
    simpa using e.1
  · have e := congrArg (fun A : Matrix n n ℂ => A.map (starRingEnd ℂ)) (h (-k))
    simp only [Matrix.map_mul, hinv, neg_neg] at e
    simp [M, chargeDouble, fromBlocks_map, fromBlocks_multiply, hmap, hinv, h k, e]

/-- A family has chiral symmetry `S` exactly if its double has `diag(S, S*)`, which commutes with
`C` and with the charge. -/
theorem double_chiral_iff (H : K → Matrix n n ℂ) (S : Matrix n n ℂ) :
    let M := fromBlocks S 0 0 (S.map (starRingEnd ℂ))
    (fromBlocks 0 1 1 0 : Matrix (n ⊕ n) (n ⊕ n) ℂ) * M.map (starRingEnd ℂ) =
        M * fromBlocks 0 1 1 0 ∧
      M * fromBlocks (Complex.I • 1) 0 0 (-Complex.I • 1) =
        fromBlocks (Complex.I • 1) 0 0 (-Complex.I • 1) * M ∧
      ((∀ k, M * chargeDouble H k = -(chargeDouble H k * M)) ↔
        ∀ k, S * H k = -(H k * S)) := by
  intro M
  have hinv : ∀ A : Matrix n n ℂ, (A.map (starRingEnd ℂ)).map (starRingEnd ℂ) = A := fun A => by
    ext i j; simp
  refine ⟨?_, ?_, ⟨fun h k => ?_, fun h k => ?_⟩⟩
  · simp [M, fromBlocks_map, fromBlocks_multiply, hinv]
  · simp [M, fromBlocks_multiply]
  · have e := h k
    simp only [M, chargeDouble, fromBlocks_multiply, fromBlocks_neg, fromBlocks_inj] at e
    simpa using e.1
  · have e := congrArg (fun A : Matrix n n ℂ => A.map (starRingEnd ℂ)) (h (-k))
    simp only [Matrix.map_neg _ (map_neg (starRingEnd ℂ)), Matrix.map_mul] at e
    simp [M, chargeDouble, fromBlocks_multiply, fromBlocks_neg, h k, e]

end AltlandZirnbauer
