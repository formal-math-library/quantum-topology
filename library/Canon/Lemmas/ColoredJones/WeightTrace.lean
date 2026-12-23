import Canon.Lemmas.ColoredJones.BraidingValues
import Canon.Lemmas.QuantumGroup.Sl2RMatrix.TensorPowerRel

/-!
# Traces of the matrix of a braid word over the labellings of one weight

The matrix `ColoredJones.braidMatrix (n + 1) p w` of a braid word on `p` strands, all of the
colour `n + 1`, preserves the weight `∑ (n - 2 a_i)` of the labellings, so that its trace is the
sum of its traces over the labellings of each weight.  It commutes with the actions of `E`, `F`
and `K` of quantum `sl₂` on the tensor power, also after its entries are mapped to a field, where
the tensor power is a weight representation in the sense of `QuantumGroup.Sl2Weight.IsRep`.

## Main definitions

* `ColoredJones.weightTrace n p w μ`: the sum of the diagonal entries of the matrix of `w` over
  the labellings of weight `μ`.

## Main results

* `ColoredJones.braidMatrix_commute_eAll`: the matrix of a braid word commutes with `E`.
* `ColoredJones.isRep_eAll_fAll_inv`: the tensor power over a field is a weight representation
  when the parameter is not a root of unity.
* `ColoredJones.map_braidMatrix_commute`: the mapped matrix of a braid word commutes with `E`,
  `F` and `K`.
* `ColoredJones.sum_filter_map_braidMatrix`: the diagonal sum of the mapped matrix over one weight
  is the image of the weight trace.
* `ColoredJones.weight_le`: the weights are at most `m n`.
-/

open QuantumGroup QuantumGroup.Sl2RMatrix QuantumGroup.Sl2Weight SiteMatrix

namespace ColoredJones

/-- The trace of the matrix of a braid word over the labellings of weight `μ`. -/
noncomputable def weightTrace (n p : ℕ) (w : List (Fin (p - 1) × Bool)) (μ : ℤ) :
    LaurentPolynomial ℤ :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin p → Fin (n + 1) => weight n p a = μ),
    braidMatrix (n + 1) p w a a

/-- The matrix of a braid word commutes with the action of `E` on the tensor power. -/
theorem braidMatrix_commute_eAll (n m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    Commute (braidMatrix (n + 1) m w) (eAll v n m) := by
  induction w with
  | nil =>
    rw [braidMatrix, YangBaxter.wordMatrix_nil]
    exact Commute.one_left _
  | cons x w ih =>
    unfold braidMatrix at ih ⊢
    rw [YangBaxter.wordMatrix_cons]
    refine Commute.mul_left ?_ ih
    obtain ⟨i, b⟩ := x
    have hne := strand_ne_strandSucc i
    have hij : ((strand i : Fin m) : ℕ) + 1 = ((strandSucc i : Fin m) : ℕ) := rfl
    cases b
    · rw [letterMatrix_false]
      exact (commute_of_mul_eq_one (braiding_mul_braidingInv v n hne)
        (braidingInv_mul_braiding v n hne) (braiding_commute_eAll v n m hij)).smul_left _
    · rw [letterMatrix_true]
      exact (braiding_commute_eAll v n m hij).smul_left _

variable {𝕜 : Type*} [Field 𝕜]

/-- Over a field, with a parameter that is not a root of unity, the tensor power of the Weyl
module is a weight representation for the inverse of `v - v⁻¹`. -/
theorem isRep_eAll_fAll_inv (u : 𝕜ˣ) (hu : ∀ a : ℤ, u ^ a = 1 → a = 0) (n m : ℕ) :
    IsRep u ((u : 𝕜) - ((u⁻¹ : 𝕜ˣ) : 𝕜))⁻¹ (weight n m) (eAll u n m) (fAll u n m) := by
  refine isRep_eAll_fAll u n m (inv_mul_cancel₀ fun h => ?_) hu
  have h2 : u ^ (2 : ℤ) = 1 := by
    rw [sub_eq_zero, Units.val_inj] at h
    rw [zpow_two]
    nth_rewrite 2 [h]
    exact mul_inv_cancel u
  exact absurd (hu 2 h2) (by norm_num)

/-- The matrix of a braid word, with its entries mapped to a field, commutes with the actions
of `E`, `F` and `K` for the image of `v`. -/
theorem map_braidMatrix_commute (φ : LaurentPolynomial ℤ →+* 𝕜) (n m : ℕ)
    (w : List (Fin (m - 1) × Bool)) :
    Commute ((braidMatrix (n + 1) m w).map φ)
        (eAll (Units.map (φ : LaurentPolynomial ℤ →* 𝕜) v) n m) ∧
      Commute ((braidMatrix (n + 1) m w).map φ)
        (fAll (Units.map (φ : LaurentPolynomial ℤ →* 𝕜) v) n m) ∧
      Commute ((braidMatrix (n + 1) m w).map φ)
        (kMat (Units.map (φ : LaurentPolynomial ℤ →* 𝕜) v) (weight n m)) := by
  have key : ∀ {A B : Matrix (Fin m → Fin (n + 1)) (Fin m → Fin (n + 1)) (LaurentPolynomial ℤ)},
      Commute A B → Commute (A.map φ) (B.map φ) := fun {A B} h => by
    rw [Commute, SemiconjBy, ← Matrix.map_mul, ← Matrix.map_mul, h.eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_eAll]
    exact key (braidMatrix_commute_eAll n m w)
  · rw [← map_fAll]
    exact key (braidMatrix_commute_fAll n m w)
  · rw [← kSet_univ_eq_kMat, ← map_kSet]
    exact key (braidMatrix_commute_kSet_univ n m v w)

/-- The sum of the diagonal entries of weight `μ` of the mapped matrix of a braid word is the
image of the weight trace. -/
theorem sum_filter_map_braidMatrix (φ : LaurentPolynomial ℤ →+* 𝕜) (n m : ℕ)
    (w : List (Fin (m - 1) × Bool)) (μ : ℤ) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin m → Fin (n + 1) => weight n m a = μ),
        ((braidMatrix (n + 1) m w).map φ) a a = φ (weightTrace n m w μ) := by
  rw [weightTrace, map_sum]
  rfl

/-- The weights of the labellings of `m` sites are at most `m n`. -/
theorem weight_le (n m : ℕ) (a : Fin m → Fin (n + 1)) : weight n m a ≤ ((m * n : ℕ) : ℤ) := by
  have h : weight n m a ≤ ∑ _l : Fin m, (n : ℤ) :=
    Finset.sum_le_sum fun l _ => by omega
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_mul] at h

end ColoredJones
