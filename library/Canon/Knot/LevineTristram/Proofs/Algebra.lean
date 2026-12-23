/-
The algebraic part of the Levine-Tristram signature theorems.
-/
import Canon.Knot.Trotter.Proofs
import Canon.LinearAlgebra.Matrix.HermitianSignature
import Canon.Lemmas.LevineTristram.SEquivalence
import Canon.Lemmas.LevineTristram.SeifertAlexander
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-!
# Levine-Tristram signatures: the algebra

All Seifert matrices of a knot are S-equivalent, so their polynomials agree up to a power of `t`,
their forms are nonsingular together and have one signature.  A rational isotropic family for
`V ⊕ -W` bounds the difference of the signatures of `V` and `W`.

## Main results

* `Knot.exists_unit_seifertAlexander_eq`: the Alexander polynomial up to a unit.
* `Knot.levineTristram_well_defined`: nonsingularity and independence of the Seifert matrix.
* `Matrix.abs_hermitianSignature_sub_le_of_isotropic`: the bound from an isotropic family.
-/

open scoped Manifold LaurentPolynomial
open Metric

namespace Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Twice the signature of a hermitian matrix is the signature of its realification. -/
theorem two_mul_hermitianSignature_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    2 * A.hermitianSignature = A.realification.signature :=
  (signature_realification_eq_roots hA).symm

/-- At a unit `ω ≠ 1` the form is nonsingular exactly if `det (V - t Vᵀ)` is nonzero at `ω`. -/
theorem det_levineTristramForm_ne_zero_iff_eval₂ {ω : Circle} (hω : ω ≠ 1) (V : Matrix n n ℤ) :
    (levineTristramForm (ω : ℂ) V).det ≠ 0 ↔
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Circle.toUnits ω) V.seifertAlexander ≠ 0 := by
  have h : (ω : ℂ) ≠ 1 := fun e => hω (Circle.ext e)
  refine (det_ltForm_ne_zero_iff (Circle.norm_coe ω) h V).trans
    (Iff.of_eq (congrArg (· ≠ 0) ?_))
  rw [seifertAlexander, RingHom.map_det]
  congr 1
  ext i j
  simp [LaurentPolynomial.eval₂_T, Circle.toUnits_apply, mul_comm]

/-- **An isotropic family bounds the difference of signatures.**  If `k` independent rational
vectors are pairwise orthogonal for `V ⊕ -W`, the signatures of the nonsingular forms of `V` and
`W` differ by at most the total size less `2 k`. -/
theorem abs_hermitianSignature_sub_le_of_isotropic {ω : ℂ} {V : Matrix m m ℤ} {W : Matrix n n ℤ}
    (hV : (levineTristramForm ω V).det ≠ 0) (hW : (levineTristramForm ω W).det ≠ 0) {k : ℕ}
    (x : Fin k → m ⊕ n → ℚ) (hx : LinearIndependent ℚ x)
    (hiso : ∀ a b, x a ⬝ᵥ (fromBlocks V 0 0 (-W)).map (Int.cast : ℤ → ℚ) *ᵥ x b = 0) :
    |(levineTristramForm ω V).hermitianSignature - (levineTristramForm ω W).hermitianSignature| ≤
      (Fintype.card m : ℤ) + Fintype.card n - 2 * k := by
  set y : Fin k → m ⊕ n → ℝ := fun a i => algebraMap ℚ ℝ (x a i) with hy
  have hyi : LinearIndependent ℝ y := linearIndependent_algebraMap_comp_iff.2 hx
  set L := Submodule.span ℝ (Set.range y)
  have hdim : Module.finrank ℝ L = k := (finrank_span_eq_card hyi).trans (Fintype.card_fin k)
  set B := (fromBlocks V 0 0 (-W)).map (Int.cast : ℤ → ℝ) with hB
  have hgen : ∀ a b, y a ⬝ᵥ B *ᵥ y b = 0 := fun a b => by
    have h := congrArg (algebraMap ℚ ℝ) (hiso a b)
    simpa [dotProduct, mulVec, hy, hB, map_sum, map_mul, map_intCast] using h
  have hL : ∀ u ∈ L, ∀ v ∈ L, u ⬝ᵥ B *ᵥ v = 0 := by
    intro u hu v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨a, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨b, rfl⟩
        exact hgen a b
      · simp
      · intro p q _ _ hp hq
        rw [mulVec_add, dotProduct_add, hp, hq, add_zero]
      · intro c p _ hp
        rw [mulVec_smul, dotProduct_smul, hp, smul_zero]
    · simp
    · intro p q _ _ hp hq
      rw [add_dotProduct, hp, hq, add_zero]
    · intro c p _ hp
      rw [smul_dotProduct, hp, smul_zero]
  have hdet : (levineTristramForm ω (fromBlocks V 0 0 (-W))).det ≠ 0 := by
    rw [ltForm_fromBlocks_zero, ltForm_neg, det_fromBlocks_zero₁₂, det_neg]
    exact mul_ne_zero hV (mul_ne_zero (pow_ne_zero _ (by norm_num)) hW)
  have h := abs_signature_ltForm_le_of_isotropic hdet L hL
  rw [ltForm_fromBlocks_zero, ltForm_neg, signature_realification_fromBlocks_zero,
    realification_neg, signature_neg, ← two_mul_hermitianSignature_eq (isHermitian_ltForm ω V),
    ← two_mul_hermitianSignature_eq (isHermitian_ltForm ω W), hdim, Fintype.card_sum,
    Nat.cast_add] at h
  rw [abs_le] at h ⊢
  constructor <;> omega

end Matrix

namespace Knot

/-- Any two Seifert matrices of a knot are S-equivalent. -/
theorem isSEquivalent_seifertMatrices
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {r s : ℕ}
    {V : Matrix (Fin r) (Fin r) ℤ} {W : Matrix (Fin s) (Fin s) ℤ}
    (hV : IsSphereSeifertMatrix K V) (hW : IsSphereSeifertMatrix K W) : V.IsSEquivalent W :=
  sEquivalent_of_isSphereSeifertMatrix_proved K K (Link.IsotopicB.refl _) V W hV hW

/-- The Alexander polynomials of two Seifert matrices of a knot differ by a unit. -/
theorem exists_unit_seifertAlexander_eq
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {r s : ℕ}
    {V : Matrix (Fin r) (Fin r) ℤ} {W : Matrix (Fin s) (Fin s) ℤ}
    (hV : IsSphereSeifertMatrix K V) (hW : IsSphereSeifertMatrix K W) :
    ∃ (e : ℤˣ) (k : ℤ), Matrix.seifertAlexander W =
      LaurentPolynomial.C (e : ℤ) * LaurentPolynomial.T k * Matrix.seifertAlexander V := by
  obtain ⟨k, hk⟩ := (isSEquivalent_seifertMatrices hV hW).exists_seifertAlexander_eq
  exact ⟨1, k, by simpa using hk⟩

/-- **Nonsingularity and independence of the Seifert matrix** of the Levine-Tristram form. -/
theorem levineTristram_well_defined {ω : Circle} (hω : ω ≠ 1)
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : ∃ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSphereSeifertMatrix K V ∧
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Circle.toUnits ω)
        (Matrix.seifertAlexander V) ≠ 0) :
    (∀ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSphereSeifertMatrix K V →
      (Matrix.levineTristramForm (ω : ℂ) V).det ≠ 0) ∧
    ∀ (r s : ℕ) (V : Matrix (Fin r) (Fin r) ℤ) (W : Matrix (Fin s) (Fin s) ℤ),
      IsSphereSeifertMatrix K V → IsSphereSeifertMatrix K W →
      (Matrix.levineTristramForm (ω : ℂ) V).hermitianSignature =
        (Matrix.levineTristramForm (ω : ℂ) W).hermitianSignature := by
  have h : (ω : ℂ) ≠ 1 := fun e => hω (Circle.ext e)
  obtain ⟨r₀, V₀, hV₀, hne⟩ := hK
  refine ⟨fun r V hV => ?_, fun r s V W hV hW => ?_⟩
  · exact ((isSEquivalent_seifertMatrices hV₀ hV).det_ltForm_ne_zero_iff h).1
      ((Matrix.det_levineTristramForm_ne_zero_iff_eval₂ hω V₀).2 hne)
  · have e := (isSEquivalent_seifertMatrices hV hW).signature_ltForm_eq h
    rw [← Matrix.two_mul_hermitianSignature_eq (Matrix.isHermitian_ltForm _ V),
      ← Matrix.two_mul_hermitianSignature_eq (Matrix.isHermitian_ltForm _ W)] at e
    omega

end Knot
