/-
The free orthogonal quantum groups of two by two matrices.
-/
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.QParameter
import Canon.QuantumGroup.FreeOrthogonal
import Canon.QuantumGroup.SUq
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The free orthogonal quantum groups of two by two matrices

Bichon, De Rijdt and Vaes define `A_o(F)` for an invertible matrix `F` such that `F F̄` is a real
scalar `c`, and remark that for two by two matrices one obtains exactly the quantized versions of
`SU(2)`.  This file proves the remark for `CompactMatrixQuantumGroup.freeOrthogonal`: the quantum
group of `F` is `SU_q(2)`, where `q` in `[-1, 1] \ {0}` solves `q + q⁻¹ = -Tr(F* F)/c`, and the
isomorphism carries the fundamental matrix to a conjugate of that of `SU_q(2)` by a unitary matrix
of numbers.

## Main results

* `Checks.FreeOrthogonalTwo.exists_unitary_normalForm`: the normal form of `F`.
* `Checks.FreeOrthogonalTwo.exists_starAlgEquiv`: the isomorphism with `SU_q(2)`.
-/

open Matrix

namespace Checks.FreeOrthogonalTwo

/-- A quadratic form in two complex variables has a zero of norm one. -/
theorem exists_unit_zero (a b d : ℂ) : ∃ z w : ℂ,
    z * starRingEnd ℂ z + w * starRingEnd ℂ w = 1 ∧
    a * (z * z) + b * (z * w) + d * (w * w) = 0 := by
  obtain ⟨z, w, hzw, h⟩ : ∃ z w : ℂ, (z ≠ 0 ∨ w ≠ 0) ∧
      a * (z * z) + b * (z * w) + d * (w * w) = 0 := by
    by_cases ha : a = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [ha]⟩
    · obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (discrim a b d)
      obtain ⟨x, hx⟩ := exists_quadratic_eq_zero ha ⟨s, hs⟩
      exact ⟨x, 1, Or.inr one_ne_zero, by linear_combination hx⟩
  set r : ℝ := Complex.normSq z + Complex.normSq w with hr
  have hpos : 0 < r := by
    rcases hzw with h0 | h0
    · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.2 h0) (Complex.normSq_nonneg w)
    · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z) (Complex.normSq_pos.2 h0)
  set t : ℂ := (((Real.sqrt r)⁻¹ : ℝ) : ℂ) with ht
  have htt : t * t * (r : ℂ) = 1 := by
    rw [ht, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hpos.le,
      inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  have hts : starRingEnd ℂ t = t := Complex.conj_ofReal _
  have hrz : (r : ℂ) = z * starRingEnd ℂ z + w * starRingEnd ℂ w := by
    rw [hr, Complex.ofReal_add, ← Complex.mul_conj, ← Complex.mul_conj]
  refine ⟨t * z, t * w, ?_, ?_⟩
  · rw [map_mul, map_mul, hts]
    linear_combination htt - t * t * hrz
  · linear_combination t * t * h

/-- Congruence by a unitary matrix keeps the product with the entrywise conjugate, when this is
a scalar. -/
theorem mul_map_star_congr {f v : Matrix (Fin 2) (Fin 2) ℂ} {c : ℂ}
    (hv : v ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ)) (hf : f * f.map star = c • 1) :
    v * f * vᵀ * (v * f * vᵀ).map star = c • 1 := by
  obtain ⟨hv1, hv2⟩ := Unitary.mem_iff.1 hv
  have hmul : ∀ x y : Matrix (Fin 2) (Fin 2) ℂ, (x * y).map star = x.map star * y.map star :=
    fun x y => Matrix.map_mul (f := starRingEnd ℂ)
  have hvt : vᵀ * v.map star = 1 := by
    rw [← Matrix.transpose_one, ← hv1, Matrix.transpose_mul]
    rfl
  calc v * f * vᵀ * (v * f * vᵀ).map star
      = v * f * (vᵀ * v.map star) * f.map star * vᵀ.map star := by
        rw [hmul, hmul]
        simp only [Matrix.mul_assoc]
    _ = v * (f * f.map star) * star v := by
        rw [hvt, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
        rfl
    _ = c • 1 := by rw [hf, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hv2]

/-- Congruence by a unitary matrix keeps the trace of `f* f`. -/
theorem trace_congr {f v : Matrix (Fin 2) (Fin 2) ℂ} (hv : v ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
    ((v * f * vᵀ)ᴴ * (v * f * vᵀ)).trace = (fᴴ * f).trace := by
  obtain ⟨hv1, -⟩ := Unitary.mem_iff.1 hv
  have hvt : vᵀ * vᵀᴴ = 1 := by
    rw [← Matrix.transpose_one, ← hv1, Matrix.transpose_mul]
    rfl
  calc ((v * f * vᵀ)ᴴ * (v * f * vᵀ)).trace
      = (vᵀᴴ * (fᴴ * (star v * v) * f * vᵀ)).trace := by
        rw [conjTranspose_mul, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
        rfl
    _ = (fᴴ * f * (vᵀ * vᵀᴴ)).trace := by
        rw [hv1, Matrix.mul_one, trace_mul_comm]
        simp only [Matrix.mul_assoc]
    _ = (fᴴ * f).trace := by rw [hvt, Matrix.mul_one]

/-- A matrix `f` with `f f̄` a non-zero scalar is congruent, by a unitary matrix, to a matrix with
zeros on the diagonal. -/
theorem exists_unitary_antidiagonal {f : Matrix (Fin 2) (Fin 2) ℂ} {c : ℂ} (hc : c ≠ 0)
    (hf : f * f.map star = c • 1) : ∃ v ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ), ∃ a b : ℂ,
      v * f * vᵀ = !![0, a; b, 0] ∧ a * starRingEnd ℂ b = c := by
  obtain ⟨z, w, hzw, h⟩ := exists_unit_zero (f 0 0) (f 0 1 + f 1 0) (f 1 1)
  set v : Matrix (Fin 2) (Fin 2) ℂ := !![z, w; -starRingEnd ℂ w, starRingEnd ℂ z] with hv
  have hvu : v ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [hv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;>
      first | linear_combination hzw | ring
  have hg := mul_map_star_congr hvu hf
  set g := v * f * vᵀ with hgdef
  have h00 : g 0 0 = 0 := by
    rw [hgdef, hv, Matrix.eta_fin_two f]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination h
  have e00 := congrFun (congrFun hg 0) 0
  have e01 := congrFun (congrFun hg 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, h00] at e00 e01
  have h01 : g 0 1 ≠ 0 := fun h0 => hc (by rw [← e00, h0, zero_mul])
  have h11 : g 1 1 = 0 := by
    rcases e01 with h0 | h0
    · exact absurd h0 h01
    · exact h0
  exact ⟨v, hvu, g 0 1, g 1 0, (Matrix.eta_fin_two g).trans (by rw [h00, h11]), e00⟩

/-- **Normal form.**  A matrix `f` with `f f̄ = c` for a real number `c ≠ 0` is congruent, by a
unitary matrix, to a multiple of the matrix `!![0, 1; -q⁻¹, 0]`, where `q` is a real number in
`[-1, 1] \ {0}` with `q + q⁻¹ = -Tr(f* f)/c`. -/
theorem exists_unitary_normalForm {f : Matrix (Fin 2) (Fin 2) ℂ} {c q : ℝ} (hc : c ≠ 0)
    (hf : f * f.map star = (c : ℂ) • 1) (hq : q ≠ 0)
    (hqc : q + q⁻¹ = -(fᴴ * f).trace.re / c) :
    ∃ v ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ), ∃ t : ℂ, t ≠ 0 ∧
      v * f * vᵀ = t • !![0, 1; -(q : ℂ)⁻¹, 0] := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
  obtain ⟨v, hv, a, b, hg, hab⟩ := exists_unitary_antidiagonal hc' hf
  have ha : a ≠ 0 := fun h => hc' (by rw [← hab, h, zero_mul])
  have hb : b ≠ 0 := fun h => hc' (by rw [← hab, h, map_zero, mul_zero])
  have ha' : starRingEnd ℂ a ≠ 0 := (map_ne_zero _).2 ha
  have hba : b * starRingEnd ℂ a = c := by
    have := congrArg (starRingEnd ℂ) hab
    rwa [map_mul, Complex.conj_conj, Complex.conj_ofReal, mul_comm] at this
  have htr : (fᴴ * f).trace.re = Complex.normSq a + Complex.normSq b := by
    rw [← trace_congr hv, hg]
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_apply]
    ring
  have hNB : Complex.normSq a * Complex.normSq b = c * c := by
    rw [← Complex.normSq_ofReal, ← hba, Complex.normSq_mul, Complex.normSq_conj, mul_comm]
  have hN : (Complex.normSq a : ℂ) = a * starRingEnd ℂ a := (Complex.mul_conj a).symm
  have key : (Complex.normSq a + q * c) * (Complex.normSq a * q + c) = 0 := by
    rw [htr] at hqc
    field_simp at hqc
    linear_combination Complex.normSq a * hqc - q * hNB
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
  rcases mul_eq_zero.1 key with h | h
  · have hqb : (q : ℂ) * b = -a := by
      refine mul_right_cancel₀ ha' ?_
      have h' := congrArg (fun x : ℝ => (x : ℂ)) h
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_zero, hN] at h'
      linear_combination h' + (q : ℂ) * hba
    refine ⟨v, hv, a, ha, ?_⟩
    have hb' : b = a * -(q : ℂ)⁻¹ := by
      field_simp
      linear_combination hqb
    rw [hg]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb']
  · have hqa : (q : ℂ) * a = -b := by
      refine mul_right_cancel₀ ha' ?_
      have h' := congrArg (fun x : ℝ => (x : ℂ)) h
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_zero, hN] at h'
      linear_combination h' + hba
    have hs : !![0, 1; 1, 0] ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
      refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
    refine ⟨!![0, 1; 1, 0] * v, mul_mem hs hv, b, hb, ?_⟩
    have ha'' : a = b * -(q : ℂ)⁻¹ := by
      field_simp
      linear_combination hqa
    have e : !![0, 1; 1, 0] * v * f * (!![0, 1; 1, 0] * v)ᵀ =
        !![0, 1; 1, 0] * (v * f * vᵀ) * (!![0, 1; 1, 0])ᵀ := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [e, hg]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha'', Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Matrices of numbers in a `*`-algebra -/

section Scalars

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

/-- The entrywise adjoint of the product with a matrix of numbers on the left. -/
theorem map_star_scalar_mul (v : Matrix (Fin 2) (Fin 2) ℂ) (s : Matrix (Fin 2) (Fin 2) B) :
    (v.map (algebraMap ℂ B) * s).map star = (v.map star).map (algebraMap ℂ B) * s.map star := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, star_sum, star_mul, ← algebraMap_star_comm]
  exact Finset.sum_congr rfl fun k _ => (Algebra.commutes _ _).symm

/-- The entrywise adjoint of the product with a matrix of numbers on the right. -/
theorem map_star_mul_scalar (v : Matrix (Fin 2) (Fin 2) ℂ) (s : Matrix (Fin 2) (Fin 2) B) :
    (s * v.map (algebraMap ℂ B)).map star = s.map star * (v.map star).map (algebraMap ℂ B) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, star_sum, star_mul, ← algebraMap_star_comm]
  exact Finset.sum_congr rfl fun k _ => Algebra.commutes _ _

/-- A unitary matrix of numbers is unitary over every `*`-algebra. -/
theorem map_algebraMap_mem_unitary {v : Matrix (Fin 2) (Fin 2) ℂ}
    (hv : v ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
    v.map (algebraMap ℂ B) ∈ unitary (Matrix (Fin 2) (Fin 2) B) := by
  obtain ⟨h1, h2⟩ := Unitary.mem_iff.1 hv
  have hs : star (v.map (algebraMap ℂ B)) = (star v).map (algebraMap ℂ B) :=
    Matrix.ext fun i j => (algebraMap_star_comm _).symm
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩
  · rw [hs, ← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [hs, ← Matrix.map_mul, h2, Matrix.map_one _ (map_zero _) (map_one _)]

/-- **Change of the parameter.**  If `s f = f s̄` and `v` is a unitary matrix of numbers, then
`(v s v*) (v f vᵀ) = (v f vᵀ) (v s v*)‾`. -/
theorem conj_mul_congr {f v : Matrix (Fin 2) (Fin 2) ℂ} {s : Matrix (Fin 2) (Fin 2) B}
    (hv : v ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ))
    (hs : s * f.map (algebraMap ℂ B) = f.map (algebraMap ℂ B) * s.map star) :
    v.map (algebraMap ℂ B) * s * (star v).map (algebraMap ℂ B) *
        (v * f * vᵀ).map (algebraMap ℂ B) =
      (v * f * vᵀ).map (algebraMap ℂ B) *
        (v.map (algebraMap ℂ B) * s * (star v).map (algebraMap ℂ B)).map star := by
  obtain ⟨h1, -⟩ := Unitary.mem_iff.1 hv
  have hvt : vᵀ * v.map star = 1 := by
    rw [← Matrix.transpose_one, ← h1, Matrix.transpose_mul]
    rfl
  have hss : (star v).map star = vᵀ := Matrix.ext fun i j => star_star _
  have e1 : (star v).map (algebraMap ℂ B) * (v * f * vᵀ).map (algebraMap ℂ B) =
      f.map (algebraMap ℂ B) * vᵀ.map (algebraMap ℂ B) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1,
      Matrix.one_mul]
  have e2 : (v * f * vᵀ).map (algebraMap ℂ B) * (v.map star).map (algebraMap ℂ B) =
      v.map (algebraMap ℂ B) * f.map (algebraMap ℂ B) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, Matrix.mul_assoc, hvt, Matrix.mul_one]
  rw [map_star_mul_scalar, map_star_scalar_mul, hss, Matrix.mul_assoc _ _ ((v * f * vᵀ).map _), e1]
  simp only [← Matrix.mul_assoc]
  rw [e2, Matrix.mul_assoc _ s, hs]
  simp only [Matrix.mul_assoc]

end Scalars

/-! ### The isomorphism -/

section SUq

open CompactMatrixQuantumGroup

variable (q : ℝ)

/-- A two by two matrix `w` with `w F_q = F_q w̄`, for `F_q = !![0, 1; -q⁻¹, 0]`, has the shape of
the fundamental matrix of `SU_q(2)`, and conversely. -/
theorem mul_eq_mul_map_star_iff (hq : q ≠ 0) {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    [StarModule ℂ B] (w : Matrix (Fin 2) (Fin 2) B) :
    w * (!![0, 1; -(q : ℂ)⁻¹, 0] : Matrix (Fin 2) (Fin 2) ℂ).map (algebraMap ℂ B) =
        (!![0, 1; -(q : ℂ)⁻¹, 0] : Matrix (Fin 2) (Fin 2) ℂ).map (algebraMap ℂ B) * w.map star ↔
      w = SUq.twoByTwo q (w 0 0) (w 1 0) := by
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
  have hsmul : ∀ b : B, star ((q : ℂ) • b) = (q : ℂ) • star b := fun b => by
    rw [star_smul, Complex.star_def, Complex.conj_ofReal]
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one, -Complex.coe_smul]
      at h00 h01
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · simp [SUq.twoByTwo, ← h00, smul_smul, hq', -Complex.coe_smul]
    · rfl
    · simp [SUq.twoByTwo, h01]
  · intro h
    rw [h]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SUq.twoByTwo, Matrix.mul_apply, Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one,
        smul_smul, hq', hsmul, -Complex.coe_smul]

/-- The relation `w f = f w̄` does not change when `f` is multiplied by a number other than zero. -/
theorem mul_smul_eq_iff {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    {w : Matrix (Fin 2) (Fin 2) B} {f : Matrix (Fin 2) (Fin 2) ℂ} {t : ℂ} (ht : t ≠ 0) :
    w * (t • f).map (algebraMap ℂ B) = (t • f).map (algebraMap ℂ B) * w.map star ↔
      w * f.map (algebraMap ℂ B) = f.map (algebraMap ℂ B) * w.map star := by
  have h : (t • f).map (algebraMap ℂ B) = t • f.map (algebraMap ℂ B) :=
    Matrix.ext fun i j => by
      rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
        Matrix.map_apply, Algebra.smul_def]
  rw [h, Matrix.mul_smul, Matrix.smul_mul]
  exact (smul_right_injective _ ht).eq_iff

open FreeOrthogonal in
/-- **The free orthogonal quantum groups of two by two matrices are the quantum groups
`SU_q(2)`.**  For an invertible two by two matrix `F` with `F F̄ = c`, a real number, let `q` in
`[-1, 1] \ {0}` solve `q + q⁻¹ = -Tr(F* F)/c`.  Then there is an isomorphism of the C*-algebras of
`O⁺(F)` and `SU_q(2)` which carries the fundamental matrix of the first to the conjugate of that
of the second by a unitary matrix of numbers. -/
theorem exists_starAlgEquiv (F : GL (Fin 2) ℂ) {c : ℝ} (hF : IsAdmissibleParameter F c) :
    ∃ (q : ℝ) (hq : q ≠ 0) (v : Matrix (Fin 2) (Fin 2) ℂ)
      (e : (freeOrthogonal F).carrier ≃⋆ₐ[ℂ] (SUq q hq).carrier),
      IsDeformationParameter F c q ∧ v ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) ∧
        (freeOrthogonal F).fund.map e =
          (star v).map (algebraMap ℂ _) * (SUq q hq).fund * v.map (algebraMap ℂ _) := by
  have hF' : (F : Matrix (Fin 2) (Fin 2) ℂ) * (F : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ) =
      (c : ℂ) • 1 := hF
  have hc : c ≠ 0 := FreeOrth.ne_zero_of_mul_conj
    ((Matrix.isUnit_iff_isUnit_det _).1 F.isUnit) hF'
  obtain ⟨q, ⟨hq1, hq, hqc⟩, -⟩ := FreeOrth.existsUnique_qParameter le_rfl hc hF'
  obtain ⟨v, hv, t, ht, hn⟩ := exists_unitary_normalForm hc hF hq hqc
  obtain ⟨hv1, hv2⟩ := Unitary.mem_iff.1 hv
  have hvs : star v ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := Unitary.star_mem hv
  set A := (freeOrthogonal F).carrier
  set B := (SUq q hq).carrier
  set u : Matrix (Fin 2) (Fin 2) A := (freeOrthogonal F).fund
  set s : Matrix (Fin 2) (Fin 2) B := (SUq q hq).fund
  have hscal : ∀ {C : Type} [Ring C] [Algebra ℂ C] (x y : Matrix (Fin 2) (Fin 2) ℂ),
      x * y = 1 → x.map (algebraMap ℂ C) * y.map (algebraMap ℂ C) = 1 := fun x y h => by
    rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]
  -- the homomorphism to `SU_q(2)`
  set b : Matrix (Fin 2) (Fin 2) B :=
    (star v).map (algebraMap ℂ B) * s * v.map (algebraMap ℂ B) with hb
  have hbu : b ∈ unitary (Matrix (Fin 2) (Fin 2) B) :=
    mul_mem (mul_mem (map_algebraMap_mem_unitary hvs) (SUq q hq).fund_mem_unitary)
      (map_algebraMap_mem_unitary hv)
  have hbF : b * scalar F B = scalar F B * b.map star := by
    have h := conj_mul_congr hvs ((mul_smul_eq_iff ht).2
      ((mul_eq_mul_map_star_iff q hq s).2 (Matrix.eta_fin_two s)))
    have hback : star v * (v * (F : Matrix (Fin 2) (Fin 2) ℂ) * vᵀ) * (star v)ᵀ = F := by
      have hvt : vᵀ * (star v)ᵀ = 1 := by rw [← Matrix.transpose_mul, hv1, Matrix.transpose_one]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hv1, Matrix.one_mul, Matrix.mul_assoc, hvt,
        Matrix.mul_one]
    rwa [← hn, star_star, hback] at h
  have hbr := (eval_relations_iff F fun p => b p.1 p.2).2 ⟨hbu, hbF⟩
  set φ : A →⋆ₐ[ℂ] B := UniversalCStarAlgebra.lift (isBoundedRelations F) _ hbr
  have hφu : u.map φ = b := Matrix.ext fun i j =>
    UniversalCStarAlgebra.lift_gen (isBoundedRelations F) _ hbr (i, j)
  -- the homomorphism from `SU_q(2)`
  set w : Matrix (Fin 2) (Fin 2) A :=
    v.map (algebraMap ℂ A) * u * (star v).map (algebraMap ℂ A) with hw
  have hwu : w ∈ unitary (Matrix (Fin 2) (Fin 2) A) :=
    mul_mem (mul_mem (map_algebraMap_mem_unitary hv) (freeOrthogonal F).fund_mem_unitary)
      (map_algebraMap_mem_unitary hvs)
  have hwq : w = SUq.twoByTwo q (w 0 0) (w 1 0) := by
    have h := conj_mul_congr hv (fundMatrix_spec F).2
    rw [hn] at h
    exact (mul_eq_mul_map_star_iff q hq w).1 ((mul_smul_eq_iff ht).1 h)
  have hwr := (SUq.eval_relations_iff q ![w 0 0, w 1 0]).2 (hwq ▸ hwu)
  set ψ : B →⋆ₐ[ℂ] A := UniversalCStarAlgebra.lift (SUq.isBoundedRelations q) _ hwr
  have hψs : s.map ψ = w := by
    refine (SUq.map_twoByTwo q ψ (s 0 0) (s 1 0)).trans (Eq.trans ?_ hwq.symm)
    rw [show ψ (s 0 0) = w 0 0 from UniversalCStarAlgebra.lift_gen _ _ hwr 0,
      show ψ (s 1 0) = w 1 0 from UniversalCStarAlgebra.lift_gen _ _ hwr 1]
  -- they are inverse to each other
  have hmapA : ∀ x : Matrix (Fin 2) (Fin 2) ℂ,
      (x.map (algebraMap ℂ A)).map φ = x.map (algebraMap ℂ B) := fun x =>
    Matrix.ext fun i j => AlgHomClass.commutes φ _
  have hmapB : ∀ x : Matrix (Fin 2) (Fin 2) ℂ,
      (x.map (algebraMap ℂ B)).map ψ = x.map (algebraMap ℂ A) := fun x =>
    Matrix.ext fun i j => AlgHomClass.commutes ψ _
  have hwφ : w.map φ = s := by
    rw [hw, Matrix.map_mul, Matrix.map_mul, hmapA, hmapA, hφu, hb]
    simp only [← Matrix.mul_assoc]
    rw [hscal _ _ hv2, Matrix.one_mul, Matrix.mul_assoc, hscal _ _ hv2, Matrix.mul_one]
  have hbψ : b.map ψ = u := by
    rw [hb, Matrix.map_mul, Matrix.map_mul, hmapB, hmapB, hψs, hw]
    simp only [← Matrix.mul_assoc]
    rw [hscal _ _ hv1, Matrix.one_mul, Matrix.mul_assoc, hscal _ _ hv1, Matrix.mul_one]
  have h₁ : ψ.comp φ = StarAlgHom.id ℂ A := UniversalCStarAlgebra.hom_ext _ fun x =>
    (congrArg ψ (congrFun (congrFun hφu x.1) x.2)).trans (congrFun (congrFun hbψ x.1) x.2)
  have h₂ : φ.comp ψ = StarAlgHom.id ℂ B := UniversalCStarAlgebra.hom_ext _ (Fin.forall_fin_two.2
    ⟨(congrArg φ (congrFun (congrFun hψs 0) 0)).trans (congrFun (congrFun hwφ 0) 0),
      (congrArg φ (congrFun (congrFun hψs 1) 0)).trans (congrFun (congrFun hwφ 1) 0)⟩)
  exact ⟨q, hq, v, StarAlgEquiv.ofStarAlgHom φ ψ h₁ h₂, ⟨hq1, hq, hqc⟩, hv, hφu⟩

end SUq

end Checks.FreeOrthogonalTwo
