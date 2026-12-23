import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Conjugation by a diagonal matrix over an imperfect field

Let `F` be a field of characteristic two with an element `t` that is not a square and not of the
form `x² + x`, and let `Ω` be a separable closure of `F`.  Let `a ∈ Ω` be a root of `x² + x = t`, and
let `τ` be an automorphism of `Ω` over `F` that moves `a`.  Then `a / τ a` is not a square in `Ω`, so
that conjugation by `diag(a / τ a, 1)`, an inner automorphism of `SL₂` over `Ω` in the sense of the
adjoint group, is not conjugation by an element of `SL(2, Ω)`.

## Main results

* `ComplementaryLemmas.InnerTwist.diagConj`: conjugation by `diag(c, 1)` on `SL(2, R)`.
* `ComplementaryLemmas.InnerTwist.diagConj_sq`: it is conjugation by `diag(s, s⁻¹)` when `c = s²`.
* `ComplementaryLemmas.InnerTwist.isSquare_of_diagConj_eq_conj`: over a field it is conjugation by an element
  of `SL(2, Ω)` only if `c` is a square.
* `ComplementaryLemmas.InnerTwist.exists_div_not_isSquare`: the elements `a` and `τ`.
* `ComplementaryLemmas.InnerTwist.not_isSquare_ratFunc_X`, `ratFunc_sq_add_ne_X`: the field of rational
  functions in one variable over a field of characteristic two contains such an element `t`.
-/

namespace ComplementaryLemmas.InnerTwist

open Matrix

section Matrices

variable {R : Type*} [CommRing R]

/-- The matrix `diag(c, 1) M diag(c, 1)⁻¹`. -/
def conjMatrix (c : Rˣ) (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  !![M 0 0, c * M 0 1; (c⁻¹ : Rˣ) * M 1 0, M 1 1]

theorem conjMatrix_mul (c : Rˣ) (M N : Matrix (Fin 2) (Fin 2) R) :
    conjMatrix c (M * N) = conjMatrix c M * conjMatrix c N := by
  have h := c.mul_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conjMatrix, mul_apply, Fin.sum_univ_two]
  · linear_combination -(M 0 1 * N 1 0) * h
  · ring
  · ring
  · linear_combination -(M 1 0 * N 0 1) * h

theorem conjMatrix_inv_conjMatrix (c : Rˣ) (M : Matrix (Fin 2) (Fin 2) R) :
    conjMatrix c⁻¹ (conjMatrix c M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conjMatrix]

theorem det_conjMatrix (c : Rˣ) (M : Matrix (Fin 2) (Fin 2) R) : (conjMatrix c M).det = M.det := by
  rw [conjMatrix, det_fin_two_of, det_fin_two]
  linear_combination -(M 0 1 * M 1 0) * c.mul_inv

/-- Conjugation by `diag(c, 1)` on `SL(2, R)`. -/
def diagConj (c : Rˣ) : SpecialLinearGroup (Fin 2) R ≃* SpecialLinearGroup (Fin 2) R where
  toFun y := ⟨conjMatrix c y, (det_conjMatrix c _).trans y.2⟩
  invFun y := ⟨conjMatrix c⁻¹ y, (det_conjMatrix c⁻¹ _).trans y.2⟩
  left_inv y := Subtype.ext (conjMatrix_inv_conjMatrix c _)
  right_inv y := Subtype.ext (by simpa using conjMatrix_inv_conjMatrix c⁻¹ y.1)
  map_mul' x y := Subtype.ext (conjMatrix_mul c x.1 y.1)

/-- Conjugation by `diag(s², 1)` is conjugation by the matrix `diag(s, s⁻¹)` of determinant one. -/
theorem diagConj_sq (s : Rˣ) :
    ∃ g : SpecialLinearGroup (Fin 2) R, ∀ y, diagConj (s ^ 2) y = g * y * g⁻¹ := by
  let g : SpecialLinearGroup (Fin 2) R := ⟨!![(s : R), 0; 0, ((s⁻¹ : Rˣ) : R)], by simp⟩
  refine ⟨g, fun y => ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  refine Subtype.ext ?_
  change conjMatrix (s ^ 2) y.1 * !![(s : R), 0; 0, ((s⁻¹ : Rˣ) : R)] =
    !![(s : R), 0; 0, ((s⁻¹ : Rˣ) : R)] * y.1
  have h := s.mul_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conjMatrix, mul_apply, Fin.sum_univ_two]
  · ring
  · linear_combination s * y.1 0 1 * h
  · linear_combination (((s⁻¹ : Rˣ) : R)) * y.1 1 0 * h
  · ring

/-- If conjugation by `diag(c, 1)` on `SL(2, Ω)` is conjugation by an element of `SL(2, Ω)`, then
`c` is a square. -/
theorem isSquare_of_diagConj_eq_conj {Ω : Type*} [Field Ω] {c : Ωˣ}
    {g : SpecialLinearGroup (Fin 2) Ω} (h : ∀ y, diagConj c y = g * y * g⁻¹) :
    IsSquare (c : Ω) := by
  let u : SpecialLinearGroup (Fin 2) Ω := ⟨!![1, 1; 0, 1], by simp⟩
  have hu : (diagConj c u * g : SpecialLinearGroup (Fin 2) Ω) = g * u := by
    rw [h u, inv_mul_cancel_right]
  have e : conjMatrix c !![1, 1; 0, 1] * g.1 = g.1 * !![1, 1; 0, 1] := congrArg Subtype.val hu
  have e00 := congrFun (congrFun e 0) 0
  have e01 := congrFun (congrFun e 0) 1
  simp [conjMatrix, mul_apply, Fin.sum_univ_two] at e00 e01
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := (det_fin_two g.1).symm.trans g.2
  have e01' : (c : Ω) * g.1 1 1 = g.1 0 0 := by linear_combination e01
  rw [e00, mul_zero, sub_zero, ← e01'] at hdet
  have hne : g.1 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  refine ⟨(g.1 1 1)⁻¹, ?_⟩
  field_simp
  linear_combination hdet

end Matrices

section Fields

variable {F : Type*} [Field F] [CharP F 2] (Ω : Type*) [Field Ω] [Algebra F Ω]

/-- Let `t ∈ F` be no square and not of the form `x² + x`.  Over a separable closure `Ω` of `F`, of
characteristic two, a root `a` of `x² + x = t` is moved by an automorphism `τ` to `a + 1`, and
`a / τ a` is not a square in `Ω`. -/
theorem exists_div_not_isSquare [IsSepClosed Ω] [Algebra.IsSeparable F Ω] {t : F}
    (ht : ¬ IsSquare t) (ht' : ∀ x : F, x ^ 2 + x ≠ t) :
    ∃ (a : Ωˣ) (τ : Ω ≃ₐ[F] Ω), τ a = a + 1 ∧ ¬ IsSquare ((a : Ω) / τ a) := by
  have : CharP Ω 2 := charP_of_injective_algebraMap (algebraMap F Ω).injective 2
  have : ExpChar F 2 := ExpChar.prime Nat.prime_two
  have : IsSepClosure F Ω := ⟨inferInstance, inferInstance⟩
  have h2 : (2 : Ω) = 0 := CharP.cast_eq_zero Ω 2
  obtain ⟨a, ha⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C' 2 2
    (1 : Ω) 1 (algebraMap F Ω t) dvd_rfl le_rfl one_ne_zero
  have ha' : a ^ 2 + a = algebraMap F Ω t := by linear_combination ha - algebraMap F Ω t * h2
  have hat : algebraMap F Ω t ≠ 0 := by
    rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
    rintro rfl
    exact ht (.zero)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hat (by rw [← ha']; ring)
  have hbot : a ∉ (⊥ : IntermediateField F Ω) := by
    rintro ⟨x, rfl⟩
    refine ht' x ((algebraMap F Ω).injective ?_)
    rw [map_add, map_pow]
    exact ha'
  rw [InfiniteGalois.mem_bot_iff_fixed, not_forall] at hbot
  obtain ⟨τ, hτ⟩ := hbot
  have hτa : τ a = a + 1 := by
    have h := congrArg τ ha'
    rw [map_add, map_pow, AlgEquiv.commutes, ← ha'] at h
    have h' : (τ a - a) * (τ a - (a + 1)) = 0 := by
      linear_combination h - τ a * (a + 1) * h2 + (a ^ 2 + a) * h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hτ))
  have ha1 : a + 1 ≠ 0 := by
    rw [← hτa]
    exact (map_ne_zero τ).2 ha0
  refine ⟨Units.mk0 a ha0, τ, hτa, ?_⟩
  rintro ⟨b, hb⟩
  rw [Units.val_mk0, hτa, div_eq_iff ha1] at hb
  have hb' : (b * (a + 1)) ^ 2 = algebraMap F Ω t := by
    rw [← ha']
    linear_combination -(a + 1) * hb
  have hmem : b * (a + 1) ∈ perfectClosure F Ω :=
    (mem_perfectClosure_iff_pow_mem 2).2 ⟨1, t, by rw [← hb', pow_one]⟩
  rw [perfectClosure.eq_bot_of_isSeparable] at hmem
  obtain ⟨x, hx⟩ := hmem
  refine ht ⟨x, (algebraMap F Ω).injective ?_⟩
  rw [map_mul, ← hb', ← pow_two]
  exact congrArg (· ^ 2) hx.symm

/-- The variable is not a square in the field of rational functions. -/
theorem not_isSquare_ratFunc_X (k : Type*) [Field k] : ¬ IsSquare (RatFunc.X : RatFunc k) := by
  rintro ⟨x, hx⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact RatFunc.X_ne_zero (hx.trans (mul_zero 0))
  have h := congrArg RatFunc.intDegree hx
  rw [RatFunc.intDegree_X, RatFunc.intDegree_mul hx0 hx0] at h
  lia

/-- The variable is not of the form `x² + x` in the field of rational functions. -/
theorem ratFunc_sq_add_ne_X {k : Type*} [Field k] (x : RatFunc k) : x ^ 2 + x ≠ RatFunc.X := by
  intro hx
  have hx' : x * (x + 1) = RatFunc.X := by rw [← hx]; ring
  have h0 : x ≠ 0 := by
    rintro rfl
    exact RatFunc.X_ne_zero ((zero_mul _).symm.trans hx').symm
  have h1 : x + 1 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hx'
    exact RatFunc.X_ne_zero hx'.symm
  have h := congrArg RatFunc.intDegree hx'
  rw [RatFunc.intDegree_X, RatFunc.intDegree_mul h0 h1] at h
  have e1 := RatFunc.intDegree_add_le (x := x) one_ne_zero h1
  have e2 := RatFunc.intDegree_add_le (x := x + 1) (y := -1) (neg_ne_zero.2 one_ne_zero)
    (by rwa [add_neg_cancel_right])
  rw [add_neg_cancel_right, RatFunc.intDegree_neg] at e2
  rw [RatFunc.intDegree_one] at e1 e2
  lia

end Fields

end ComplementaryLemmas.InnerTwist
