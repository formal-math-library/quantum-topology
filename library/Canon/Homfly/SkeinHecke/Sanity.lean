import Canon.Homfly.SkeinHecke
import Canon.Homfly.SkeinTower
import Canon.Hecke.MarkovTrace
import Canon.Lemmas.Homfly.SkeinAlgebra
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests for the standard isomorphism between the skein algebra and the Hecke algebra

The standard isomorphism for an invertible `s` exists when `t ≠ 0`, between the skein algebra
with `x = s - s⁻¹` and the Hecke algebra with `q = s ^ 2`, and it is unique; this covers the
positive square root of a positive real `q` and the imaginary square roots of a negative `q`.
Its inverse sends the generator `g_i` to `t s σ_i` and the idempotent `(q - g_i) / (1 + q)` to
`(q - t s σ_i) / (1 + q)`.  On two strands the value on the generator forces the relation
`x = s - s⁻¹`, for `x ≠ 0` the parameters determine `s`, and for `t = 0` or `s = 0` no isomorphism
on two or more strands is standard.  An isomorphism between the right algebras need not be
standard.  Every standard isomorphism is the composite of the division of the generators by `t`,
which leads to the skein algebra with `t = 1`, and the standard isomorphism for `t = 1`; and the
standard isomorphisms commute with the tower maps.
-/

namespace Homfly.SkeinHeckeSanity

open Braid.BraidGroup

variable {K : Type*} [Field K]

/-- For `t ≠ 0` and `s ≠ 0` the standard isomorphism for `s` exists on every number of strands,
from the skein algebra with `x = s - s⁻¹` onto the Hecke algebra with `q = s ^ 2`. -/
theorem exists_isStandardIso (t s : K) (ht : t ≠ 0) (hs : s ≠ 0) (k : ℕ) :
    ∃ φ : SkeinAlgebra K t (s - s⁻¹) k ≃ₐ[K] HeckeAlgebraB K (s ^ 2 - 1) (s ^ 2) k,
      IsStandardIso t s φ := by
  have ha : (s ^ 2 - 1) * t = t * s * (s - s⁻¹) := by
    field_simp
  have hb : s ^ 2 * (t * t) = t * s * (t * s) := by
    ring
  refine ⟨(SkeinAlgebra.heckeEquiv t (s - s⁻¹) ht (t * s) (mul_ne_zero ht hs)
    (s ^ 2 - 1) (s ^ 2) ha hb k).symm, rfl, rfl, fun i => ?_⟩
  rw [SkeinAlgebra.heckeEquiv_symm_ofBraid_σ, mul_inv]

/-- The square root of a positive real, as a complex number, is not zero. -/
theorem sqrt_ne_zero {q : ℝ} (hq : 0 < q) : ((Real.sqrt q : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'

/-- The square root of a positive real, as a complex number, squares to it. -/
theorem sqrt_sq {q : ℝ} (hq : 0 < q) : ((Real.sqrt q : ℝ) : ℂ) ^ 2 = (q : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt hq.le]

/-- Over the complex numbers, for `t ≠ 0`, a real `q > 0` and `x = √q - 1 / √q`, the standard
isomorphism for the positive square root of `q` exists on every number of strands, from the skein
algebra with parameters `t`, `x` onto the Hecke algebra with parameter `q`. -/
theorem exists_isStandardIso_sqrt (t : ℂ) (ht : t ≠ 0) (x : ℂ) (q : ℝ) (hq : 0 < q)
    (hx : ((Real.sqrt q : ℝ) : ℂ) - ((Real.sqrt q : ℝ) : ℂ)⁻¹ = x) (k : ℕ) :
    ∃ φ : SkeinAlgebra ℂ t x k ≃ₐ[ℂ] HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) k,
      IsStandardIso t ((Real.sqrt q : ℝ) : ℂ) φ := by
  have hs := sqrt_ne_zero hq
  have hs2 := sqrt_sq hq
  have ha : ((q : ℂ) - 1) * t = t * ((Real.sqrt q : ℝ) : ℂ) * x := by
    rw [← hx, ← hs2]
    field_simp
  have hb : (q : ℂ) * (t * t) = t * ((Real.sqrt q : ℝ) : ℂ) * (t * ((Real.sqrt q : ℝ) : ℂ)) := by
    rw [← hs2]
    ring
  refine ⟨(SkeinAlgebra.heckeEquiv t x ht (t * ((Real.sqrt q : ℝ) : ℂ)) (mul_ne_zero ht hs)
    ((q : ℂ) - 1) (q : ℂ) ha hb k).symm, hx.symm, hs2.symm, fun i => ?_⟩
  rw [SkeinAlgebra.heckeEquiv_symm_ofBraid_σ, mul_inv]

/-- A negative parameter is covered: for `q = -4`, with the square root `s = 2 i` and
`x = s - s⁻¹ = (5 / 2) i`, the standard isomorphism exists on every number of strands. -/
theorem exists_isStandardIso_neg_four (k : ℕ) :
    ∃ φ : SkeinAlgebra ℂ 1 (5 / 2 * Complex.I) k ≃ₐ[ℂ] HeckeAlgebraB ℂ (-4 - 1) (-4) k,
      IsStandardIso 1 (2 * Complex.I) φ := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have h2 : (2 * Complex.I)⁻¹ = -(1 / 2) * Complex.I :=
    inv_eq_of_mul_eq_one_right (by linear_combination (-1 : ℂ) * hI)
  have ha : ((-4 : ℂ) - 1) * 1 = 2 * Complex.I * (5 / 2 * Complex.I) := by
    linear_combination (-5 : ℂ) * hI
  have hb : (-4 : ℂ) * (1 * 1) = 2 * Complex.I * (2 * Complex.I) := by
    linear_combination (-4 : ℂ) * hI
  refine ⟨(SkeinAlgebra.heckeEquiv (1 : ℂ) (5 / 2 * Complex.I) one_ne_zero (2 * Complex.I)
    (by simp) (-4 - 1) (-4) ha hb k).symm, ?_, ?_, fun i => ?_⟩
  · rw [h2]
    ring
  · linear_combination (-4 : ℂ) * hI
  · rw [SkeinAlgebra.heckeEquiv_symm_ofBraid_σ, inv_one, one_mul]

/-- Two standard isomorphisms for the same `s` are equal. -/
theorem isStandardIso_unique {t s x q : K} {k : ℕ}
    {φ ψ : SkeinAlgebra K t x k ≃ₐ[K] HeckeAlgebraB K (q - 1) q k}
    (hφ : IsStandardIso t s φ) (hψ : IsStandardIso t s ψ) : φ = ψ := by
  have h : (φ : SkeinAlgebra K t x k →ₐ[K] HeckeAlgebraB K (q - 1) q k) = ψ :=
    SkeinAlgebra.algHom_ext t x fun i => by
      rw [AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom]
      exact (hφ.2.2 i).trans (hψ.2.2 i).symm
  exact AlgEquiv.ext fun y => congrArg (fun f => f y) h

/-- For `x ≠ 0` the parameters `x` and `q` determine the square root `s`: it is
`(q - 1) / x`. -/
theorem sqrt_eq_of_isStandardIso {t s x q : K} {k : ℕ} (hx : x ≠ 0)
    {φ : SkeinAlgebra K t x k ≃ₐ[K] HeckeAlgebraB K (q - 1) q k}
    (hφ : IsStandardIso t s φ) : s = (q - 1) / x := by
  obtain ⟨h1, h2, -⟩ := hφ
  have hs : s ≠ 0 := by
    rintro rfl
    exact hx (by rw [h1, inv_zero, sub_zero])
  rw [eq_div_iff hx, h1, h2]
  field_simp

/-- The standard isomorphism is the composite of two steps: dividing the generators by `t`,
which leads to the skein algebra with `t = 1`, followed by the standard isomorphism for `t = 1`,
which sends the class of `σ_i` to `s⁻¹ g_i`. -/
theorem isStandardIso_trans {t s x q : K} {k : ℕ}
    (e : SkeinAlgebra K t x k ≃ₐ[K] SkeinAlgebra K 1 x k)
    (he : ∀ i : Fin (k - 1), e (SkeinAlgebra.ofBraid t x (σ i)) =
      t⁻¹ • SkeinAlgebra.ofBraid 1 x (σ i))
    {ψ : SkeinAlgebra K 1 x k ≃ₐ[K] HeckeAlgebraB K (q - 1) q k}
    (hψ : IsStandardIso 1 s ψ) : IsStandardIso t s (e.trans ψ) :=
  ⟨hψ.1, hψ.2.1, fun i => by
    rw [AlgEquiv.trans_apply, he i, map_smul, hψ.2.2 i, smul_smul, inv_one, one_mul]⟩

/-- Every standard isomorphism is such a composite: for `t ≠ 0` there is an isomorphism `e` onto
the skein algebra with `t = 1` that divides the class of every generator by `t`, and the standard
isomorphism for `t`, `s` is `e` followed by the standard isomorphism for `1`, `s`. -/
theorem exists_trans_of_isStandardIso {t s x q : K} {k : ℕ} (ht : t ≠ 0)
    {φ : SkeinAlgebra K t x k ≃ₐ[K] HeckeAlgebraB K (q - 1) q k} (hφ : IsStandardIso t s φ) :
    ∃ (e : SkeinAlgebra K t x k ≃ₐ[K] SkeinAlgebra K 1 x k)
      (ψ : SkeinAlgebra K 1 x k ≃ₐ[K] HeckeAlgebraB K (q - 1) q k),
      (∀ i : Fin (k - 1), e (SkeinAlgebra.ofBraid t x (σ i)) =
        t⁻¹ • SkeinAlgebra.ofBraid 1 x (σ i)) ∧ IsStandardIso 1 s ψ ∧ φ = e.trans ψ := by
  have ha : x * t = t * x := mul_comm x t
  have hb : (1 : K) * (t * t) = t * t := one_mul _
  have ha1 : x * 1 = 1 * x := by rw [mul_one, one_mul]
  have hb1 : (1 : K) * (1 * 1) = 1 * 1 := one_mul _
  let e : SkeinAlgebra K t x k ≃ₐ[K] SkeinAlgebra K 1 x k :=
    (SkeinAlgebra.heckeEquiv t x ht t ht x 1 ha hb k).symm.trans
      (SkeinAlgebra.heckeEquiv 1 x one_ne_zero 1 one_ne_zero x 1 ha1 hb1 k)
  have he : ∀ i : Fin (k - 1), e (SkeinAlgebra.ofBraid t x (σ i)) =
      t⁻¹ • SkeinAlgebra.ofBraid 1 x (σ i) := fun i => by
    rw [AlgEquiv.trans_apply, SkeinAlgebra.heckeEquiv_symm_ofBraid_σ, map_smul,
      SkeinAlgebra.heckeEquiv_T, one_smul]
  have hsymm : ∀ i : Fin (k - 1), e.symm (SkeinAlgebra.ofBraid 1 x (σ i)) =
      t • SkeinAlgebra.ofBraid t x (σ i) := fun i => by
    rw [AlgEquiv.symm_apply_eq, map_smul, he i, smul_smul, mul_inv_cancel₀ ht, one_smul]
  refine ⟨e, e.symm.trans φ, he, ⟨hφ.1, hφ.2.1, fun i => ?_⟩, AlgEquiv.ext fun y => ?_⟩
  · rw [AlgEquiv.trans_apply, hsymm i, map_smul, hφ.2.2 i, smul_smul, inv_one, one_mul,
      ← mul_assoc, mul_inv_cancel₀ ht, one_mul]
  · rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]

/-- The inverse of the standard isomorphism sends the generator `g_i` of the Hecke algebra to
`t s σ_i`. -/
theorem symm_generator {t s x q : K} {k : ℕ} (ht : t ≠ 0) (hs : s ≠ 0)
    {φ : SkeinAlgebra K t x k ≃ₐ[K] HeckeAlgebraB K (q - 1) q k}
    (hφ : IsStandardIso t s φ) (i : Fin (k - 1)) :
    φ.symm (HeckeAlgebraB.T (q - 1) q i) = (t * s) • SkeinAlgebra.ofBraid t x (σ i) := by
  rw [AlgEquiv.symm_apply_eq, map_smul, hφ.2.2 i, smul_smul]
  have : t * s * (t⁻¹ * s⁻¹) = 1 := by
    field_simp
  rw [this, one_smul]

/-- The inverse of the standard isomorphism sends the idempotent `(q - g_i) / (1 + q)` of the
Hecke algebra to `(q - t s σ_i) / (1 + q)`. -/
theorem symm_idem {t s x q : K} {k : ℕ} (ht : t ≠ 0) (hs : s ≠ 0)
    {φ : SkeinAlgebra K t x k ≃ₐ[K] HeckeAlgebraB K (q - 1) q k}
    (hφ : IsStandardIso t s φ) (i : Fin (k - 1)) :
    φ.symm (HeckeAlgebraB.idem q i) =
      (1 + q)⁻¹ • (q • (1 : SkeinAlgebra K t x k) -
        (t * s) • SkeinAlgebra.ofBraid t x (σ i)) := by
  rw [HeckeAlgebraB.idem, map_smul, map_sub, map_smul, map_one, symm_generator ht hs hφ i]

/-- On two strands the value on the generator forces the relation between the parameters: an
isomorphism onto the Hecke algebra with `q = s ^ 2` that sends the class of `σ` to `t⁻¹ s⁻¹ g`
exists only for `x = s - s⁻¹`. -/
theorem parameter_of_generator {t s x : K} (ht : t ≠ 0) (hs : s ≠ 0)
    {φ : SkeinAlgebra K t x 2 ≃ₐ[K] HeckeAlgebraB K (s ^ 2 - 1) (s ^ 2) 2}
    (hφ : φ (SkeinAlgebra.ofBraid t x (σ (0 : Fin (2 - 1)))) =
      (t⁻¹ * s⁻¹) • HeckeAlgebraB.T (s ^ 2 - 1) (s ^ 2) 0) :
    x = s - s⁻¹ := by
  have h := SkeinAlgebra.quadratic_of_algHom t x ht (a := s ^ 2 - 1) (b := s ^ 2)
    (φ : SkeinAlgebra K t x 2 →ₐ[K] HeckeAlgebraB K (s ^ 2 - 1) (s ^ 2) 2)
    (0 : Fin (2 - 1)) (t⁻¹ * s⁻¹) hφ (-1) (by ring)
  field_simp at h
  have hx : x = (s ^ 2 - 1) / s := by
    rw [eq_div_iff hs]
    linear_combination h
  rw [hx]
  field_simp

/-- The one-dimensional representation of the Hecke algebra that sends every generator to
`-1`. -/
noncomputable def signCharacter (q : K) (k : ℕ) : HeckeAlgebraB K (q - 1) q k →ₐ[K] K :=
  HeckeAlgebraB.lift (q - 1) q (fun _ => -1) (fun _ => by simp) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)

/-- For `t = 0` or `s = 0` no isomorphism on two or more strands is standard: the class of a
generator would be sent to `0`. -/
theorem not_isStandardIso_of_eq_zero {t s x q : K} {k : ℕ} (hk : 2 ≤ k) (h0 : t = 0 ∨ s = 0)
    (φ : SkeinAlgebra K t x k ≃ₐ[K] HeckeAlgebraB K (q - 1) q k) : ¬ IsStandardIso t s φ := by
  intro hφ
  have hc : t⁻¹ * s⁻¹ = 0 := by
    rcases h0 with rfl | rfl <;> simp
  have h := hφ.2.2 ⟨0, by omega⟩
  rw [hc, zero_smul] at h
  have h1 : φ (1 : SkeinAlgebra K t x k) = 0 := by
    have e : (1 : SkeinAlgebra K t x k) =
        SkeinAlgebra.ofBraid t x (σ (⟨0, by omega⟩ : Fin (k - 1))) *
          SkeinAlgebra.ofBraid t x (σ (⟨0, by omega⟩ : Fin (k - 1)))⁻¹ := by
      rw [← map_mul, mul_inv_cancel, map_one]
    rw [e, map_mul, h, zero_mul]
  have h2 := congrArg (signCharacter q k) h1
  rw [map_one, map_one, map_zero] at h2
  exact one_ne_zero h2

/-- On at most one strand there is no generator, and every isomorphism between the skein algebra
with `x = s - s⁻¹` and the Hecke algebra with `q = s ^ 2` is standard. -/
theorem isStandardIso_of_le_one (t s : K) {k : ℕ} (hk : k ≤ 1)
    (φ : SkeinAlgebra K t (s - s⁻¹) k ≃ₐ[K] HeckeAlgebraB K (s ^ 2 - 1) (s ^ 2) k) :
    IsStandardIso t s φ :=
  ⟨rfl, rfl, fun i => absurd i.isLt (by omega)⟩

/-- An isomorphism between the right algebras need not be standard: over the rationals, on two
strands and with `t = 1`, `s = 2`, the standard isomorphism followed by the automorphism
`g ↦ (q - 1) - g` of the Hecke algebra, which exchanges the two roots of the quadratic relation,
is not standard. -/
theorem exists_not_isStandardIso :
    ∃ φ : SkeinAlgebra ℚ 1 ((2 : ℚ) - 2⁻¹) 2 ≃ₐ[ℚ] HeckeAlgebraB ℚ ((2 : ℚ) ^ 2 - 1) (2 ^ 2) 2,
      ¬ IsStandardIso 1 2 φ := by
  obtain ⟨φ₀, h₀⟩ := exists_isStandardIso (1 : ℚ) 2 one_ne_zero two_ne_zero 2
  let α : HeckeAlgebraB ℚ ((2 : ℚ) ^ 2 - 1) (2 ^ 2) 2 →ₐ[ℚ]
      HeckeAlgebraB ℚ ((2 : ℚ) ^ 2 - 1) (2 ^ 2) 2 :=
    HeckeAlgebraB.lift _ _
      (fun i => ((2 : ℚ) ^ 2 - 1) • (1 : HeckeAlgebraB ℚ ((2 : ℚ) ^ 2 - 1) (2 ^ 2) 2) -
        HeckeAlgebraB.T ((2 : ℚ) ^ 2 - 1) (2 ^ 2) i)
      (fun i => by
        have hT := HeckeAlgebraB.T_mul_self ((2 : ℚ) ^ 2 - 1) (2 ^ 2) i
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hT,
          smul_sub]
        abel)
      (fun i j h => absurd h (by omega)) (fun i j h => absurd h (by omega))
  have hα : ∀ i, α (HeckeAlgebraB.T _ _ i) =
      ((2 : ℚ) ^ 2 - 1) • (1 : HeckeAlgebraB ℚ ((2 : ℚ) ^ 2 - 1) (2 ^ 2) 2) -
        HeckeAlgebraB.T ((2 : ℚ) ^ 2 - 1) (2 ^ 2) i :=
    fun i => HeckeAlgebraB.lift_T _ _ _ _ _ _ i
  have hαα : α.comp α = AlgHom.id ℚ _ :=
    HeckeAlgebraB.algHom_ext _ _ fun i => by
      rw [AlgHom.comp_apply, hα, map_sub, map_smul, map_one, hα, AlgHom.id_apply,
        sub_sub_cancel]
  refine ⟨φ₀.trans (AlgEquiv.ofAlgHom α α hαα hαα), fun h => ?_⟩
  have e := h.2.2 0
  rw [AlgEquiv.trans_apply, h₀.2.2 0, map_smul, AlgEquiv.ofAlgHom_apply, hα] at e
  have e' := congrArg (signCharacter ((2 : ℚ) ^ 2) 2) e
  simp only [signCharacter, map_smul, map_sub, map_one, HeckeAlgebraB.lift_T, smul_eq_mul] at e'
  norm_num at e'

/-- The standard isomorphisms commute with the tower maps of the skein algebras and of the
Hecke algebras. -/
theorem apply_incl {t s x q : K} {m n : ℕ} (h : m ≤ n)
    {φ : SkeinAlgebra K t x m ≃ₐ[K] HeckeAlgebraB K (q - 1) q m}
    {ψ : SkeinAlgebra K t x n ≃ₐ[K] HeckeAlgebraB K (q - 1) q n}
    (hφ : IsStandardIso t s φ) (hψ : IsStandardIso t s ψ) (y : SkeinAlgebra K t x m) :
    ψ (SkeinAlgebra.incl t x h y) = HeckeAlgebraB.incl (q - 1) q h (φ y) := by
  have key : (ψ : SkeinAlgebra K t x n →ₐ[K] _).comp (SkeinAlgebra.incl t x h) =
      (HeckeAlgebraB.incl (q - 1) q h).comp (φ : SkeinAlgebra K t x m →ₐ[K] _) :=
    SkeinAlgebra.algHom_ext t x fun i => by
      have e : SkeinAlgebra.incl t x h (SkeinAlgebra.ofBraid t x (σ i)) =
          SkeinAlgebra.ofBraid t x (σ (Fin.castLE (Nat.sub_le_sub_right h 1) i)) := by
        rw [SkeinAlgebra.incl, SkeinAlgebra.lift_ofBraid, MonoidHom.comp_apply,
          Braid.BraidGroup.lift_σ]
      rw [AlgHom.comp_apply, AlgHom.comp_apply, e]
      exact (hψ.2.2 _).trans (by
        rw [AlgEquiv.coe_toAlgHom, hφ.2.2 i, map_smul, HeckeAlgebraB.incl_T])
  exact congrArg (fun f => f y) key

end Homfly.SkeinHeckeSanity
