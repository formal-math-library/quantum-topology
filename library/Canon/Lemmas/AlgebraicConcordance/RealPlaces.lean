/-
Approximation at the real embeddings of a number field, and extensions of real embeddings to a
quadratic extension.
-/
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Real embeddings of the fixed field of an involution

Let `E` be a number field, `σ` an involution of `E` and `s ≠ 0` an element with `σ s = - s`.  The
fixed field `F` of `σ` has `E = F + F s`.  The embeddings `φ` of `E` in `ℂ` that turn `σ` into
complex conjugation correspond to the real embeddings of `F` at which `s²` is negative.

## Main results

* `AlgConc.exists_forall_abs_sub_lt`: weak approximation at real embeddings.
* `AlgConc.exists_real_restrict`: the real embedding under an imaginary embedding.
* `AlgConc.exists_imaginary_extend`: the imaginary embedding over a real one.

This file contains lemmas and auxiliary definitions only.
-/

open ComplexConjugate NumberField

namespace AlgConc

/-- Weak approximation at the real embeddings of a number field: some element is close to given
elements at all of them. -/
theorem exists_forall_abs_sub_lt {F : Type*} [Field F] [NumberField F] (z : (F →+* ℝ) → F) {ε : ℝ}
    (hε : 0 < ε) : ∃ y : F, ∀ v : F →+* ℝ, |v y - v (z v)| < ε := by
  classical
  let ψ : (F →+* ℝ) → InfinitePlace F := fun v => InfinitePlace.mk (Complex.ofRealHom.comp v)
  have hψ : Function.Injective ψ := by
    intro v w h
    have key : ∀ x, Complex.ofRealHom (v x) = Complex.ofRealHom (w x) := by
      rcases InfinitePlace.mk_eq_iff.1 h with h | h
      · exact fun x => RingHom.congr_fun h x
      · intro x
        have := RingHom.congr_fun h x
        simpa [ComplexEmbedding.conjugate] using this
    exact RingHom.ext fun x => Complex.ofReal_injective (key x)
  let t : (w : InfinitePlace F) → WithAbs w.1 := fun w =>
    (WithAbs.equiv w.1).symm (if h : ∃ v, ψ v = w then z h.choose else 0)
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.1 (InfinitePlace.denseRange_algebraMap_pi F) t ε hε
  refine ⟨y, fun v => ?_⟩
  let Y := algebraMap F ((w : InfinitePlace F) → WithAbs w.1) y
  have hv := lt_of_le_of_lt (dist_le_pi_dist t Y (ψ v)) hy
  have hz : ∀ h : ∃ u, ψ u = ψ v, z h.choose = z v := fun h => by rw [hψ h.choose_spec]
  rw [dist_eq_norm, WithAbs.norm_eq_apply_ofAbs] at hv
  have he : WithAbs.equiv (ψ v).1 (t (ψ v) - Y (ψ v)) = z v - y := by
    rw [map_sub, RingEquiv.apply_symm_apply, dif_pos ⟨v, rfl⟩, hz]
    rfl
  change (ψ v) (WithAbs.equiv (ψ v).1 (t (ψ v) - Y (ψ v))) < ε at hv
  rw [he, InfinitePlace.apply] at hv
  simpa [abs_sub_comm, ← Complex.ofReal_sub] using hv

variable {E : Type*} [Field E] (σ : E ≃+* E)

/-- The fixed field of an automorphism. -/
abbrev fixedSubfield : Subfield E := (σ.toRingHom).eqLocusField (RingHom.id E)

/-- Membership in the fixed field. -/
theorem mem_fixedSubfield {x : E} : x ∈ fixedSubfield σ ↔ σ x = x := Iff.rfl

/-- An embedding in `ℂ` turns the automorphism into complex conjugation. -/
def IsImaginary (φ : E →+* ℂ) : Prop := ∀ a, φ (σ a) = conj (φ a)

/-- The fixed field of an automorphism of a number field is a number field. -/
theorem numberField_fixedSubfield [NumberField E] : NumberField (fixedSubfield σ) :=
  NumberField.of_module_finite ℚ (fixedSubfield σ)

variable {σ}

/-- An imaginary embedding takes real values on the fixed field, given by a real embedding. -/
theorem exists_real_restrict {φ : E →+* ℂ} (hφ : IsImaginary σ φ) :
    ∃ v : fixedSubfield σ →+* ℝ, ∀ x : fixedSubfield σ, φ x = (v x : ℂ) := by
  have hre : ∀ x : fixedSubfield σ, φ x = ((φ x).re : ℂ) := fun x => by
    refine (Complex.conj_eq_iff_re.1 ?_).symm
    rw [← hφ, show σ (x : E) = x from x.2]
  refine ⟨{ toFun := fun x => (φ x).re, map_one' := by simp, map_mul' := fun x y => ?_,
            map_zero' := by simp, map_add' := fun x y => by simp }, hre⟩
  rw [MulMemClass.coe_mul, map_mul, hre x, hre y, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.ofReal_re, Complex.ofReal_re]

variable {s : E} (hσ : ∀ a, σ (σ a) = a) (hs : σ s = -s) (hs0 : s ≠ 0)

include hs in
/-- The square of an anti-invariant element is invariant. -/
theorem sq_mem_fixedSubfield : s * s ∈ fixedSubfield σ := by
  rw [mem_fixedSubfield, map_mul, hs, neg_mul_neg]

include hσ hs hs0 in
/-- Over a real embedding of the fixed field at which `s²` is negative lies an imaginary
embedding. -/
theorem exists_imaginary_extend [NumberField E] (v : fixedSubfield σ →+* ℝ)
    (hv : v ⟨s * s, sq_mem_fixedSubfield hs⟩ < 0) :
    ∃ φ : E →+* ℂ, IsImaginary σ φ ∧ ∀ x : fixedSubfield σ, φ x = (v x : ℂ) := by
  let := numberField_fixedSubfield σ
  let alg : Algebra (fixedSubfield σ) ℂ := (Complex.ofRealHom.comp v).toAlgebra
  have : Algebra.IsAlgebraic (fixedSubfield σ) E := Algebra.IsAlgebraic.tower_top (K := ℚ) _
  let φ : E →ₐ[fixedSubfield σ] ℂ := IsAlgClosed.lift
  have hval : ∀ x : fixedSubfield σ, φ x = (v x : ℂ) := fun x => φ.commutes x
  refine ⟨φ.toRingHom, fun a => ?_, hval⟩
  -- the value at `s` is purely imaginary
  have hsq : φ s * φ s = (v ⟨s * s, sq_mem_fixedSubfield hs⟩ : ℂ) := by
    rw [← hval, ← map_mul]
  have hre : (φ s).re = 0 := by
    have h1 := congrArg Complex.im hsq
    have h2 := congrArg Complex.re hsq
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re] at h1 h2
    by_contra h
    have : (φ s).im = 0 := by
      rcases mul_eq_zero.1 (show (φ s).re * (φ s).im = 0 by linarith) with h3 | h3
      · exact absurd h3 h
      · exact h3
    nlinarith [mul_self_nonneg (φ s).re]
  have hconj : conj (φ s) = -φ s := Complex.ext (by simp [hre]) (by simp)
  -- every element is `p + q s` with `p`, `q` invariant
  have hp : (a + σ a) / 2 ∈ fixedSubfield σ := by
    rw [mem_fixedSubfield, map_div₀, map_add, hσ, map_ofNat, add_comm]
  have hq : (a - σ a) / (2 * s) ∈ fixedSubfield σ := by
    rw [mem_fixedSubfield, map_div₀, map_sub, hσ, map_mul, map_ofNat, hs, mul_neg, div_neg,
      neg_div', neg_sub]
  have hdec : a = ((⟨_, hp⟩ : fixedSubfield σ) : E) + (⟨_, hq⟩ : fixedSubfield σ) * s := by
    field_simp
    ring
  have hσa : σ a = ((⟨_, hp⟩ : fixedSubfield σ) : E) - (⟨_, hq⟩ : fixedSubfield σ) * s := by
    field_simp
    ring
  change φ (σ a) = conj (φ a)
  rw [hσa]
  conv_rhs => rw [hdec]
  rw [map_sub, map_add, map_mul, map_add, map_mul, hval, hval, Complex.conj_ofReal,
    Complex.conj_ofReal, hconj, mul_neg, sub_eq_add_neg]

end AlgConc
