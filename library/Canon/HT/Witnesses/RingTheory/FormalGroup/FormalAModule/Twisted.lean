import Canon.RingTheory.FormalGroup.FormalAModule.Twisted
import Canon.RingTheory.FormalGroup.FormalAModule.Twisted.Sanity
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

noncomputable section

open MvPowerSeries TensorProduct ComplexConjugate

namespace HT.Witnesses.RingTheory.FormalGroup.FormalAModule.Twisted

open _root_.FormalAModule _root_.FormalGroup FormalAModule.TwistedSanity

/-- `ℤ[i]` as a subring of `ℂ`. -/
abbrev gaussianAlgebra : Algebra GaussianInt ℂ := GaussianInt.toComplex.toAlgebra

attribute [local instance] gaussianAlgebra

/-- `conj a ≡ a³ mod 3` in `ℤ[i]` (`3` is inert, conjugation is the Frobenius). -/
theorem star_sub_pow_three (a : GaussianInt) : ∃ b : GaussianInt, star a - a ^ 3 = 3 * b := by
  obtain ⟨c, hc⟩ := fermat_int 3 Nat.prime_three a.re
  obtain ⟨d, hd⟩ := fermat_int 3 Nat.prime_three a.im
  refine ⟨⟨c + a.re * a.im ^ 2, -d - a.re ^ 2 * a.im⟩, ?_⟩
  push_cast at hc hd
  ext
  · simp [pow_succ]
    linear_combination hc
  · simp [pow_succ]
    linear_combination -hd

/-- `conj a ≡ a³ mod 3` for `a ∈ ℤ[i] ⊂ ℂ`. -/
theorem conj_sub_pow_three (a : GaussianInt) :
    ∃ b : GaussianInt, conj (a : ℂ) - (a : ℂ) ^ 3 = ((3 * b : GaussianInt) : ℂ) := by
  obtain ⟨b, hb⟩ := star_sub_pow_three a
  exact ⟨b, by rw [← GaussianInt.toComplex_star, ← map_pow, ← map_sub, hb]⟩

/-- The data of (25.9.1) over `ℤ[i] ⊂ ℂ`: `π = p = q = 3`, `σ` complex conjugation. -/
def gaussianData : TwistedLubinTate.Data GaussianInt ℂ where
  injective := GaussianInt.toComplex_injective
  π := 3
  isUnit_π := by
    rw [isUnit_iff_ne_zero, map_ofNat]
    norm_num
  σ := starRingEnd ℂ
  p := 3
  q := 3
  p_prime := Nat.prime_three
  exists_q_eq := ⟨1, one_pos, (pow_one 3).symm⟩
  frobenius a := conj_sub_pow_three a
  p_mem := by
    rw [Nat.cast_ofNat]
    exact Ideal.mem_span_singleton_self _

/-- `σ_B` on `ℤ[i] ⊗_{ℤ[i]} ℂ ≅ ℂ`: complex conjugation. -/
def sigmaGaussian : GaussianInt ⊗[GaussianInt] ℂ →+* GaussianInt ⊗[GaussianInt] ℂ :=
  (Algebra.TensorProduct.lid GaussianInt ℂ).symm.toRingHom.comp
    ((starRingEnd ℂ).comp (Algebra.TensorProduct.lid GaussianInt ℂ).toRingHom)

/-- The datum of (25.10.3) over `B = ℤ[i]`: `σ_B = conj`, `b_i = 0`, `f = X`. -/
def gaussianLog : TwistedMatrixLog gaussianData GaussianInt 1 where
  σB := sigmaGaussian
  σB_tmul x := by
    simp [sigmaGaussian, gaussianData]
  σB_frobenius b := by
    obtain ⟨c, hc⟩ := conj_sub_pow_three b
    refine ⟨c, (Algebra.TensorProduct.lid GaussianInt ℂ).injective ?_⟩
    simp [sigmaGaussian, gaussianData, Algebra.smul_def] at hc ⊢
    exact hc
  b _ := 0
  log i := X i
  log_linear i n _ := coeff_X n i
  funEq i n := ⟨if n = Finsupp.single i 1 then 1 else 0, by
    simp only [Matrix.zero_apply, TensorProduct.zero_tmul, mul_zero, zero_mul,
      Finset.sum_const_zero, sub_zero, coeff_X]
    split_ifs
    · exact Algebra.TensorProduct.one_def
    · exact (TensorProduct.zero_tmul _ _).symm⟩

/-- A twisted formal `ℤ[i]`-module over `ℤ[i]` with twist `σ` = complex conjugation
(`π = q = 3`): type (i) of (25.10.7) for the datum `σ_B = conj`, `b_i = 0`, `f = X`, whose law
is `X + Y` and whose operators are `{a}γ = Σ σ^{r_3(n)}(a) γ_n tⁿ`. -/
def twistedGaussian : TwistedFormalAModule gaussianData GaussianInt 1 where
  B := GaussianInt
  T := gaussianLog
  φ := AlgHom.id GaussianInt GaussianInt
  law := MvFormalGroup.additive GaussianInt 1
  law_eq := ⟨fun i ↦ X (0, i) + X (1, i), fun i ↦ by
      change _ = lawOfLog (fun i ↦ X i) i
      simp only [lawOfLog_X, map_add, MvPowerSeries.map_X], fun i ↦ by
      simp only [map_add, MvPowerSeries.map_X]; rfl⟩

/-- The twist is non-trivial: `σ_B(1 ⊗ i) = 1 ⊗ (-i) ≠ 1 ⊗ i`. -/
theorem gaussianLog_σB_ne_id : gaussianLog.σB ≠ RingHom.id _ := by
  intro h
  have h1 := gaussianLog.σB_tmul Complex.I
  rw [h, RingHom.id_apply] at h1
  have := congrArg (Algebra.TensorProduct.lid GaussianInt ℂ) h1
  simp [gaussianData, Complex.ext_iff] at this
  norm_num at this
