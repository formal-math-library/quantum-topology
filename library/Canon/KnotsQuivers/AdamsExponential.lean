/-
The plethystic exponential of power series over a field of rational functions.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# The plethystic exponential

Let `K = ℚ(v i)` be a field of rational functions in variables `v i`: they are algebraically
independent and generate it. Its Adams operation `ψ_s`, `s ≥ 1`, is the endomorphism
`v i ↦ v i ^ s`, and `Exp f = exp (∑_{s ≥ 1} ∑_{d ≠ 0} (1/s) ψ_s (f_d) x ^ (s d))`: it takes sums
to products and a Laurent monomial `c` in the `v i` at `x ^ d` to `1 / (1 - c x ^ d)`.

* `KnotsQuivers.adamsOperation v hv hgen s`: the operation `ψ_s`.
* `KnotsQuivers.adamsSum ψ f`: the exponent.
* `KnotsQuivers.adamsExp v hv hgen f`: the exponential.
-/

noncomputable section

namespace KnotsQuivers

variable {K : Type*} [Field K] {σ : Type*}

open scoped Classical in
/-- The series `∑_{s ≥ 1} ∑_{d ≠ 0} (1/s) ψ_s (f_d) x ^ (s d)`: its coefficient at `n` is the sum
over the positive integers `s` that divide every entry of `n`, and its constant term is `0`. -/
def adamsSum (ψ : ℕ → K →+* K) (f : MvPowerSeries σ K) : MvPowerSeries σ K := fun n =>
  ∑ s ∈ Finset.Icc 1 n.degree with ∀ i, s ∣ n i,
    (s : K)⁻¹ * ψ s (MvPowerSeries.coeff (n.mapRange (· / s) (Nat.zero_div s)) f)

section Operation

variable [CharZero K] {ι : Type*} (v : ι → K) (hv : AlgebraicIndependent ℚ v)
  (hgen : Subfield.closure (Set.range v) = ⊤)

include hv in
/-- No nonzero polynomial vanishes when each variable is replaced by the `s`-th power of its
element, `s ≥ 1`. -/
theorem aeval_expand_injective {s : ℕ} (hs : 0 < s) :
    Function.Injective (((MvPolynomial.aeval v).comp (MvPolynomial.expand s)).toRingHom :
      MvPolynomial ι ℚ →+* K) :=
  (algebraicIndependent_iff_injective_aeval.1 hv).comp (MvPolynomial.expand_injective hs)

/-- The homomorphism from the rational functions in variables indexed by `ι` that sends each
variable to its element `v i`. -/
def rationalEvalHom : FractionRing (MvPolynomial ι ℚ) →+* K :=
  IsFractionRing.lift (g := (MvPolynomial.aeval v : MvPolynomial ι ℚ →ₐ[ℚ] K).toRingHom)
    (show Function.Injective _ from algebraicIndependent_iff_injective_aeval.1 hv)

include hgen in
/-- It is bijective, as the elements generate the field. -/
theorem rationalEvalHom_bijective : Function.Bijective (rationalEvalHom v hv) :=
  ⟨(rationalEvalHom v hv).injective, RingHom.fieldRange_eq_top_iff.1 (top_le_iff.1 (hgen ▸
    Subfield.closure_le.2 (Set.range_subset_iff.2 fun i =>
      RingHom.mem_fieldRange.2
        ⟨algebraMap (MvPolynomial ι ℚ) _ (MvPolynomial.X i), by simp [rationalEvalHom]⟩)))⟩

/-- The Adams operation `ψ_s` of a field of rational functions in the variables `v i`, `s ≥ 1`:
its endomorphism that replaces every variable by its `s`-th power. For `s = 0`, where there is
none, the identity; it is not used. -/
def adamsOperation (s : ℕ) : K →+* K :=
  if hs : 0 < s then
    ((IsFractionRing.lift (aeval_expand_injective v hv hs) :
        FractionRing (MvPolynomial ι ℚ) →+* K)).comp
      (RingEquiv.ofBijective (rationalEvalHom v hv)
        (rationalEvalHom_bijective v hv hgen)).symm.toRingHom
  else RingHom.id K

/-- The operation `ψ_s` sends `v i` to `v i ^ s`. -/
theorem adamsOperation_apply_var {s : ℕ} (hs : s ≠ 0) (i : ι) :
    adamsOperation v hv hgen s (v i) = v i ^ s := by
  have h : (RingEquiv.ofBijective (rationalEvalHom v hv)
      (rationalEvalHom_bijective v hv hgen)).symm (v i) =
        algebraMap (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ)) (MvPolynomial.X i) :=
    (RingEquiv.symm_apply_eq _).2 (by simp [rationalEvalHom])
  simp [adamsOperation, dif_pos (Nat.pos_of_ne_zero hs), h]

/-- Generation determines the operations: an endomorphism with these values at the variables is
`ψ_s`. -/
theorem eq_adamsOperation (φ : K →+* K) {s : ℕ} (hs : s ≠ 0) (hφ : ∀ i, φ (v i) = v i ^ s) :
    φ = adamsOperation v hv hgen s :=
  RingHom.eq_of_eqOn_of_field_closure_eq_top hgen fun _ hx => by
    obtain ⟨i, rfl⟩ := hx
    rw [hφ, adamsOperation_apply_var v hv hgen hs]

/-- The plethystic exponential `Exp f` over a field `K = ℚ(v i)` of rational functions: with `ψ_s`
the Adams operation, which raises each variable of `K` to the power `s`, and `x` raised to the
power `s`, it is `exp (∑_{s ≥ 1} (1/s) ψ_s f)`, the constant term of `f` left out. So
`Exp (f + g) = Exp f * Exp g` and `Exp (q ^ i x ^ d) = 1 / (1 - q ^ i x ^ d)`.

See more: krss-knots-quivers-correspondence p.11
Convention: `K` is a field of rational functions over `ℚ`: the `v i` are algebraically independent and generate it, the source's being `ℚ(q)`; the constant term of `f` plays no part. -/
def adamsExp (f : MvPowerSeries σ K) : MvPowerSeries σ K :=
  (PowerSeries.exp K).subst (adamsSum (adamsOperation v hv hgen) f)

/-- Any family of endomorphisms with these values at the variables computes the exponential. -/
theorem adamsExp_eq_subst (ψ : ℕ → K →+* K) (hψ : ∀ s, s ≠ 0 → ∀ i, ψ s (v i) = v i ^ s)
    (f : MvPowerSeries σ K) :
    adamsExp v hv hgen f = (PowerSeries.exp K).subst (adamsSum ψ f) := by
  classical
  suffices h : adamsSum (adamsOperation v hv hgen) f = adamsSum ψ f by rw [adamsExp, h]
  funext n
  simp only [adamsSum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs0 : s ≠ 0 := by simp only [Finset.mem_filter, Finset.mem_Icc] at hs; omega
  rw [eq_adamsOperation v hv hgen (ψ s) hs0 (hψ s hs0)]

end Operation

end KnotsQuivers
