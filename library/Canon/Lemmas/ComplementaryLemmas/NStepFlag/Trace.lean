import Canon.Lemmas.ComplementaryLemmas.NStepFlag.Composite
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The trace of a line that moves to another block and back

A line moves from the block `f` of a flag to the block `t`, and then a line moves back.  Where the
two lines agree, the flag is the old one with a line in the block `f`, and integration over the
choices of this line gives a map to the ring of the flag.
-/

noncomputable section

namespace ComplementaryLemmas.NStepFlag

open PowerSeries

/-- The integral of the power `x ^ a` of the class of a line in a bundle of rank `n`, over the
choices of the line; `w` is the inverse of the total Chern class of the bundle. -/
def segre {B : Type*} [CommRing B] (n : ℕ) (w : B⟦X⟧) (a : ℕ) : B :=
  if a + 1 < n then 0 else (-1) ^ (a + 1 - n) * coeff (a + 1 - n) w

/-- The integrals of the powers of a line satisfy the relation of the projective bundle. -/
theorem sum_segre {B : Type*} [CommRing B] {n : ℕ} {c w : B⟦X⟧} (hc : Below (n + 1) c)
    (hw : c * w = 1) (m : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, coeff p.1 c * ((-1) ^ p.2 * segre n w (m + p.2)) = 0 := by
  have h := congrArg (coeff (m + 1)) hw
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j => coeff i c * coeff j w,
    coeff_one, if_neg (by omega)] at h
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    fun i j => coeff i c * ((-1) ^ j * segre n w (m + j))]
  have hi (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      coeff i c * ((-1) ^ (n - i) * segre n w (m + (n - i))) =
        (-1) ^ (n + m + 1) * if i ≤ m + 1 then coeff i c * coeff (m + 1 - i) w else 0 := by
    rw [Finset.mem_range] at hi
    unfold segre
    by_cases him : i ≤ m + 1
    · rw [if_neg (by omega), if_pos him, show m + (n - i) + 1 - n = m + 1 - i by omega,
        show n + m + 1 = (n - i) + (m + 1 - i) + 2 * i by omega, pow_add _ _ (2 * i), pow_mul,
        neg_one_sq, one_pow, pow_add]
      ring
    · rw [if_pos (by omega), if_neg him, mul_zero, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl hi, ← Finset.mul_sum, ← Finset.sum_filter,
    Finset.sum_subset (s₂ := Finset.range (m + 1).succ) (fun i hi => ?_) fun i hi hi' => ?_, h,
    mul_zero]
  · simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hi hi'
    rw [hc i (by omega), zero_mul]

/-- The quotient of a bundle of rank `n` by a line has rank `n - 1` if its class of degree `n`
vanishes. -/
theorem below_mul_linInv {R : Type*} [CommRing R] {n : ℕ} {c : R⟦X⟧} {y : R} (hc : Below (n + 1) c)
    (h : coeff n (c * linInv y) = 0) : Below n (c * linInv y) := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => exact h
  | succ a ha ih =>
    have := coeff_mul_lin (c * linInv y) y a
    rw [mul_assoc, mul_comm (linInv y), lin_mul_linInv, mul_one, hc _ (by omega), ih, mul_zero,
      add_zero] at this
    exact this.symm

variable {β : Type*} [DecidableEq β] {B S P : Type} [CommRing B] [CommRing S] [CommRing P]
  {v : β → P⟦X⟧} {n : β → ℕ} {u : β → B⟦X⟧} {f t : β} {l : P →+* S} {r : B →+* S} {x₁ x₂ : S}

/-- **The trace**: a line moves from the block `f` to `t` and a line moves back. -/
theorem IsComposite.exists_trace
    (hP : ∀ {R : Type} [CommRing R] (φ ψ : P →+* R), (∀ b, (v b).map φ = (v b).map ψ) → φ = ψ)
    (hS : IsComposite v n u t f f t l r x₁ x₂) (h : t ≠ f) {q : P →+* B}
    (hq : ∀ b, (v b).map q = u b) (hu : ∀ b, Below (n b + 1) (u b)) {w : B⟦X⟧} (hw : u f * w = 1) :
    ∃ g : S →+ B, (∀ p s, g (l p * s) = q p * g s) ∧ (∀ b s, g (r b * s) = b * g s) ∧
      ∀ a b, g (x₁ ^ a * x₂ ^ b) = segre (n f) w (a + b) := by
  let p : Polynomial B := ∑ m ∈ Finset.antidiagonal (n f),
    Polynomial.C (coeff m.1 (u f)) * (-Polynomial.X) ^ m.2
  let I : Ideal (Polynomial B) := Ideal.span {p}
  let π : Polynomial B →+* Polynomial B ⧸ I := Ideal.Quotient.mk I
  let τ : Polynomial B →ₗ[B] B := (Polynomial.basisMonomials B).constr B (segre (n f) w)
  have hτ (a : ℕ) (b : B) : τ (Polynomial.monomial a b) = b * segre (n f) w a := by
    have := (Polynomial.basisMonomials B).constr_basis B (segre (n f) w) a
    rw [Polynomial.coe_basisMonomials] at this
    rw [← mul_one b, ← smul_eq_mul, ← Polynomial.smul_monomial, map_smul, smul_eq_mul, this,
      smul_eq_mul, mul_one]
  have hI : I.restrictScalars B ≤ LinearMap.ker τ := by
    intro z hz
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 (show z ∈ I from hz)
    clear hz
    rw [LinearMap.mem_ker]
    induction z using Polynomial.induction_on' with
    | add y z hy hz => rw [add_mul, map_add, hy, hz, add_zero]
    | monomial m b =>
      have (k : ℕ × ℕ) : τ (Polynomial.monomial m b *
          (Polynomial.C (coeff k.1 (u f)) * (-Polynomial.X) ^ k.2)) =
            b * (coeff k.1 (u f) * ((-1) ^ k.2 * segre (n f) w (m + k.2))) := by
        have : Polynomial.monomial m b * (Polynomial.C (coeff k.1 (u f)) * (-Polynomial.X) ^ k.2) =
            Polynomial.monomial (m + k.2) (b * coeff k.1 (u f) * (-1) ^ k.2) := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
            neg_pow, pow_add, map_mul, map_mul, map_pow, map_neg, map_one]
          ring
        rw [this, hτ]
        ring
      rw [Finset.mul_sum, map_sum, Finset.sum_congr rfl fun k _ => this k, ← Finset.mul_sum,
        sum_segre (hu f) hw, mul_zero]
  let g : Polynomial B ⧸ I →ₗ[B] B := ((I.restrictScalars B).liftQ τ hI) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv B I).symm.toLinearMap
  have hg (z : Polynomial B) : g (π z) = τ z := rfl
  let y : Polynomial B ⧸ I := π Polynomial.X
  let ι : B →+* Polynomial B ⧸ I := π.comp Polynomial.C
  have hι (b : B) (z : Polynomial B ⧸ I) : g (ι b * z) = b * g z := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    change g (π (Polynomial.C b) * π z) = b * g (π z)
    rw [← map_mul, hg, hg, Polynomial.C_mul', map_smul, smul_eq_mul]
  have e₂ : Below (n f) ((u f).map ι * linInv y) := by
    refine below_mul_linInv ((hu f).map ι) ?_
    have hp : π p = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self p)
    rw [coeff_mul, ← hp, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_map, linInv, coeff_mk, map_mul, map_pow, map_neg]
    rfl
  have e₁ : Below (n t + 1) ((u t).map ι * lin y * linInv y) := by
    rw [mul_assoc, lin_mul_linInv, mul_one]
    exact (hu t).map ι
  obtain ⟨ψ, hr, hx₁, hx₂⟩ := hS.lift ι y y e₂ (by rwa [if_pos rfl, factor, if_pos rfl])
  have hfac (b : β) : factor f t y b * factor t f y b = 1 := by
    unfold factor
    by_cases hb : b = t
    · rw [if_pos hb, if_neg (hb.trans_ne h), if_pos hb, lin_mul_linInv]
    · rw [if_neg hb, if_neg hb]
      split_ifs
      · rw [mul_comm, lin_mul_linInv]
      · exact one_mul 1
  have hl : ψ.comp l = ι.comp q := hP _ _ fun b => by
    have : (v b).map (ι.comp q) = (u b).map ι := by
      rw [← hq b, ← RingHom.comp_apply, ← PowerSeries.map_comp]
    rw [this, PowerSeries.map_comp, RingHom.comp_apply, hS.left, map_mul, map_mul, map_factor,
      map_factor, hx₁, hx₂, mul_assoc, hfac, mul_one, ← RingHom.comp_apply, ← PowerSeries.map_comp,
      hr]
  refine ⟨g.toAddMonoidHom.comp ψ.toAddMonoidHom, fun p s => ?_, fun b s => ?_, fun a b => ?_⟩
  · change g (ψ (l p * s)) = q p * g (ψ s)
    rw [map_mul, ← hι]
    exact congrArg (fun z => g (z * ψ s)) (RingHom.congr_fun hl p)
  · change g (ψ (r b * s)) = b * g (ψ s)
    rw [map_mul, ← hι]
    exact congrArg (fun z => g (z * ψ s)) (RingHom.congr_fun hr b)
  · change g (ψ (x₁ ^ a * x₂ ^ b)) = _
    rw [map_mul, map_pow, map_pow, hx₁, hx₂, ← pow_add, ← map_pow, hg,
      ← Polynomial.monomial_one_right_eq_X_pow, hτ, one_mul]

end ComplementaryLemmas.NStepFlag
