import Canon.GPPV.Conjecture.Proofs.ConjectureProofs.RadialInterpolation
import Canon.GPPV.Conjecture.Proofs.ConjectureProofs.WRTValue
import Canon.GPPV.Conjecture.Proofs.Formula

/-!
# Series whose radial limits give the quantum invariants

The formula of Gukov, Pei, Putrov and Vafa has positive weights.  So one series, taken for every
Euler structure of a rational homology sphere, satisfies it as soon as its radial limits are certain
multiples of the `SU(2)` invariants.  Such a series is found by interpolation; nothing here ties it
to BPS counts or to modularity.

## Main results

* `Supplements.GPPV.formula_invariantLimit`: the formula for a series with these limits
* `Supplements.GPPV.exists_hasInvariantLimits`: a series with these limits
-/

open AlgebraicTopology Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Supplements.GPPV

open ConjectureProofs.GPPV Manifold3

variable {M : Type} [TopologicalSpace M]

/-- The radial limit at `1/k` that one series for all structures needs, if `τ` is the value of the
invariant of level `k`. -/
def invariantLimit (M : Type) [TopologicalSpace M] (k : ℕ) (τ : ℂ) : ℂ :=
  Complex.I * ((√(2 * k) * √(firstHomologyOrder M : ℝ) * (√(2 / k) * Real.sin (Real.pi / k)) * 2 /
    firstHomologyOrder M : ℝ) : ℂ) * τ

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- The series `2 ^ (-c) q ^ Δ ∑ a n q ^ n` converges for `|q| < 1`, and at `1/k` it has the radial
limit that belongs to the invariant of level `k`, for every `k ≥ 2`. -/
def HasInvariantLimits (o : Manifold.Orientation (𝓡 3) M) (c : ℕ) (Δ : ℚ) (a : ℕ → ℤ) : Prop :=
  (∀ q : ℂ, ‖q‖ < 1 → Summable fun n => (a n : ℂ) * q ^ n) ∧
    ∀ (k : ℕ) (u : ℂˣ) (τ : ℂ), 2 ≤ k → (u : ℂ) = -Complex.exp (Real.pi * Complex.I / (2 * k)) →
      WRT.IsValue k u M o τ → Tendsto (fun t : ℝ =>
          Complex.exp (2 * Real.pi * Complex.I * (Δ : ℂ) * (1 / (k : ℂ) + t * Complex.I)) / 2 ^ c *
            ∑' n, (a n : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (1 / (k : ℂ) + t * Complex.I)) ^ n)
        (𝓝[>] 0) (𝓝 (invariantLimit M k τ))

/-- **The formula for one series.**  Let `lk` be a nondegenerate form on the first homology and `ι`
a bijection of the Euler structures with it under which conjugation becomes the sign.  The limits
that belong to the invariant of level `k`, taken for every structure, satisfy the formula. -/
theorem formula_invariantLimit [TopologicalSpace.MetrizableSpace M] [Finite (H1 M)]
    {lk : H1 M → H1 M → ℚ} (hadd : ∀ x y z, (lk (x + y) z : AddCircle (1 : ℚ)) = lk x z + lk y z)
    (hsymm : ∀ x y, (lk x y : AddCircle (1 : ℚ)) = lk y x)
    (hnd : ∀ x, (∀ y, (lk x y : AddCircle (1 : ℚ)) = 0) → x = 0) {ι : Euler M ≃ H1 M}
    (hι : ∀ σ, ι σ.conj = -ι σ) {k : ℕ} (hk : 2 ≤ k) (τ : ℂ) :
    Formula lk ι k τ fun _ => invariantLimit M k τ := by
  classical
  have := Fintype.ofFinite (H1 M)
  have : Fintype (Euler M) := Fintype.ofEquiv _ ι.symm
  refine formula_of_sum_eq hadd hsymm hι (fun _ => rfl) ?_
  set b := formHom lk hadd fun x y z => by rw [hsymm, hadd, hsymm x y, hsymm x z]
  have hb : ∀ x y, b x y = (lk x y : AddCircle (1 : ℚ)) := fun x y => rfl
  have hsum : ∑ σ, ∑ x, Complex.exp (2 * Real.pi * Complex.I *
      ((k * lk x x + lk x (ι σ) : ℚ) : ℂ)) = firstHomologyOrder M := by
    rw [show firstHomologyOrder M = Fintype.card (H1 M) from Nat.card_eq_fintype_card,
      ← sum_sum_circleExp b hnd k, ← ι.sum_comp]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun x _ => ?_
    rw [← circleExp_coe, hb, hb, QuotientAddGroup.mk_add, ← nsmul_eq_mul, QuotientAddGroup.mk_nsmul]
  have hm : 0 < firstHomologyOrder M := Nat.card_pos (α := H1 M)
  have hN : ((√(firstHomologyOrder M : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 hm))
  have hm' : (firstHomologyOrder M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hk0 : Complex.I * ((√(2 * k) : ℝ) : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity)))
  rw [← Finset.sum_mul, hsum, invariantLimit, eq_inv_mul_iff_mul_eq₀ hk0]
  push_cast
  field_simp

variable [T2Space M] [CompactSpace M]

/-- **Interpolation.**  Some series with integral coefficients has the radial limits that belong to
the invariants of a rational homology sphere. -/
theorem exists_hasInvariantLimits (hM : IsRationalHomologySphere (𝓡 3) M)
    (o : Manifold.Orientation (𝓡 3) M) : ∃ a, HasInvariantLimits o 0 (1 / 2) a := by
  let root : ℕ → ℂˣ := fun k =>
    Units.mk0 (-Complex.exp (Real.pi * Complex.I / (2 * k)))
      (neg_ne_zero.2 (Complex.exp_ne_zero _))
  choose τ hτ hτu using fun (k : ℕ) (hk : 2 ≤ k) => existsUnique_value hM o hk (u := root k) rfl
  obtain ⟨a, ha, hlim⟩ := exists_intSeries_tendsto_tau (1 / 2) 0
    (fun k => if hk : 2 ≤ k then invariantLimit M k (τ k hk) else 0) (by
      have e : Complex.exp (-(Real.pi * Complex.I * ((1 / 2 : ℚ) : ℂ))) = -Complex.I := by
        rw [← Complex.exp_neg_pi_div_two_mul_I]
        congr 1
        push_cast
        ring
      rw [e]
      simp [invariantLimit, value_two_im (hτ 2 le_rfl)])
  refine ⟨a, ha, fun k u τ' hk hu h => ?_⟩
  obtain rfl : u = root k := Units.ext hu
  simpa only [dif_pos hk, ← hτu k hk _ h] using hlim k hk

end Supplements.GPPV
