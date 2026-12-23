/-
Radial limits of the Eichler integral of a torus knot and the coloured Jones values at roots of
unity.
-/
import Canon.Lemmas.ColoredJones.TorusKnotLimit
import Canon.Lemmas.ColoredJones.OfLink
import Canon.Lemmas.EichlerIntegral.TorusMeanZero
import Canon.Lemmas.Knot.TorusKnotSwap

/-!
# Torus knots at roots of unity

The Eichler integral `Φ(τ) = ∑ n χ(n) exp (2πi τ n² / (4pq))` of the sign of the torus knot
`T(p, q)` has a limit at every rational point, and at `1/N` this limit gives the value of the
`N`-coloured Jones polynomial of the knot at `exp (2πi/N)`.

* `EichlerIntegral.exists_tendsto_torusEichler`: the limits exist;
* `EichlerIntegral.eval₂_ofLink_torusKnot`: the value, with the root of unity
  `ζ_N^((p-1)(q-1)/2)` of the framing `0`.
-/

open Filter Topology Finset
open scoped Manifold ComplexConjugate

namespace EichlerIntegral

variable {p q : ℕ}

/-- The terms of the Eichler integral on the vertical line over `x = a / b`. -/
theorem torusEichler_term (p q n : ℕ) (x y : ℝ) :
    (n : ℂ) * (torusSign p q n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) + y * Complex.I) * (n : ℂ) ^ 2 / (4 * p * q)) =
      (torusSign p q n : ℂ) * Complex.exp (Real.pi * Complex.I * (x : ℂ) * (n : ℂ) ^ 2 / (2 * p * q)) *
        ((n : ℂ) * Complex.exp (-((Real.pi * y / (2 * p * q) : ℝ) : ℂ) * (n : ℂ) ^ 2)) := by
  rw [show Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) + y * Complex.I) * (n : ℂ) ^ 2 /
        (4 * p * q)) =
      Complex.exp (Real.pi * Complex.I * (x : ℂ) * (n : ℂ) ^ 2 / (2 * p * q)) *
        Complex.exp (-((Real.pi * y / (2 * p * q) : ℝ) : ℂ) * (n : ℂ) ^ 2) by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (2 * Real.pi * y * (n : ℂ) ^ 2 / (4 * p * q)) * Complex.I_sq]
  ring

/-- The rate `π y / (2pq)` of the vertical line tends to `0` from the right. -/
theorem tendsto_torusRate (hp : 2 ≤ p) (hq : 2 ≤ q) :
    Tendsto (fun y : ℝ => ((Real.pi * y / (2 * p * q) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < ((Real.pi * y / (2 * p * q) : ℝ) : ℂ).re ∧
        ‖((Real.pi * y / (2 * p * q) : ℝ) : ℂ)‖ ≤ 1 * ((Real.pi * y / (2 * p * q) : ℝ) : ℂ).re := by
  refine ⟨?_, ?_⟩
  · exact ((by fun_prop : Continuous fun y : ℝ =>
      ((Real.pi * y / (2 * p * q) : ℝ) : ℂ)).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hy : (0 : ℝ) < y := hy
    have : (0 : ℝ) < p * q := by positivity
    have h : 0 < Real.pi * y / (2 * p * q) := by positivity
    rw [Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg h.le, one_mul]
    exact ⟨h, le_rfl⟩

/-- **The radial limits exist.** -/
theorem exists_tendsto_torusEichler (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q) (x : ℚ) :
    ∃ v, Tendsto (fun y : ℝ => ∑' n : ℕ, (n : ℂ) * (torusSign p q n : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) + y * Complex.I) * (n : ℂ) ^ 2 / (4 * p * q)))
      (𝓝[>] 0) (𝓝 v) := by
  set φ : ℕ → ℂ :=
    fun n => Complex.exp (Real.pi * Complex.I * (x : ℂ) * (n : ℂ) ^ 2 / (2 * p * q)) with hφdef
  set K := 4 * p * q * x.den with hKdef
  have hK : 0 < K := by have := x.den_pos; positivity
  have hφK : ∀ a b : ℕ, ((a * a : ℕ) : ZMod K) = ((b * b : ℕ) : ZMod K) → φ a = φ b := by
    intro a b h
    obtain ⟨c, hc⟩ : (K : ℤ) ∣ (a * a : ℕ) - (b * b : ℕ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa [sub_eq_zero] using h
    simp only [hφdef]
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨x.num * c, ?_⟩
    have hc' := congrArg (Int.cast : ℤ → ℂ) hc
    simp only [hKdef] at hc'
    push_cast at hc' ⊢
    rw [Rat.cast_def]
    have : (x.den : ℂ) ≠ 0 := Nat.cast_ne_zero.2 x.den_nz
    have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
    linear_combination (x.num : ℂ) * hc'
  have hdvd : 2 * p * q ∣ K := ⟨2 * x.den, by rw [hKdef]; ring⟩
  have hu : Function.Periodic (fun n => (torusSign p q n : ℂ) * φ n) K := fun n => by
    obtain ⟨m, hm⟩ := hdvd
    have h1 : torusSign p q (n + K) = torusSign p q n := by
      rw [hm, mul_comm]; exact (torusSign_periodic p q).nat_mul m n
    have h2 : φ (n + K) = φ n := hφK _ _ (by simp)
    simp [h1, h2]
  obtain ⟨hs, hcone⟩ := tendsto_torusRate hp hq
  refine ⟨_, (tendsto_tsum_mul_nat_mul_exp_sq hK hu
    (sum_torusSign_mul_eq_zero hp hq hpq hK hdvd hφK) one_pos hs hcone).congr fun y => ?_⟩
  exact tsum_congr fun n => by
    rw [← Complex.ofReal_ratCast, torusEichler_term, hφdef]
    simp

attribute [local instance 2000] chartedSpaceSelf in
/-- **The coloured Jones values of a torus knot at roots of unity.**  The value at
`q = exp (2πi/N)` of the `N`-coloured Jones polynomial of a knot isotopic to `T(p, q)` is
`ζ_N^((p-1)(q-1)/2) · (-½) exp (-2πi m²/(4pqN)) Φ*(1/N)`, `m = pq - p - q`. -/
theorem eval₂_ofLink_torusKnot (hp : 2 ≤ p) (hq : 2 ≤ q) (h : Int.gcd (p : ℤ) (q : ℤ) = 1)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsotopicB (Knot.torusKnot p q h)) (N : ℕ) (hN : 1 ≤ N) :
    ∃ v, Tendsto (fun y : ℝ => ∑' n : ℕ, (n : ℂ) * (torusSign p q n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((N : ℂ))⁻¹ + y * Complex.I) * (n : ℂ) ^ 2 /
          (4 * p * q))) (𝓝[>] 0) (𝓝 v) ∧
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
          (ColoredJones.ofLink K N) =
        Complex.exp (2 * Real.pi * Complex.I / N) ^ ((p - 1) * (q - 1) / 2) *
          (-(1 / 2 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) *
              (((p * q - p - q : ℕ) : ℂ) ^ 2) / (4 * p * q * N)) * v) := by
  have hpq : Nat.Coprime p q := by simpa [Int.gcd_natCast_natCast] using h
  set L := 2 * p * q * N
  have hL : 0 < L := by positivity
  have h0 : ∑ n ∈ range L, torusCoeff p q N n = 0 := by
    have hzero := sum_torusSign_mul_eq_zero hp hq hpq (K := 2 * L) (by positivity)
      ⟨2 * N, by simp only [L]; ring⟩
      (φ := fun n => Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 / (2 * p * q * N))) ?_
    · rw [two_mul, sum_range_add] at hzero
      have hper : ∀ n, torusCoeff p q N (L + n) = torusCoeff p q N n := fun n => by
        rw [add_comm]; exact torusCoeff_periodic (by omega) (by omega) hN n
      simp only [torusCoeff] at hper ⊢
      simp only [hper] at hzero
      linear_combination hzero / 2
    · intro a b hab
      obtain ⟨c, hc⟩ : ((2 * L : ℕ) : ℤ) ∣ (a * a : ℕ) - (b * b : ℕ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [sub_eq_zero] using hab
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨c, ?_⟩
      have hc' := congrArg (Int.cast : ℤ → ℂ) hc
      simp only [L] at hc'
      push_cast at hc' ⊢
      have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      field_simp
      linear_combination hc'
  obtain ⟨hs, hcone⟩ := tendsto_torusRate hp hq
  refine ⟨_, (tendsto_torusEichler_natInv hp hq hN h0 one_pos hs hcone).congr fun y => ?_, ?_⟩
  · exact tsum_congr fun n => by
      rw [show ((N : ℂ))⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) by simp, torusEichler_term, torusCoeff,
        Complex.ofReal_inv, Complex.ofReal_natCast]
      congr 3
      field_simp
  obtain ⟨K₀, hK₀⟩ := Knot.Link.exists_isotopic_toSphere K
  obtain ⟨m, w, hw⟩ := ColoredJones.exists_isClosure_mk K₀
  rw [ColoredJones.eval₂_exp_ofLink hw hK₀.symm N N]
  have h' : Int.gcd (q : ℤ) (p : ℤ) = 1 := by rwa [Int.gcd_comm]
  obtain ⟨K₁, hK₁, hsph⟩ := Braid.exists_isClosure_torusBraid p q hp (by omega) h'
  have hiso : K₀.IsotopicB K₁ := Knot.Link.isotopic_toSphere_iff.1 (hsph ▸
    ((hK₀.symm.trans hK).trans (Knot.torusKnot_isotopic_swap p q h h')))
  obtain ⟨g, hg⟩ := Braid.BraidGroup.mk_surjective p (Braid.torusBraid p q)
  obtain ⟨w₀, rfl⟩ : ∃ w₀, FreeGroup.mk w₀ = g := Quot.exists_rep g
  rw [ColoredJones.normalized_eq_of_isClosure_of_isotopic hiso w w₀ hw (hg ▸ hK₁) N]
  exact conj_eval₂_of_torus_formula hp hq hpq hN
    ((ColoredJones.unnormalized_of_ne_zero N (by omega) w₀).symm.trans
      (ColoredJones.unnormalized_torusBraid N p hp q (Nat.isCoprime_iff_coprime.2 hpq) w₀ hg))

end EichlerIntegral
