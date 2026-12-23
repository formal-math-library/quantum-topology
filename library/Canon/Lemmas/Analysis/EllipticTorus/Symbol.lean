/-
From an elliptic symbol at one point to a nearly elliptic system on the torus.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Canon.Lemmas.Analysis.EllipticTorus.Estimate

/-!
# Elliptic symbols

A homogeneous symbol `ξ ↦ ∑ α, ξ ^ α • A α` of degree `m` which is injective for every real
`ξ ≠ 0` bounds `‖ξ‖ ^ m ‖v‖` from below, by compactness of the unit spheres.  On the lattice this
is the constant of ellipticity of `EllipticTorus.NearlyElliptic`, so small enough perturbations
of the leading coefficients give a nearly elliptic system.

## Main definitions

* `EllipticTorus.realMonomial`: the monomial `ξ ^ α` of a real vector.
* `EllipticTorus.IsEllipticSymbol`: injectivity of the symbol off the origin.

## Main results

* `EllipticTorus.IsEllipticSymbol.exists_bound`: the lower bound of the symbol.
* `EllipticTorus.IsEllipticSymbol.exists_small`: the size of perturbation it tolerates.
-/

open scoped ENNReal NNReal

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

/-- The monomial `ξ ^ α`. -/
def realMonomial (α : ι → ℕ) (ξ : ι → ℝ) : ℝ := ∏ i, ξ i ^ α i

/-- The symbol of the leading coefficients is injective off the origin. -/
def IsEllipticSymbol (top : Finset (ι → ℕ)) (A : (ι → ℕ) → V →L[ℂ] W) : Prop :=
  ∀ ξ : ι → ℝ, ξ ≠ 0 → ∀ v : V, ∑ α ∈ top, (realMonomial α ξ : ℂ) • A α v = 0 → v = 0

/-- A monomial is homogeneous of its degree. -/
theorem realMonomial_smul (α : ι → ℕ) (r : ℝ) (ξ : ι → ℝ) :
    realMonomial α (r • ξ) = r ^ degree α * realMonomial α ξ := by
  simp only [realMonomial, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, degree]

/-- The multiplier of a derivative is the monomial times a power of `2 π i`. -/
theorem monomial_eq (α : ι → ℕ) (n : ι → ℤ) :
    monomial α n = (2 * Real.pi * Complex.I) ^ degree α *
      (realMonomial α (fun i => (n i : ℝ)) : ℂ) := by
  simp only [monomial, realMonomial, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, degree, Complex.ofReal_prod, Complex.ofReal_pow,
    Complex.ofReal_intCast]

variable [FiniteDimensional ℂ V] {top : Finset (ι → ℕ)} {m : ℕ} {A : (ι → ℕ) → V →L[ℂ] W}

/-- The lower bound of an elliptic symbol of degree `m`. -/
theorem IsEllipticSymbol.exists_bound (hA : IsEllipticSymbol top A) (hm : 0 < m)
    (htop : ∀ α ∈ top, degree α = m) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ξ : ι → ℝ) (v : V),
      c * ‖ξ‖ ^ m * ‖v‖ ≤ ‖∑ α ∈ top, (realMonomial α ξ : ℂ) • A α v‖ := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  let σ : (ι → ℝ) × V → W := fun p => ∑ α ∈ top, (realMonomial α p.1 : ℂ) • A α p.2
  have hσ : Continuous σ := continuous_finsetSum _ fun α _ =>
    (Complex.continuous_ofReal.comp (continuous_finsetProd _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).pow _)).smul
      ((A α).continuous.comp continuous_snd)
  set T := Metric.sphere (0 : ι → ℝ) 1 ×ˢ Metric.sphere (0 : V) 1
  obtain ⟨c, hc, hT⟩ : ∃ c : ℝ, 0 < c ∧ ∀ p ∈ T, c ≤ ‖σ p‖ := by
    rcases T.eq_empty_or_nonempty with hE | hE
    · exact ⟨1, one_pos, fun p hp => by simp [hE] at hp⟩
    obtain ⟨p, hp, hmin⟩ := ((isCompact_sphere _ _).prod (isCompact_sphere _ _)).exists_isMinOn
      hE hσ.norm.continuousOn
    refine ⟨‖σ p‖, norm_pos_iff.2 fun h0 => ?_, fun q hq => hmin hq⟩
    obtain ⟨h1, h2⟩ := hp
    have := hA p.1 (fun h => by simp [h] at h1) p.2 h0
    simp [this] at h2
  refine ⟨c, hc, fun ξ v => ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [zero_pow hm.ne']
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hξ' : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hmem : (‖ξ‖⁻¹ • ξ, (‖v‖⁻¹ : ℂ) • v) ∈ T := by
    constructor <;>
      simp [norm_smul, hξ'.ne', hv'.ne']
  have h := hT _ hmem
  have he : σ (‖ξ‖⁻¹ • ξ, (‖v‖⁻¹ : ℂ) • v) =
      (((‖ξ‖ ^ m)⁻¹ * ‖v‖⁻¹ : ℝ) : ℂ) •
        ∑ α ∈ top, (realMonomial α ξ : ℂ) • A α v := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    simp only [realMonomial_smul, htop α hα, map_smul, smul_smul, inv_pow]
    congr 1
    push_cast
    exact mul_right_comm _ _ _
  rw [he, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at h
  calc c * ‖ξ‖ ^ m * ‖v‖
      ≤ (‖ξ‖ ^ m)⁻¹ * ‖v‖⁻¹ * ‖∑ α ∈ top, (realMonomial α ξ : ℂ) • A α v‖ *
          ‖ξ‖ ^ m * ‖v‖ := by gcongr
    _ = _ := by field_simp

/-- An elliptic symbol has a constant of ellipticity on the lattice and tolerates a positive
size of perturbation. -/
theorem IsEllipticSymbol.exists_small (hA : IsEllipticSymbol top A) (hm : 0 < m)
    (htop : ∀ α ∈ top, degree α = m) :
    ∃ c₀ ε : ℝ≥0, 0 < ε ∧
      (∀ n v, weight n ^ m * ‖v‖ ≤ c₀ * (‖∑ α ∈ top, monomial α n • A α v‖ + ‖v‖)) ∧
      c₀ * ε * top.card * (2 * NNReal.pi) ^ m ≤ 1 / 2 := by
  obtain ⟨c, hc, hbound⟩ := hA.exists_bound hm htop
  set a : ℝ := 2 * Real.pi
  have ha : 0 < a := by positivity
  set L : ℝ := 1 + (Fintype.card ι : ℝ)
  have hL : 0 < L := by positivity
  set C : ℝ := L ^ m * max 1 (1 / (c * a ^ m))
  have hC : 0 < C := by positivity
  set C₀ : ℝ≥0 := C.toNNReal
  refine ⟨C₀, 1 / (2 * (C₀ + 1) * (top.card + 1) * (2 * NNReal.pi + 1) ^ m),
    by positivity, fun n v => ?_, ?_⟩
  · rw [Real.coe_toNNReal _ hC.le]
    set ξ : ι → ℝ := fun i => (n i : ℝ)
    set s := ‖∑ α ∈ top, monomial α n • A α v‖
    have hs : s = a ^ m * ‖∑ α ∈ top, (realMonomial α ξ : ℂ) • A α v‖ := by
      have : ∑ α ∈ top, monomial α n • A α v =
          (2 * Real.pi * Complex.I) ^ m • ∑ α ∈ top, (realMonomial α ξ : ℂ) • A α v := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun α hα => by rw [monomial_eq, htop α hα, smul_smul]
      simp [s, this, norm_smul, a, abs_of_pos Real.pi_pos]
    have hw : weight n ≤ 1 + (Fintype.card ι : ℝ) * ‖ξ‖ := by
      simp only [weight]
      gcongr
      calc ∑ i, |(n i : ℝ)| ≤ ∑ _i : ι, ‖ξ‖ :=
            Finset.sum_le_sum fun i _ => norm_le_pi_norm ξ i
        _ = _ := by simp
    have hw' : weight n ≤ L * max 1 ‖ξ‖ := by
      calc weight n ≤ 1 + (Fintype.card ι : ℝ) * ‖ξ‖ := hw
        _ ≤ max 1 ‖ξ‖ + (Fintype.card ι : ℝ) * max 1 ‖ξ‖ :=
            add_le_add (le_max_left _ _) (by gcongr; exact le_max_right _ _)
        _ = _ := by ring
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (weight_pos n).le hw' m)
      (norm_nonneg v)).trans ?_
    rw [mul_pow, mul_assoc, mul_assoc (L ^ m)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hK1 : (1 : ℝ) ≤ max 1 (1 / (c * a ^ m)) := le_max_left _ _
    rcases le_total ‖ξ‖ 1 with hle | hge
    · rw [max_eq_left hle, one_pow, one_mul]
      calc ‖v‖ ≤ 1 * (s + ‖v‖) := by simp [s]
        _ ≤ _ := mul_le_mul_of_nonneg_right hK1 (by positivity)
    · rw [max_eq_right hge]
      have h1 : c * a ^ m * (‖ξ‖ ^ m * ‖v‖) ≤ s := by
        rw [hs]
        calc c * a ^ m * (‖ξ‖ ^ m * ‖v‖) = a ^ m * (c * ‖ξ‖ ^ m * ‖v‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hbound ξ v) (by positivity)
      calc ‖ξ‖ ^ m * ‖v‖ ≤ 1 / (c * a ^ m) * s := by
            rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
            exact h1
        _ ≤ _ := mul_le_mul (le_max_right _ _) (le_add_of_nonneg_right (norm_nonneg v))
            (norm_nonneg _) (by positivity)
  · set B : ℝ≥0 := (C₀ + 1) * (top.card + 1) * (2 * NNReal.pi + 1) ^ m
    have hB : 0 < B := by positivity
    calc C₀ * (1 / (2 * (C₀ + 1) * (top.card + 1) *
          (2 * NNReal.pi + 1) ^ m)) * top.card * (2 * NNReal.pi) ^ m
        = (C₀ * top.card * (2 * NNReal.pi) ^ m) / (2 * B) := by
          simp only [B]; ring
      _ ≤ B / (2 * B) := by
          gcongr ?_ / _
          simp only [B]
          gcongr <;> exact le_self_add
      _ = 1 / 2 := by field_simp

end EllipticTorus
