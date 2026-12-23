/-
Duhamel's principle for an approximate heat solution, tested against an orthonormal eigensystem.
-/
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.RCLike.Basic

/-!
# Duhamel's principle in eigencoordinates

Let `φ i` be orthonormal, let `0 ≤ eig i`, and let `u s` be a curve whose coordinates
`⟪φ i, u s⟫` satisfy `f' = -eig i * f + ⟪φ i, r s⟫` and tend to `c i` at zero.  If `‖r s‖ ≤ R` up to
time `t`, the coordinates of `u t` differ from `exp (-(t * eig i)) * c i` by at most `t * R` in `ℓ²`.
With Parseval's identity for `u t` this computes `∑ exp (-(2 * t * eig i)) * ‖c i‖ ^ 2`, the norm
squared of the heat kernel issued from the initial distribution, up to that error.
-/

open Filter Finset Set
open scoped Topology InnerProductSpace

noncomputable section

namespace HeatTrace

variable {ι V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The hypotheses of Duhamel's principle: the coordinates of the curve `u` in the orthonormal
system `φ` solve the heat equation with the residual `r`, bounded by `R`, and start at `c`. -/
structure IsApproxSolution (φ : ι → V) (eig : ι → ℝ) (u r : ℝ → V) (c : ι → ℂ) (t R : ℝ) :
    Prop where
  /-- The system is orthonormal. -/
  orthonormal : Orthonormal ℂ φ
  /-- The eigenvalues are not negative. -/
  eig_nonneg : ∀ i, 0 ≤ eig i
  /-- The coordinates solve the equation with the residual. -/
  hasDerivAt : ∀ i, ∀ s ∈ Ioc (0 : ℝ) t,
    HasDerivAt (fun s => ⟪φ i, u s⟫_ℂ) (⟪φ i, r s⟫_ℂ - (eig i : ℂ) * ⟪φ i, u s⟫_ℂ) s
  /-- The residual is bounded. -/
  norm_le : ∀ s ∈ Ioc (0 : ℝ) t, ‖r s‖ ≤ R
  /-- The initial coordinates. -/
  tendsto : ∀ i, Tendsto (fun s => ⟪φ i, u s⟫_ℂ) (𝓝[>] 0) (𝓝 (c i))

variable {φ : ι → V} {eig : ι → ℝ} {u r : ℝ → V} {c : ι → ℂ} {t R : ℝ}

/-- The coordinates of `u t` are, in `ℓ²`, within `t * R` of the exact ones. -/
theorem IsApproxSolution.sum_norm_sub_sq_le (h : IsApproxSolution φ eig u r c t R) (ht : 0 < t)
    (S : Finset ι) :
    ∑ i ∈ S, ‖⟪φ i, u t⟫_ℂ - (Real.exp (-(t * eig i)) : ℂ) * c i‖ ^ 2 ≤ (t * R) ^ 2 := by
  classical
  have hR : 0 ≤ R := (norm_nonneg _).trans (h.norm_le t ⟨ht, le_rfl⟩)
  set w : S → ℝ → ℂ := fun i s => ((Real.exp ((s - t) * eig i) : ℝ) : ℂ)
  set F : ℝ → EuclideanSpace ℂ S := fun s =>
    WithLp.toLp 2 fun i : S => w i s * ⟪φ i, u s⟫_ℂ
  set F' : ℝ → EuclideanSpace ℂ S := fun s =>
    WithLp.toLp 2 fun i : S => w i s * ⟪φ i, r s⟫_ℂ
  have hder : ∀ s ∈ Ioc (0 : ℝ) t, HasDerivAt F (F' s) s := by
    intro s hs
    have hi : ∀ i : S, HasDerivAt (fun s => w i s * ⟪φ i, u s⟫_ℂ) (w i s * ⟪φ i, r s⟫_ℂ) s := by
      intro i
      have hw : HasDerivAt (w i) (w i s * (eig i : ℂ)) s := by
        have h1 := ((((hasDerivAt_id s).sub_const t).mul_const (eig i)).exp).ofReal_comp
        simpa [w, mul_comm] using h1
      exact (hw.mul (h.hasDerivAt i s hs)).congr_deriv (by ring)
    exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : S => ℂ).symm
      ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_pi.2 hi)
  have hbound : ∀ s ∈ Ioc (0 : ℝ) t, ‖F' s‖ ≤ R := by
    intro s hs
    refine le_trans ?_ (h.norm_le s hs)
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine le_trans (sum_le_sum fun i _ => ?_)
      ((S.sum_coe_sort fun i => ‖⟪φ i, r s⟫_ℂ‖ ^ 2).trans_le (h.orthonormal.sum_inner_products_le _))
    simp only [F', w, norm_mul, mul_pow]
    refine mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hs.2) (h.eig_nonneg _)
  set G : EuclideanSpace ℂ S := WithLp.toLp 2 fun i : S => (Real.exp (-(t * eig i)) : ℂ) * c i
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 G) := by
    refine ((PiLp.continuous_toLp 2 fun _ : S => ℂ).tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
    refine Tendsto.mul ?_ (h.tendsto i)
    have : Continuous (w i) := by simp only [w]; fun_prop
    simpa [w, neg_mul] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hFt : ‖F t - G‖ ≤ R * t := by
    have l1 : Tendsto (fun a => ‖F t - F a‖) (𝓝[>] 0) (𝓝 ‖F t - G‖) :=
      (tendsto_const_nhds.sub hlim).norm
    have l2 : Tendsto (fun a => R * (t - a)) (𝓝[>] 0) (𝓝 (R * t)) := by
      have h2 : Continuous fun a : ℝ => R * (t - a) := by fun_prop
      simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto l1 l2 ?_
    filter_upwards [Ioc_mem_nhdsGT ht] with a ha
    exact norm_image_sub_le_of_norm_deriv_le_segment'
        (fun s hs => (hder s ⟨ha.1.trans_le hs.1, hs.2⟩).hasDerivWithinAt)
        (fun s hs => hbound s ⟨ha.1.trans_le hs.1, hs.2.le⟩) t ⟨ha.2, le_rfl⟩
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hFt 2
  rw [EuclideanSpace.norm_sq_eq, mul_comm R t] at hsq
  rw [← S.sum_coe_sort]
  simpa [F, G, w] using hsq

/-- The exact coordinates are square summable, and their norm is within `t * R` of the norm of
`u t` when Parseval's identity holds for it. -/
theorem IsApproxSolution.summable_and_abs_tsum_sub_le (h : IsApproxSolution φ eig u r c t R)
    (ht : 0 < t) (hu : HasSum (fun i => ‖⟪φ i, u t⟫_ℂ‖ ^ 2) (‖u t‖ ^ 2)) :
    Summable (fun i => Real.exp (-(2 * t * eig i)) * ‖c i‖ ^ 2) ∧
      |(∑' i, Real.exp (-(2 * t * eig i)) * ‖c i‖ ^ 2) - ‖u t‖ ^ 2| ≤
        2 * ‖u t‖ * (t * R) + (t * R) ^ 2 := by
  have hR : 0 ≤ t * R := mul_nonneg ht.le ((norm_nonneg _).trans (h.norm_le t ⟨ht, le_rfl⟩))
  have hN : ∀ i, Real.exp (-(2 * t * eig i)) * ‖c i‖ ^ 2 =
      ‖(Real.exp (-(t * eig i)) : ℂ) * c i‖ ^ 2 := by
    intro i
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
      ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  simp only [hN]
  set g : ι → ℂ := fun i => (Real.exp (-(t * eig i)) : ℂ) * c i
  have hfin : ∀ S : Finset ι,
      (√(∑ i ∈ S, ‖⟪φ i, u t⟫_ℂ‖ ^ 2) - t * R ≤ √(∑ i ∈ S, ‖g i‖ ^ 2)) ∧
        √(∑ i ∈ S, ‖g i‖ ^ 2) ≤ √(∑ i ∈ S, ‖⟪φ i, u t⟫_ℂ‖ ^ 2) + t * R := by
    intro S
    have hl : ∀ f : ι → ℂ,
        √(∑ i ∈ S, ‖f i‖ ^ 2) = ‖(WithLp.toLp 2 fun i : S => f i : EuclideanSpace ℂ S)‖ := by
      intro f
      rw [EuclideanSpace.norm_eq]
      exact congrArg _ (S.sum_coe_sort fun i => ‖f i‖ ^ 2).symm
    rw [hl, hl]
    set a : EuclideanSpace ℂ S := WithLp.toLp 2 fun i : S => ⟪φ i, u t⟫_ℂ
    set b : EuclideanSpace ℂ S := WithLp.toLp 2 fun i : S => g i
    have hab : ‖a - b‖ ≤ t * R := by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).1 ?_
      rw [EuclideanSpace.norm_sq_eq]
      refine le_of_eq_of_le ?_ (h.sum_norm_sub_sq_le ht S)
      exact S.sum_coe_sort fun i => ‖⟪φ i, u t⟫_ℂ - g i‖ ^ 2
    have := abs_le.1 ((abs_norm_sub_norm_le a b).trans hab)
    constructor <;> linarith
  have hle : ∀ S : Finset ι, √(∑ i ∈ S, ‖g i‖ ^ 2) ≤ ‖u t‖ + t * R := by
    intro S
    refine (hfin S).2.trans (add_le_add ?_ le_rfl)
    rw [← Real.sqrt_sq (norm_nonneg (u t))]
    exact Real.sqrt_le_sqrt (sum_le_hasSum S (fun i _ => sq_nonneg _) hu)
  have hs : Summable fun i => ‖g i‖ ^ 2 :=
    summable_of_sum_le (fun i => sq_nonneg _) fun S => (Real.sqrt_le_iff.1 (hle S)).2
  refine ⟨hs, ?_⟩
  have l1 : Tendsto (fun S : Finset ι => √(∑ i ∈ S, ‖g i‖ ^ 2)) atTop
      (𝓝 √(∑' i, ‖g i‖ ^ 2)) := (Real.continuous_sqrt.tendsto _).comp hs.hasSum
  have l2 : Tendsto (fun S : Finset ι => √(∑ i ∈ S, ‖⟪φ i, u t⟫_ℂ‖ ^ 2)) atTop (𝓝 ‖u t‖) := by
    have := (Real.continuous_sqrt.tendsto _).comp hu
    rwa [Real.sqrt_sq (norm_nonneg (u t))] at this
  have hx := le_of_tendsto_of_tendsto' l1 (l2.add_const (t * R)) fun S => (hfin S).2
  have hy := le_of_tendsto_of_tendsto' (l2.sub_const (t * R)) l1 fun S => (hfin S).1
  have hT : (√(∑' i, ‖g i‖ ^ 2)) ^ 2 = ∑' i, ‖g i‖ ^ 2 :=
    Real.sq_sqrt (tsum_nonneg fun i => sq_nonneg _)
  have h0 := Real.sqrt_nonneg (∑' i, ‖g i‖ ^ 2)
  have hn := norm_nonneg (u t)
  rw [abs_le]
  constructor <;> nlinarith

end HeatTrace
