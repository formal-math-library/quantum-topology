/-
Tests for the intertwiners of quantum cluster varieties.
-/
import Canon.Cluster.QuantumIntertwiner
import Canon.Cluster.FeedAMutationParts
import Canon.Cluster.QuantumXVariety
import Canon.Analysis.UnitaryGroup
import Canon.Analysis.UnitaryGroup.Schrodinger.Sanity
import Canon.Lemmas.Analysis.UnitaryGroup.PhaseTranslationProduct
import Canon.Lemmas.Cluster.QuantumIntertwiner.Gauge
import Canon.Lemmas.Cluster.QuantumIntertwiner.Groupoid
import Canon.Lemmas.Cluster.QuantumIntertwiner.Inverse
import Canon.Lemmas.Cluster.QuantumIntertwiner.Monomial

/-!
# Tests for quantum cluster intertwiners

* the groups of `x_p`, `x̃_p` and of `b_p = 2 a_p` have the commutation relations of the double;
* in exponential coordinates the linear map is the monomial part of the mutation, and it carries
  the monomials of the mutated feed to their monomial images;
* the pull-back does the same to the generators `x`, `x̃` and `b`;
* a rescaling and a quadratic phase carry the realisation (78) to (68), (69), where the plain
  pull-back does not intertwine;
* after the phases of the two feeds `K` is `K♯` of (68) times the monomial operator of (68),
  which is unique up to a scalar;
* `K_c` is unitary, its inverse is that of formula (76), a mutation and the mutation back give a
  scalar, and the two factors of `K` do not commute;
* the intertwiners of a pentagon give a phase;
* at an isolated vertex the intertwiner is the reflection; intertwiners are isometries, and are
  composed in the reversed order.
-/

noncomputable section

open MeasureTheory CategoryTheory

namespace Cluster.QuantumIntertwinerSanity

open Schrodinger

universe v

variable {I J K : Type v} [Fintype I] [Fintype J] [Fintype K]

/-- A relabelling takes `h` to `a ↦ h (a ∘ σ⁻¹)`. -/
theorem coeFn_relabelling (σ : I ≃ J) (h : L2 J) :
    (relabelling σ h : (I → ℝ) → ℂ) =ᵐ[volume] fun a => h (a ∘ σ.symm) :=
  Lp.coeFn_compMeasurePreserving h _

/-- Relabellings compose contravariantly. -/
theorem relabelling_comp (σ : I ≃ J) (τ : J ≃ K) :
    relabelling σ ∘L relabelling τ = relabelling (σ.trans τ) := by
  ext h : 1
  rw [ContinuousLinearMap.comp_apply]
  refine Lp.ext ?_
  have hq := (volume_preserving_arrowCongr' σ (.refl ℝ) (.id volume)).quasiMeasurePreserving
  filter_upwards [coeFn_relabelling σ (relabelling τ h), hq.ae_eq_comp (coeFn_relabelling τ h),
    coeFn_relabelling (σ.trans τ) h] with a h1 h2 h3
  simp only [Function.comp_apply] at h2
  rw [h1, h3]
  exact h2

/-- The identity relabels nothing. -/
theorem relabelling_refl : relabelling (Equiv.refl I) = 1 := by
  ext h : 1
  refine Lp.ext ?_
  filter_upwards [coeFn_relabelling (Equiv.refl I) h] with a h1
  rw [h1]
  rfl

variable [DecidableEq I] (f : RationalFeed I) (ħ : ℝ)

/-- The linear form of the row `p`. -/
theorem logMonomial_apply (p : I) (a : I → ℝ) :
    f.logMonomial p a = ∑ q, (f.ε p q : ℝ) * a q := by
  simp [RationalFeed.logMonomial]

theorem logMonomial_single' (p q : I) (x : ℝ) :
    f.logMonomial p (Pi.single q x) = f.ε p q * x := by
  simp [logMonomial_apply, Pi.single_apply]

theorem skew_real (p q : I) : (f.ε q p : ℝ) / f.d p = -((f.ε p q : ℝ) / f.d q) := by
  exact_mod_cast f.skew q p

/-- The group of `x_p` takes `h` to `a ↦ exp (-i t ∑ ε_pq a_q) h (a - π ħ_p t e_p)`. -/
theorem coeFn_xGroup (p : I) (t : ℝ) (h : L2 I) :
    (f.xGroup ħ p t h : (I → ℝ) → ℂ) =ᵐ[volume] fun a =>
      Complex.exp ((-(t * ∑ q, (f.ε p q : ℝ) * a q) : ℝ) * Complex.I) *
        h (a - Pi.single p (t * Real.pi * ħ / f.d p)) := by
  rw [RationalFeed.xGroup, mul_apply_eq_comp]
  filter_upwards [coeFn_phase ⟨fun a => -t * f.logMonomial p a, by fun_prop⟩
      (translation (Pi.single p (-t * (Real.pi * (ħ / f.d p)))) h),
    coeFn_translation (Pi.single p (-t * (Real.pi * (ħ / f.d p)))) h] with a h1 h2
  rw [h1, h2]
  simp only [ContinuousMap.coe_mk, logMonomial_apply, neg_mul, Pi.single_neg, ← sub_eq_add_neg,
    mul_div_assoc, mul_assoc]

/-- The relation `[x_p, x_q] = 2 π i ħ ε_pq / d_q` in the form of Weyl. -/
theorem xGroup_xGroup (p q : I) (s t : ℝ) :
    f.xGroup ħ p s * f.xGroup ħ q t =
      Complex.exp (((-(2 * Real.pi * ħ * (f.ε p q / f.d q) * (s * t)) : ℝ) : ℂ) * Complex.I) •
        (f.xGroup ħ q t * f.xGroup ħ p s) := by
  simp only [RationalFeed.xGroup]
  rw [phase_translation_mul_phase_translation, phase_translation_mul_phase_translation, ← smul_mul_assoc, smul_phase_eq_phase_add_const]
  congr 2
  rotate_left
  · exact add_comm _ _
  ext a
  simp only [ContinuousMap.add_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, map_add,
    logMonomial_single', ContinuousMap.const_apply]
  linear_combination (s * t * Real.pi * ħ) * skew_real f p q

/-- The operators `x_p` and `x̃_q` commute. -/
theorem xGroup_oppositeXGroup (p q : I) (s t : ℝ) :
    Commute (f.xGroup ħ p s) (f.oppositeXGroup ħ q t) := by
  simp only [RationalFeed.xGroup, RationalFeed.oppositeXGroup, commute_iff_eq]
  rw [phase_translation_mul_phase_translation, phase_translation_mul_phase_translation]
  congr 2
  rotate_left
  · exact add_comm _ _
  ext a
  simp only [ContinuousMap.add_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, map_add,
    logMonomial_single']
  linear_combination (-(s * t * Real.pi * ħ)) * skew_real f p q

/-- The relation `[x̃_p, x̃_q] = -2 π i ħ ε_pq / d_q` in the form of Weyl. -/
theorem oppositeXGroup_oppositeXGroup (p q : I) (s t : ℝ) :
    f.oppositeXGroup ħ p s * f.oppositeXGroup ħ q t =
      Complex.exp (((2 * Real.pi * ħ * (f.ε p q / f.d q) * (s * t) : ℝ) : ℂ) * Complex.I) •
        (f.oppositeXGroup ħ q t * f.oppositeXGroup ħ p s) := by
  simp only [RationalFeed.oppositeXGroup]
  rw [phase_translation_mul_phase_translation, phase_translation_mul_phase_translation, ← smul_mul_assoc, smul_phase_eq_phase_add_const]
  congr 2
  rotate_left
  · exact add_comm _ _
  ext a
  simp only [ContinuousMap.add_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, map_add,
    logMonomial_single', ContinuousMap.const_apply]
  linear_combination (-(s * t * Real.pi * ħ)) * skew_real f p q

/-- The relation `[x_p, b_q] = 2 π i ħ_p δ_pq` with `b_q = 2 a_q` in the form of Weyl. -/
theorem xGroup_bGroup (p q : I) (s t : ℝ) :
    f.xGroup ħ p s * positionGroup q (2 * t) =
      Complex.exp (((-(if q = p then 2 * Real.pi * (ħ / f.d p) * (s * t) else 0) : ℝ) : ℂ) *
          Complex.I) • (positionGroup q (2 * t) * f.xGroup ħ p s) := by
  have hQ : positionGroup q (2 * t) =
      phase ⟨fun x => 2 * t * x q, by fun_prop⟩ * translation (0 : I → ℝ) :=
    (phase_mul_translation_zero _).symm
  rw [hQ, RationalFeed.xGroup, phase_translation_mul_phase_translation, phase_translation_mul_phase_translation, ← smul_mul_assoc,
    smul_phase_eq_phase_add_const, add_comm (0 : I → ℝ)]
  congr 2
  ext a
  simp only [ContinuousMap.add_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    ContinuousMap.const_apply, add_zero, Pi.add_apply, Pi.single_apply]
  split_ifs <;> ring

/-- The relation `[x̃_p, b_q] = 2 π i ħ_p δ_pq` of the opposite algebra, in the form of Weyl. -/
theorem oppositeXGroup_bGroup (p q : I) (s t : ℝ) :
    f.oppositeXGroup ħ p s * positionGroup q (2 * t) =
      Complex.exp (((-(if q = p then 2 * Real.pi * (ħ / f.d p) * (s * t) else 0) : ℝ) : ℂ) *
          Complex.I) • (positionGroup q (2 * t) * f.oppositeXGroup ħ p s) := by
  have hQ : positionGroup q (2 * t) =
      phase ⟨fun x => 2 * t * x q, by fun_prop⟩ * translation (0 : I → ℝ) :=
    (phase_mul_translation_zero _).symm
  rw [hQ, RationalFeed.oppositeXGroup, phase_translation_mul_phase_translation,
    phase_translation_mul_phase_translation, ← smul_mul_assoc, smul_phase_eq_phase_add_const,
    add_comm (0 : I → ℝ)]
  congr 2
  ext a
  simp only [ContinuousMap.add_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    ContinuousMap.const_apply, add_zero, Pi.add_apply, Pi.single_apply]
  split_ifs <;> ring

/-- The quadratic form that takes the realisation (78) to (68) and (69). -/
def gaugeForm : C(I → ℝ, ℝ) :=
  ⟨fun a => -(1 / (2 * Real.pi * ħ)) *
    ∑ i, ∑ j, (f.d i : ℝ) * |(f.ε i j : ℝ)| * a i * a j, by fun_prop⟩

/-- The group of `2 π i ħ_p ∂/∂y_p - α⁺_p (y)`, formula (68), in the variable `a = y / 2`. -/
def plusGroup (p : I) (t : ℝ) : L2 I →L[ℂ] L2 I :=
  phase ⟨fun a => -(2 * t) * ∑ q, max (f.ε p q : ℝ) 0 * a q, by fun_prop⟩ *
    translation (Pi.single p (-t * (Real.pi * (ħ / f.d p))))

/-- The group of `2 π i ħ_p ∂/∂y_p - α⁻_p (y)`, formula (69), in the variable `a = y / 2`. -/
def minusGroup (p : I) (t : ℝ) : L2 I →L[ℂ] L2 I :=
  phase ⟨fun a => -(2 * t) * ∑ q, max (-f.ε p q : ℝ) 0 * a q, by fun_prop⟩ *
    translation (Pi.single p (-t * (Real.pi * (ħ / f.d p))))

/-- In the variable `y = 2 a` the group of (68) takes `g` to
`y ↦ exp (-i t α⁺_p (y)) g (y - 2 π ħ_p t e_p)`: its value at `t = -i` is the operator (70). -/
theorem coeFn_plusGroup_rescaled (p : I) (t : ℝ) (h : L2 I) (g : (I → ℝ) → ℂ)
    (hg : (h : (I → ℝ) → ℂ) =ᵐ[volume] fun a => g ((2 : ℝ) • a)) :
    (plusGroup f ħ p t h : (I → ℝ) → ℂ) =ᵐ[volume] fun a =>
      Complex.exp ((-(t * ∑ q, max (f.ε p q : ℝ) 0 * ((2 : ℝ) • a) q) : ℝ) * Complex.I) *
        g ((2 : ℝ) • a - Pi.single p (2 * Real.pi * (ħ / f.d p) * t)) := by
  rw [plusGroup, mul_apply_eq_comp]
  have hq := (measurePreserving_add_right (volume : Measure (I → ℝ))
    (Pi.single p (-t * (Real.pi * (ħ / f.d p))))).quasiMeasurePreserving
  filter_upwards [coeFn_phase ⟨fun a => -(2 * t) * ∑ q, max (f.ε p q : ℝ) 0 * a q, by fun_prop⟩
      (translation (Pi.single p (-t * (Real.pi * (ħ / f.d p)))) h),
    coeFn_translation (Pi.single p (-t * (Real.pi * (ħ / f.d p)))) h,
    hq.ae_eq_comp hg] with a h1 h2 h3
  simp only [Function.comp_apply] at h3
  rw [h1, h2, h3]
  congr 2
  · congr 2
    simp only [ContinuousMap.coe_mk, Finset.mul_sum, ← Finset.sum_neg_distrib, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun q _ => by ring
  · funext j
    rcases eq_or_ne j p with rfl | hj
    · simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, smul_eq_mul]
      ring
    · simp [hj]

/-- A step along `p` changes the quadratic form by the linear form of the absolute values. -/
theorem gaugeForm_add_single (hħ : ħ ≠ 0) (p : I) (a : I → ℝ) (t : ℝ) :
    gaugeForm f ħ (a + Pi.single p (-t * (Real.pi * (ħ / f.d p)))) =
      gaugeForm f ħ a + t * ∑ q, |(f.ε p q : ℝ)| * a q := by
  have hd : ∀ i, (0 : ℝ) < f.d i := fun i => by exact_mod_cast f.d_pos i
  have hw : ∀ i j, (f.d i : ℝ) * |(f.ε i j : ℝ)| = (f.d j : ℝ) * |(f.ε j i : ℝ)| := fun i j => by
    have h := skew_real f i j
    field_simp [(hd i).ne', (hd j).ne'] at h
    rw [← abs_of_pos (hd i), ← abs_mul, ← abs_of_pos (hd j), ← abs_mul, ← abs_neg]
    congr 1
    linarith
  set c := -t * (Real.pi * (ħ / f.d p)) with hc
  have hzero : (f.d p : ℝ) * |(f.ε p p : ℝ)| = 0 := by simp [f.exchange_self]
  have key : ∑ i, ∑ j, (f.d i : ℝ) * |(f.ε i j : ℝ)| * (a + (Pi.single p c : I → ℝ)) i *
        (a + (Pi.single p c : I → ℝ)) j =
      (∑ i, ∑ j, (f.d i : ℝ) * |(f.ε i j : ℝ)| * a i * a j) +
        2 * c * ((f.d p : ℝ) * ∑ q, |(f.ε p q : ℝ)| * a q) := by
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib, Pi.single_apply, mul_ite,
      ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.mem_univ, if_true, hzero, add_zero, Finset.mul_sum]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun q _ => by rw [hw q p]; ring
  simp only [gaugeForm, ContinuousMap.coe_mk]
  rw [key, hc]
  field_simp [Real.pi_pos.ne', (hd p).ne']
  ring

/-- The quadratic phase carries `x_p` and `x̃_p` to the operators (68) and (69). -/
theorem gauge_xGroup_oppositeXGroup (hħ : ħ ≠ 0) (p : I) (t : ℝ) :
    phase (gaugeForm f ħ) * f.xGroup ħ p t = plusGroup f ħ p t * phase (gaugeForm f ħ) ∧
      phase (gaugeForm f ħ) * f.oppositeXGroup ħ p t =
        minusGroup f ħ p t * phase (gaugeForm f ħ) := by
  have h0 := (phase_mul_translation_zero (gaugeForm f ħ)).symm
  have hsum : ∀ a : I → ℝ,
      2 * ∑ q, max (f.ε p q : ℝ) 0 * a q =
          (∑ q, (f.ε p q : ℝ) * a q) + ∑ q, |(f.ε p q : ℝ)| * a q ∧
        2 * ∑ q, max (-f.ε p q : ℝ) 0 * a q =
          -(∑ q, (f.ε p q : ℝ) * a q) + ∑ q, |(f.ε p q : ℝ)| * a q := fun a => by
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    constructor <;> refine Finset.sum_congr rfl fun q _ => ?_ <;>
      rcases le_total (f.ε p q : ℝ) 0 with hx | hx <;>
        simp [hx, abs_of_nonpos, abs_of_nonneg] <;> ring
  constructor <;>
  · simp only [RationalFeed.xGroup, RationalFeed.oppositeXGroup, plusGroup, minusGroup]
    rw [h0, phase_translation_mul_phase_translation, phase_translation_mul_phase_translation,
      zero_add, add_zero]
    congr 2
    ext a
    simp only [ContinuousMap.add_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, add_zero,
      logMonomial_apply, gaugeForm_add_single f ħ hħ]
    first
      | linear_combination t * (hsum a).1
      | linear_combination t * (hsum a).2

/-- After the quadratic phase, written in the variable `y = 2 a`, the group of `x_p` takes `g` to
`y ↦ exp (-i t α⁺_p (y)) g (y - 2 π ħ_p t e_p)`, the group of the operator (68), whose value at
`t = -i` is the difference operator (70). -/
theorem coeFn_xGroup_gauge (hħ : ħ ≠ 0) (p : I) (t : ℝ) (h : L2 I) (g : (I → ℝ) → ℂ)
    (hg : (phase (gaugeForm f ħ) h : (I → ℝ) → ℂ) =ᵐ[volume] fun a => g ((2 : ℝ) • a)) :
    (phase (gaugeForm f ħ) (f.xGroup ħ p t h) : (I → ℝ) → ℂ) =ᵐ[volume] fun a =>
      Complex.exp ((-(t * ∑ q, max (f.ε p q : ℝ) 0 * ((2 : ℝ) • a) q) : ℝ) * Complex.I) *
        g ((2 : ℝ) • a - Pi.single p (2 * Real.pi * (ħ / f.d p) * t)) := by
  have e : phase (gaugeForm f ħ) (f.xGroup ħ p t h) =
      plusGroup f ħ p t (phase (gaugeForm f ħ) h) :=
    congrArg (fun T => T h) (gauge_xGroup_oppositeXGroup f ħ hħ p t).1
  rw [e]
  exact coeFn_plusGroup_rescaled f ħ p t _ g hg

/-- The linear map in coordinates. -/
theorem logMutationPrime_apply (k : I) (a : I → ℝ) :
    f.logMutationPrime k a =
      Function.update a k (∑ j, ((max (-f.ε k j) 0 : ℤ) : ℝ) * a j - a k) := by
  simp [RationalFeed.logMutationPrime, RationalFeed.logMonomialMinus]

/-- The monomial part of a mutation changes the sign of the volume form. -/
theorem det_logMutationPrime (k : I) : LinearMap.det (f.logMutationPrime k) = -1 := by
  rw [← LinearMap.det_toMatrix']
  have h : LinearMap.toMatrix' (f.logMutationPrime k) = (1 : Matrix I I ℝ).updateRow k
      (∑ j, ((if j = k then -1 else ((max (-f.ε k j) 0 : ℤ) : ℝ)) : ℝ) • (1 : Matrix I I ℝ) j) := by
    ext i j
    rw [LinearMap.toMatrix'_apply, logMutationPrime_apply]
    rcases eq_or_ne i k with rfl | hi
    · rw [Matrix.updateRow_self, Finset.sum_apply]
      simp only [Pi.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Function.update_self, Pi.single_apply]
      rcases eq_or_ne j i with rfl | hj <;> simp [f.exchange_self, *, Ne.symm]
    · simp [hi, Matrix.one_apply, Pi.single_apply]
  rw [h, Matrix.det_updateRow_sum]
  simp

/-- In exponential coordinates it is the monomial part of the mutation of the `A`-torus. -/
theorem exp_logMutationPrime (g : Feed I) (k : I) (a : I → ℝ) :
    (fun j => Real.exp (g.toRationalFeed.logMutationPrime k a j)) =
      (Feed.aMutationParts g k fun j => Real.exp (a j)).2.2 := by
  funext j
  rw [logMutationPrime_apply, Feed.aMutationParts]
  rcases eq_or_ne j k with rfl | hj
  · simp only [Function.update_self, Real.exp_sub, Real.exp_sum, ← Real.exp_nat_mul]
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← Int.toNat_eq_max]
    norm_cast
  · simp [hj]

/-- The pull-back takes `h` to `a ↦ h (μ'(a) ∘ μ⁻¹)`. -/
theorem coeFn_mutationPullback (k : I) (μ : I ≃ J) (h : L2 J) :
    (f.mutationPullback k μ h : (I → ℝ) → ℂ) =ᵐ[volume]
      fun a => h (f.logMutationPrime k a ∘ μ.symm) := by
  have hm : MeasurePreserving (f.logMutationPrime k) (volume : Measure (I → ℝ)) volume :=
    LinearMap.measurePreserving_volume_of_involutive (f.logMutationPrime_involutive k)
  filter_upwards [Lp.coeFn_compMeasurePreserving (relabelling μ h) hm,
    hm.quasiMeasurePreserving.ae_eq_comp (coeFn_relabelling μ h)] with a h1 h2
  exact h1.trans h2

/-- The pull-back carries `x` of the mutated feed in the direction of the mutation to `-x_k`. -/
theorem mutationPullback_xGroup [DecidableEq J] (g : RationalFeed J) (k : I) (μ : I ≃ J)
    (hg : f.IsMutation g k μ) (t : ℝ) :
    f.mutationPullback k μ ∘L g.xGroup ħ (μ k) t =
      f.xGroup ħ k (-t) ∘L f.mutationPullback k μ := by
  ext h : 1
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  refine Lp.ext ?_
  have hm : MeasurePreserving (fun a : I → ℝ => f.logMutationPrime k a ∘ μ.symm)
      (volume : Measure (I → ℝ)) (volume : Measure (J → ℝ)) :=
    (volume_preserving_arrowCongr' μ (.refl ℝ) (.id volume)).comp
      (LinearMap.measurePreserving_volume_of_involutive (f.logMutationPrime_involutive k))
  have hs := (measurePreserving_sub_right (volume : Measure (I → ℝ))
    (Pi.single k (-t * Real.pi * ħ / f.d k))).quasiMeasurePreserving
  filter_upwards [coeFn_mutationPullback f k μ (g.xGroup ħ (μ k) t h),
    hm.quasiMeasurePreserving.ae_eq_comp (coeFn_xGroup g ħ (μ k) t h),
    coeFn_xGroup f ħ k (-t) (f.mutationPullback k μ h),
    hs.ae_eq_comp (coeFn_mutationPullback f k μ h)] with a h1 h2 h3 h4
  simp only [Function.comp_apply] at h2 h4
  rw [h1, h2, h3, h4]
  have hε : ∀ q, g.ε (μ k) (μ q) = -f.ε k q := fun q => hg.2.1 k q (Or.inl rfl)
  congr 1
  · congr 2
    rw [← μ.sum_comp]
    simp only [hε, Int.cast_neg, neg_mul, Function.comp_apply, Equiv.symm_apply_apply,
      Finset.sum_neg_distrib, mul_neg, neg_neg]
    congr 2
    refine Finset.sum_congr rfl fun q _ => ?_
    rcases eq_or_ne q k with rfl | hq
    · simp [f.exchange_self]
    · rw [logMutationPrime_apply, Function.update_of_ne hq]
  · congr 1
    funext j
    obtain ⟨q, rfl⟩ := μ.surjective j
    simp only [Pi.sub_apply, Function.comp_apply, Equiv.symm_apply_apply, hg.1, logMutationPrime_apply]
    rcases eq_or_ne q k with rfl | hq
    · simp only [Function.update_self, Pi.sub_apply, Pi.single_eq_same]
      have : ∀ l, ((max (-f.ε q l) 0 : ℤ) : ℝ) *
          (a l - (Pi.single q (-t * Real.pi * ħ / f.d q) : I → ℝ) l) =
            ((max (-f.ε q l) 0 : ℤ) : ℝ) * a l := fun l => by
        rcases eq_or_ne l q with rfl | hl
        · simp [f.exchange_self]
        · simp [hl]
      simp only [this]
      ring
    · simp [hq]

/-- The map carries the monomials `p^* X` of the mutated feed to their monomial images:
`log X'_k = -log X_k` and `log X'_i = log X_i + [ε_ik]₊ log X_k`. -/
theorem logMonomial_logMutationPrime (k i : I) (a : I → ℝ) :
    (RationalFeed.ClusterTransformation.mutation f k).logMonomial i (f.logMutationPrime k a) =
      if i = k then -f.logMonomial k a
      else f.logMonomial i a + ((max (f.ε i k) 0 : ℤ) : ℝ) * f.logMonomial k a :=
  f.logMonomial_logMutationPrime k i a

/-- The pull-back carries `x'_i`, `i ≠ k`, to `x_i + [ε_ik]₊ x_k`. -/
theorem mutationPullback_xGroup_of_ne {k i : I} (hi : i ≠ k) (t : ℝ) :
    f.mutationPullback k (Equiv.refl I) ∘L
        (RationalFeed.ClusterTransformation.mutation f k).xGroup ħ i t =
      Complex.exp (((Real.pi * (ħ / f.d k) * max (f.ε i k) 0 * f.ε i k * t ^ 2 : ℝ) : ℂ) *
          Complex.I) •
        ((f.xGroup ħ i t * f.xGroup ħ k ((max (f.ε i k) 0 : ℤ) * t)) ∘L
          f.mutationPullback k (Equiv.refl I)) :=
  f.mutationPullback_comp_xGroup_of_ne ħ hi t

/-- The pull-back carries `x̃'_k` to `-x̃_k`. -/
theorem mutationPullback_oppositeXGroup (k : I) (t : ℝ) :
    f.mutationPullback k (Equiv.refl I) ∘L
        (RationalFeed.ClusterTransformation.mutation f k).oppositeXGroup ħ k t =
      f.oppositeXGroup ħ k (-t) ∘L f.mutationPullback k (Equiv.refl I) := by
  have hv : QuantumTeichmuller.doubleMap f.ε k (QuantumTeichmuller.doubleXTilde
      (RationalFeed.ClusterTransformation.mutation f k).ε k) =
        -QuantumTeichmuller.doubleXTilde f.ε k := by
    simpa [RationalFeed.mutation_ε] using QuantumTeichmuller.doubleMap_doubleXTilde f.ε
      (t := 1) (Or.inl rfl) (f.exchange_self k) k
  refine ContinuousLinearMap.ext fun h => ?_
  simp only [ContinuousLinearMap.comp_apply, RationalFeed.oppositeXGroup_eq]
  rw [f.intertwines_mutationPullback ħ k, map_smul, hv, smul_neg, neg_smul]

/-- The pull-back carries the multiplications by `exp (i F)`, hence the functions `b = 2 a`, to
those by `exp (i F ∘ μ')`. -/
theorem mutationPullback_phase (k : I) (F : C(I → ℝ, ℝ)) :
    f.mutationPullback k (Equiv.refl I) ∘L phase F =
      phase (F.comp ⟨f.logMutationPrime k,
        (f.logMutationPrime k).continuous_of_finiteDimensional⟩) ∘L
          f.mutationPullback k (Equiv.refl I) := by
  have h0 : phase (0 : C(I → ℝ, ℝ)) = 1 := by
    refine ContinuousLinearMap.ext fun h => Lp.ext ?_
    filter_upwards [coeFn_phase (0 : C(I → ℝ, ℝ)) h] with a ha
    simp [ha]
  rw [f.phase_comp_mutationPullback k _ F, sub_self, h0]
  rfl

/-- In the realisation (68) the plain pull-back does not send `x'_k` to `-x_k` as soon as some
`ε_kq` is not zero. -/
theorem mutationPullback_plusGroup_ne {k q : I} (hq : f.ε k q ≠ 0) :
    ∃ t, f.mutationPullback k (Equiv.refl I) ∘L
        plusGroup (RationalFeed.ClusterTransformation.mutation f k) ħ k t ≠
      plusGroup f ħ k (-t) ∘L f.mutationPullback k (Equiv.refl I) :=
  f.exists_mutationPullback_comp_plus_ne ħ hq

/-- The values of `Φ` have modulus one. -/
theorem norm_fockGoncharovPhiLine (c x : ℝ) : ‖Complex.fockGoncharovPhiLine c x‖ = 1 := by
  rcases le_or_gt c 0 with hc | hc
  · simp [Complex.fockGoncharovPhiLine, Complex.faddeevPhiLine, Real.sqrt_eq_zero_of_nonpos hc]
  · have hb := Real.sqrt_pos.2 hc
    have h := StateIntegral.norm_faddeevPhi_real hb (x / (2 * Real.pi * Real.sqrt c))
    push_cast at h
    simp [Complex.fockGoncharovPhiLine, Complex.faddeevPhiLine, hb.ne', h]

/-- Under an isolated vertex the intertwiner is the pull-back by the reflection of that
coordinate. -/
theorem coeFn_mutationIntertwiner_isolated (k : I) (hk : ∀ q, f.ε k q = 0) (h : L2 I) :
    (f.mutationIntertwiner ħ k (Equiv.refl I) h : (I → ℝ) → ℂ) =ᵐ[volume]
      fun a => h (Function.update a k (-a k)) := by
  have he : f.oppositeXGroup ħ k = f.xGroup ħ k := by
    funext t
    rw [RationalFeed.oppositeXGroup, RationalFeed.xGroup]
    congr 2
    ext a
    simp [logMonomial_apply, hk]
  have hcalc : ∀ {U V : ℝ → L2 I →L[ℂ] L2 I} (hU : UnitaryGroup U) (hV : UnitaryGroup V),
      U = V → ∀ φ, hU.functionalCalculus φ = hV.functionalCalculus φ := by
    rintro U V hU hV rfl φ
    rfl
  have h1 : star (Complex.fockGoncharovPhiLine (ħ / f.d k)) *
      Complex.fockGoncharovPhiLine (ħ / f.d k) = 1 := by
    ext x
    simp [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      norm_fockGoncharovPhiLine]
  rw [RationalFeed.mutationIntertwiner, RationalFeed.dilogFactor,
    hcalc (f.unitaryGroup_oppositeXGroup ħ k) (f.unitaryGroup_xGroup ħ k) he, ← map_mul,
    mul_comm, h1, map_one, ContinuousLinearMap.comp_apply, one_apply_eq_self]
  filter_upwards [coeFn_mutationPullback f k (Equiv.refl I) h] with a ha
  rw [ha, logMutationPrime_apply]
  simp [hk]

/-- The functions of `x_p` commute with those of `x̃_q`. -/
theorem commute_calculus (p q : I) (φ ψ : BoundedContinuousFunction ℝ ℂ) :
    Commute ((f.unitaryGroup_xGroup ħ p).functionalCalculus φ)
      ((f.unitaryGroup_oppositeXGroup ħ q).functionalCalculus ψ) := by
  simp only [UnitaryGroup.functionalCalculus_eq_calculus]
  have h1 : ∀ t, Commute ((f.unitaryGroup_xGroup ħ p).calculus φ)
      (f.oppositeXGroup ħ q t) := fun t => by
    refine (ContinuousLinearMap.ext fun v => ?_).symm
    exact (f.unitaryGroup_xGroup ħ p).intertwine_calculus (f.unitaryGroup_xGroup ħ p)
      (f.oppositeXGroup ħ q t)
      (fun s w => congrArg (fun T => T w) (xGroup_oppositeXGroup f ħ p q s t).symm.eq) φ v
  refine ContinuousLinearMap.ext fun v => ?_
  exact (f.unitaryGroup_oppositeXGroup ħ q).intertwine_calculus (f.unitaryGroup_oppositeXGroup ħ q)
    ((f.unitaryGroup_xGroup ħ p).calculus φ)
    (fun t w => congrArg (fun T => T w) (h1 t).eq) ψ v

/-- The function `Φ` is a unitary element of the bounded functions on the line. -/
theorem fockGoncharovPhiLine_mem_unitary (c : ℝ) :
    Complex.fockGoncharovPhiLine c ∈ unitary (BoundedContinuousFunction ℝ ℂ) := by
  rw [Unitary.mem_iff]
  constructor <;> ext x <;>
    simp [← Complex.normSq_eq_conj_mul_self, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_fockGoncharovPhiLine]

/-- The intertwiner times `Φ(x̃_k)` is `Φ(x_k)` times the pull-back. -/
theorem oppositePhi_comp_mutationIntertwiner (k : I) (μ : I ≃ J) :
    (f.unitaryGroup_oppositeXGroup ħ k).functionalCalculus
        (Complex.fockGoncharovPhiLine (ħ / f.d k)) ∘L f.mutationIntertwiner ħ k μ =
      (f.unitaryGroup_xGroup ħ k).functionalCalculus (Complex.fockGoncharovPhiLine (ħ / f.d k)) ∘L
        f.mutationPullback k μ := by
  rw [RationalFeed.mutationIntertwiner, ← ContinuousLinearMap.comp_assoc, RationalFeed.dilogFactor,
    ← ContinuousLinearMap.mul_def, ← mul_assoc, ← (commute_calculus f ħ k k _ _).eq, mul_assoc,
    ← map_mul, (Unitary.mem_iff.1 (fockGoncharovPhiLine_mem_unitary (ħ / f.d k))).2, map_one,
    mul_one]

/-- Intertwiners of mutations are isometries. -/
theorem norm_mutationIntertwiner (k : I) (μ : I ≃ J) (h : L2 J) :
    ‖f.mutationIntertwiner ħ k μ h‖ = ‖h‖ := by
  have hu := mul_mem
    (Unitary.map_mem (f.unitaryGroup_xGroup ħ k).functionalCalculus
      (fockGoncharovPhiLine_mem_unitary (ħ / f.d k)))
    (Unitary.map_mem (f.unitaryGroup_oppositeXGroup ħ k).functionalCalculus
      (Unitary.star_mem (fockGoncharovPhiLine_mem_unitary (ħ / f.d k))))
  rw [RationalFeed.mutationIntertwiner, ContinuousLinearMap.comp_apply, RationalFeed.dilogFactor,
    ContinuousLinearMap.norm_map_of_mem_unitary hu, RationalFeed.mutationPullback,
    ContinuousLinearMap.comp_apply]
  exact (LinearIsometry.norm_map _ _).trans (LinearIsometry.norm_map _ _)

/-- The quadratic phase carries `K♯` to the ratio of the dilogarithms of (68) and (69). -/
theorem gauge_dilogFactor (hħ : ħ ≠ 0) (k : I) (hU : UnitaryGroup (plusGroup f ħ k))
    (hV : UnitaryGroup (minusGroup f ħ k)) :
    phase (gaugeForm f ħ) * f.dilogFactor ħ k =
      hU.functionalCalculus (Complex.fockGoncharovPhiLine (ħ / f.d k)) *
        hV.functionalCalculus (star (Complex.fockGoncharovPhiLine (ħ / f.d k))) *
          phase (gaugeForm f ħ) := by
  ext v : 1
  simp only [mul_apply_eq_comp, RationalFeed.dilogFactor,
    UnitaryGroup.functionalCalculus_eq_calculus]
  refine ((f.unitaryGroup_xGroup ħ k).intertwine_calculus hU (phase (gaugeForm f ħ))
    (fun t w => congrArg (fun T => T w) (gauge_xGroup_oppositeXGroup f ħ hħ k t).1) _ _).trans ?_
  exact congrArg _ ((f.unitaryGroup_oppositeXGroup ħ k).intertwine_calculus hV
    (phase (gaugeForm f ħ))
    (fun t w => congrArg (fun T => T w) (gauge_xGroup_oppositeXGroup f ħ hħ k t).2) _ _)

/-- After the quadratic phase the intertwiner is the ratio of the dilogarithms of the operators
(68) and (69) times the pull-back followed by the phase. -/
theorem gauge_mutationIntertwiner (hħ : ħ ≠ 0) (k : I) (μ : I ≃ J)
    (hU : UnitaryGroup (plusGroup f ħ k)) (hV : UnitaryGroup (minusGroup f ħ k)) :
    phase (gaugeForm f ħ) ∘L f.mutationIntertwiner ħ k μ =
      (hU.functionalCalculus (Complex.fockGoncharovPhiLine (ħ / f.d k)) *
        hV.functionalCalculus (star (Complex.fockGoncharovPhiLine (ħ / f.d k)))) ∘L
          (phase (gaugeForm f ħ) ∘L f.mutationPullback k μ) := by
  rw [RationalFeed.mutationIntertwiner, ← ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.mul_def, gauge_dilogFactor f ħ hħ k hU hV, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_assoc]

/-- In the realisation (68) of both feeds the intertwiner is the ratio of the dilogarithms times
the pull-back and the phase `exp (i (G_f - G_g ∘ μ'))`, which corrects that pull-back. -/
theorem gauge_mutationIntertwiner_both (hħ : ħ ≠ 0) (k : I) (hU : UnitaryGroup (plusGroup f ħ k))
    (hV : UnitaryGroup (minusGroup f ħ k)) :
    let g := RationalFeed.ClusterTransformation.mutation f k
    phase (gaugeForm f ħ) ∘L f.mutationIntertwiner ħ k (Equiv.refl I) =
      (hU.functionalCalculus (Complex.fockGoncharovPhiLine (ħ / f.d k)) *
        hV.functionalCalculus (star (Complex.fockGoncharovPhiLine (ħ / f.d k)))) ∘L
          (phase (gaugeForm f ħ - (gaugeForm g ħ).comp ⟨f.logMutationPrime k,
              (f.logMutationPrime k).continuous_of_finiteDimensional⟩) ∘L
            f.mutationPullback k (Equiv.refl I) ∘L phase (gaugeForm g ħ)) := by
  intro g
  rw [gauge_mutationIntertwiner f ħ hħ k _ hU hV,
    f.phase_comp_mutationPullback k (gaugeForm f ħ) (gaugeForm g ħ)]

/-- The group of (68) is that of `x` conjugated by the quadratic phase. -/
theorem plusGroup_eq_conj (hħ : ħ ≠ 0) (p : I) (t : ℝ) :
    plusGroup f ħ p t = phase (gaugeForm f ħ) * f.xGroup ħ p t * phase (-gaugeForm f ħ) := by
  rw [(gauge_xGroup_oppositeXGroup f ħ hħ p t).1, mul_assoc, phase_mul_phase, add_neg_cancel,
    phase_of_zero, mul_one]

/-- After the phases of the two feeds the intertwiner is `K♯` of (68), (69) times an operator `T`
that moves the generators of (68) by the monomial part. -/
theorem gauge_monomialIntertwiner (hħ : ħ ≠ 0) (k : I) (t : ℝ) :
    let g := RationalFeed.ClusterTransformation.mutation f k
    let T := phase (gaugeForm f ħ) ∘L f.mutationPullback k (Equiv.refl I) ∘L
      phase (-gaugeForm g ħ)
    T ∘L plusGroup g ħ k t = plusGroup f ħ k (-t) ∘L T ∧
      (∀ i, i ≠ k → T ∘L plusGroup g ħ i t =
        Complex.exp (((Real.pi * (ħ / f.d k) * max (f.ε i k) 0 * f.ε i k * t ^ 2 : ℝ) : ℂ) *
            Complex.I) •
          ((plusGroup f ħ i t * plusGroup f ħ k ((max (f.ε i k) 0 : ℤ) * t)) ∘L T)) ∧
      ∀ p, T ∘L positionGroup p t =
        phase ((⟨fun x => t * x p, by fun_prop⟩ : C(I → ℝ, ℝ)).comp ⟨f.logMutationPrime k,
          (f.logMutationPrime k).continuous_of_finiteDimensional⟩) ∘L T := by
  intro g T
  have h := f.conjugatePullback_comp_generators ħ k (gaugeForm f ħ) (gaugeForm g ħ)
  simp only [plusGroup_eq_conj _ _ hħ]
  exact ⟨h.1 t, fun i hi => h.2.1 i hi t, fun p => h.2.2 p t⟩

/-- That operator is the only one up to a scalar, so it is the `K'` of the realisation (68). -/
theorem gauge_monomialIntertwiner_unique (hħ : 0 < ħ) (k : I) {T : L2 I →L[ℂ] L2 I}
    (hk : ∀ t, T ∘L plusGroup (RationalFeed.ClusterTransformation.mutation f k) ħ k t =
      plusGroup f ħ k (-t) ∘L T)
    (hne : ∀ i, i ≠ k → ∀ t,
      T ∘L plusGroup (RationalFeed.ClusterTransformation.mutation f k) ħ i t =
        Complex.exp (((Real.pi * (ħ / f.d k) * max (f.ε i k) 0 * f.ε i k * t ^ 2 : ℝ) : ℂ) *
            Complex.I) •
          ((plusGroup f ħ i t * plusGroup f ħ k ((max (f.ε i k) 0 : ℤ) * t)) ∘L T))
    (ha : ∀ p t, T ∘L positionGroup p t =
      phase ((⟨fun x => t * x p, by fun_prop⟩ : C(I → ℝ, ℝ)).comp ⟨f.logMutationPrime k,
        (f.logMutationPrime k).continuous_of_finiteDimensional⟩) ∘L T) :
    ∃ a : ℂ, T = a • (phase (gaugeForm f ħ) ∘L f.mutationPullback k (Equiv.refl I) ∘L
      phase (-gaugeForm (RationalFeed.ClusterTransformation.mutation f k) ħ)) := by
  simp only [plusGroup_eq_conj _ _ hħ.ne'] at hk hne
  exact f.exists_eq_smul_conjugatePullback hħ k _ _ hk hne ha

/-- `G K = K♯ T G`. -/
theorem gauge_mutationIntertwiner_monomial (hħ : ħ ≠ 0) (k : I)
    (hU : UnitaryGroup (plusGroup f ħ k)) (hV : UnitaryGroup (minusGroup f ħ k)) :
    let g := RationalFeed.ClusterTransformation.mutation f k
    phase (gaugeForm f ħ) ∘L f.mutationIntertwiner ħ k (Equiv.refl I) ∘L phase (-gaugeForm g ħ) =
      (hU.functionalCalculus (Complex.fockGoncharovPhiLine (ħ / f.d k)) *
        hV.functionalCalculus (star (Complex.fockGoncharovPhiLine (ħ / f.d k)))) ∘L
          (phase (gaugeForm f ħ) ∘L f.mutationPullback k (Equiv.refl I) ∘L
            phase (-gaugeForm g ħ)) := by
  intro g
  rw [← ContinuousLinearMap.comp_assoc, gauge_mutationIntertwiner f ħ hħ k _ hU hV]
  simp only [ContinuousLinearMap.comp_assoc]

/-- The inverse of `K` is formula (76): the inverse of `K♯`, then that of the pull-back. -/
theorem mutationIntertwiner_inverse (hħ : 0 < ħ) (k : I) (μ : I ≃ J) :
    let Kinv := relabelling μ.symm ∘L (f.mutationPullback k (Equiv.refl I) ∘L
      ((f.unitaryGroup_oppositeXGroup ħ k).functionalCalculus
          (Complex.fockGoncharovPhiLine (ħ / f.d k)) *
        (f.unitaryGroup_xGroup ħ k).functionalCalculus
          (star (Complex.fockGoncharovPhiLine (ħ / f.d k)))))
    f.mutationIntertwiner ħ k μ ∘L Kinv = ContinuousLinearMap.id ℂ _ ∧
      Kinv ∘L f.mutationIntertwiner ħ k μ = ContinuousLinearMap.id ℂ _ :=
  f.mutationIntertwiner_inverse hħ k μ

/-- A mutation and the mutation back give a number of modulus one, part (ii) of Theorem 5.4 for
the identity transformation that they compose to.  The inversion formula of `Φ` makes the two
ratios of dilogarithms the shear that undoes the product of the two pull-backs; this happens for
one sign of the inverse factor and for the parameter `ħ / d_k` only. -/
theorem mutationIntertwiner_mutation_back (hħ : 0 < ħ) (k : I) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ f.mutationIntertwiner ħ k (Equiv.refl I) ∘L
      (RationalFeed.ClusterTransformation.mutation f k).mutationIntertwiner ħ k (Equiv.refl I) =
        a • ContinuousLinearMap.id ℂ _ :=
  f.exists_mutationIntertwiner_sq hħ k

/-- The order of the factors matters: no multiple of `K♯ K'` is `K' K♯` once some `ε_kq` is not
zero. -/
theorem mutationPullback_comp_dilogFactor_ne (hħ : 0 < ħ) {k q : I} (hq : f.ε k q ≠ 0) (c : ℂ) :
    f.mutationPullback k (Equiv.refl I) ∘L f.dilogFactor ħ k ≠
      c • f.mutationIntertwiner ħ k (Equiv.refl I) :=
  f.mutationPullback_comp_dilogFactor_ne hħ hq c

/-- For `ħ ≤ 0`, outside the domain, the intertwiner is only the pull-back. -/
theorem mutationIntertwiner_of_nonpos (hħ : ħ ≤ 0) (k : I) (μ : I ≃ J) :
    f.mutationIntertwiner ħ k μ = f.mutationPullback k μ := by
  have hd : (0 : ℝ) < f.d k := by exact_mod_cast f.d_pos k
  have h1 : Complex.fockGoncharovPhiLine (ħ / f.d k) = 1 := by
    ext x
    simp [Complex.fockGoncharovPhiLine, Complex.faddeevPhiLine,
      Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hħ hd.le)]
  rw [RationalFeed.mutationIntertwiner, RationalFeed.dilogFactor, h1, star_one, map_one, map_one,
    one_mul]
  exact ContinuousLinearMap.id_comp _

universe u

attribute [local instance] FintypeCat.fintype

/-- The empty transformation gives the identity, a single letter its operator, and a composite the
product in the reversed order. -/
theorem quantumIntertwiner_laws :
    (∀ x : IndexedFeed.{u}, quantumIntertwiner ħ (Quiver.Path.nil : Quiver.Path x x) =
        ContinuousLinearMap.id ℂ _) ∧
      (∀ (x y : IndexedFeed.{u}) (σ : x.1 ≃ y.1) (hσ : x.2.IsIsomorphism y.2 σ),
        quantumIntertwiner ħ (isoPath σ hσ) = relabelling σ) ∧
      ∀ (x y z : IndexedFeed.{u}) (p : Quiver.Path x y) (q : Quiver.Path y z),
        quantumIntertwiner ħ (p.comp q) = quantumIntertwiner ħ p ∘L quantumIntertwiner ħ q := by
  refine ⟨fun _ => rfl, fun x y σ hσ => ContinuousLinearMap.id_comp _, fun x y z p q => ?_⟩
  induction q with
  | nil => exact (ContinuousLinearMap.comp_id _).symm
  | cons q e ih =>
    rw [Quiver.Path.comp_cons, quantumIntertwiner, quantumIntertwiner, ih]
    rfl

/-- The space of a feed is `L²` of as many real variables as it has indices: the indicator of a
cube of side `4` has norm `2` to that number. -/
theorem indexedFeedL2_norm_indicator (x : IndexedFeed.{u}) :
    ‖(indicatorConstLp 2
      (measurableSet_Icc (a := fun _ : x.1 => (0 : ℝ)) (b := fun _ : x.1 => (4 : ℝ)))
      isCompact_Icc.measure_ne_top (1 : ℂ) : IndexedFeed.L2 x)‖ = 2 ^ Fintype.card x.1 :=
  Schrodinger.Sanity.norm_indicator_cube

/-- The logarithms of the positive points fill a set of positive measure, unlike the integral
tropical points: the space of a feed is not zero. -/
theorem nontrivial_indexedFeedL2 (x : IndexedFeed.{u}) : Nontrivial (IndexedFeed.L2 x) := by
  refine ⟨⟨indicatorConstLp 2
    (measurableSet_Icc (a := fun _ : x.1 => (0 : ℝ)) (b := fun _ : x.1 => (4 : ℝ)))
    isCompact_Icc.measure_ne_top (1 : ℂ), 0, fun e => ?_⟩⟩
  have hn := indexedFeedL2_norm_indicator x
  rw [e, norm_zero] at hn
  exact pow_ne_zero _ two_ne_zero hn.symm

open Classical in
/-- A single mutation gives its intertwiner. -/
theorem quantumIntertwiner_mutation (x y : IndexedFeed.{u}) (k : x.1) (μ : x.1 ≃ y.1)
    (hμ : x.2.IsMutation y.2 k μ) :
    quantumIntertwiner ħ (mutationPath k μ hμ) = x.2.mutationIntertwiner ħ k μ :=
  ContinuousLinearMap.id_comp _

open Classical in
/-- At an isolated vertex the operator of a mutation is the reflection of its coordinate. -/
theorem coeFn_quantumIntertwiner_isolated (x : IndexedFeed.{u}) (k : x.1)
    (hμ : x.2.IsMutation x.2 k (Equiv.refl x.1)) (hk : ∀ q, x.2.ε k q = 0)
    (h : IndexedFeed.L2 x) :
    (quantumIntertwiner ħ (mutationPath k (Equiv.refl x.1) hμ) h : (x.1 → ℝ) → ℂ) =ᵐ[volume]
      fun a => h (Function.update a k (-a k)) := by
  rw [quantumIntertwiner_mutation]
  exact coeFn_mutationIntertwiner_isolated x.2 ħ k hk h

/-- Every `K_c` is unitary. -/
theorem quantumIntertwiner_unitary (hħ : 0 < ħ) {x y : IndexedFeed.{u}} (c : Quiver.Path x y) :
    Function.Bijective (quantumIntertwiner ħ c) ∧
      ∀ h, ‖quantumIntertwiner ħ c h‖ = ‖h‖ :=
  ⟨bijective_quantumIntertwiner hħ c, norm_quantumIntertwiner_apply hħ c⟩

/-- A mutation and then the inverse mutation act by a phase, so that each is the inverse of the
other up to a phase. -/
theorem quantumIntertwiner_mutation_twice (hħ : 0 < ħ) (x y : IndexedFeed.{u}) (k : x.1)
    (μ : x.1 ≃ y.1) (hμ : x.2.IsMutation y.2 k μ) (hμ' : y.2.IsMutation x.2 (μ k) μ.symm) :
    ∃ l : Circle, quantumIntertwiner ħ ((mutationPath k μ hμ : Quiver.Path x y).comp
      (mutationPath (μ k) μ.symm hμ')) = (l : ℂ) • ContinuousLinearMap.id ℂ _ := by
  refine exists_phase_of_map_eq hħ (c' := Quiver.Path.nil) ?_
  have h := CategoryTheory.Quotient.sound SaturatedRel
    (f₁ := mutationPath k μ hμ ≫ mutationPath (μ k) μ.symm hμ' ≫ 𝟙 _) (f₂ := 𝟙 _)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, y, k, μ, hμ, hμ', rfl, rfl⟩)))))
  rw [Category.comp_id] at h
  exact h

/-- The pentagon: for `ε_ij = -1`, `ε_ji = 1` five rounds of the mutation at `i` and the
transposition of `i` and `j` return to the feed, and the five intertwiners give a phase, the
relation (81) at `p = 1`. -/
theorem quantumIntertwiner_pentagon (hħ : 0 < ħ) {I : FintypeCat.{u}} [DecidableEq I]
    (f : RationalFeed I) {i j : I} (hij : i ≠ j) (h1 : f.ε i j = -1) (h2 : f.ε j i = 1) :
    ∃ w : Quiver.Path (⟨I, f⟩ : IndexedFeed.{u}) ⟨I, f⟩, IsPolygonWalk i j 5 f f w ∧
      ∃ l : Circle, quantumIntertwiner ħ w = (l : ℂ) • ContinuousLinearMap.id ℂ _ := by
  have hpair := isGonPair_of_saturated f hij (1 : Fin 4) (by simp [h1, h2]) (s := -1) (Or.inr rfl)
    (by simp [h1])
  obtain ⟨g, w, hw⟩ := exists_isPolygonWalk i j (QuantumTeichmuller.gonLength ((1 : Fin 4) : ℕ)) f
  obtain ⟨rfl, a, ha, e⟩ := hw.exists_phase hħ hpair
  rw [gonLength_eq] at hw
  exact ⟨w, by simpa using hw, exists_circle_smul ha e⟩

end Cluster.QuantumIntertwinerSanity

end
