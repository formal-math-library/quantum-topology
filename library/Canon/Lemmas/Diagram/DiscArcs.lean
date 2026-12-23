/-
How plane curves meet a small round disc: tools for the local pictures of Reidemeister moves.
-/
import Canon.Diagram.Plane
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Arcs of plane curves in a round disc

Tools for reading off what a round disc contains of a family of closed plane curves, used at the
event times of an isotopy, next to those of `Canon/Lemmas/Diagram/EventDisc.lean`.

* `Diagram.exists_pos_forall_mem_closedBall_near`: if some parameter points are the only ones
  with image `x`, then the parameters whose image is close to `x` are close to them.
* `Diagram.exists_pos_forall_mul_inner_pos`: a regular curve moves towards a point on it before
  passing through it and away from it afterwards.
* `Diagram.exists_pos_forall_mul_inner_pos_of_close`: this is stable under perturbations small
  with their derivative.
* `Diagram.eq_of_apply_eq_of_deriv_close`: a curve close, with its derivative, to an immersed
  arc takes no value twice near that arc.
-/

open scoped ContDiff

namespace Diagram

variable {n : ℕ}

/-- Parameters whose image is close to a point are close to the parameters whose image is that
point.  Let `γ` be `n` continuous closed curves of period `2π` and let the parameter points
`(κ b, τ b)` be, up to periods, the only ones with image `x`.  Then for every `w > 0` there is a
radius `R > 0` such that every parameter point with image in the closed disc of radius `R` round
`x` lies, after a shift by a multiple of `2π`, within `w` of one of the `τ b` on the same curve. -/
theorem exists_pos_forall_mem_closedBall_near {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ i, Continuous (γ i)) (hper : ∀ i, Function.Periodic (γ i) (2 * Real.pi))
    (x : EuclideanSpace ℝ (Fin 2)) {B : Type*} (κ : B → Fin n) (τ : B → ℝ)
    (hx : ∀ i t, γ i t = x → ∃ b, SameParam (κ b) i (τ b) t) {w : ℝ} (hw : 0 < w) :
    ∃ R > 0, ∀ i t, γ i t ∈ Metric.closedBall x R →
      ∃ b, κ b = i ∧ ∃ k : ℤ, |t + k * (2 * Real.pi) - τ b| < w := by
  classical
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  -- the far parameters of the `i`-th curve in one period
  set K : Fin n → Set ℝ := fun i => Set.Icc 0 (2 * Real.pi) ∩
    ⋂ (b : B) (_ : κ b = i) (k : ℤ), {t | w ≤ |t + k * (2 * Real.pi) - τ b|} with hKdef
  have hK : ∀ i, IsCompact (K i) := fun i =>
    isCompact_Icc.inter_right (isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_iInter fun k => isClosed_le continuous_const (by fun_prop))
  have hpos : ∀ i, ∃ m > 0, ∀ t ∈ K i, m ≤ dist (γ i t) x := by
    intro i
    rcases (K i).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨t₁, ht₁, hmin⟩ :=
        (hK i).exists_isMinOn h ((hγ i).dist continuous_const).continuousOn
      refine ⟨dist (γ i t₁) x, dist_pos.2 fun h0 => ?_, fun t ht => hmin ht⟩
      obtain ⟨b, hb, k, hk⟩ := hx i t₁ h0
      have h1 := ht₁.2
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at h1
      have h2 := h1 b hb k
      have h3 : t₁ + k * (2 * Real.pi) - τ b = 0 := by linarith
      rw [h3, abs_zero] at h2
      linarith
  choose m hm hmK using hpos
  -- a radius below all the minima
  obtain ⟨R, hR, hRm⟩ : ∃ R > 0, ∀ i, R < m i := by
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min m
      exact ⟨m i₀ / 2, half_pos (hm i₀), fun i => lt_of_lt_of_le (half_lt_self (hm i₀)) (hi₀ i)⟩
  refine ⟨R, hR, fun i t ht => ?_⟩
  -- reduce the parameter to one period
  set t' := toIcoMod hpi 0 t with ht'
  have ht'mem : t' ∈ Set.Ico 0 (2 * Real.pi) := by
    have := toIcoMod_mem_Ico hpi 0 t
    simpa using this
  have ht'eq : t' = t - toIcoDiv hpi 0 t • (2 * Real.pi) := rfl
  have hγt' : γ i t' = γ i t := by
    rw [ht'eq]
    exact (hper i).sub_zsmul_eq _
  have hnot : t' ∉ K i := by
    intro hmem
    have h1 := hmK i t' hmem
    rw [hγt'] at h1
    have h2 : dist (γ i t) x ≤ R := Metric.mem_closedBall.1 ht
    linarith [hRm i]
  have h3 : ¬ ∀ (b : B), κ b = i → ∀ k : ℤ, w ≤ |t' + k * (2 * Real.pi) - τ b| := by
    intro hall
    exact hnot ⟨⟨ht'mem.1, ht'mem.2.le⟩, by simpa using hall⟩
  push Not at h3
  obtain ⟨b, hb, k, hk⟩ := h3
  refine ⟨b, hb, k - toIcoDiv hpi 0 t, ?_⟩
  have h4 : t + ((k - toIcoDiv hpi 0 t : ℤ) : ℝ) * (2 * Real.pi) - τ b =
      t' + k * (2 * Real.pi) - τ b := by
    rw [ht'eq]
    push_cast
    simp only [zsmul_eq_mul]
    ring
  rw [h4]
  exact hk

/-- A regular curve approaches a point on it before passing through it and leaves it afterwards:
if the velocity of the `C¹` curve `γ` does not vanish at `t₀`, then for `t ≠ t₀` near `t₀` the
inner product of `γ t - γ t₀` with the velocity at `t` has the sign of `t - t₀`. -/
theorem exists_pos_forall_mul_inner_pos {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContDiff ℝ 1 γ)
    {t₀ : ℝ} (h : deriv γ t₀ ≠ 0) :
    ∃ w₀ > 0, ∀ t, |t - t₀| ≤ w₀ → t ≠ t₀ →
      0 < (t - t₀) * inner ℝ (γ t - γ t₀) (deriv γ t) := by
  set a := deriv γ t₀ with ha
  have hA : 0 < ‖a‖ := norm_pos_iff.2 h
  have hcont : Continuous (deriv γ) := hγ.continuous_deriv_one
  obtain ⟨δ, hδ, hδa⟩ := Metric.continuousAt_iff.1 hcont.continuousAt (‖a‖ / 4) (by positivity)
  have hb : ∀ u, |u - t₀| ≤ δ / 2 → ‖deriv γ u - a‖ ≤ ‖a‖ / 4 := fun u hu => by
    have := hδa (x := u) (by rw [Real.dist_eq]; linarith)
    rw [dist_eq_norm] at this
    exact this.le
  refine ⟨δ / 2, by positivity, fun t ht hne => ?_⟩
  -- the remainder of the first-order expansion
  set r := γ t - γ t₀ - (t - t₀) • a with hr
  have hrb : ‖r‖ ≤ ‖a‖ / 4 * |t - t₀| := by
    have hg : ∀ u, HasDerivAt (fun u => γ u - u • a) (deriv γ u - a) u := fun u => by
      have h0 := ((hγ.differentiable one_ne_zero u).hasDerivAt).sub ((hasDerivAt_id u).smul_const a)
      rw [one_smul] at h0
      exact h0
    have hs : ∀ u ∈ Set.uIcc t₀ t, |u - t₀| ≤ δ / 2 := fun u hu => by
      have := Set.abs_sub_left_of_mem_uIcc hu
      linarith [abs_sub_comm t₀ t]
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun u => γ u - u • a)
      (s := Set.uIcc t₀ t) (C := ‖a‖ / 4) (fun u _ => (hg u).differentiableAt)
      (fun u hu => by rw [(hg u).deriv]; exact hb u (hs u hu)) (convex_uIcc _ _)
      Set.left_mem_uIcc Set.right_mem_uIcc
    have he : (fun u => γ u - u • a) t - (fun u => γ u - u • a) t₀ = r := by
      simp only [hr, sub_smul]
      abel
    rw [he, Real.norm_eq_abs] at this
    exact this
  set b := deriv γ t - a with hbdef
  have hbb : ‖b‖ ≤ ‖a‖ / 4 := hb t ht
  have e1 : γ t - γ t₀ = (t - t₀) • a + r := by rw [hr]; abel
  have e2 : deriv γ t = a + b := by rw [hbdef]; abel
  rw [e1, e2, inner_add_left, real_inner_smul_left, inner_add_right, real_inner_self_eq_norm_sq]
  have hX : |inner ℝ a b| ≤ ‖a‖ * (‖a‖ / 4) :=
    (abs_real_inner_le_norm a b).trans (mul_le_mul_of_nonneg_left hbb (norm_nonneg _))
  have hY : |inner ℝ r (a + b)| ≤ ‖a‖ / 4 * |t - t₀| * (‖a‖ + ‖a‖ / 4) := by
    refine (abs_real_inner_le_norm r (a + b)).trans ?_
    have h1 : ‖a + b‖ ≤ ‖a‖ + ‖a‖ / 4 := (norm_add_le a b).trans (by linarith)
    exact mul_le_mul hrb h1 (norm_nonneg _) (by positivity)
  set d := t - t₀ with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 hne
  have hdd : 0 < d * d := mul_self_pos.2 hd0
  have hX' := abs_le.1 hX
  have hY' := abs_le.1 hY
  have h1 : d * (d * inner ℝ a b) ≥ -(d * d * (‖a‖ * (‖a‖ / 4))) := by nlinarith
  have h2 : d * inner ℝ r (a + b) ≥ -(5 / 16 * ‖a‖ * ‖a‖ * (d * d)) := by
    have h3 : |d * inner ℝ r (a + b)| ≤ |d| * (‖a‖ / 4 * |d| * (‖a‖ + ‖a‖ / 4)) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hY (abs_nonneg _)
    have h4 : |d| * |d| = d * d := abs_mul_abs_self d
    have h5 := (abs_le.1 h3).1
    nlinarith
  have h6 : 0 < ‖a‖ * ‖a‖ * (d * d) := by positivity
  nlinarith

/-- The sign of the radial motion is stable under small perturbations.  Let `γ` be a curve with
continuous velocity on a compact set `K` of parameters on which `σ` times the inner product of
`γ t - x` with the velocity is positive.  Then the same holds on `K` for every curve `P` which is
close enough to `γ` on `K` together with its velocity. -/
theorem exists_pos_forall_mul_inner_pos_of_close {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {K : Set ℝ}
    (hK : IsCompact K) (hγ : ContinuousOn γ K) (hγ' : ContinuousOn (deriv γ) K)
    {x : EuclideanSpace ℝ (Fin 2)} {σ : ℝ}
    (h : ∀ t ∈ K, 0 < σ * inner ℝ (γ t - x) (deriv γ t)) :
    ∃ η > 0, ∀ P : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ t ∈ K, dist (P t) (γ t) ≤ η ∧ dist (deriv P t) (deriv γ t) ≤ η) →
      ∀ t ∈ K, 0 < σ * inner ℝ (P t - x) (deriv P t) := by
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · exact ⟨1, one_pos, fun P _ t ht => by simp [hKe] at ht⟩
  have hg : ContinuousOn (fun t => σ * inner ℝ (γ t - x) (deriv γ t)) K :=
    continuousOn_const.mul ((hγ.sub continuousOn_const).inner hγ')
  obtain ⟨t₁, ht₁, hmin⟩ := hK.exists_isMinOn hKne hg
  set m := σ * inner ℝ (γ t₁ - x) (deriv γ t₁) with hm
  have hm0 : 0 < m := h t₁ ht₁
  have hN : ContinuousOn (fun t => ‖γ t - x‖ + ‖deriv γ t‖) K :=
    (hγ.sub continuousOn_const).norm.add hγ'.norm
  obtain ⟨t₂, ht₂, hmax⟩ := hK.exists_isMaxOn hKne hN
  set M := ‖γ t₂ - x‖ + ‖deriv γ t₂‖ with hM
  have hM0 : 0 ≤ M := by positivity
  set η := min 1 (m / (2 * (|σ| + 1) * (M + 1))) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  refine ⟨η, hη0, fun P hP t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hP t ht
  rw [dist_eq_norm] at h1 h2
  set a := P t - γ t with ha
  set b := deriv P t - deriv γ t with hb
  have e1 : P t - x = (γ t - x) + a := by rw [ha]; abel
  have e2 : deriv P t = deriv γ t + b := by rw [hb]; abel
  rw [e1, e2, inner_add_left, inner_add_right, inner_add_right]
  have hm1 : m ≤ σ * inner ℝ (γ t - x) (deriv γ t) := hmin ht
  have hM1 : ‖γ t - x‖ + ‖deriv γ t‖ ≤ M := hmax ht
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ m / (2 * (|σ| + 1) * (M + 1)) := min_le_right _ _
  have b1 : |inner ℝ (γ t - x) b| ≤ ‖γ t - x‖ * η :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  have b2 : |inner ℝ a (deriv γ t)| ≤ η * ‖deriv γ t‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  have b3 : |inner ℝ a b| ≤ η * η :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) hη0.le)
  set E := inner ℝ (γ t - x) b + (inner ℝ a (deriv γ t) + inner ℝ a b) with hE
  have hEb : |E| ≤ η * (M + 1) := by
    have := abs_add_three (inner ℝ (γ t - x) b) (inner ℝ a (deriv γ t)) (inner ℝ a b)
    have h3 : |E| ≤ |inner ℝ (γ t - x) b| + |inner ℝ a (deriv γ t)| + |inner ℝ a b| := by
      rw [hE, ← add_assoc]
      exact this
    have h4 : η * η ≤ η * 1 := mul_le_mul_of_nonneg_left hη1 hη0.le
    have h5 := norm_nonneg (γ t - x)
    have h6 := norm_nonneg (deriv γ t)
    nlinarith
  have hσE : |σ * E| ≤ m / 2 := by
    rw [abs_mul]
    have h3 : |σ| * |E| ≤ |σ| * (η * (M + 1)) := mul_le_mul_of_nonneg_left hEb (abs_nonneg _)
    have h4 : η * (2 * (|σ| + 1) * (M + 1)) ≤ m := by
      rw [← le_div_iff₀ (by positivity)]
      exact hη2
    have h5 : 0 ≤ η * (M + 1) := by positivity
    have h6 := abs_nonneg σ
    nlinarith
  have e3 : σ * (inner ℝ (γ t - x) (deriv γ t) + inner ℝ (γ t - x) b +
      (inner ℝ a (deriv γ t) + inner ℝ a b)) = σ * inner ℝ (γ t - x) (deriv γ t) + σ * E := by
    rw [hE]; ring
  rw [e3]
  have := (abs_le.1 hσE).1
  linarith

/-- Near an immersed arc a close curve is injective: if the velocity of `γ` at `t` has norm at
least `m`, varies by less than `m / 4` on the interval between `t` and `t'`, and the curve `P` is
differentiable there with velocity within `m / 4` of that of `γ`, then `P t = P t'` forces
`t = t'`. -/
theorem eq_of_apply_eq_of_deriv_close {γ P : ℝ → EuclideanSpace ℝ (Fin 2)} {m t t' : ℝ}
    (hm : 0 < m) (hmt : m ≤ ‖deriv γ t‖)
    (hγ : ∀ u ∈ Set.uIcc t t', ‖deriv γ u - deriv γ t‖ ≤ m / 4)
    (hP : ∀ u ∈ Set.uIcc t t', DifferentiableAt ℝ P u ∧ ‖deriv P u - deriv γ u‖ ≤ m / 4)
    (h : P t = P t') : t = t' := by
  by_contra hne
  set a := deriv γ t with ha
  have hg : ∀ u ∈ Set.uIcc t t', HasDerivAt (fun u => P u - u • a) (deriv P u - a) u :=
    fun u hu => by
      have h0 := (hP u hu).1.hasDerivAt.sub ((hasDerivAt_id u).smul_const a)
      rw [one_smul] at h0
      exact h0
  have hbound := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun u => P u - u • a)
    (s := Set.uIcc t t') (C := m / 2) (fun u hu => (hg u hu).differentiableAt)
    (fun u hu => by
      rw [(hg u hu).deriv]
      have h1 : deriv P u - a = (deriv P u - deriv γ u) + (deriv γ u - a) := by abel
      rw [h1]
      exact (norm_add_le _ _).trans (by linarith [(hP u hu).2, hγ u hu]))
    (convex_uIcc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
  have he : (fun u => P u - u • a) t' - (fun u => P u - u • a) t = -((t' - t) • a) := by
    simp only [h, sub_smul]
    abel
  rw [he, norm_neg, norm_smul, Real.norm_eq_abs] at hbound
  have hpos : 0 < |t' - t| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
  have : ‖a‖ ≤ m / 2 := le_of_mul_le_mul_left (by linarith [mul_comm (m / 2) |t' - t|]) hpos
  linarith

end Diagram
