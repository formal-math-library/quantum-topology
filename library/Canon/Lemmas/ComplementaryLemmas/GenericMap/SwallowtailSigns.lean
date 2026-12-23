/-
The signs in the normal form of the swallowtail are invariants.
-/
import Canon.Lemmas.ComplementaryLemmas.GenericMap.SignsOfForms
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The signs of the swallowtail

Near the origin, the values that a swallowtail takes at two points fill one side of a surface that
touches the plane `w 0 = 0`, and the values that it takes at three points lie in a thin region
around a half of the plane `w 1 = 0`. A germ that takes these values of one swallowtail to those of
another relates the signs in the two normal forms.

* `ComplementaryLemmas.SingularityIndex.tail`: the normal form.
* `ComplementaryLemmas.SingularityIndex.apply_zero_of_relates_tail`: values at two points.
* `ComplementaryLemmas.SingularityIndex.apply_two_of_relates_tail`: values at three points.
-/

open Set Filter Function
open scoped Topology

namespace ComplementaryLemmas.SingularityIndex

/-- The normal form of the swallowtail with arbitrary coefficients. -/
def tail (a b : ℝ) : (Fin 3 → ℝ) → Fin 3 → ℝ :=
  fun z => update z 0 (a * z 0 ^ 4 + z 1 * z 0 + b * z 2 * z 0 ^ 2)

/-- A quartic without cubic term that has three different roots has a negative quadratic
coefficient, and its linear coefficient is small compared to it. -/
theorem quartic_bounds {B C D t u v : ℝ} (htu : t ≠ u) (huv : u ≠ v) (htv : t ≠ v)
    (ht : t ^ 4 + B * t ^ 2 + C * t = D) (hu : u ^ 4 + B * u ^ 2 + C * u = D)
    (hv : v ^ 4 + B * v ^ 2 + C * v = D) : B < 0 ∧ C ^ 2 ≤ 8 * |B| ^ 3 := by
  have h1 : (t - u) * ((t + u) * (t ^ 2 + u ^ 2) + B * (t + u) + C) = 0 := by
    linear_combination ht - hu
  have h2 : (t - v) * ((t + v) * (t ^ 2 + v ^ 2) + B * (t + v) + C) = 0 := by
    linear_combination ht - hv
  have h1 := (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 htu)
  have h2 := (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 htv)
  have h3 : (u - v) * (t ^ 2 + u ^ 2 + v ^ 2 + t * u + t * v + u * v + B) = 0 := by
    linear_combination h1 - h2
  have h3 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 huv)
  have hB : -B = ((t + u) ^ 2 + (t + v) ^ 2 + (u + v) ^ 2) / 2 := by linear_combination -h3
  have hC : C = (t + u) * (t + v) * (u + v) := by linear_combination h1 - (t + u) * h3
  have hB0 : B < 0 := by
    have : 0 < (t - u) ^ 2 := by
      have := sub_ne_zero.2 htu
      positivity
    nlinarith [sq_nonneg (t + u + v), sq_nonneg v, sq_nonneg (t + u), sq_nonneg (t + v),
      sq_nonneg (u + v)]
  refine ⟨hB0, ?_⟩
  rw [abs_of_neg hB0, hC, mul_pow, mul_pow]
  have x := sq_nonneg (t + u)
  have y := sq_nonneg (t + v)
  have z := sq_nonneg (u + v)
  have e : 8 * (-B) ^ 3 = ((t + u) ^ 2 + (t + v) ^ 2 + (u + v) ^ 2) ^ 3 := by rw [hB]; ring
  rw [e]
  set S := (t + u) ^ 2 + (t + v) ^ 2 + (u + v) ^ 2
  calc (t + u) ^ 2 * (t + v) ^ 2 * (u + v) ^ 2 ≤ S * S * S := by
        gcongr <;> simp only [S] <;> linarith
    _ = S ^ 3 := by ring

/-- A lower bound for a quartic with small coefficients. -/
theorem quartic_lower {m δ t : ℝ} (hm : 0 ≤ m) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hmδ : 2 * m ≤ δ ^ 3) :
    -(2 * m * δ) ≤ t ^ 4 - m * |t| - m * t ^ 2 := by
  have h4 : t ^ 4 = |t| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [h4, ← sq_abs t]
  set τ := |t|
  have hτ : 0 ≤ τ := abs_nonneg t
  rcases le_or_gt δ τ with h | h
  · have h1 : δ ^ 3 ≤ τ ^ 3 := by gcongr
    have h0 : 0 ≤ 2 * m * δ := by positivity
    rcases le_or_gt τ 1 with h2 | h2
    · have h3 : τ ^ 2 ≤ τ := by nlinarith
      have h5 : m * τ ^ 2 ≤ m * τ := by gcongr
      have h6 : 2 * m * τ ≤ τ ^ 3 * τ := by
        gcongr
        linarith
      nlinarith
    · have h3 : τ ≤ τ ^ 2 := by nlinarith
      have h5 : m * τ ≤ m * τ ^ 2 := by gcongr
      have h7 : 2 * m ≤ 1 := hmδ.trans (pow_le_one₀ hδ.le hδ1)
      have h6 : 2 * m * τ ^ 2 ≤ τ ^ 2 * τ ^ 2 := by
        gcongr
        nlinarith
      nlinarith
  · have h1 : τ ^ 2 ≤ τ := by nlinarith
    have h2 : m * τ ^ 2 ≤ m * τ := by gcongr
    have h3 : m * τ ≤ m * δ := by gcongr
    have h5 : 0 ≤ τ ^ 4 := by positivity
    linarith

/-- A quartic whose value is on the side of its leading coefficient takes it twice. -/
theorem mem_multipleValues_tail {a b : ℝ} (ha : a = 1 ∨ a = -1) {w : Fin 3 → ℝ}
    (hw : 0 < a * w 0) : w ∈ multipleValues (tail a b) 2 := by
  have haa : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  let q : ℝ → ℝ := fun t => t ^ 4 + a * b * w 2 * t ^ 2 + a * w 1 * t - a * w 0
  have hq : Continuous q := by fun_prop
  have h0 : q 0 < 0 := by simpa [q] using hw
  set T := 1 + |a * b * w 2| + |a * w 1| + |a * w 0| with hT
  have h1 := abs_nonneg (a * b * w 2)
  have h2 := abs_nonneg (a * w 1)
  have h3 := abs_nonneg (a * w 0)
  have hT1 : 1 ≤ T := by linarith
  have hpos : ∀ t : ℝ, |t| = T → 0 ≤ q t := by
    intro t ht
    have e2 : t ^ 2 = T ^ 2 := by rw [← ht, sq_abs]
    have e4 : t ^ 4 = T ^ 4 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, e2]; ring
    have k1 : -(|a * b * w 2| * T ^ 2) ≤ a * b * w 2 * t ^ 2 := by
      rw [e2]
      linarith [mul_le_mul_of_nonneg_right (neg_abs_le (a * b * w 2)) (sq_nonneg T)]
    have k2 : -(|a * w 1| * T) ≤ a * w 1 * t := by
      have := neg_abs_le (a * w 1 * t)
      rwa [abs_mul, ht] at this
    have k3 := le_abs_self (a * w 0)
    have k4 : T ≤ T ^ 2 := le_self_pow₀ hT1 two_ne_zero
    have k5 : T ^ 4 = T ^ 2 * T ^ 2 := by ring
    have k6 : T ^ 2 * T ≤ T ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_left k4 (sq_nonneg T)
    have k7 : T ^ 2 * T = T ^ 2 + |a * b * w 2| * T ^ 2 + |a * w 1| * T ^ 2 +
        |a * w 0| * T ^ 2 := by
      linear_combination T ^ 2 * hT
    have k8 := mul_le_mul_of_nonneg_left k4 h2
    have k9 := mul_le_mul_of_nonneg_left (hT1.trans k4) h3
    simp only [q]
    rw [e4]
    linarith [sq_nonneg T]
  have hTT : |T| = T := abs_of_nonneg (by linarith)
  obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ T) hq.continuousOn
    (⟨h0.le, hpos T hTT⟩ : (0 : ℝ) ∈ Icc _ _)
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc' (by linarith : -T ≤ (0 : ℝ)) hq.continuousOn
    (⟨h0.le, hpos (-T) (by rwa [abs_neg])⟩ : (0 : ℝ) ∈ Icc _ _)
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact h0.ne ht'
  refine mem_multipleValues_update_two.2 ⟨t, u, ?_, ?_, ?_⟩
  · rintro rfl
    exact ht0 (le_antisymm hu.2 ht.1)
  · simp only [update_self, ne_eq, one_ne_zero, not_false_eq_true, update_of_ne,
      show (2 : Fin 3) ≠ 0 by decide]
    simp only [q] at ht'
    linear_combination a * ht' + (-b * w 2 * t ^ 2 - w 1 * t + w 0) * haa
  · simp only [update_self, ne_eq, one_ne_zero, not_false_eq_true, update_of_ne,
      show (2 : Fin 3) ≠ 0 by decide]
    simp only [q] at hu'
    linear_combination a * hu' + (-b * w 2 * u ^ 2 - w 1 * u + w 0) * haa

variable {χ : OpenPartialHomeomorph (Fin 3 → ℝ) (Fin 3 → ℝ)}
  {A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {a b a' b' : ℝ}

/-- The values of a swallowtail at two points lie, to the first order, on the side of the tangent
plane that the first sign tells. -/
theorem nonneg_of_relates_tail (hχ : χ 0 = 0)
    (hA : HasFDerivAt χ (A : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) 0) (ha : a = 1 ∨ a = -1)
    (ha' : a' = 1 ∨ a' = -1) (hb' : b' = 1 ∨ b' = -1)
    (h : Relates χ 2 (tail a b) (tail a' b')) {v : Fin 3 → ℝ} (hv : 0 < a * v 0) :
    0 ≤ a' * A v 0 := by
  have hγ : HasDerivAt (fun s : ℝ => s • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hγ0 : (0 : ℝ) • v = 0 := zero_smul _ _
  have hc : Tendsto (fun s : ℝ => s • v) (𝓝[>] 0) (𝓝 0) := by
    simpa using hγ.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have t0 := IsTriangularGerm.tendsto_smul hχ hA hγ hγ0 0
  have t1 := IsTriangularGerm.tendsto_smul hχ hA hγ hγ0 1
  have t2 := IsTriangularGerm.tendsto_smul hχ hA hγ hγ0 2
  set K := |A v 1| + |A v 2| + 1 with hK
  have hK1 := abs_nonneg (A v 1)
  have hK2 := abs_nonneg (A v 2)
  have key : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → -(2 * K * δ) ≤ a' * A v 0 := by
    intro δ hδ hδ1
    refine ge_of_tendsto (t0.const_mul a') ?_
    have hs : ∀ᶠ s in 𝓝[>] (0 : ℝ), 2 * (K * s) < δ ^ 3 :=
      ((by fun_prop : Continuous fun s : ℝ => 2 * (K * s)).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds |>.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hc.eventually h, self_mem_nhdsWithin, hs,
      t1.abs.eventually (gt_mem_nhds (by linarith : |A v 1| < K)),
      t2.abs.eventually (gt_mem_nhds (by linarith : |A v 2| < K))] with s h1 hs0 h3 h4 h5
    have hs0 : 0 < s := hs0
    obtain ⟨t, -, -, ht, -⟩ := mem_multipleValues_update_two.1 (h1.1
      (mem_multipleValues_tail ha (by
        show 0 < a * (s * v 0)
        rw [mul_left_comm]
        exact mul_pos hs0 hv)))
    simp only [update_self, ne_eq, one_ne_zero, not_false_eq_true, update_of_ne,
      show (2 : Fin 3) ≠ 0 by decide] at ht
    set μ := χ (s • v)
    have bound : ∀ x : ℝ, |s⁻¹ * x| < K → |x| ≤ K * s := by
      intro x hx
      rw [abs_mul, abs_of_pos (inv_pos.2 hs0), inv_mul_lt_iff₀ hs0] at hx
      linarith
    have b1 := bound _ h4
    have b2 := bound _ h5
    have h6 := quartic_lower (m := K * s) (t := t) (by positivity) hδ hδ1 h3.le
    have h7 : a' * μ 0 = t ^ 4 + a' * μ 1 * t + a' * b' * μ 2 * t ^ 2 := by
      have : a' * a' = 1 := by rcases ha' with rfl | rfl <;> norm_num
      linear_combination -a' * ht + t ^ 4 * this
    have h8 : -(K * s * |t|) ≤ a' * μ 1 * t := by
      have h9 : |a' * μ 1 * t| ≤ K * s * |t| := by
        rw [abs_mul, abs_mul]
        have : |a'| = 1 := by rcases ha' with rfl | rfl <;> simp
        rw [this, one_mul]
        gcongr
      linarith [neg_abs_le (a' * μ 1 * t)]
    have h9 : -(K * s * t ^ 2) ≤ a' * b' * μ 2 * t ^ 2 := by
      have h10 : |a' * b' * μ 2| ≤ K * s := by
        rw [abs_mul, abs_mul]
        have h11 : |a'| = 1 := by rcases ha' with rfl | rfl <;> simp
        have h12 : |b'| = 1 := by rcases hb' with rfl | rfl <;> simp
        rwa [h11, h12, one_mul, one_mul]
      linarith [mul_le_mul_of_nonneg_right ((neg_le_neg h10).trans (neg_abs_le _)) (sq_nonneg t)]
    have h10 : -(2 * (K * s) * δ) ≤ a' * μ 0 := by linarith
    have h11 := mul_le_mul_of_nonneg_left h10 (inv_pos.2 hs0).le
    calc -(2 * K * δ) = s⁻¹ * -(2 * (K * s) * δ) := by field_simp
      _ ≤ s⁻¹ * (a' * μ 0) := h11
      _ = a' * (s⁻¹ * μ 0) := by ring
  by_contra hn
  rw [not_le] at hn
  have h1 := key (min 1 (-(a' * A v 0) / (4 * K))) (lt_min one_pos (by
    have : 0 < -(a' * A v 0) := by linarith
    positivity)) (min_le_left _ _)
  have h2 : 2 * K * min 1 (-(a' * A v 0) / (4 * K)) ≤ 2 * K * (-(a' * A v 0) / (4 * K)) := by
    gcongr
    exact min_le_right _ _
  have h3 : 2 * K * (-(a' * A v 0) / (4 * K)) = -(a' * A v 0) / 2 := by
    have : K ≠ 0 := by positivity
    field_simp
    ring
  linarith

/-- The tangent plane of a swallowtail is kept, and so is its side up to the first signs. -/
theorem apply_zero_of_relates_tail (hχ : χ 0 = 0)
    (hA : HasFDerivAt χ (A : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) 0) (ha : a = 1 ∨ a = -1)
    (ha' : a' = 1 ∨ a' = -1) (hb' : b' = 1 ∨ b' = -1)
    (h : Relates χ 2 (tail a b) (tail a' b')) :
    (∀ v, v 0 = 0 → A v 0 = 0) ∧ 0 ≤ a * a' * A (Pi.single 0 1) 0 := by
  have haa : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  have ha0 : a' ≠ 0 := by rcases ha' with rfl | rfl <;> norm_num
  have h1 : ∀ v : Fin 3 → ℝ, v 0 = 0 → 0 ≤ a' * A v 0 := by
    intro v hv
    have hc : Tendsto (fun r : ℝ => a' * A (v + (r * a) • Pi.single 0 1) 0) (𝓝[>] 0)
        (𝓝 (a' * A v 0)) := by
      have : Continuous fun r : ℝ => a' * A (v + (r * a) • Pi.single 0 1) 0 := by fun_prop
      exact (this.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hc ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    refine nonneg_of_relates_tail hχ hA ha ha' hb' h ?_
    have hr : 0 < r := hr
    have : a * (v + (r * a) • (Pi.single 0 1 : Fin 3 → ℝ)) 0 = r := by
      simp [hv]
      linear_combination r * haa
    rwa [this]
  constructor
  · intro v hv
    have h2 := h1 v hv
    have h3 := h1 (-v) (by simpa using hv)
    rw [map_neg, Pi.neg_apply] at h3
    exact (mul_eq_zero.1 (le_antisymm (by linarith) h2)).resolve_left ha0
  · have h2 := nonneg_of_relates_tail hχ hA ha ha' hb' h (v := a • Pi.single 0 1)
      (by simp [haa])
    rw [map_smul, Pi.smul_apply, smul_eq_mul] at h2
    linarith

/-- The direction of the cuspidal edges of a swallowtail is kept, and so is its sense up to the
signs. -/
theorem apply_two_of_relates_tail (hχ : χ 0 = 0)
    (hA : HasFDerivAt χ (A : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) 0) (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) (ha' : a' = 1 ∨ a' = -1) (hb' : b' = 1 ∨ b' = -1)
    (h : Relates χ 3 (tail a b) (tail a' b')) :
    A (Pi.single 2 1) 1 = 0 ∧ 0 ≤ a * b * (a' * b') * A (Pi.single 2 1) 2 := by
  have haa : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  have hbb : b * b = 1 := by rcases hb with rfl | rfl <;> norm_num
  have haa' : a' * a' = 1 := by rcases ha' with rfl | rfl <;> norm_num
  let γ : ℝ → Fin 3 → ℝ := fun s => ![-4 * a * s ^ 2, 0, -5 * (a * b) * s]
  have hγ : HasDerivAt γ ((-5 * (a * b)) • Pi.single 2 1) 0 := by
    refine hasDerivAt_pi.2 fun j => ?_
    fin_cases j
    · simpa [γ] using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (-4 * a)
    · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [γ] using (hasDerivAt_id (0 : ℝ)).const_mul (-5 * (a * b))
  have hγ0 : γ 0 = 0 := by ext j; fin_cases j <;> simp [γ]
  have hc : Tendsto γ (𝓝[>] 0) (𝓝 0) := by
    simpa [hγ0] using hγ.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have t1 := IsTriangularGerm.tendsto_smul hχ hA hγ hγ0 1
  have t2 := IsTriangularGerm.tendsto_smul hχ hA hγ hγ0 2
  -- the values at three points of the second swallowtail
  have key : ∀ᶠ s in 𝓝[>] (0 : ℝ), a' * b' * (s⁻¹ * χ (γ s) 2) ≤ 0 ∧
      (s⁻¹ * χ (γ s) 1) ^ 2 ≤ 8 * (s * |s⁻¹ * χ (γ s) 2| ^ 3) := by
    filter_upwards [hc.eventually h, self_mem_nhdsWithin] with s hs hs0
    have hs0 : 0 < s := hs0
    have hr := Real.sq_sqrt hs0.le
    have hr0 : 0 < √s := Real.sqrt_pos.2 hs0
    obtain ⟨t, ht⟩ := mem_multipleValues_update.1 (hs.1 (mem_multipleValues_update.2
      ⟨⟨![√s, -√s, 2 * √s], fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith⟩, fun i => by
        have hq : ∀ t : ℝ, t ^ 2 = s ∨ t ^ 2 = 4 * s →
            a * t ^ 4 + 0 * t + b * (-5 * (a * b) * s) * t ^ 2 = -4 * a * s ^ 2 := by
          rintro t (h | h)
          · linear_combination a * (t ^ 2 + s) * h - 5 * a * s * h - 5 * a * s * t ^ 2 * hbb
          · linear_combination a * (t ^ 2 + 4 * s) * h - 5 * a * s * h - 5 * a * s * t ^ 2 * hbb
        fin_cases i
        · exact hq (√s) (Or.inl hr)
        · exact hq (-√s) (Or.inl (by rw [neg_sq, hr]))
        · exact hq (2 * √s) (Or.inr (by rw [mul_pow, hr]; norm_num))⟩))
    set μ := χ (γ s)
    have hq : ∀ i, t i ^ 4 + a' * b' * μ 2 * t i ^ 2 + a' * μ 1 * t i = a' * μ 0 := fun i => by
      have := ht i
      simp only [update_self, ne_eq, one_ne_zero, not_false_eq_true, update_of_ne,
        show (2 : Fin 3) ≠ 0 by decide] at this
      linear_combination a' * this - t i ^ 4 * haa'
    obtain ⟨h1, h2⟩ := quartic_bounds (t.injective.ne (by decide : (0 : Fin 3) ≠ 1))
      (t.injective.ne (by decide : (1 : Fin 3) ≠ 2)) (t.injective.ne (by decide : (0 : Fin 3) ≠ 2))
      (hq 0) (hq 1) (hq 2)
    have hi := inv_pos.2 hs0
    constructor
    · nlinarith
    · have e1 : |a' * b' * μ 2| = |μ 2| := by
        rw [abs_mul, abs_mul]
        have h11 : |a'| = 1 := by rcases ha' with rfl | rfl <;> simp
        have h12 : |b'| = 1 := by rcases hb' with rfl | rfl <;> simp
        rw [h11, h12, one_mul, one_mul]
      have e2 : (a' * μ 1) ^ 2 = μ 1 ^ 2 := by linear_combination μ 1 ^ 2 * haa'
      rw [e1, e2] at h2
      rw [abs_mul, abs_of_pos hi]
      calc (s⁻¹ * μ 1) ^ 2 = (s⁻¹) ^ 2 * μ 1 ^ 2 := by ring
        _ ≤ (s⁻¹) ^ 2 * (8 * |μ 2| ^ 3) := by gcongr
        _ = 8 * (s * (s⁻¹ * |μ 2|) ^ 3) := by field_simp
  have ts : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have l1 := le_of_tendsto (t2.const_mul (a' * b')) (key.mono fun s hs => hs.1)
  have l2 := le_of_tendsto_of_tendsto (t1.pow 2) ((ts.mul (t2.abs.pow 3)).const_mul 8)
    (key.mono fun s hs => hs.2)
  rw [map_smul, Pi.smul_apply, smul_eq_mul] at l1 l2
  rw [zero_mul, mul_zero] at l2
  have hab : -5 * (a * b) ≠ 0 := by
    intro h0
    have : (a * b) * (a * b) = 1 := by linear_combination b * b * haa + hbb
    nlinarith
  have l3 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm l2 (sq_nonneg _))
  exact ⟨(mul_eq_zero.1 l3).resolve_left hab, by linarith⟩

end ComplementaryLemmas.SingularityIndex
