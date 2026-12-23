/-
Diffeomorphisms of the circle, lifted to the line.
-/
import Canon.Lemmas.ConformalNet.IntervalMaps
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Diffeomorphisms of the circle of length four

An orientation preserving diffeomorphism of the circle `ℝ / 4ℤ` is used through a lift to the
line. One close to the identity is a composite of two that each fix an arc, and every one is a
composite of some close to the identity.

## Main definitions

* `ConformalNet.IsCircleDiffeo`: lifts of diffeomorphisms of the circle.

## Main results

* `ConformalNet.IsCircleDiffeo.exists_fragments`: the two factors of a small diffeomorphism.
* `ConformalNet.IsCircleDiffeo.induction_small`: every diffeomorphism is made of small ones.
-/

open Set
open scoped ContDiff

noncomputable section

namespace ConformalNet

/-- A lift to the line of an orientation preserving diffeomorphism of the circle. -/
structure IsCircleDiffeo (Φ : ℝ → ℝ) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ Φ
  /-- Its derivative is positive. -/
  deriv_pos : ∀ t, 0 < deriv Φ t
  /-- It commutes with the turn. -/
  map_add_four : ∀ t, Φ (t + 4) = Φ t + 4

namespace IsCircleDiffeo

variable {Φ Ψ : ℝ → ℝ}

/-- A lift is strictly increasing. -/
theorem strictMono (h : IsCircleDiffeo Φ) : StrictMono Φ :=
  strictMono_of_deriv_pos h.deriv_pos

/-- The derivative of a lift. -/
theorem hasDerivAt (h : IsCircleDiffeo Φ) (t : ℝ) : HasDerivAt Φ (deriv Φ t) t :=
  ((h.contDiff.differentiable (by simp)) t).hasDerivAt

/-- The identity. -/
theorem refl : IsCircleDiffeo fun t => t :=
  ⟨contDiff_id, fun t => by simp, fun _ => rfl⟩

/-- Composites. -/
theorem comp (h : IsCircleDiffeo Ψ) (h' : IsCircleDiffeo Φ) : IsCircleDiffeo (Ψ ∘ Φ) where
  contDiff := h.contDiff.comp h'.contDiff
  deriv_pos t := by
    rw [((h.hasDerivAt (Φ t)).comp t (h'.hasDerivAt t)).deriv]
    exact mul_pos (h.deriv_pos _) (h'.deriv_pos t)
  map_add_four t := by simp [h'.map_add_four, h.map_add_four]

/-- A lift commutes with all turns. -/
theorem map_add_int (h : IsCircleDiffeo Φ) (t : ℝ) (k : ℤ) :
    Φ (t + 4 * (k : ℝ)) = Φ t + 4 * (k : ℝ) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have := h.map_add_four (t + 4 * (k : ℝ))
    push_cast at ih ⊢
    rw [show t + 4 * ((k : ℝ) + 1) = t + 4 * (k : ℝ) + 4 by ring, this, ih]
    ring
  | pred k ih =>
    have := h.map_add_four (t + 4 * (-(k : ℝ) - 1))
    push_cast at ih ⊢
    rw [show t + 4 * (-(k : ℝ) - 1) + 4 = t + 4 * -(k : ℝ) by ring, ih] at this
    linarith

/-- A lift has finite displacement. -/
theorem exists_bound (h : IsCircleDiffeo Φ) :
    ∃ M, 0 ≤ M ∧ (∀ t, |Φ t - t| ≤ M) ∧ ∀ t, |deriv Φ t - 1| ≤ M := by
  have hp : Function.Periodic (fun t => Φ t - t) 4 := fun t => by
    show Φ (t + 4) - (t + 4) = Φ t - t
    rw [h.map_add_four]
    ring
  have hd : Function.Periodic (fun t => deriv Φ t - 1) 4 := fun t => by
    show deriv Φ (t + 4) - 1 = deriv Φ t - 1
    rw [← deriv_comp_add_const Φ 4 t, funext h.map_add_four, deriv_add_const]
  have b₁ := (hp.compact_of_continuous (by norm_num)
    (h.contDiff.continuous.sub continuous_id)).bddAbove_image continuous_abs.continuousOn
  have b₂ := (hd.compact_of_continuous (by norm_num)
    ((h.contDiff.continuous_deriv (by simp)).sub continuous_const)).bddAbove_image
      continuous_abs.continuousOn
  obtain ⟨M, hM⟩ := b₁
  obtain ⟨M', hM'⟩ := b₂
  refine ⟨max (max M M') 0, le_max_right _ _, fun t => ?_, fun t => ?_⟩
  · exact (hM ⟨_, ⟨t, rfl⟩, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (hM' ⟨_, ⟨t, rfl⟩, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))

/-- The inverse of a lift. -/
theorem exists_inverse (h : IsCircleDiffeo Φ) :
    ∃ Ψ, IsCircleDiffeo Ψ ∧ (∀ t, Ψ (Φ t) = t) ∧ ∀ t, Φ (Ψ t) = t := by
  obtain ⟨M, -, hM, -⟩ := h.exists_bound
  have hsurj : Function.Surjective Φ := fun y => by
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show y - M - 1 ≤ y + M + 1 by linarith [(abs_nonneg _).trans (hM 0)])
      h.contDiff.continuous.continuousOn (show y ∈ Icc (Φ (y - M - 1)) (Φ (y + M + 1)) from
        ⟨by linarith [(abs_le.1 (hM (y - M - 1))).2], by linarith [(abs_le.1 (hM (y + M + 1))).1]⟩)
    exact ⟨t, ht⟩
  let e : ℝ ≃ₜ ℝ := (h.strictMono.orderIsoOfSurjective Φ hsurj).toHomeomorph
  have he : ∀ t, e t = Φ t := fun _ => rfl
  have hl : ∀ t, e.symm (Φ t) = t := fun t => by rw [← he, e.symm_apply_apply]
  have hr : ∀ t, Φ (e.symm t) = t := fun t => by rw [← he, e.apply_symm_apply]
  have hs : ContDiff ℝ ∞ e.symm :=
    e.contDiff_symm_deriv (fun t => (h.deriv_pos t).ne') h.hasDerivAt h.contDiff
  refine ⟨e.symm, ⟨hs, fun t => ?_, fun t => h.strictMono.injective ?_⟩, hl, hr⟩
  · have hc := (h.hasDerivAt (e.symm t)).comp t ((hs.differentiable (by simp)) t).hasDerivAt
    rw [show Φ ∘ e.symm = id from funext hr] at hc
    have := hc.unique (hasDerivAt_id t)
    nlinarith [h.deriv_pos (e.symm t)]
  · rw [h.map_add_four, hr, hr]

/-- A periodic smooth function that is `1` around `0` and `0` around `2`. -/
theorem exists_cutoff : ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ Function.Periodic ρ 4 ∧ (∀ t, |ρ t| ≤ 1) ∧
    (∀ t, |t| ≤ 2 / 3 → ρ t = 1) ∧ ∀ t, |t - 2| ≤ 2 / 3 → ρ t = 0 := by
  have key : ∀ t, |t| ≤ 2 / 3 → 1 / 2 ≤ Real.cos (Real.pi / 2 * t) := fun t ht => by
    rw [← Real.cos_pi_div_three, ← Real.cos_abs (Real.pi / 2 * t), abs_mul,
      abs_of_pos (half_pos Real.pi_pos)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
  refine ⟨fun t => Real.smoothTransition (Real.cos (Real.pi / 2 * t) + 1 / 2), ?_, fun t => ?_,
    fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact Real.smoothTransition.contDiff.comp
      ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).add contDiff_const)
  · show Real.smoothTransition _ = Real.smoothTransition _
    rw [show Real.pi / 2 * (t + 4) = Real.pi / 2 * t + 2 * Real.pi by ring, Real.cos_add_two_pi]
  · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · exact Real.smoothTransition.one_of_one_le (by linarith [key t ht])
  · refine Real.smoothTransition.zero_of_nonpos ?_
    have := key (t - 2) ht
    rw [show Real.pi / 2 * (t - 2) = Real.pi / 2 * t - Real.pi by ring, Real.cos_sub_pi] at this
    linarith

/-- **Fragmentation.** A diffeomorphism close enough to the identity is a composite of two, of
which the first fixes an arc around `2` and the second an arc around `0`. -/
theorem exists_fragments : ∃ η > (0 : ℝ), ∀ Φ : ℝ → ℝ, IsCircleDiffeo Φ →
    (∀ t, |Φ t - t| ≤ η) → (∀ t, |deriv Φ t - 1| ≤ η) →
      ∃ Φ₁ Φ₂, IsCircleDiffeo Φ₁ ∧ IsCircleDiffeo Φ₂ ∧ Φ = Φ₂ ∘ Φ₁ ∧
        (∀ t, |t - 2| ≤ 2 / 3 → Φ₁ t = t) ∧ ∀ t, |t| ≤ 1 / 3 → Φ₂ t = t := by
  obtain ⟨ρ, hρ, hρp, hρ1, hone, hzero⟩ := exists_cutoff
  have hdρ : Function.Periodic (deriv ρ) 4 := fun t => by
    rw [← deriv_comp_add_const ρ 4 t, funext hρp]
  obtain ⟨R, hR⟩ := (hdρ.compact_of_continuous (by norm_num)
    (hρ.continuous_deriv (by simp))).bddAbove_image continuous_abs.continuousOn
  have hR' : ∀ t, |deriv ρ t| ≤ R := fun t => hR ⟨_, ⟨t, rfl⟩, rfl⟩
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR' 0)
  refine ⟨1 / (3 * (R + 1)), by positivity, fun Φ h h₁ h₂ => ?_⟩
  set η := 1 / (3 * (R + 1)) with hη
  have hη' : 3 * (R + 1) * η = 1 := by rw [hη]; field_simp
  let Φ₁ : ℝ → ℝ := fun t => t + ρ t * (Φ t - t)
  have hΦ₁ : IsCircleDiffeo Φ₁ := by
    refine ⟨contDiff_id.add (hρ.mul (h.contDiff.sub contDiff_id)), fun t => ?_, fun t => ?_⟩
    · have hd : HasDerivAt Φ₁ (1 + (deriv ρ t * (Φ t - t) + ρ t * (deriv Φ t - 1))) t :=
        (hasDerivAt_id' t).fun_add ((((hρ.differentiable (by simp)) t).hasDerivAt).fun_mul
          ((h.hasDerivAt t).fun_sub (hasDerivAt_id' t)))
      rw [hd.deriv]
      have a₁ : |deriv ρ t * (Φ t - t)| ≤ R * η := by
        rw [abs_mul]
        exact mul_le_mul (hR' t) (h₁ t) (abs_nonneg _) hR0
      have a₂ : |ρ t * (deriv Φ t - 1)| ≤ 1 * η := by
        rw [abs_mul]
        exact mul_le_mul (hρ1 t) (h₂ t) (abs_nonneg _) zero_le_one
      nlinarith [(abs_le.1 a₁).1, (abs_le.1 a₂).1]
    · show t + 4 + ρ (t + 4) * (Φ (t + 4) - (t + 4)) = t + ρ t * (Φ t - t) + 4
      rw [hρp t, h.map_add_four]
      ring
  obtain ⟨Ψ, hΨ, hl, hr⟩ := hΦ₁.exists_inverse
  refine ⟨Φ₁, Φ ∘ Ψ, hΦ₁, h.comp hΨ, funext fun t => by simp [hl], fun t ht => ?_, fun t ht => ?_⟩
  · show t + ρ t * (Φ t - t) = t
    rw [hzero t ht, zero_mul, add_zero]
  · have hs : |Ψ t| ≤ 2 / 3 := by
      have h' : |Φ₁ (Ψ t) - Ψ t| ≤ 1 / 3 := by
        show |Ψ t + ρ (Ψ t) * (Φ (Ψ t) - Ψ t) - Ψ t| ≤ 1 / 3
        rw [add_sub_cancel_left, abs_mul]
        refine (mul_le_mul (hρ1 _) (h₁ _) (abs_nonneg _) zero_le_one).trans ?_
        nlinarith
      rw [hr] at h'
      rw [abs_le] at ht h' ⊢
      constructor <;> linarith [h'.1, h'.2, ht.1, ht.2]
    have e := hr t
    simp only [Φ₁, hone _ hs, one_mul, add_sub_cancel] at e
    exact e

/-- **Every diffeomorphism is a composite of small ones.** -/
theorem induction_small {η : ℝ} (hη : 0 < η) {P : (ℝ → ℝ) → Prop} (h₀ : P fun t => t)
    (hstep : ∀ Φ Ψ, IsCircleDiffeo Φ → IsCircleDiffeo Ψ → (∀ t, |Ψ t - t| ≤ η) →
      (∀ t, |deriv Ψ t - 1| ≤ η) → P Φ → P (Ψ ∘ Φ))
    (h : IsCircleDiffeo Φ) : P Φ := by
  obtain ⟨M, hM0, hM, hM'⟩ := h.exists_bound
  obtain ⟨t₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (show (0 : ℝ) ≤ 4 by norm_num))
    (h.contDiff.continuous_deriv (by simp)).continuousOn
  set c := min 1 (deriv Φ t₀) with hc
  have hc0 : 0 < c := lt_min one_pos (h.deriv_pos _)
  have hcle : ∀ t, c ≤ deriv Φ t := fun t => by
    have hd : Function.Periodic (deriv Φ) 4 := fun t => by
      rw [← deriv_comp_add_const Φ 4 t, funext h.map_add_four, deriv_add_const]
    obtain ⟨s, hs, e⟩ := hd.exists_mem_Ico₀ (by norm_num) t
    exact e ▸ (min_le_right _ _).trans (hmin (Ico_subset_Icc_self hs))
  obtain ⟨N, hN⟩ := exists_nat_gt (M * (1 + 1 / c) / η)
  rw [div_lt_iff₀ hη] at hN
  have hN' : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let F : ℕ → ℝ → ℝ := fun m t => t + (m : ℝ) / ((N : ℝ) + 1) * (Φ t - t)
  have hd : ∀ m t, HasDerivAt (F m) (1 + (m : ℝ) / ((N : ℝ) + 1) * (deriv Φ t - 1)) t :=
    fun m t => (hasDerivAt_id' t).fun_add (((h.hasDerivAt t).fun_sub (hasDerivAt_id' t)).const_mul _)
  have hlow : ∀ m, m ≤ N + 1 → ∀ t, c ≤ deriv (F m) t := fun m hm t => by
    rw [(hd m t).deriv]
    have h₁ : (m : ℝ) / ((N : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hN']; exact_mod_cast hm
    have h₂ : 0 ≤ (m : ℝ) / ((N : ℝ) + 1) := by positivity
    nlinarith [hcle t, min_le_left 1 (deriv Φ t₀)]
  have hF : ∀ m, m ≤ N + 1 → IsCircleDiffeo (F m) := fun m hm =>
    ⟨contDiff_id.add (contDiff_const.mul (h.contDiff.sub contDiff_id)),
      fun t => hc0.trans_le (hlow m hm t), fun t => by
        show t + 4 + _ * (Φ (t + 4) - (t + 4)) = t + _ * (Φ t - t) + 4
        rw [h.map_add_four]; ring⟩
  suffices key : ∀ m ≤ N + 1, P (F m) by
    have e : F (N + 1) = Φ := funext fun t => by
      simp only [F]; push_cast; rw [div_self hN'.ne']; ring
    exact e ▸ key (N + 1) le_rfl
  intro m
  induction m with
  | zero => exact fun _ => by simpa [F] using h₀
  | succ m ih =>
    intro hm
    have hm' := Nat.le_of_succ_le hm
    obtain ⟨G, hG, hl, hr⟩ := (hF m hm').exists_inverse
    have e : F (m + 1) = (F (m + 1) ∘ G) ∘ F m := funext fun t => by simp [hl]
    rw [e]
    have hdiff : ∀ t, F (m + 1) t - F m t = (Φ t - t) / ((N : ℝ) + 1) := fun t => by
      simp only [F]; push_cast; ring
    refine hstep _ _ (hF m hm') ((hF _ hm).comp hG) (fun t => ?_) (fun t => ?_) (ih hm')
    · show |F (m + 1) (G t) - t| ≤ η
      conv_lhs => enter [1, 2]; rw [← hr t]
      rw [hdiff, abs_div, abs_of_pos hN', div_le_iff₀ hN']
      have : M ≤ M * (1 + 1 / c) := le_mul_of_one_le_right hM0 (by simp [hc0.le])
      nlinarith [hM (G t)]
    · have e₁ : deriv (F (m + 1) ∘ G) t = deriv (F (m + 1)) (G t) * deriv G t :=
        (((hF _ hm).hasDerivAt (G t)).comp t (hG.hasDerivAt t)).deriv
      have e₂ : deriv (F m) (G t) * deriv G t = 1 := by
        have := (((hF m hm').hasDerivAt (G t)).comp t (hG.hasDerivAt t))
        rw [show F m ∘ G = id from funext hr] at this
        exact this.unique (hasDerivAt_id t)
      have e₃ : deriv (F (m + 1)) (G t) - deriv (F m) (G t) =
          (deriv Φ (G t) - 1) / ((N : ℝ) + 1) := by
        rw [(hd _ _).deriv, (hd _ _).deriv]; push_cast; ring
      rw [e₁, show deriv (F (m + 1)) (G t) * deriv G t - 1 =
        (deriv (F (m + 1)) (G t) - deriv (F m) (G t)) * deriv G t by rw [sub_mul, e₂], e₃, abs_mul,
        abs_div, abs_of_pos hN', abs_of_pos (hG.deriv_pos t), div_mul_eq_mul_div, div_le_iff₀ hN']
      have hG1 : deriv G t ≤ 1 / c := by
        rw [le_div_iff₀ hc0]
        nlinarith [hlow m hm' (G t), hG.deriv_pos t]
      have := mul_le_mul (hM' (G t)) hG1 (hG.deriv_pos t).le hM0
      nlinarith

end IsCircleDiffeo

end ConformalNet
