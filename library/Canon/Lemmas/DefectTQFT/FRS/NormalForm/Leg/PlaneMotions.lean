/-
Shears and turns of the plane with small support, in families.
-/
import Canon.Lemmas.Analysis.DirectionalShear
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.PlaneShear
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Shears and turns with small support

For every height `u` of a compact interval a shear `y ↦ y + m (u, t) t` or a turn by the angle
`α u` of the `(y, t)`-plane is cut off to a diffeomorphism with support in a small square, joined
to the identity by a time.

## Main results

* `DefectTQFT.FRS.exists_shearFamily`: cut-off shears.
* `DefectTQFT.FRS.exists_planeTurnFamily`: cut-off turns.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

open Plane (heightCutoff_mem exists_bound_deriv_heightCutoff)

/-- The linear shear along the first axis. -/
def shearMap (c : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem shearMap_apply (c : ℝ) (w : ℝ × ℝ) : shearMap c w = (w.1 + c * w.2, w.2) :=
  rfl

/-- The linear turn which takes the second axis towards the first by the angle `β`. -/
def turnMap (β : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Real.cos β • ContinuousLinearMap.fst ℝ ℝ ℝ + Real.sin β • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (-Real.sin β • ContinuousLinearMap.fst ℝ ℝ ℝ + Real.cos β • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem turnMap_apply (β : ℝ) (w : ℝ × ℝ) :
    turnMap β w = (Real.cos β * w.1 + Real.sin β * w.2, -Real.sin β * w.1 + Real.cos β * w.2) :=
  rfl

/-- **Cut-off shears.** -/
theorem exists_shearFamily {m : ℝ × ℝ → ℝ} (hm : ContDiff ℝ ∞ m) {a b : ℝ}
    (hsupp : ∀ u t, u ∉ Icc a b → m (u, t) = 0) {r : ℝ} (hr : 0 < r) :
    ∃ F G : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ,
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × (ℝ × ℝ) => F z.1 z.2.1 z.2.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × (ℝ × ℝ) => G z.1 z.2.1 z.2.2) ∧
      (∀ s u w, F s u (G s u w) = w) ∧ (∀ s u w, G s u (F s u w) = w) ∧ (∀ u w, F 0 u w = w) ∧
      (∀ s u w, (u, w) ∉ Icc a b ×ˢ (Icc (-r) r ×ˢ Icc (-r) r) → F s u w = w) ∧
      (∀ s u w, (F s u w).2 = w.2) ∧ (∀ s u w, w.2 * m (u, w.2) = 0 → F s u w = w) ∧
      ∀ u, HasFDerivAt (F 1 u) (shearMap (m (u, 0))) 0 := by
  obtain ⟨B₁, hB₁⟩ := exists_bound_deriv_heightCutoff (half_pos hr) (half_lt_self hr)
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := a) (b := b)).prod
    (isCompact_Icc (a := -r) (b := r))).exists_bound_of_continuousOn hm.continuous.continuousOn
  set B := max B₁ 1
  set K := max M 1
  have hB : 1 ≤ B := le_max_right _ _
  have hK : 1 ≤ K := le_max_right _ _
  set r₂ := min r (1 / (2 * K * B))
  have hr₂ : 0 < r₂ := lt_min hr (by positivity)
  have hr₂r : r₂ ≤ r := min_le_left _ _
  set χ₁ : ℝ → ℝ := heightCutoff (r / 2) r
  set χ₂ : ℝ → ℝ := heightCutoff (r₂ / 2) r₂
  have hχ₁ : ContDiff ℝ ∞ χ₁ := contDiff_heightCutoff _ _
  have hχ₂ : ContDiff ℝ ∞ χ₂ := contDiff_heightCutoff _ _
  -- the coefficient
  let g : ℝ × ℝ → ℝ := fun p => p.2 * m p * χ₂ p.2
  have hg : ContDiff ℝ ∞ g := (contDiff_snd.mul hm).mul (hχ₂.comp contDiff_snd)
  have hgB : ∀ p, |g p| ≤ r₂ * K := fun p => by
    simp only [g]
    by_cases h1 : r₂ ≤ |p.2|
    · rw [show χ₂ p.2 = 0 from heightCutoff_of_le_abs (half_pos hr₂).le (half_lt_self hr₂) h1,
        mul_zero, abs_zero]
      positivity
    by_cases h2 : p.1 ∈ Icc a b
    · have h3 : |m p| ≤ K := ((Real.norm_eq_abs _).ge.trans (hM p ⟨h2, by
        have := abs_le.1 ((not_le.1 h1).le.trans hr₂r)
        exact ⟨this.1, this.2⟩⟩)).trans (le_max_left _ _)
      rw [abs_mul, abs_mul, abs_of_nonneg (heightCutoff_mem _ _ _).1]
      exact (mul_le_of_le_one_right (by positivity) (heightCutoff_mem _ _ _).2).trans
        (mul_le_mul (not_le.1 h1).le h3 (abs_nonneg _) hr₂.le)
    · rw [show m p = 0 from hsupp p.1 p.2 h2, mul_zero, zero_mul, abs_zero]
      positivity
  have hgsmall : r₂ * K * B ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right r (1 / (2 * K * B)))
      (show 0 ≤ K * B by positivity)
    rw [← mul_assoc] at h
    exact h.trans_eq (by field_simp)
  let σ : ℝ × ℝ × (ℝ × ℝ) → ℝ := fun z =>
    Real.smoothTransition z.1 * (χ₁ z.2.2.1 * g (z.2.1, z.2.2.2))
  have hσ : ContDiff ℝ ∞ σ :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hχ₁.comp contDiff_snd.snd.fst).mul
        (hg.comp (contDiff_snd.fst.prodMk contDiff_snd.snd.snd)))
  set v : ℝ × ℝ × (ℝ × ℝ) := (0, 0, 1, 0) with hv
  have hbound : ∀ z, |σ z| ≤ r₂ * K := fun z => by
    simp only [σ, abs_mul]
    refine le_trans (mul_le_of_le_one_left (by positivity) ?_)
      ((mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hgB _))
    · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    · rw [abs_of_nonneg (heightCutoff_mem _ _ _).1]
      exact (heightCutoff_mem _ _ _).2
  have hpos : ∀ z, 0 < 1 + fderiv ℝ σ z v := fun z => by
    rw [DirectionalShear.fderiv_apply_eq_deriv (hσ.differentiable (by simp))]
    have h1 : (fun t : ℝ => σ (z + t • v)) =
        fun t : ℝ => (Real.smoothTransition z.1 * g (z.2.1, z.2.2.2)) * χ₁ (z.2.2.1 + t) := by
      funext t
      simp [σ, v]
      ring
    rw [h1, deriv_const_mul_field, deriv_comp_const_add, add_zero]
    have h2 : |Real.smoothTransition z.1 * g (z.2.1, z.2.2.2) * deriv χ₁ z.2.2.1| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      refine le_trans (mul_le_mul (mul_le_of_le_one_left (abs_nonneg _)
        (Real.smoothTransition.le_one _) |>.trans (hgB _))
        ((hB₁ _).trans (le_max_left B₁ 1)) (abs_nonneg _) (by positivity)) hgsmall
    linarith [(abs_le.1 h2).1]
  obtain ⟨φ, hφ⟩ := DirectionalShear.exists_diffeomorph hσ v hpos hbound
  let F : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ := fun s u w => (w.1 + σ (s, u, w), w.2)
  let G : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ := fun s u w => (φ.symm (s, u, w)).2.2
  have hφF : ∀ s u w, φ (s, u, w) = (s, u, F s u w) := fun s u w => by
    rw [hφ]
    ext <;> simp [F, v]
  have hpre : ∀ s u w, φ.symm (s, u, w) = (s, u, G s u w) := fun s u w => by
    have h := φ.apply_symm_apply (s, u, w)
    generalize hz : φ.symm (s, u, w) = z at h ⊢
    obtain ⟨s₁, u₁, w₁⟩ := z
    rw [hφF] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨h3, -⟩ := Prod.mk.inj h2
    simp [G, hz, h1, h3]
  refine ⟨F, G, (contDiff_snd.snd.fst.add hσ).prodMk contDiff_snd.snd.snd,
    (φ.symm.contMDiff.contDiff).snd.snd, fun s u w => ?_, fun s u w => ?_, fun u w => ?_,
    fun s u w h => ?_, fun _ _ _ => rfl, fun s u w h => ?_, fun u => ?_⟩
  · have h := φ.apply_symm_apply (s, u, w)
    rw [hpre, hφF] at h
    exact (Prod.mk.inj (Prod.mk.inj h).2).2
  · show (φ.symm (s, u, F s u w)).2.2 = w
    rw [← hφF, φ.symm_apply_apply]
  · simp [F, σ, Real.smoothTransition.zero_of_nonpos le_rfl]
  · suffices hz : σ (s, u, w) = 0 by simp [F, hz]
    simp only [mem_prod, not_and_or] at h
    rcases h with h | h | h
    · simp [σ, g, hsupp u w.2 h]
    · have : r ≤ |w.1| := le_of_lt (not_le.1 fun h' => h (abs_le.1 h'))
      simp [σ, χ₁, heightCutoff_of_le_abs (half_pos hr).le (half_lt_self hr) this]
    · have : r₂ ≤ |w.2| := hr₂r.trans (le_of_lt (not_le.1 fun h' => h (abs_le.1 h')))
      simp [σ, g, χ₂, heightCutoff_of_le_abs (half_pos hr₂).le (half_lt_self hr₂) this]
  · simp [F, σ, g, h]
  · have hev : F 1 u =ᶠ[𝓝 0] fun w => (w.1 + w.2 * m (u, w.2), w.2) := by
      filter_upwards [((isOpen_lt continuous_fst.abs continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const)).mem_nhds
        (show (0 : ℝ × ℝ) ∈ {w : ℝ × ℝ | |w.1| < r / 2} ∩ {w | |w.2| < r₂ / 2} from
          ⟨by simpa using half_pos hr, by simpa using half_pos hr₂⟩)] with w ⟨h1, h2⟩
      simp [F, σ, g, χ₁, χ₂, Real.smoothTransition.one_of_one_le le_rfl,
        heightCutoff_of_abs_le (half_pos hr).le (half_lt_self hr) h1.le,
        heightCutoff_of_abs_le (half_pos hr₂).le (half_lt_self hr₂) h2.le]
    refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
    have hk : HasFDerivAt (fun w : ℝ × ℝ => m (u, w.2))
        ((fderiv ℝ m (u, 0)).comp ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) 0 :=
      ((hm.differentiable (by simp) (u, 0)).hasFDerivAt).comp (0 : ℝ × ℝ)
        ((hasFDerivAt_const u (0 : ℝ × ℝ)).prodMk hasFDerivAt_snd)
    refine HasFDerivAt.congr_fderiv
      ((hasFDerivAt_fst.add (hasFDerivAt_snd.mul hk)).prodMk hasFDerivAt_snd) ?_
    ext <;> simp [shearMap]

/-- **Cut-off turns.** -/
theorem exists_planeTurnFamily {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) {a b : ℝ}
    (hsupp : ∀ u ∉ Icc a b, α u = 0) {r : ℝ} (hr : 0 < r) :
    ∃ F G : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ,
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × (ℝ × ℝ) => F z.1 z.2.1 z.2.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × (ℝ × ℝ) => G z.1 z.2.1 z.2.2) ∧
      (∀ s u w, F s u (G s u w) = w) ∧ (∀ s u w, G s u (F s u w) = w) ∧ (∀ u w, F 0 u w = w) ∧
      (∀ s u w, (u, w) ∉ Icc a b ×ˢ (Icc (-r) r ×ˢ Icc (-r) r) → F s u w = w) ∧
      ∀ u, F 1 u 0 = 0 ∧ HasFDerivAt (F 1 u) (turnMap (α u)) 0 := by
  set χ : ℝ → ℝ := heightCutoff (r ^ 2 / 4) (r ^ 2) with hχdef
  have hr2 : 0 < r ^ 2 := by positivity
  have hab : r ^ 2 / 4 < r ^ 2 := by linarith
  let ang : ℝ → ℝ → ℝ × ℝ → ℝ := fun s u w =>
    Real.smoothTransition s * α u * χ (w.1 ^ 2 + w.2 ^ 2)
  let R : ℝ → ℝ → ℝ → ℝ × ℝ → ℝ × ℝ := fun c s u w => turnMap (c * ang s u w) w
  have hnorm : ∀ β (w : ℝ × ℝ), (turnMap β w).1 ^ 2 + (turnMap β w).2 ^ 2 = w.1 ^ 2 + w.2 ^ 2 :=
    fun β w => by
      simp only [turnMap_apply]
      linear_combination (w.1 ^ 2 + w.2 ^ 2) * Real.sin_sq_add_cos_sq β
  have hinv : ∀ c s u w, R (-c) s u (R c s u w) = w := fun c s u w => by
    show turnMap (-c * ang s u (turnMap (c * ang s u w) w)) (turnMap (c * ang s u w) w) = w
    rw [show ang s u (turnMap (c * ang s u w) w) = ang s u w by simp only [ang, hnorm]]
    generalize ang s u w = β
    simp only [turnMap_apply, neg_mul, Real.cos_neg, Real.sin_neg]
    ext <;> simp only
    · linear_combination w.1 * Real.sin_sq_add_cos_sq (c * β)
    · linear_combination w.2 * Real.sin_sq_add_cos_sq (c * β)
  have hsm : ∀ c : ℝ, ContDiff ℝ ∞ fun z : ℝ × ℝ × (ℝ × ℝ) => R c z.1 z.2.1 z.2.2 := fun c => by
    have hang : ContDiff ℝ ∞ fun z : ℝ × ℝ × (ℝ × ℝ) => c * ang z.1 z.2.1 z.2.2 :=
      contDiff_const.mul (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        (hα.comp contDiff_snd.fst)).mul ((contDiff_heightCutoff _ _).comp
          ((contDiff_snd.snd.fst.pow 2).add (contDiff_snd.snd.snd.pow 2))))
    exact (((Real.contDiff_cos.comp hang).mul contDiff_snd.snd.fst).add
      ((Real.contDiff_sin.comp hang).mul contDiff_snd.snd.snd)).prodMk
      (((Real.contDiff_sin.comp hang).neg.mul contDiff_snd.snd.fst).add
      ((Real.contDiff_cos.comp hang).mul contDiff_snd.snd.snd))
  refine ⟨R 1, R (-1), hsm 1, hsm (-1), fun s u w => ?_, fun s u w => hinv 1 s u w,
    fun u w => ?_, fun s u w h => ?_, fun u => ⟨?_, ?_⟩⟩
  · simpa using hinv (-1) s u w
  · simp [R, ang, Real.smoothTransition.zero_of_nonpos le_rfl, turnMap_apply]
  · have hz : ang s u w = 0 := by
      simp only [mem_prod, not_and_or] at h
      rcases h with h | h
      · simp [ang, hsupp u h]
      · have h' : r ^ 2 ≤ |w.1 ^ 2 + w.2 ^ 2| := by
          rw [abs_of_nonneg (by positivity)]
          rcases h with h | h <;>
          · have h' : r < |_| := not_le.1 fun h' => h (abs_le.1 h')
            nlinarith [sq_nonneg w.1, sq_nonneg w.2, sq_abs w.1, sq_abs w.2]
        simp [ang, χ, heightCutoff_of_le_abs (by positivity) hab h']
    simp [R, hz, turnMap_apply]
  · simp [R, turnMap_apply]
  · refine (turnMap (α u)).hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)).abs
      continuous_const).mem_nhds (show (0 : ℝ × ℝ) ∈ {w : ℝ × ℝ | |w.1 ^ 2 + w.2 ^ 2| < r ^ 2 / 4}
        by simpa using div_pos hr2 four_pos)] with w hw
    have hw' : |w.1 ^ 2 + w.2 ^ 2| ≤ r ^ 2 / 4 := le_of_lt hw
    simp [R, ang, χ, Real.smoothTransition.one_of_one_le le_rfl,
      heightCutoff_of_abs_le (by positivity) hab hw']

end DefectTQFT.FRS

end
