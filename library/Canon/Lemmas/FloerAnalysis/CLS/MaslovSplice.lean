/-
The Maslov index of two Whitney disks stacked at the real diameter.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.HeegaardFloer.WhitneyPath
import Canon.Lemmas.HeegaardFloer.WhitneyTranslation

/-!
# The Maslov index adds under juxtaposition

The lower half of the closed unit disk maps onto the disk by `z ↦ -2hx + i(1 - 2h²)` for
`z = x + ih`, and the upper half by `z ↦ 2hx + i(2h² - 1)`; on the unit circle these double the
angle.  A disk that is the composite of a Whitney disk from `x` to `y` with the first map below
the real diameter and of one from `y` to `z` with the second map above it has as trivialisation
the two given ones, the second turned by a constant so that they agree at `y`, and the two
boundary angles add up along each arc.

## Main results

* `FloerAnalysis.MaslovSplice.hasMaslovIndex_splice`: the index of the spliced disk is the sum.
* `FloerAnalysis.MaslovSplice.hasClassMaslovIndex_trans`: the index adds under composition of
  classes, read as paths of arcs.
* `FloerAnalysis.MaslovSplice.maslovIndex_trans`, `FloerAnalysis.MaslovSplice.maslovIndex_refl`,
  `FloerAnalysis.MaslovSplice.maslovIndex_symm`: for two crossing families of curves, the index
  of a composite, of the constant class and of a reversed class.
-/

noncomputable section

open Set Metric Complex Filter HeegaardFloer
open scoped Manifold Topology Real

namespace FloerAnalysis

namespace MaslovSplice

/-! ### The two halves of the disk -/

/-- The map of the lower half of the disk onto the disk. -/
def lowerMap (z : ℂ) : ℂ := ⟨-2 * z.im * z.re, 1 - 2 * z.im ^ 2⟩

/-- The map of the upper half of the disk onto the disk. -/
def upperMap (z : ℂ) : ℂ := ⟨2 * z.im * z.re, 2 * z.im ^ 2 - 1⟩

/-- The map of the lower half is continuous. -/
theorem continuous_lowerMap : Continuous lowerMap :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (((continuous_const.mul Complex.continuous_im).mul Complex.continuous_re).prodMk
      (continuous_const.sub (continuous_const.mul (Complex.continuous_im.pow 2))))

/-- The map of the upper half is continuous. -/
theorem continuous_upperMap : Continuous upperMap :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (((continuous_const.mul Complex.continuous_im).mul Complex.continuous_re).prodMk
      ((continuous_const.mul (Complex.continuous_im.pow 2)).sub continuous_const))

/-- On the real diameter the lower map is `i`. -/
theorem lowerMap_of_im_eq_zero {z : ℂ} (h : z.im = 0) : lowerMap z = I := by
  apply Complex.ext <;> simp [lowerMap, h]

/-- On the real diameter the upper map is `-i`. -/
theorem upperMap_of_im_eq_zero {z : ℂ} (h : z.im = 0) : upperMap z = -I := by
  apply Complex.ext <;> simp [upperMap, h]

/-- On the unit circle the lower map doubles the angle and adds a quarter turn. -/
theorem lowerMap_exp (t : ℝ) :
    lowerMap (Complex.exp (t * I)) = Complex.exp ((2 * t + π / 2 : ℝ) * I) := by
  apply Complex.ext <;>
    simp only [lowerMap, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_two_mul, Real.cos_two_mul'] <;>
    nlinarith [Real.sin_sq_add_cos_sq t]

/-- On the unit circle the upper map doubles the angle and subtracts a quarter turn. -/
theorem upperMap_exp (t : ℝ) :
    upperMap (Complex.exp (t * I)) = Complex.exp ((2 * t - π / 2 : ℝ) * I) := by
  apply Complex.ext
  all_goals
    simp only [upperMap, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, Real.sin_two_mul, Real.cos_two_mul']
  all_goals nlinarith [Real.sin_sq_add_cos_sq t]

/-- A point of the disk with non-positive imaginary part is the strip point of a time at most
one half, and the lower map doubles the time. -/
theorem exists_lower_time (p : closedBall (0 : ℂ) 1) (hp : (p : ℂ).im ≤ 0) :
    ∃ t s t' : unitInterval, (t' : ℝ) = 2 * t ∧ WhitneyPath.strip (t, s) = p ∧
      (WhitneyPath.strip (t', s) : ℂ) = lowerMap p := by
  obtain ⟨⟨t, s⟩, rfl⟩ := WhitneyPath.surjective_strip p
  rw [WhitneyPath.coe_strip] at hp
  have ht : (t : ℝ) ≤ 1 / 2 := by
    by_contra hlt
    rw [not_le] at hlt
    have : 0 < Real.sin (π * ((t : ℝ) - 1 / 2)) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith))
        (by nlinarith [Real.pi_pos, t.2.2])
    exact absurd hp (not_le.2 this)
  refine ⟨t, s, ⟨2 * t, by constructor <;> linarith [t.2.1]⟩, rfl, rfl, ?_⟩
  rw [WhitneyPath.coe_strip, WhitneyPath.coe_strip, lowerMap]
  have e : π * (2 * (t : ℝ) - 1 / 2) = 2 * (π * ((t : ℝ) - 1 / 2)) + π / 2 := by ring
  simp only [e, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_two_mul,
    Real.cos_two_mul', Complex.ext_iff]
  constructor
  · ring
  · nlinarith [Real.sin_sq_add_cos_sq (π * ((t : ℝ) - 1 / 2))]

/-- A point of the disk with non-negative imaginary part is the strip point of a time at least
one half, and the upper map doubles the time after it. -/
theorem exists_upper_time (p : closedBall (0 : ℂ) 1) (hp : 0 ≤ (p : ℂ).im) :
    ∃ t s t' : unitInterval, (t' : ℝ) = 2 * t - 1 ∧ WhitneyPath.strip (t, s) = p ∧
      (WhitneyPath.strip (t', s) : ℂ) = upperMap p := by
  obtain ⟨⟨t, s⟩, rfl⟩ := WhitneyPath.surjective_strip p
  rw [WhitneyPath.coe_strip] at hp
  have ht : 1 / 2 ≤ (t : ℝ) := by
    by_contra hlt
    rw [not_le] at hlt
    have : Real.sin (π * ((t : ℝ) - 1 / 2)) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg Real.pi_pos (by linarith))
        (by nlinarith [Real.pi_pos, t.2.1])
    exact absurd hp (not_le.2 this)
  refine ⟨t, s, ⟨2 * t - 1, by constructor <;> linarith [t.2.2]⟩, rfl, rfl, ?_⟩
  rw [WhitneyPath.coe_strip, WhitneyPath.coe_strip, upperMap]
  have e : π * (2 * (t : ℝ) - 1 - 1 / 2) = 2 * (π * ((t : ℝ) - 1 / 2)) - π / 2 := by ring
  simp only [e, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, Real.sin_two_mul,
    Real.cos_two_mul', Complex.ext_iff]
  constructor
  · ring
  · nlinarith [Real.sin_sq_add_cos_sq (π * ((t : ℝ) - 1 / 2))]

/-- The lower map sends the lower half of the disk into the disk. -/
theorem lowerMap_mem {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (h : z.im ≤ 0) :
    lowerMap z ∈ closedBall (0 : ℂ) 1 := by
  obtain ⟨t, s, t', -, -, he⟩ := exists_lower_time ⟨z, hz⟩ h
  exact he ▸ (WhitneyPath.strip (t', s)).2

/-- The upper map sends the upper half of the disk into the disk. -/
theorem upperMap_mem {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (h : 0 ≤ z.im) :
    upperMap z ∈ closedBall (0 : ℂ) 1 := by
  obtain ⟨t, s, t', -, -, he⟩ := exists_upper_time ⟨z, hz⟩ h
  exact he ▸ (WhitneyPath.strip (t', s)).2

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

section Disks

variable {Tα Tβ : Set X} {x y z : X} (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ)
  (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u})
  (v : {v : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ y z v})

omit [ChartedSpace (Fin d → ℂ) X] in
/-- Below the real diameter the spliced disk is the first disk after the lower map. -/
theorem diskExtension_splice_lower {p : ℂ} (hp : p ∈ closedBall (0 : ℂ) 1) (h : p.im ≤ 0) :
    diskExtension (WhitneyPath.splice u v hx hy hz).1 p = diskExtension u.1 (lowerMap p) := by
  obtain ⟨t, s, t', ht, he, he'⟩ := exists_lower_time ⟨p, hp⟩ h
  rw [← he', diskExtension, dif_pos hp, diskExtension, dif_pos (WhitneyPath.strip (t', s)).2,
    ← he]
  exact WhitneyPath.splice_lower u v t s t' ht

omit [ChartedSpace (Fin d → ℂ) X] in
/-- Above the real diameter the spliced disk is the second disk after the upper map. -/
theorem diskExtension_splice_upper {p : ℂ} (hp : p ∈ closedBall (0 : ℂ) 1) (h : 0 ≤ p.im) :
    diskExtension (WhitneyPath.splice u v hx hy hz).1 p = diskExtension v.1 (upperMap p) := by
  obtain ⟨t, s, t', ht, he, he'⟩ := exists_upper_time ⟨p, hp⟩ h
  rw [← he', diskExtension, dif_pos hp, diskExtension, dif_pos (WhitneyPath.strip (t', s)).2,
    ← he]
  exact WhitneyPath.splice_upper u v t s t' ht

end Disks

/-! ### Boundary angles -/

/-- The boundary angle on an interval inside another. -/
theorem isBoundaryAngle_mono {q : (Fin d → S) → X} {c : Fin d → Set S}
    {u : C(closedBall (0 : ℂ) 1, X)} {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {t₀ t₁ s₀ s₁ : ℝ}
    {ϑ : ℝ → ℝ} (h : IsBoundaryAngle q c u Ψ t₀ t₁ ϑ) (hs : Icc s₀ s₁ ⊆ Icc t₀ t₁) :
    IsBoundaryAngle q c u Ψ s₀ s₁ ϑ := by
  obtain ⟨hc, P, τ, D, hD⟩ := h
  exact ⟨hc.mono hs, P, τ, D, fun t ht => hD t (hs ht)⟩

/-- A boundary angle of a disk that is, along an arc, another disk after doubling the angle, in
the trivialisation of that disk turned by a constant. -/
theorem isBoundaryAngle_double {q : (Fin d → S) → X} {c : Fin d → Set S}
    {u w : C(closedBall (0 : ℂ) 1, X)} {Ψ Ψ' : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    {t₀ t₁ s₀ s₁ e κ : ℝ} {ϑ : ℝ → ℝ} {C : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hC : C.det ≠ 0) (hκ : C.det ^ 2 = (‖C.det‖ ^ 2 : ℝ) * Complex.exp (κ * I))
    (h : IsBoundaryAngle q c u Ψ t₀ t₁ ϑ)
    (hmaps : ∀ t ∈ Icc s₀ s₁, 2 * t + e ∈ Icc t₀ t₁)
    (hw : ∀ t ∈ Icc s₀ s₁, diskExtension w (Complex.exp (t * I)) =
      diskExtension u (Complex.exp ((2 * t + e : ℝ) * I)))
    (hΨ : ∀ t ∈ Icc s₀ s₁, Ψ' (Complex.exp (t * I)) =
      C.comp (Ψ (Complex.exp ((2 * t + e : ℝ) * I)))) :
    IsBoundaryAngle q c w Ψ' s₀ s₁ fun t => ϑ (2 * t + e) + κ := by
  obtain ⟨hc, P, τ, D, hD⟩ := h
  refine ⟨(hc.comp (by fun_prop) hmaps).add continuousOn_const, fun t => P (2 * t + e),
    fun t => τ (2 * t + e), fun t => C.det * D (2 * t + e), fun t ht => ?_⟩
  obtain ⟨hP, hτ, hdet, hD0, hsq⟩ := hD _ (hmaps t ht)
  refine ⟨hP.trans (hw t ht).symm, hτ, ?_, mul_ne_zero hC hD0, ?_⟩
  · beta_reduce
    rw [hΨ t ht]
    set V : Fin d → Fin d → ℂ := fun k =>
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q (P (2 * t + e))
        (Pi.single k (τ (2 * t + e) k)) with hV
    have hD' : D (2 * t + e) = (Ψ (Complex.exp ((2 * t + e : ℝ) * I))).det *
        (Matrix.of fun i k : Fin d => V k i).det :=
      hdet.trans (MaslovUnique.det_of_apply _ V)
    refine Eq.trans ?_ (MaslovUnique.det_of_apply
      (C.comp (Ψ (Complex.exp ((2 * t + e : ℝ) * I)))) V).symm
    rw [hD', ← mul_assoc]
    congr 1
    exact (LinearMap.det_comp _ _).symm
  · beta_reduce
    rw [mul_pow, hκ, hsq, norm_mul, mul_pow, ofReal_mul, ofReal_add, add_mul, Complex.exp_add]
    ring

open Classical in
/-- Boundary angles on two adjacent arcs give one on their union, whose increase is the sum of
the increases. -/
theorem exists_isBoundaryAngle_union {q : (Fin d → S) → X}
    (hq : ∀ p p' : Fin d → S, q p = q p' → ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    {c : Fin d → Set S} (hc : Pairwise (Function.onFun Disjoint c))
    (htc : ∀ k p τ τ', IsTangentVector (c k) p τ → IsTangentVector (c k) p τ' → τ ≠ 0 →
      ∃ r : ℝ, τ' = r * τ)
    {w : C(closedBall (0 : ℂ) 1, X)} {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {t₀ t₁ t₂ : ℝ}
    (h01 : t₀ ≤ t₁) (h12 : t₁ ≤ t₂) {ϑ₁ ϑ₂ : ℝ → ℝ}
    (h₁ : IsBoundaryAngle q c w Ψ t₀ t₁ ϑ₁) (h₂ : IsBoundaryAngle q c w Ψ t₁ t₂ ϑ₂)
    (hΨ : (Ψ (Complex.exp (t₁ * I))).det ≠ 0) :
    ∃ ϑ, IsBoundaryAngle q c w Ψ t₀ t₂ ϑ ∧
      ϑ t₂ - ϑ t₀ = (ϑ₁ t₁ - ϑ₁ t₀) + (ϑ₂ t₂ - ϑ₂ t₁) := by
  have hshift : Complex.exp ((ϑ₁ t₁ - ϑ₂ t₁ : ℝ) * I) = 1 := by
    rw [MaslovUnique.exp_sub_eq_of_isBoundaryAngle hq hc htc
      (isBoundaryAngle_mono h₂ (Icc_subset_Icc le_rfl h12))
      (isBoundaryAngle_mono h₁ (Icc_subset_Icc h01 le_rfl))
      (t := t₁) ⟨le_rfl, le_rfl⟩, div_self hΨ]
    simp
  set ϑ : ℝ → ℝ := fun t => if t ≤ t₁ then ϑ₁ t else ϑ₂ t + (ϑ₁ t₁ - ϑ₂ t₁) with hϑ
  have e1 : ∀ t ∈ Icc t₀ t₁, ϑ t = ϑ₁ t := fun t ht => by simp [hϑ, ht.2]
  have e2 : ∀ t ∈ Icc t₁ t₂, ϑ t = ϑ₂ t + (ϑ₁ t₁ - ϑ₂ t₁) := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp [hϑ]
    · simp [hϑ, not_le.2 hlt]
  obtain ⟨hc₁, P₁, τ₁, D₁, hD₁⟩ := h₁
  obtain ⟨hc₂, P₂, τ₂, D₂, hD₂⟩ := h₂
  have hall : ∀ t, ∃ (p : Fin d → S) (τ : Fin d → ℂ) (D : ℂ), t ∈ Icc t₀ t₂ →
      q p = diskExtension w (Complex.exp (t * I)) ∧
      (∀ k, p k ∈ c k ∧ IsTangentVector (c k) (p k) (τ k)) ∧
      D = (Matrix.of fun i k : Fin d => Ψ (Complex.exp (t * I))
        (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q p
          (Pi.single k (τ k))) i).det ∧
      D ≠ 0 ∧ D ^ 2 = (‖D‖ ^ 2 : ℝ) * Complex.exp (ϑ t * I) := fun t => by
    by_cases htt : t ≤ t₁
    · exact ⟨P₁ t, τ₁ t, D₁ t, fun ht => by rw [e1 t ⟨ht.1, htt⟩]; exact hD₁ t ⟨ht.1, htt⟩⟩
    · refine ⟨P₂ t, τ₂ t, D₂ t, fun ht => ?_⟩
      have ht' : t ∈ Icc t₁ t₂ := ⟨(not_le.1 htt).le, ht.2⟩
      rw [e2 t ht', ofReal_add, add_mul, Complex.exp_add, hshift, mul_one]
      exact hD₂ t ht'
  choose P τ D hD using hall
  refine ⟨ϑ, ⟨?_, P, τ, D, hD⟩, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc h01 h12]
    exact (hc₁.congr e1).union_of_isClosed ((hc₂.add continuousOn_const).congr e2)
      isClosed_Icc isClosed_Icc
  · rw [e1 t₀ ⟨le_rfl, h01⟩, e2 t₂ ⟨h12, le_rfl⟩]
    ring

/-! ### The spliced disk -/

/-- An angle of the square of a complex number. -/
theorem exists_angle_sq (δ : ℂ) :
    ∃ κ : ℝ, δ ^ 2 = (‖δ‖ ^ 2 : ℝ) * Complex.exp (κ * I) := by
  refine ⟨2 * Complex.arg δ, ?_⟩
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I δ]
  rw [mul_pow, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

open Classical in
/-- Two trivialisations, the second turned by a constant so that they agree at the common
corner, give one of the spliced disk. -/
theorem exists_trivialization_splice {Tα Tβ : Set X} {x y z : X} (hx : x ∈ Tα ∩ Tβ)
    (hy : y ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ)
    (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u})
    (v : {v : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ y z v})
    {Ψ₁ Ψ₂ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (h₁ : IsTrivialization u.1 Ψ₁)
    (h₂ : IsTrivialization v.1 Ψ₂) :
    ∃ (C : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)),
      C.det ≠ 0 ∧ IsTrivialization (WhitneyPath.splice u v hx hy hz).1 Ψ ∧
      (∀ p : ℂ, p.im ≤ 0 → Ψ p = Ψ₁ (lowerMap p)) ∧
      ∀ p : ℂ, 0 ≤ p.im → Ψ p = C.comp (Ψ₂ (upperMap p)) := by
  have hI : I ∈ closedBall (0 : ℂ) 1 := by simp
  have hnI : -I ∈ closedBall (0 : ℂ) 1 := by simp
  obtain ⟨Φ, hΦ⟩ := (h₂ _ hnI).1
  set C := (Ψ₁ I).comp Φ with hC
  have hΦ0 : Φ.det ≠ 0 := fun h => by
    have h1 : (Φ.comp (Ψ₂ (-I))).det = 1 := by rw [hΦ]; exact LinearMap.det_id
    rw [show (Φ.comp (Ψ₂ (-I))).det = Φ.det * (Ψ₂ (-I)).det from LinearMap.det_comp _ _, h,
      zero_mul] at h1
    exact zero_ne_one h1
  have hC0 : C.det ≠ 0 := by
    rw [show C.det = (Ψ₁ I).det * Φ.det from LinearMap.det_comp _ _]
    exact mul_ne_zero (MaslovUnique.det_ne_zero h₁ hI) hΦ0
  set Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := fun p =>
    if p.im ≤ 0 then Ψ₁ (lowerMap p) else C.comp (Ψ₂ (upperMap p)) with hΨ
  have el : ∀ p : ℂ, p.im ≤ 0 → Ψ p = Ψ₁ (lowerMap p) := fun p hp => by simp [hΨ, hp]
  have eu : ∀ p : ℂ, 0 ≤ p.im → Ψ p = C.comp (Ψ₂ (upperMap p)) := fun p hp => by
    rcases eq_or_lt_of_le hp with h | h
    · rw [el p h.symm.le, lowerMap_of_im_eq_zero h.symm, upperMap_of_im_eq_zero h.symm, hC,
        ContinuousLinearMap.comp_assoc, hΦ, ContinuousLinearMap.comp_id]
    · simp [hΨ, not_le.2 h]
  refine ⟨C, Ψ, hC0, fun z₀ hz₀ => ⟨?_, ?_⟩, el, eu⟩
  · have hd : (Ψ z₀).det ≠ 0 := by
      rcases le_total z₀.im 0 with h | h
      · rw [el z₀ h]
        exact MaslovUnique.det_ne_zero h₁ (lowerMap_mem hz₀ h)
      · rw [eu z₀ h, show (C.comp (Ψ₂ (upperMap z₀))).det = C.det * (Ψ₂ (upperMap z₀)).det from
          LinearMap.det_comp _ _]
        exact mul_ne_zero hC0 (MaslovUnique.det_ne_zero h₂ (upperMap_mem hz₀ h))
    let e := LinearMap.equivOfDetNeZero (Ψ z₀).toLinearMap hd
    exact ⟨LinearMap.toContinuousLinearMap e.symm.toLinearMap,
      ContinuousLinearMap.ext fun v => e.symm_apply_apply v⟩
  · set L : Set ℂ := closedBall 0 1 ∩ {p | p.im ≤ 0} with hL
    set U : Set ℂ := closedBall 0 1 ∩ {p | 0 ≤ p.im} with hU
    have hLU : closedBall (0 : ℂ) 1 = L ∪ U := by
      ext p
      simp only [hL, hU, mem_union, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h => (le_total p.im 0).imp (⟨h, ·⟩) (⟨h, ·⟩), fun h => h.elim And.left And.left⟩
    set Mf : X → X → ((Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) := fun x₀ x =>
      mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (chartAt (Fin d → ℂ) x₀).symm
        (chartAt (Fin d → ℂ) x₀ x)
    refine (ContinuousWithinAt.union (s := L) (t := U) ?_ ?_).mono hLU.subset
    · by_cases h : z₀.im ≤ 0
      · have hc := ((h₁ _ (lowerMap_mem hz₀ h)).2).comp (f := lowerMap) (s := L)
          continuous_lowerMap.continuousWithinAt fun p hp => lowerMap_mem hp.1 hp.2
        rw [← diskExtension_splice_lower hx hy hz u v hz₀ h] at hc
        refine hc.congr (fun p hp => ?_) ?_
        · simp only [Function.comp_apply, el p hp.2]
          exact congrArg (fun ζ => (Ψ₁ (lowerMap p)).comp (Mf _ ζ))
            (diskExtension_splice_lower hx hy hz u v hp.1 hp.2)
        · simp only [Function.comp_apply, el z₀ h]
          exact congrArg (fun ζ => (Ψ₁ (lowerMap z₀)).comp (Mf _ ζ))
            (diskExtension_splice_lower hx hy hz u v hz₀ h)
      · exact continuousWithinAt_of_notMem_closure fun hcl =>
          h (((isClosed_closedBall.inter (isClosed_le Complex.continuous_im
            continuous_const)).closure_subset hcl).2)
    · by_cases h : 0 ≤ z₀.im
      · have hc := ((h₂ _ (upperMap_mem hz₀ h)).2).comp (f := upperMap) (s := U)
          continuous_upperMap.continuousWithinAt fun p hp => upperMap_mem hp.1 hp.2
        rw [← diskExtension_splice_upper hx hy hz u v hz₀ h] at hc
        refine (ContinuousWithinAt.clm_comp (continuousWithinAt_const (b := C)) hc).congr
          (fun p hp => ?_) ?_
        · simp only [Function.comp_apply, eu p hp.2]
          exact (ContinuousLinearMap.comp_assoc C (Ψ₂ (upperMap p)) _).trans (congrArg
            (fun ζ => C.comp ((Ψ₂ (upperMap p)).comp (Mf _ ζ)))
            (diskExtension_splice_upper hx hy hz u v hp.1 hp.2))
        · simp only [Function.comp_apply, eu z₀ h]
          exact (ContinuousLinearMap.comp_assoc C (Ψ₂ (upperMap z₀)) _).trans (congrArg
            (fun ζ => C.comp ((Ψ₂ (upperMap z₀)).comp (Mf _ ζ)))
            (diskExtension_splice_upper hx hy hz u v hz₀ h))
      · exact continuousWithinAt_of_notMem_closure fun hcl =>
          h (((isClosed_closedBall.inter (isClosed_le continuous_const
            Complex.continuous_im)).closure_subset hcl).2)

section Splice

variable {q : (Fin d → S) → X} {a b : Fin d → Set S}
  (hq : ∀ p p' : Fin d → S, q p = q p' → ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
  (ha : Pairwise (Function.onFun Disjoint a)) (hb : Pairwise (Function.onFun Disjoint b))
  (hta : ∀ k p τ τ', IsTangentVector (a k) p τ → IsTangentVector (a k) p τ' → τ ≠ 0 →
    ∃ r : ℝ, τ' = r * τ)
  (htb : ∀ p τ τ', IsTangentVector (⋃ j, b j) p τ → IsTangentVector (⋃ j, b j) p τ' → τ ≠ 0 →
    ∃ r : ℝ, τ' = r * τ)
  (htr : ∀ k p τ τ', IsTangentVector (a k) p τ → IsTangentVector (⋃ j, b j) p τ' → τ ≠ 0 →
    τ' ≠ 0 → (τ' / τ).im ≠ 0)

include hq ha hb hta htb htr in
/-- **The Maslov index of a spliced disk is the sum of the indices of the two disks.** -/
theorem hasMaslovIndex_splice {x y z : X} (hx : x ∈ torus.model q a ∩ torus.model q b)
    (hy : y ∈ torus.model q a ∩ torus.model q b) (hz : z ∈ torus.model q a ∩ torus.model q b)
    (u : {u : C(closedBall (0 : ℂ) 1, X) //
      IsWhitneyDisk (torus.model q a) (torus.model q b) x y u})
    (v : {v : C(closedBall (0 : ℂ) 1, X) //
      IsWhitneyDisk (torus.model q a) (torus.model q b) y z v})
    {μ ν : ℤ} (hμ : HasMaslovIndex q a b x y u.1 μ) (hν : HasMaslovIndex q a b y z v.1 ν) :
    HasMaslovIndex q a b x z (WhitneyPath.splice u v hx hy hz).1 (μ + ν) := by
  obtain ⟨Ψ₁, α₁, β₁, Θx, Θy, hΨ₁, hα₁, hβ₁, hΘx, hΘy, hμ⟩ := hμ
  obtain ⟨Ψ₂, α₂, β₂, Θy', Θz, hΨ₂, hα₂, hβ₂, hΘy', hΘz, hν⟩ := hν
  obtain rfl : Θy = Θy' := MaslovUnique.isCornerAngle_unique hq ha hta htb htr hΘy hΘy'
  obtain ⟨C, Ψ, hC, hΨ, el, eu⟩ := exists_trivialization_splice hx hy hz u v hΨ₁ hΨ₂
  set w := (WhitneyPath.splice u v hx hy hz).1
  obtain ⟨κ, hκ⟩ := exists_angle_sq C.det
  have hid : (ContinuousLinearMap.id ℂ (Fin d → ℂ)).det = 1 := LinearMap.det_id
  have hκ0 : (ContinuousLinearMap.id ℂ (Fin d → ℂ)).det ^ 2 =
      (‖(ContinuousLinearMap.id ℂ (Fin d → ℂ)).det‖ ^ 2 : ℝ) * Complex.exp ((0 : ℝ) * I) := by
    simp [hid]
  have hmem : ∀ t : ℝ, Complex.exp (t * I) ∈ closedBall (0 : ℂ) 1 := fun t => by
    simp [Complex.norm_exp_ofReal_mul_I]
  have hdet : ∀ t : ℝ, (Ψ (Complex.exp (t * I))).det ≠ 0 := fun t =>
    MaslovUnique.det_ne_zero hΨ (hmem t)
  have hπ := Real.pi_pos
  have him : ∀ t : ℝ, (Complex.exp (t * I)).im = Real.sin t := Complex.exp_ofReal_mul_I_im
  have sinl : ∀ t ∈ Icc (-(π / 2)) (0 : ℝ), (Complex.exp (t * I)).im ≤ 0 := fun t ht => by
    rw [him]; exact Real.sin_nonpos_of_nonpos_of_neg_pi_le ht.2 (by linarith [ht.1])
  have sinl' : ∀ t ∈ Icc π (3 * π / 2), (Complex.exp (t * I)).im ≤ 0 := fun t ht => by
    rw [him, ← neg_neg (Real.sin t), ← Real.sin_sub_pi]
    exact neg_nonpos.2 (Real.sin_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have sinu : ∀ t ∈ Icc (0 : ℝ) (π / 2), 0 ≤ (Complex.exp (t * I)).im := fun t ht => by
    rw [him]; exact Real.sin_nonneg_of_mem_Icc ⟨ht.1, by linarith [ht.2]⟩
  have sinu' : ∀ t ∈ Icc (π / 2) π, 0 ≤ (Complex.exp (t * I)).im := fun t ht => by
    rw [him]; exact Real.sin_nonneg_of_mem_Icc ⟨by linarith [ht.1], ht.2⟩
  have htwo : ∀ t e : ℝ, Complex.exp (((2 * t + e) + 2 * π : ℝ) * I) =
      Complex.exp ((2 * t + e : ℝ) * I) := fun t e => by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  -- the four quarters
  have hA₁ : IsBoundaryAngle q a w Ψ (-(π / 2)) 0 fun t => α₁ (2 * t + π / 2) + 0 :=
    isBoundaryAngle_double (C := ContinuousLinearMap.id ℂ _) (by simp [hid]) hκ0 hα₁
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun t ht => by
        rw [diskExtension_splice_lower hx hy hz u v (hmem t) (sinl t ht), lowerMap_exp])
      fun t ht => by rw [el _ (sinl t ht), lowerMap_exp, ContinuousLinearMap.id_comp]
  have hA₂ : IsBoundaryAngle q a w Ψ 0 (π / 2) fun t => α₂ (2 * t + -(π / 2)) + κ :=
    isBoundaryAngle_double hC hκ hα₂
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun t ht => by
        rw [diskExtension_splice_upper hx hy hz u v (hmem t) (sinu t ht), upperMap_exp,
          sub_eq_add_neg])
      fun t ht => by rw [eu _ (sinu t ht), upperMap_exp, sub_eq_add_neg]
  have hB₂ : IsBoundaryAngle q b w Ψ (π / 2) π fun t => β₂ (2 * t + -(π / 2)) + κ :=
    isBoundaryAngle_double hC hκ hβ₂
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun t ht => by
        rw [diskExtension_splice_upper hx hy hz u v (hmem t) (sinu' t ht), upperMap_exp,
          sub_eq_add_neg])
      fun t ht => by rw [eu _ (sinu' t ht), upperMap_exp, sub_eq_add_neg]
  have hB₁ : IsBoundaryAngle q b w Ψ π (3 * π / 2) fun t => β₁ (2 * t + -(3 * π / 2)) + 0 :=
    isBoundaryAngle_double (C := ContinuousLinearMap.id ℂ _) (by simp [hid]) hκ0 hβ₁
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun t ht => by
        rw [diskExtension_splice_lower hx hy hz u v (hmem t) (sinl' t ht), lowerMap_exp,
          ← htwo t (-(3 * π / 2))]
        ring_nf)
      fun t ht => by
        rw [el _ (sinl' t ht), lowerMap_exp, ContinuousLinearMap.id_comp,
          ← htwo t (-(3 * π / 2))]
        ring_nf
  have htb' : ∀ k p τ τ', IsTangentVector (b k) p τ → IsTangentVector (b k) p τ' → τ ≠ 0 →
      ∃ r : ℝ, τ' = r * τ := fun k p τ τ' h1 h2 h0 =>
    htb p τ τ' (MaslovUnique.isTangentVector_of_subset (Set.subset_iUnion b k) h1)
      (MaslovUnique.isTangentVector_of_subset (Set.subset_iUnion b k) h2) h0
  obtain ⟨ϑa, hϑa, ha'⟩ := exists_isBoundaryAngle_union hq ha hta (by linarith) (by linarith)
    hA₁ hA₂ (hdet 0)
  obtain ⟨ϑb, hϑb, hb'⟩ := exists_isBoundaryAngle_union hq hb htb' (by linarith) (by linarith)
    hB₂ hB₁ (hdet π)
  refine ⟨Ψ, ϑa, ϑb, Θx, Θz, hΨ, hϑa, hϑb, hΘx, hΘz, ?_⟩
  ring_nf at ha' hb' hμ hν ⊢
  push_cast
  linarith

include hq ha hb hta htb htr in
/-- The Maslov index adds when classes are composed as paths of arcs. -/
theorem hasClassMaslovIndex_trans {x y z : X} (hx : x ∈ torus.model q a ∩ torus.model q b)
    (hy : y ∈ torus.model q a ∩ torus.model q b) (hz : z ∈ torus.model q a ∩ torus.model q b)
    {φ : WhitneyClass (torus.model q a) (torus.model q b) x y}
    {ψ : WhitneyClass (torus.model q a) (torus.model q b) y z}
    {μ ν : ℤ} (hμ : HasClassMaslovIndex q a b φ μ) (hν : HasClassMaslovIndex q a b ψ ν) :
    HasClassMaslovIndex q a b ((WhitneyPath.classEquiv hx hz).symm
      ((WhitneyPath.classEquiv hx hy φ).trans (WhitneyPath.classEquiv hy hz ψ))) (μ + ν) := by
  obtain ⟨u, hu, rfl, hμ⟩ := hμ
  obtain ⟨v, hv, rfl, hν⟩ := hν
  exact ⟨_, (WhitneyPath.splice ⟨u, hu⟩ ⟨v, hv⟩ hx hy hz).2,
    ((Equiv.symm_apply_eq _).2 (WhitneyPath.classEquiv_splice _ _).symm).symm,
    hasMaslovIndex_splice hq ha hb hta htb htr hx hy hz ⟨u, hu⟩ ⟨v, hv⟩ hμ hν⟩

end Splice

section Crossing

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Circle → S} (ha : CurveFamily.IsCurveFamily a)
  (hb : CurveFamily.IsCurveFamily b) (hab : CurveFamily.Crosses a b)
  {x y z : SymmetricProductSpace S d}
  (hx : x ∈ torus (fun k => range (a k)) ∩ torus fun k => range (b k))
  (hy : y ∈ torus (fun k => range (a k)) ∩ torus fun k => range (b k))
  (hz : z ∈ torus (fun k => range (a k)) ∩ torus fun k => range (b k))

include ha hb hab in
/-- In the symmetric product of a Riemann surface, for two crossing families of curves, every
Maslov index of a composite class is the sum of the indices of its two parts. -/
theorem maslovIndex_trans
    {φ : WhitneyClass (torus fun k => range (a k)) (torus fun k => range (b k)) x y}
    {ψ : WhitneyClass (torus fun k => range (a k)) (torus fun k => range (b k)) y z}
    {μ ν ρ : ℤ} (hμ : IsMaslovIndex (fun k => range (a k)) (fun k => range (b k)) φ μ)
    (hν : IsMaslovIndex (fun k => range (a k)) (fun k => range (b k)) ψ ν)
    (hρ : IsMaslovIndex (fun k => range (a k)) (fun k => range (b k))
      ((WhitneyPath.classEquiv hx hz).symm
        ((WhitneyPath.classEquiv hx hy φ).trans (WhitneyPath.classEquiv hy hz ψ))) ρ) :
    ρ = μ + ν := by
  obtain ⟨hta, htb, htr⟩ := ClassMaslov.tangentLines ha hb hab
  exact (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab _).unique hρ
    (hasClassMaslovIndex_trans (fun p p' => (SymmetricProductSpace.mk_eq_mk_iff p p').1)
      ha.disjoint hb.disjoint hta htb htr hx hy hz hμ hν)

include ha hb hab in
/-- The constant class has Maslov index zero. -/
theorem maslovIndex_refl : IsMaslovIndex (fun k => range (a k)) (fun k => range (b k))
    ((WhitneyPath.classEquiv hx hx).symm (Path.Homotopic.Quotient.refl _)) 0 := by
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab
    ((WhitneyPath.classEquiv hx hx).symm (Path.Homotopic.Quotient.refl _))
  have h := maslovIndex_trans ha hb hab hx hx hx hμ hμ (ρ := μ) (by
    rw [Equiv.apply_symm_apply, Path.Homotopic.Quotient.refl_trans]
    exact hμ)
  obtain rfl : μ = 0 := by linarith
  exact hμ

include ha hb hab in
/-- The reversed class has the opposite Maslov index. -/
theorem maslovIndex_symm
    {φ : WhitneyClass (torus fun k => range (a k)) (torus fun k => range (b k)) x y} {μ : ℤ}
    (hμ : IsMaslovIndex (fun k => range (a k)) (fun k => range (b k)) φ μ) :
    IsMaslovIndex (fun k => range (a k)) (fun k => range (b k))
      ((WhitneyPath.classEquiv hy hx).symm (WhitneyPath.classEquiv hx hy φ).symm) (-μ) := by
  obtain ⟨ν, hν, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab
    ((WhitneyPath.classEquiv hy hx).symm (WhitneyPath.classEquiv hx hy φ).symm)
  have h := maslovIndex_trans ha hb hab hx hy hx hμ hν (ρ := 0) (by
    rw [Equiv.apply_symm_apply, Path.Homotopic.Quotient.trans_symm]
    exact maslovIndex_refl ha hb hab hx)
  obtain rfl : ν = -μ := by linarith
  exact hν

end Crossing

end MaslovSplice

end FloerAnalysis
