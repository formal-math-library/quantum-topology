/-
A smooth pair of pants across the neck of a sewing of a band and a torus.
-/
import Canon.Lemmas.FloerAnalysis.Stab.HoleDiffeo
import Canon.Manifold3.Handlebody
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The pair of pants across the neck of a stabilisation

A band about a circle is read in `W = exp (-i ζ)`, the circle being `‖W‖ = 1`, and the torus
summand in `V = exp (-i u)`.  The two are sewn about `W = 1` and `V = 1` by
`V * (b - a * W) = a - b * W`, with `a = 1 + κ` and `b = 1 - κ` for a small `κ > 0`, which is
`η(W) * η(V) = -κ` for `η(W) = (1 - W) / (1 + W)`.  The half band `exp (-1/2) ≤ ‖W‖ ≤ 1` and the
half torus `1 ≤ ‖V‖ ≤ exp π` together are then a smoothly embedded pair of pants, the part
`exp (-1/2) ≤ ‖W‖ ≤ 1` outside a small round disc of the plane of `W`.

In the invariance of Floer homology under stabilisation this is the handleslide that takes a
circle through the point of the connected sum to one side of it.

## Main results

* `FloerAnalysis.PantsModel.transition`: the change of coordinates from `W` to `V`.
* `FloerAnalysis.PantsModel.exists_pants`: the pair of pants.
-/

open Set Metric
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FloerAnalysis.PantsModel

variable {κ r q : ℝ}

/-- The change of coordinates from the band to the torus, `W ↦ (a - b W) / (b - a W)`. -/
def transition (κ : ℝ) (W : ℂ) : ℂ := ((1 + κ) - (1 - κ) * W) / ((1 - κ) - (1 + κ) * W)

/-- The part of the band outside the neck. -/
def bandSide (r : ℝ) : Set ℂ :=
  {W | Real.exp (-1) < ‖W‖ ∧ ‖W‖ < Real.exp 1 ∧ r * ‖1 + W‖ < ‖1 - W‖}

/-- The part of the torus outside the neck. -/
def torusSide (q : ℝ) : Set ℂ :=
  {V | Real.exp (-1) < ‖V‖ ∧ ‖V‖ < Real.exp (Real.pi + 1) ∧ q * ‖1 + V‖ < ‖1 - V‖}

/-- The torus side read in the coordinate of the band. -/
def torusInBand (κ q : ℝ) : Set ℂ :=
  {W | (1 - κ : ℂ) - (1 + κ) * W ≠ 0 ∧ transition κ W ∈ torusSide q}

/-- The band side is open. -/
theorem isOpen_bandSide (r : ℝ) : IsOpen (bandSide r) :=
  (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt (continuous_const.mul (continuous_const.add continuous_id).norm)
      (continuous_const.sub continuous_id).norm))

/-- The torus side is open. -/
theorem isOpen_torusSide (q : ℝ) : IsOpen (torusSide q) :=
  (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt (continuous_const.mul (continuous_const.add continuous_id).norm)
      (continuous_const.sub continuous_id).norm))

/-- The transition is continuous off its pole. -/
theorem continuousOn_transition (κ : ℝ) :
    ContinuousOn (transition κ) {W | (1 - κ : ℂ) - (1 + κ) * W ≠ 0} :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun _ h => h

/-- The torus side read in the band is open. -/
theorem isOpen_torusInBand (κ q : ℝ) : IsOpen (torusInBand κ q) :=
  (continuousOn_transition κ).isOpen_inter_preimage (isOpen_ne_fun (by fun_prop) (by fun_prop))
    (isOpen_torusSide q)

/-- The transition is an involution. -/
theorem transition_transition (hκ : 0 < κ) {W : ℂ}
    (h : (1 - κ : ℂ) - (1 + κ) * W ≠ 0) :
    (1 - κ : ℂ) - (1 + κ) * transition κ W ≠ 0 ∧ transition κ (transition κ W) = W := by
  have hd : (1 - κ : ℂ) - (1 + κ) * transition κ W =
      -(4 * κ) / ((1 - κ) - (1 + κ) * W) := by
    rw [transition, eq_div_iff h, sub_mul, mul_assoc, div_mul_cancel₀ _ h]
    ring
  have hne : -(4 * (κ : ℂ)) / ((1 - κ) - (1 + κ) * W) ≠ 0 :=
    div_ne_zero (neg_ne_zero.2 (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0)
      (Complex.ofReal_ne_zero.2 hκ.ne'))) h
  refine ⟨hd ▸ hne, ?_⟩
  rw [show transition κ (transition κ W) = ((1 + κ) - (1 - κ) * transition κ W) /
    ((1 - κ) - (1 + κ) * transition κ W) from rfl, hd, div_eq_iff hne, transition]
  field_simp
  ring

/-- The sums with one of a number and of its transition. -/
theorem one_sub_transition {W : ℂ} (h : (1 - κ : ℂ) - (1 + κ) * W ≠ 0) :
    1 - transition κ W = -(2 * κ) * (1 + W) / ((1 - κ) - (1 + κ) * W) ∧
      1 + transition κ W = 2 * (1 - W) / ((1 - κ) - (1 + κ) * W) := by
  refine ⟨?_, ?_⟩ <;> rw [transition, eq_div_iff h] <;>
    [rw [sub_mul]; rw [add_mul]] <;> rw [one_mul, div_mul_cancel₀ _ h] <;> ring

/-- The neck condition on the torus, read in the band. -/
theorem neck_transition_iff (hκ : 0 < κ) {W : ℂ} (h : (1 - κ : ℂ) - (1 + κ) * W ≠ 0) :
    q * ‖1 + transition κ W‖ < ‖1 - transition κ W‖ ↔ q * ‖1 - W‖ < κ * ‖1 + W‖ := by
  obtain ⟨h1, h2⟩ := one_sub_transition h
  rw [h1, h2, norm_div, norm_div, ← mul_div_assoc, div_lt_div_iff_of_pos_right (norm_pos_iff.2 h),
    norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ.le,
    Complex.norm_ofNat]
  constructor <;> intro h <;> linarith

/-- The circle `‖W‖ = 1` and the sign of its complement, in terms of the transition. -/
theorem sq_sub_sq_transition (κ : ℝ) (W : ℂ) :
    ‖(1 + κ : ℂ) - (1 - κ) * W‖ ^ 2 - ‖(1 - κ : ℂ) - (1 + κ) * W‖ ^ 2 =
      4 * κ * (1 - ‖W‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The centre of the disc that the transition sends outside `‖V‖ ≤ t`. -/
def holeCentre (κ t : ℝ) : ℝ :=
  (1 + κ) * (1 - κ) * (t ^ 2 - 1) / (t ^ 2 * (1 + κ) ^ 2 - (1 - κ) ^ 2)

/-- The radius of this disc. -/
def holeRadius (κ t : ℝ) : ℝ := 4 * κ * t / (t ^ 2 * (1 + κ) ^ 2 - (1 - κ) ^ 2)

variable {t : ℝ}

/-- The denominator of the centre and the radius is positive. -/
theorem holeDenom_pos (hκ : 0 < κ) (hκ' : κ < 1) (ht : 1 < t) :
    0 < t ^ 2 * (1 + κ) ^ 2 - (1 - κ) ^ 2 := by
  nlinarith [mul_pos (sub_pos.2 ht) (by positivity : (0 : ℝ) < (1 + κ) ^ 2)]

/-- The level `t` of the transition is a round circle. -/
theorem sq_transition_level (hκ : 0 < κ) (hκ' : κ < 1) (ht : 1 < t) (W : ℂ) :
    t ^ 2 * ‖(1 - κ : ℂ) - (1 + κ) * W‖ ^ 2 - ‖(1 + κ : ℂ) - (1 - κ) * W‖ ^ 2 =
      (t ^ 2 * (1 + κ) ^ 2 - (1 - κ) ^ 2) *
        (‖W - holeCentre κ t‖ ^ 2 - holeRadius κ t ^ 2) := by
  have h := (holeDenom_pos hκ hκ' ht).ne'
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im, holeCentre, holeRadius]
  field_simp
  ring

/-- The disc lies between the inner circle of the band and the circle `‖W‖ = 1`. -/
theorem hole_bounds (hκ : 0 < κ) (hκ' : κ ≤ 1 / 20) (ht : 8 ≤ t) :
    0 < holeRadius κ t ∧ 2 / 3 < holeCentre κ t - holeRadius κ t ∧
      holeCentre κ t + holeRadius κ t < 1 := by
  have hD := holeDenom_pos hκ (by linarith) (by linarith : 1 < t)
  refine ⟨div_pos (by positivity) hD, ?_, ?_⟩
  · rw [holeCentre, holeRadius, ← sub_div, lt_div_iff₀ hD]
    nlinarith [mul_pos hκ (by positivity : (0 : ℝ) < t), sq_nonneg κ,
      mul_le_mul_of_nonneg_left hκ' (sq_nonneg t),
      mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ t)]
  · rw [holeCentre, holeRadius, ← add_div, div_lt_one hD]
    nlinarith [mul_pos hκ (mul_pos (by linarith : 0 < t) (by linarith : 0 < t - 1)),
      mul_pos (mul_pos hκ hκ) (by positivity : (0 : ℝ) < t ^ 2)]

/-- Numerical bounds on the two radii. -/
theorem exp_bounds : Real.exp (-1) < Real.exp (-(1 / 2)) ∧ Real.exp (-(1 / 2)) ≤ 2 / 3 ∧
    1 / 3 ≤ Real.exp (-(1 / 2)) ∧ Real.exp (-1) < 1 ∧ 1 < Real.exp 1 ∧
    8 ≤ Real.exp Real.pi ∧ Real.exp Real.pi < Real.exp (Real.pi + 1) := by
  refine ⟨Real.exp_lt_exp.2 (by norm_num), ?_, ?_, Real.exp_lt_one_iff.2 (by norm_num),
    Real.one_lt_exp_iff.2 one_pos, ?_, Real.exp_lt_exp.2 (by linarith)⟩
  · have h := Real.add_one_le_exp (1 / 2 : ℝ)
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  · have h := Real.add_one_le_exp (-(1 / 2) : ℝ)
    linarith
  · have h := Real.quadratic_le_exp_of_nonneg Real.pi_pos.le
    nlinarith [Real.pi_gt_d2]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- **The pair of pants across the neck.**  Let `Γ` on the band side and `T` on the torus side
be smooth injective immersions into a surface whose values agree exactly along the transition.
Then the half band and the half torus form a smoothly embedded pair of pants: the images of the
three boundary circles are the circle through the neck, the inner circle of the band and the far
circle of the torus. -/
theorem exists_pants {Γ T : ℂ → X} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 20) (hr : 0 < r) (hr' : r < 1 / 5)
    (hq : 0 < q) (hq' : q < 1 / 2) (hqr : r * q < κ)
    (hΓ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Γ (bandSide r))
    (hΓd : ∀ W ∈ bandSide r, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Γ W))
    (hΓi : InjOn Γ (bandSide r))
    (hT : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ T (torusSide q))
    (hTd : ∀ V ∈ torusSide q, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) T V))
    (hTi : InjOn T (torusSide q))
    (hrel : ∀ W ∈ bandSide r, ∀ V ∈ torusSide q,
      Γ W = T V ↔ V * ((1 - κ) - (1 + κ) * W) = (1 + κ) - (1 - κ) * W) :
    ∃ (U : Set ℂ) (P : ℂ → X), IsOpen U ∧ Manifold3.discWithHoles 2 ⊆ U ∧ InjOn P U ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U ∧
      (∀ w ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P w)) ∧
      P '' Manifold3.discWithHoles 2 ⊆
        Γ '' {W ∈ bandSide r | Real.exp (-(1 / 2)) ≤ ‖W‖ ∧ ‖W‖ ≤ 1} ∪
          T '' {V ∈ torusSide q | 1 ≤ ‖V‖ ∧ ‖V‖ ≤ Real.exp Real.pi} ∧
      P '' sphere 0 3 = Γ '' {W ∈ bandSide r | ‖W‖ = 1} ∪ T '' {V ∈ torusSide q | ‖V‖ = 1} ∧
      P '' sphere 0 (1 / 4) = Γ '' {W | ‖W‖ = Real.exp (-(1 / 2))} ∧
      P '' sphere 1 (1 / 4) = T '' {V | ‖V‖ = Real.exp Real.pi} := by
  classical
  obtain ⟨he1, he2, he3, he4, he5, ht, he6⟩ := exp_bounds
  set τ := Real.exp Real.pi with hτ
  set ρ₀ := Real.exp (-(1 / 2)) with hρ₀
  obtain ⟨hρ, hinner, houter⟩ := hole_bounds hκ hκ' ht
  set c := holeCentre κ τ
  set ρ := holeRadius κ τ
  have hκ1 : κ < 1 := by linarith
  have hτ1 : 1 < τ := by linarith
  have hlevel : ∀ W : ℂ,
      τ ^ 2 * ‖(1 - κ : ℂ) - (1 + κ) * W‖ ^ 2 - ‖(1 + κ : ℂ) - (1 - κ) * W‖ ^ 2 =
        (τ ^ 2 * (1 + κ) ^ 2 - (1 - κ) ^ 2) * (‖W - c‖ ^ 2 - ρ ^ 2) :=
    sq_transition_level hκ hκ1 hτ1
  obtain ⟨H, hH, hH3, hH0, hH1⟩ := exists_holeDiffeo (R₀ := 3 * ρ₀) (c := 3 * c) (r := 3 * ρ)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  set h : ℂ → ℂ := fun w => (3 : ℝ)⁻¹ • H w with hh
  have hhc : ContDiff ℝ ∞ h := hH.contDiff.const_smul _
  have hh_inj : Function.Injective h := fun x y e =>
    H.injective (smul_right_injective ℂ (by norm_num : (3 : ℝ)⁻¹ ≠ 0) e)
  have hh_norm : ∀ w, ‖h w‖ = ‖H w‖ / 3 := fun w => by
    rw [hh]; dsimp only
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), inv_mul_eq_div]
  have hh_sub : ∀ w, ‖h w - c‖ = ‖H w - (3 * c : ℝ)‖ / 3 := fun w => by
    rw [hh, show (3 : ℝ)⁻¹ • H w - (c : ℂ) = (3 : ℝ)⁻¹ • (H w - (3 * c : ℝ)) by
      simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
      ring, norm_smul, Real.norm_of_nonneg (by norm_num), inv_mul_eq_div]
  have hout : ∀ W : ℂ, ρ ≤ ‖W - c‖ → (1 - κ : ℂ) - (1 + κ) * W ≠ 0 ∧ ‖transition κ W‖ ≤ τ := by
    intro W hW
    have hnum : 0 ≤ ‖(1 + κ : ℂ) - (1 - κ) * W‖ := norm_nonneg _
    have h2 := hlevel W
    have h3 : 0 ≤ (τ ^ 2 * (1 + κ) ^ 2 - (1 - κ) ^ 2) * (‖W - c‖ ^ 2 - ρ ^ 2) :=
      mul_nonneg (holeDenom_pos hκ hκ1 hτ1).le (by nlinarith)
    have hne : (1 - κ : ℂ) - (1 + κ) * W ≠ 0 := fun h0 => by
      have h4 := sq_sub_sq_transition κ W
      rw [h0, norm_zero] at h2 h4
      have h5 : W = (1 - κ : ℂ) / (1 + κ) := by
        rw [eq_div_iff (by norm_cast; positivity)]
        linear_combination -h0
      have h6 : ‖W‖ < 1 := by
        rw [h5, show ((1 - κ : ℂ) / (1 + κ)) = (((1 - κ) / (1 + κ) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
          div_lt_one (by linarith)]
        linarith
      have h7 : 0 < 4 * κ * (1 - ‖W‖ ^ 2) :=
        mul_pos (by linarith) (sub_pos.2 (pow_lt_one₀ (norm_nonneg W) h6 two_ne_zero))
      linarith
    refine ⟨hne, ?_⟩
    rw [transition, norm_div, div_le_iff₀ (norm_pos_iff.2 hne),
      ← sq_le_sq₀ hnum (by positivity), mul_pow]
    linarith
  have hge : ∀ W : ℂ, ‖W‖ ≤ 1 → (1 - κ : ℂ) - (1 + κ) * W ≠ 0 → 1 ≤ ‖transition κ W‖ := by
    intro W hW hne
    rw [transition, norm_div, le_div_iff₀ (norm_pos_iff.2 hne), one_mul]
    have h4 := sq_sub_sq_transition κ W
    have : 0 ≤ 4 * κ * (1 - ‖W‖ ^ 2) := by
      have : ‖W‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg W) hW
      nlinarith
    nlinarith [norm_nonneg ((1 + κ : ℂ) - (1 - κ) * W)]
  have hV1 : ∀ W : ℂ, ‖W‖ = 1 → (1 - κ : ℂ) - (1 + κ) * W ≠ 0 → ‖transition κ W‖ = 1 := by
    intro W hW hne
    rw [transition, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hne)]
    have h4 := sq_sub_sq_transition κ W
    rw [hW] at h4
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  have hcover : ∀ W : ℂ, ρ₀ ≤ ‖W‖ → ‖W‖ ≤ 1 → ρ ≤ ‖W - c‖ →
      W ∈ bandSide r ∨ W ∈ torusInBand κ q ∧ 1 ≤ ‖transition κ W‖ ∧ ‖transition κ W‖ ≤ τ := by
    intro W h0 h1 hc
    by_cases hb : r * ‖1 + W‖ < ‖1 - W‖
    · exact Or.inl ⟨lt_of_lt_of_le he1 h0, lt_of_le_of_lt h1 he5, hb⟩
    · obtain ⟨hne, hle⟩ := hout W hc
      have hge' := hge W h1 hne
      refine Or.inr ⟨⟨hne, lt_of_lt_of_le he4 hge', hle.trans_lt he6,
        (neck_transition_iff hκ hne).2 ?_⟩, hge', hle⟩
      push Not at hb
      have hpos : 0 < ‖1 + W‖ := norm_pos_iff.2 fun h0 => by
        have h2 : W = -1 := by linear_combination h0
        rw [h0, norm_zero, mul_zero, h2] at hb
        norm_num at hb
      calc q * ‖1 - W‖ ≤ q * (r * ‖1 + W‖) := mul_le_mul_of_nonneg_left hb hq.le
        _ = r * q * ‖1 + W‖ := by ring
        _ < κ * ‖1 + W‖ := mul_lt_mul_of_pos_right hqr hpos
  set Q : ℂ → X := fun W => if W ∈ bandSide r then Γ W else T (transition κ W) with hQ
  have hQΓ : ∀ W ∈ bandSide r, Q W = Γ W := fun W hW => if_pos hW
  have hQT : ∀ W ∈ torusInBand κ q, Q W = T (transition κ W) := by
    intro W hW
    by_cases hb : W ∈ bandSide r
    · rw [hQΓ W hb, (hrel W hb _ hW.2)]
      exact div_mul_cancel₀ _ hW.1
    · exact if_neg hb
  have hQi : InjOn Q (bandSide r ∪ torusInBand κ q) := by
    have hmix : ∀ W ∈ bandSide r, ∀ W' ∈ torusInBand κ q, Q W = Q W' → W = W' := by
      intro W hW W' hW' e
      rw [hQΓ W hW, hQT W' hW', hrel W hW _ hW'.2] at e
      obtain ⟨hne, hinv⟩ := transition_transition hκ hW'.1
      rw [← hinv]
      show W = ((1 + κ) - (1 - κ) * transition κ W') / ((1 - κ) - (1 + κ) * transition κ W')
      rw [eq_div_iff hne]
      linear_combination e
    rintro W (hW | hW) W' (hW' | hW') e
    · exact hΓi hW hW' (by rwa [hQΓ W hW, hQΓ W' hW'] at e)
    · exact hmix W hW W' hW' e
    · exact (hmix W' hW' W hW e.symm).symm
    · rw [hQT W hW, hQT W' hW'] at e
      rw [← (transition_transition hκ hW.1).2, hTi hW.2 hW'.2 e,
        (transition_transition hκ hW'.1).2]
  have hVs : ∀ W ∈ torusInBand κ q, ContDiffAt ℝ ∞ (transition κ) W := fun W hW => by
    unfold transition
    simp only [div_eq_mul_inv]
    exact ContDiffAt.mul (by fun_prop) (ContDiffAt.inv (by fun_prop) hW.1)
  have hQs : ∀ W ∈ bandSide r ∪ torusInBand κ q,
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Q W ∧
        Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q W) := by
    rintro W (hW | hW)
    · have he : Q =ᶠ[nhds W] Γ :=
        Filter.eventuallyEq_of_mem ((isOpen_bandSide r).mem_nhds hW) hQΓ
      refine ⟨(hΓ.contMDiffAt ((isOpen_bandSide r).mem_nhds hW)).congr_of_eventuallyEq he, ?_⟩
      rw [he.mfderiv_eq]
      exact hΓd W hW
    · have he : Q =ᶠ[nhds W] T ∘ transition κ :=
        Filter.eventuallyEq_of_mem ((isOpen_torusInBand κ q).mem_nhds hW) hQT
      have hTat := hT.contMDiffAt ((isOpen_torusSide q).mem_nhds hW.2)
      refine ⟨(hTat.comp W (hVs W hW).contMDiffAt).congr_of_eventuallyEq he, ?_⟩
      rw [he.mfderiv_eq, mfderiv_comp W (hTat.mdifferentiableAt (by simp))
        ((hVs W hW).contMDiffAt.mdifferentiableAt (by simp))]
      refine (hTd _ hW.2).comp ?_
      have hd : HasDerivAt (transition κ)
          (4 * κ / ((1 - κ : ℂ) - (1 + κ) * W) ^ 2) W := by
        have h1 := (((hasDerivAt_id W).const_mul (1 - κ : ℂ)).const_sub (1 + κ : ℂ)).div
          (((hasDerivAt_id W).const_mul (1 + κ : ℂ)).const_sub (1 - κ : ℂ)) hW.1
        refine h1.congr_deriv ?_
        simp only [id, mul_one]
        ring
      rw [(hd.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.mfderiv]
      intro (x : ℂ) (y : ℂ) exy
      have hne : (4 * κ / ((1 - κ : ℂ) - (1 + κ) * W) ^ 2) ≠ 0 :=
        div_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 hκ.ne'))
          (pow_ne_zero 2 hW.1)
      have key : ∀ x y A : ℂ, A ≠ 0 → x • A = y • A → x = y := fun x y A hA e =>
        mul_right_cancel₀ hA e
      exact key x y _ hne exy
  have hK : ∀ w ∈ Manifold3.discWithHoles 2,
      ρ₀ ≤ ‖h w‖ ∧ ‖h w‖ ≤ 1 ∧ ρ ≤ ‖h w - c‖ := by
    rintro w ⟨hw3, hholes⟩
    norm_num at hw3
    have h00 := hholes 0 (by norm_num)
    have h01 := hholes 1 (by norm_num)
    push_cast at h00 h01
    rw [sub_zero] at h00
    refine ⟨?_, ?_, ?_⟩
    · rw [hh_norm, le_div_iff₀ (by norm_num)]
      by_contra! hlt
      set v := (4 * (3 * ρ₀))⁻¹ • H w with hv
      have hvn : ‖v‖ < 1 / 4 := by
        rw [hv, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ (by positivity)]
        linarith
      have hvw : H v = H w := by
        rw [hH0 v hvn.le, hv, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
      rw [H.injective hvw] at hvn
      linarith
    · rw [hh_norm, div_le_one (by norm_num)]
      by_contra! hlt
      have := H.injective (hH3 (H w) hlt.le)
      rw [this] at hlt
      linarith
    · rw [hh_sub, le_div_iff₀ (by norm_num)]
      by_contra! hlt
      set v := 1 + (4 * (3 * ρ))⁻¹ • (H w - (3 * c : ℝ)) with hv
      have hvn : ‖v - 1‖ < 1 / 4 := by
        rw [hv, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_lt_iff₀ (by positivity)]
        linarith
      have hvw : H v = H w := by
        rw [hH1 v hvn.le, hv, add_sub_cancel_left, smul_smul,
          mul_inv_cancel₀ (by positivity), one_smul, add_sub_cancel]
      rw [H.injective hvw] at hvn
      linarith
  have hKU : ∀ w ∈ Manifold3.discWithHoles 2, h w ∈ bandSide r ∪ torusInBand κ q := fun w hw =>
    (hcover _ (hK w hw).1 (hK w hw).2.1 (hK w hw).2.2).imp id fun h => h.1
  refine ⟨h ⁻¹' (bandSide r ∪ torusInBand κ q), Q ∘ h,
    ((isOpen_bandSide r).union (isOpen_torusInBand κ q)).preimage hhc.continuous, hKU,
    fun x hx y hy e => hh_inj (hQi hx hy e),
    fun w hw => ((hQs _ hw).1.comp w hhc.contMDiff.contMDiffAt).contMDiffWithinAt,
    fun w hw => ?_, ?_, ?_, ?_, ?_⟩
  · rw [mfderiv_comp w ((hQs _ hw).1.mdifferentiableAt (by simp))
      (hhc.contMDiff.contMDiffAt.mdifferentiableAt (by simp))]
    refine (hQs _ hw).2.comp ?_
    rw [mfderiv_eq_fderiv, hh, fderiv_fun_const_smul (hH.contDiff.differentiable (by simp) w)]
    intro x y exy
    have hbij : Function.Bijective (fderiv ℝ H w) :=
      ((LinearMap.equivOfDetNeZero (fderiv ℝ H w).toLinearMap (hH.det_pos w).ne')).bijective
    exact hbij.1 (smul_right_injective ℂ (by norm_num : (3 : ℝ)⁻¹ ≠ 0) exy)
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨k0, k1, kc⟩ := hK w hw
    rcases hcover _ k0 k1 kc with hb | ⟨hb, hge', hle⟩
    · exact Or.inl ⟨h w, ⟨hb, k0, k1⟩, (hQΓ _ hb).symm⟩
    · exact Or.inr ⟨_, ⟨hb.2, hge', hle⟩, (hQT _ hb).symm⟩
  · have hsph : h '' sphere 0 3 = {W : ℂ | ‖W‖ = 1} := by
      ext W
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [mem_sphere_zero_iff_norm] at hw
        rw [mem_ofPred_eq, hh_norm, hH3 w hw.ge, hw, div_self (by norm_num)]
      · intro hW
        have hn : ‖(3 : ℝ) • W‖ = 3 := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), hW, mul_one]
        refine ⟨(3 : ℝ) • W, mem_sphere_zero_iff_norm.2 hn, ?_⟩
        rw [hh]; dsimp only
        rw [hH3 _ hn.ge, smul_smul, inv_mul_cancel₀ (by norm_num : (3 : ℝ) ≠ 0), one_smul]
    rw [image_comp, hsph]
    refine subset_antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨W, hW, rfl⟩
      have hWc : ρ ≤ ‖W - c‖ := by
        have := norm_sub_norm_le W (c : ℂ)
        rw [hW, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
        linarith
      rcases hcover W (by rw [hW]; linarith) hW.le hWc with hb | ⟨hb, -, -⟩
      · exact Or.inl ⟨W, ⟨hb, hW⟩, (hQΓ _ hb).symm⟩
      · exact Or.inr ⟨_, ⟨hb.2, hV1 W hW hb.1⟩, (hQT _ hb).symm⟩
    · rintro _ ⟨W, ⟨hb, hW⟩, rfl⟩
      exact ⟨W, hW, hQΓ _ hb⟩
    · rintro _ ⟨V, ⟨hb, hV⟩, rfl⟩
      have hne : (1 - κ : ℂ) - (1 + κ) * V ≠ 0 := fun h0 => by
        have h4 := sq_sub_sq_transition κ V
        rw [h0, norm_zero, hV] at h4
        have h5 : ((1 + κ : ℂ) - (1 - κ) * V) = 0 := by
          rw [← norm_eq_zero, ← sq_eq_zero_iff]; linarith
        have h6 : V = 1 := by linear_combination -(1 / 2 : ℂ) * h5 - (1 / 2 : ℂ) * h0
        rw [h6] at h0
        have : (κ : ℂ) = 0 := by linear_combination -(1 / 2 : ℂ) * h0
        exact hκ.ne' (Complex.ofReal_eq_zero.1 this)
      obtain ⟨hne', hinv⟩ := transition_transition hκ hne
      have hmem : transition κ V ∈ torusInBand κ q := ⟨hne', hinv.symm ▸ hb⟩
      exact ⟨transition κ V, hV1 V hV hne, (hQT _ hmem).trans (by rw [hinv])⟩
  · have hsph : h '' sphere 0 (1 / 4) = {W : ℂ | ‖W‖ = ρ₀} := by
      ext W
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [mem_sphere_zero_iff_norm] at hw
        rw [mem_ofPred_eq, hh_norm, hH0 w hw.le, norm_smul,
          Real.norm_of_nonneg (by positivity), hw]
        ring
      · intro hW
        have hn : ‖(4 * ρ₀)⁻¹ • W‖ = 1 / 4 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), hW]
          field_simp
        refine ⟨(4 * ρ₀)⁻¹ • W, mem_sphere_zero_iff_norm.2 hn, ?_⟩
        rw [hh]; dsimp only
        rw [hH0 _ hn.le, smul_smul, smul_smul]
        convert one_smul ℝ W using 2
        field_simp
    rw [image_comp, hsph]
    refine image_congr fun W (hW : ‖W‖ = ρ₀) => hQΓ W ⟨hW.symm ▸ he1, ?_, ?_⟩
    · rw [hW]; linarith
    · have h1 : ‖1 + W‖ ≤ 1 + ρ₀ := (norm_add_le _ _).trans (by rw [norm_one, hW])
      have h2 := norm_sub_norm_le (1 : ℂ) W
      rw [norm_one, hW] at h2
      nlinarith [norm_nonneg (1 + W)]
  · have hsph : h '' sphere 1 (1 / 4) = {W : ℂ | ‖W - c‖ = ρ} := by
      ext W
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [mem_sphere_iff_norm] at hw
        rw [mem_ofPred_eq, hh_sub, hH1 w hw.le, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity), hw]
        ring
      · intro hW
        have hn : ‖(4 * ρ)⁻¹ • (W - c)‖ = 1 / 4 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), hW]
          field_simp
        refine ⟨1 + (4 * ρ)⁻¹ • (W - c), by
          rw [mem_sphere_iff_norm, add_sub_cancel_left, hn], ?_⟩
        rw [hh]; dsimp only
        rw [hH1 _ (by rw [add_sub_cancel_left, hn]), add_sub_cancel_left, smul_smul]
        simp only [Complex.real_smul]
        push_cast
        field_simp [Complex.ofReal_ne_zero.2 hρ.ne']
        ring
    have hlev : ∀ W : ℂ, ‖W - c‖ = ρ →
        (1 - κ : ℂ) - (1 + κ) * W ≠ 0 ∧ ‖transition κ W‖ = τ := fun W hW => by
      obtain ⟨hne, -⟩ := hout W hW.ge
      refine ⟨hne, ?_⟩
      have h2 := hlevel W
      rw [hW, sub_self, mul_zero, sub_eq_zero] at h2
      rw [transition, norm_div, div_eq_iff (norm_ne_zero_iff.2 hne)]
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 (by rw [mul_pow]; linarith)
    have hfar : ∀ V : ℂ, ‖V‖ = τ → V ∈ torusSide q := fun V hV => by
      refine ⟨by rw [hV]; linarith, hV.trans_lt he6, ?_⟩
      have h1 : ‖1 + V‖ ≤ 1 + τ := (norm_add_le _ _).trans (by rw [norm_one, hV])
      have h2 := norm_sub_norm_le V (1 : ℂ)
      rw [norm_one, hV, norm_sub_rev] at h2
      nlinarith [norm_nonneg (1 + V)]
    rw [image_comp, hsph]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨W, hW, rfl⟩
      obtain ⟨hne, hV⟩ := hlev W hW
      exact ⟨_, hV, (hQT W ⟨hne, hfar _ hV⟩).symm⟩
    · rintro _ ⟨V, hV, rfl⟩
      have hne : (1 - κ : ℂ) - (1 + κ) * V ≠ 0 := fun h0 => by
        have h1 : ‖(1 + κ : ℂ) * V‖ = ‖(1 - κ : ℂ)‖ := by rw [sub_eq_zero.1 h0]
        rw [norm_mul, show (1 + κ : ℂ) = ((1 + κ : ℝ) : ℂ) by push_cast; ring,
          show (1 - κ : ℂ) = ((1 - κ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 1 + κ),
          Real.norm_of_nonneg (by linarith : 0 ≤ 1 - κ)] at h1
        rw [hV] at h1
        nlinarith
      obtain ⟨hne', hinv⟩ := transition_transition hκ hne
      refine ⟨transition κ V, ?_, (hQT _ ⟨hne', hinv.symm ▸ hfar V hV⟩).trans (by rw [hinv])⟩
      have h2 := hlevel (transition κ V)
      have hV' : ‖transition κ (transition κ V)‖ = τ := by rw [hinv, hV]
      rw [transition, norm_div, div_eq_iff (norm_ne_zero_iff.2 hne')] at hV'
      rw [hV', mul_pow, sub_self, zero_eq_mul, or_iff_right (holeDenom_pos hκ hκ1 hτ1).ne',
        sub_eq_zero] at h2
      exact (sq_eq_sq₀ (norm_nonneg _) hρ.le).1 h2

end FloerAnalysis.PantsModel
