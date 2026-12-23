/-
A window in which a plane and a sphere above it are two caps.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.PlaneWindow
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Levels
import Canon.Lemmas.FurtherNotions.AnnularCobordism.SphereWindow

/-!
# A plane and a sphere as two caps

The two caps of a cut neck are, in suitable coordinates of the space, the planes at the heights `0`
and `1`.  So there is a window in which a plane together with a round sphere above it looks like two
caps.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_caps_diffeo`: the caps are two planes.
* `ComparisonTheorems.WehrliEmbedded.exists_capsWindow`: the plane and the sphere are two caps.
-/

open Set Function Metric FurtherNotions FurtherNotions.AnnularCobordism
open scoped ContDiff Topology

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

/-- The squared radius of the caps, divided by `16 t ^ 2 - 1`. -/
def capFactor (t : ℝ) : ℝ :=
  1 - Real.smoothTransition ((64 * t ^ 2 - 9) / 7) * (1 - (16 * t ^ 2 - 1)⁻¹)

/-- Near the middle level the factor is `1`. -/
theorem capFactor_of_le {t : ℝ} (h : t ^ 2 ≤ 9 / 64) : capFactor t = 1 := by
  rw [capFactor, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, sub_zero]

/-- The factor is positive. -/
theorem capFactor_pos (t : ℝ) : 0 < capFactor t := by
  rcases le_total (t ^ 2) (9 / 64) with h | h
  · rw [capFactor_of_le h]
    exact one_pos
  · have h1 : 0 < (16 * t ^ 2 - 1)⁻¹ := inv_pos.2 (by linarith)
    have h2 := Real.smoothTransition.nonneg ((64 * t ^ 2 - 9) / 7)
    have h3 := Real.smoothTransition.le_one ((64 * t ^ 2 - 9) / 7)
    rw [capFactor]
    rcases h2.eq_or_lt with h4 | h4
    · rw [← h4]
      norm_num
    · nlinarith [mul_pos h4 h1]

/-- The squared radius of the caps is the product of `16 t ^ 2 - 1` with the factor. -/
theorem capProfile_eq_mul (t : ℝ) : capProfile t = (16 * t ^ 2 - 1) * capFactor t := by
  rcases le_total (t ^ 2) (9 / 64) with h | h
  · rw [capFactor_of_le h, capProfile_of_le h, mul_one]
  · have h1 : (16 * t ^ 2 - 1) * (16 * t ^ 2 - 1)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
    rw [capFactor, capProfile]
    linear_combination -Real.smoothTransition ((64 * t ^ 2 - 9) / 7) * h1

/-- The factor is smooth. -/
theorem contDiff_capFactor : ContDiff ℝ ∞ capFactor := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  rcases lt_or_ge (t ^ 2) (9 / 64) with h | h
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (continuous_pow 2) continuous_const).mem_nhds h] with s hs
    exact capFactor_of_le (le_of_lt hs)
  · have h1 : 16 * t ^ 2 - 1 ≠ 0 := by linarith
    have h2 : ContDiffAt ℝ ∞ (fun t : ℝ => t ^ 2) t := contDiffAt_id.pow 2
    exact contDiffAt_const.sub ((Real.smoothTransition.contDiffAt.comp t
      (((contDiffAt_const.mul h2).sub contDiffAt_const).div_const 7)).mul
        (contDiffAt_const.sub (((contDiffAt_const.mul h2).sub contDiffAt_const).inv h1)))

/-- **The caps are two planes** in suitable coordinates of the space. -/
theorem exists_caps_diffeo : ∃ f g : ℂ × ℝ → ℂ × ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
    LeftInverse g f ∧ RightInverse g f ∧ ∀ q, ((f q).2 = 0 ↔ q ∈ caps ∧ q.2 < 0) ∧
      ((f q).2 = 1 ↔ q ∈ caps ∧ 0 < q.2) := by
  have hu : ∀ t, 0 < √(capFactor t) := fun t => Real.sqrt_pos.2 (capFactor_pos t)
  have hr : ∀ z : ℂ, 0 < √(1 + ‖z‖ ^ 2) := fun z => Real.sqrt_pos.2 (by positivity)
  have hus : ContDiff ℝ ∞ fun t => √(capFactor t) :=
    contDiff_capFactor.sqrt fun t => (capFactor_pos t).ne'
  have hrs : ContDiff ℝ ∞ fun z : ℂ => √(1 + ‖z‖ ^ 2) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun z => by positivity
  -- first the caps become a hyperboloid, then two planes
  let f₁ : ℂ × ℝ → ℂ × ℝ := fun q => ((√(capFactor q.2))⁻¹ • q.1, q.2)
  let g₁ : ℂ × ℝ → ℂ × ℝ := fun q => (√(capFactor q.2) • q.1, q.2)
  let f₂ : ℂ × ℝ → ℂ × ℝ := fun q => (q.1, (1 + 4 * q.2 / √(1 + ‖q.1‖ ^ 2)) / 2)
  let g₂ : ℂ × ℝ → ℂ × ℝ := fun q => (q.1, (2 * q.2 - 1) * √(1 + ‖q.1‖ ^ 2) / 4)
  have hf₁ : ContDiff ℝ ∞ f₁ :=
    (((hus.comp contDiff_snd).inv fun q => (hu _).ne').smul contDiff_fst).prodMk contDiff_snd
  have hg₁ : ContDiff ℝ ∞ g₁ := ((hus.comp contDiff_snd).smul contDiff_fst).prodMk contDiff_snd
  have hf₂ : ContDiff ℝ ∞ f₂ := contDiff_fst.prodMk ((contDiff_const.add
    ((contDiff_const.mul contDiff_snd).div (hrs.comp contDiff_fst)
      fun q => (hr _).ne')).div_const 2)
  have hg₂ : ContDiff ℝ ∞ g₂ := contDiff_fst.prodMk ((((contDiff_const.mul contDiff_snd).sub
    contDiff_const).mul (hrs.comp contDiff_fst)).div_const 4)
  have h₁ : LeftInverse g₁ f₁ := fun q => Prod.ext (smul_inv_smul₀ (hu _).ne' _) rfl
  have h₁' : RightInverse g₁ f₁ := fun q => Prod.ext (inv_smul_smul₀ (hu _).ne' _) rfl
  have h₂ : LeftInverse g₂ f₂ := fun q => Prod.ext rfl (by
    have := (hr q.1).ne'
    simp only [f₂, g₂]
    field_simp
    ring)
  have h₂' : RightInverse g₂ f₂ := fun q => Prod.ext rfl (by
    have := (hr q.1).ne'
    simp only [f₂, g₂]
    field_simp
    ring)
  refine ⟨f₂ ∘ f₁, g₁ ∘ g₂, hf₂.comp hf₁, hg₁.comp hg₂, h₂.comp h₁, h₂'.comp h₁', fun q => ?_⟩
  set w : ℂ := (√(capFactor q.2))⁻¹ • q.1
  have hcap : q ∈ caps ↔ (4 * q.2) ^ 2 = √(1 + ‖w‖ ^ 2) ^ 2 := by
    have h3 : ‖w‖ ^ 2 = (capFactor q.2)⁻¹ * ‖q.1‖ ^ 2 := by
      rw [norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_of_nonneg (hu _).le,
        Real.sq_sqrt (capFactor_pos _).le]
    rw [Real.sq_sqrt (by positivity), h3]
    show ‖q.1‖ ^ 2 = capProfile q.2 ↔ _
    have := (capFactor_pos q.2).ne'
    rw [capProfile_eq_mul]
    field_simp
    constructor <;> intro h <;> linarith
  have hw := hr w
  have hval : ((f₂ ∘ f₁) q).2 = (1 + 4 * q.2 / √(1 + ‖w‖ ^ 2)) / 2 := rfl
  rw [hval, hcap, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rw [div_eq_zero_iff, or_iff_left two_ne_zero, add_comm, add_eq_zero_iff_eq_neg,
      div_eq_iff hw.ne', neg_one_mul]
    exact ⟨fun h => ⟨Or.inr h, by linarith⟩, fun h => h.1.resolve_left fun h' => by linarith [h.2]⟩
  · rw [div_eq_one_iff_eq two_ne_zero, ← eq_sub_iff_add_eq', div_eq_iff hw.ne']
    constructor
    · intro h
      have h : 4 * q.2 = √(1 + ‖w‖ ^ 2) := by linarith
      exact ⟨Or.inl h, by linarith⟩
    · rintro ⟨h | h, h0⟩ <;> linarith

/-- **A plane and a sphere as two caps.**  There are a window `g` above the plane at height `0` and
a window `κ` in which this plane is the lower one of two caps, and the sphere in `g` the upper one,
apart from some points. -/
theorem exists_capsWindow : ∃ g κ : ℂ × ℝ → ℂ × ℝ, IsWindow {q | 0 < q.2} g ∧ IsWindow univ κ ∧
    (∀ q, (κ q).2 = 0 ↔ q ∈ caps ∧ q.2 < 0) ∧ (∀ q, κ q ∈ g '' sphere ↔ q ∈ caps ∧ 0 < q.2) ∧
      ∃ x ∈ sphere, g x ∉ range κ := by
  obtain ⟨β, hβ, hβs⟩ := exists_ballWindow
  obtain ⟨σ, hσ, hσi, hσd, hσr, -⟩ := exists_embedding_ball (0 : ℂ)
    (show (0 : ℝ) < 1 / 4 by norm_num) (show (1 / 4 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨j, hj, hji, hjd, hjr, hj1⟩ := exists_embedding_ball (1 / 2 : ℝ)
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨f, f', hf, hf', hff, hff', hcaps⟩ := exists_caps_diffeo
  have hj0 : j 0 = 0 := hj1 0 (by norm_num [Real.dist_eq])
  have hj1 : j 1 = 1 := hj1 1 (by norm_num [Real.dist_eq])
  -- the sphere and its lower half
  have hg : IsWindow {q : ℂ × ℝ | 0 < q.2} ((fun q : ℂ × ℝ => (q.1, 3 + q.2)) ∘ β) :=
    hβ.comp (isWindow_shift 3).contDiff (isWindow_shift 3).injective
      (isWindow_shift 3).bijective_fderiv fun q hq => by
        have := hq.2.1
        show 0 < 3 + q.2
        linarith
  have hgs : ∀ q, q ∈ ((fun q : ℂ × ℝ => (q.1, 3 + q.2)) ∘ β) '' sphere ↔
      ‖q.1‖ ^ 2 + (q.2 - 3) ^ 2 = 1 := fun q => by
    rw [image_comp, hβs]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp : ‖p.1‖ ^ 2 + p.2 ^ 2 = 1 := hp
      simpa using hp
    · exact fun h => ⟨(q.1, q.2 - 3), h, by simp⟩
  let b : ℂ → ℝ := fun z => 3 - √(1 - ‖z‖ ^ 2)
  let B : ℂ × ℝ → ℂ × ℝ := fun q => (q.1, q.2 * b q.1)
  have hz : ∀ z ∈ ball (0 : ℂ) (1 / 2), 3 / 4 < 1 - ‖z‖ ^ 2 := fun z hz => by
    have := mem_ball_zero_iff.1 hz
    nlinarith [norm_nonneg z]
  have hr : ∀ z ∈ ball (0 : ℂ) (1 / 2), 4 / 5 < √(1 - ‖z‖ ^ 2) ∧ √(1 - ‖z‖ ^ 2) ≤ 1 := fun z h =>
    ⟨Real.lt_sqrt_of_sq_lt (by linarith [hz z h]),
      Real.sqrt_le_one.2 (sub_le_self _ (sq_nonneg _))⟩
  have hO : IsOpen (ball (0 : ℂ) (1 / 2) ×ˢ ball (1 / 2 : ℝ) 1) := isOpen_ball.prod isOpen_ball
  have hbs : ContDiffOn ℝ ∞ b (ball 0 (1 / 2)) := contDiffOn_const.sub
    ((contDiffOn_const.sub (contDiff_norm_sq ℝ).contDiffOn).sqrt fun z h => by linarith [hz z h])
  have hB : ContDiffOn ℝ ∞ B (ball (0 : ℂ) (1 / 2) ×ˢ ball (1 / 2 : ℝ) 1) :=
    contDiffOn_fst.prodMk (contDiffOn_snd.mul (hbs.comp contDiffOn_fst fun q hq => hq.1))
  have hBi : InjOn B (ball (0 : ℂ) (1 / 2) ×ˢ ball (1 / 2 : ℝ) 1) := fun p hp q hq h => by
    obtain ⟨h1, h2⟩ : p.1 = q.1 ∧ p.2 * b p.1 = q.2 * b q.1 := Prod.ext_iff.1 h
    have h3 : b q.1 ≠ 0 := by
      have := (hr q.1 hq.1).2
      simp only [b]
      linarith
    rw [h1] at h2
    exact Prod.ext h1 (mul_right_cancel₀ h3 h2)
  have hBd : ∀ x ∈ ball (0 : ℂ) (1 / 2) ×ˢ ball (1 / 2 : ℝ) 1, Bijective (fderiv ℝ B x) :=
    fun x hx => by
      have h1 : HasFDerivAt b (fderiv ℝ b x.1) x.1 :=
        ((hbs.contDiffAt (isOpen_ball.mem_nhds hx.1)).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasFDerivAt B _ x := hasFDerivAt_fst.prodMk
        (hasFDerivAt_snd.mul (h1.comp x hasFDerivAt_fst))
      have h3 : b x.1 ≠ 0 := by
        have := (hr x.1 hx.1).2
        simp only [b]
        linarith
      have h4 : Injective (fderiv ℝ B x : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) := by
        refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
        rw [h2.fderiv] at hv
        have h5 : v.1 = 0 := congrArg Prod.fst hv
        have h6 := congrArg Prod.snd hv
        refine Prod.ext h5 ?_
        simpa [h5, h3] using h6
      exact ⟨h4, LinearMap.injective_iff_surjective.1 h4⟩
  have hκ := (isWindow_comp (O' := univ) (isWindow_prodMap hσ hj hσi hji hσd hjd hσr hjr) hO hB hBi
    hBd (mapsTo_univ _ _)).comp_of_inverse hf hf' hff hff'
  have key : ∀ q, ∃ w ∈ ball (0 : ℂ) (1 / 2), (B ∘ Prod.map σ j ∘ f) q = (w, j (f q).2 * b w) :=
    fun q => ⟨σ (f q).1, hσr (mem_range_self _), rfl⟩
  have hj3 : ∀ s, j s < 3 / 2 := fun s => by
    have := mem_ball.1 (hjr (mem_range_self s))
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.2]
  refine ⟨_, B ∘ Prod.map σ j ∘ f, hg, hκ, fun q => ?_, fun q => ?_, ?_⟩
  · obtain ⟨w, hw, h⟩ := key q
    have h1 : b w ≠ 0 := by
      have := (hr w hw).2
      simp only [b]
      linarith
    rw [← (hcaps q).1, ← hji.eq_iff (a := (f q).2), hj0, h]
    exact mul_eq_zero_iff_right h1
  · obtain ⟨w, hw, h⟩ := key q
    obtain ⟨h1, h2⟩ := hr w hw
    rw [hgs, ← (hcaps q).2, ← hji.eq_iff (a := (f q).2), hj1, h]
    have h3 : ‖w‖ ^ 2 = 1 - √(1 - ‖w‖ ^ 2) ^ 2 := by
      rw [Real.sq_sqrt (by linarith [hz w hw])]
      ring
    show ‖w‖ ^ 2 + (j (f q).2 * (3 - √(1 - ‖w‖ ^ 2)) - 3) ^ 2 = 1 ↔ _
    set r := √(1 - ‖w‖ ^ 2)
    have h4 : ‖w‖ ^ 2 + (j (f q).2 * (3 - r) - 3) ^ 2 = 1 ↔
        (3 - r) * (j (f q).2 - 1) * (j (f q).2 * (3 - r) - 3 - r) = 0 :=
      ⟨fun h => by linear_combination h - h3, fun h => by linear_combination h + h3⟩
    rw [h4, mul_eq_zero, mul_eq_zero, sub_eq_zero (a := j (f q).2)]
    exact (or_iff_left fun h => by nlinarith [hj3 (f q).2]).trans
      (or_iff_right fun h => by linarith)
  · obtain ⟨x, hx, hx'⟩ := (hgs (0, 4)).2 (by norm_num)
    refine ⟨x, hx, ?_⟩
    rw [hx']
    rintro ⟨q, hq⟩
    obtain ⟨w, hw, h⟩ := key q
    have h1 : j (f q).2 * (3 - √(1 - ‖w‖ ^ 2)) = 4 := congrArg Prod.snd (h.symm.trans hq)
    nlinarith [hj3 (f q).2, hr w hw]

end ComparisonTheorems.WehrliEmbedded
