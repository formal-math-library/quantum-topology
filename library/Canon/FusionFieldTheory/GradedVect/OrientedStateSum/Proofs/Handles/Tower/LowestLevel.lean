/-
The lowest level of the tower as the oriented sphere.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Domain
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.ProfileSlices
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.PlanarDouble

/-!
# The lowest level is a sphere

At the lowest level all upper bridges are cut, and the level is the double of the region
`0 ≤ P + t ρ` of the plane, `ρ` the weight and `t` the level.  The part of the region below the
axis has intervals as slices over an interval, and so has each tooth above the axis between two
centres, which meets the lower part in a segment of the axis: a gap would give a critical value of
the height below the axis, or a second half disc of a cut bridge.  So the region has no holes and
the level is the oriented sphere.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_diffeomorph_sphere_lowestLevel`: **the sphere.**
-/

open Set Filter Surface.StandardModel BordismB Jordan ContinuousLog Module
open scoped Topology Manifold ContDiff

noncomputable section

namespace FusionFieldTheory.Handles.Tower

variable {g : ℕ}

/-- A compact plane set with preconnected slices over a preconnected shadow is preconnected. -/
theorem isPreconnected_of_slices {K : Set ℂ} (hK : IsCompact K)
    (h : ∀ x : ℝ, IsPreconnected (K ∩ Complex.re ⁻¹' {x}))
    (hre : IsPreconnected (Complex.re '' K)) : IsPreconnected K := by
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hsub ⟨a, ha, hat⟩ ⟨b, hb, hbt⟩
  have himg : ∀ {s : Set ℂ}, IsClosed s → IsClosed (Complex.re '' (K ∩ s)) := fun hs =>
    ((hK.inter_right hs).image Complex.continuous_re).isClosed
  obtain ⟨x, -, ⟨z, ⟨hz, hzt⟩, rfl⟩, ⟨z', ⟨hz', hzt'⟩, hzz⟩⟩ :=
    isPreconnected_closed_iff.1 hre _ _ (himg ht) (himg ht') (by
      rintro _ ⟨z, hz, rfl⟩
      exact (hsub hz).imp (fun h => ⟨z, ⟨hz, h⟩, rfl⟩) fun h => ⟨z, ⟨hz, h⟩, rfl⟩)
      ⟨a.re, ⟨a, ha, rfl⟩, a, ⟨ha, hat⟩, rfl⟩ ⟨b.re, ⟨b, hb, rfl⟩, b, ⟨hb, hbt⟩, rfl⟩
  obtain ⟨w, hw, hwt⟩ := isPreconnected_closed_iff.1 (h z.re) t t' ht ht'
    (inter_subset_left.trans hsub) ⟨z, ⟨hz, rfl⟩, hzt⟩ ⟨z', ⟨hz', hzz⟩, hzt'⟩
  exact ⟨w, hw.1, hwt⟩

/-- Where the bumps are not felt: below the axis and outside the slabs. -/
theorem weight_eq_one {lam : Fin g → ℝ} {x y : ℝ}
    (h : y ≤ 0 ∨ ∀ i : Fin g, halfWidth g ≤ |x - centre g i|) : weight g lam x y = 1 := by
  rw [weight, add_eq_left]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases h with h | h
  · rw [cutoff_eq_zero i h]
    simp
  · rw [bump_eq_zero (h i)]
    simp

/-- The region of the plane over which a level lies. -/
def levelRegion (g : ℕ) (lam : Fin g → ℝ) (t : ℝ) (z : ℂ) : ℝ :=
  profile g z.re z.im + t * weight g lam z.re z.im

/-- The level is the double of the region. -/
theorem height_eq_iff {lam : Fin g → ℝ} (hlam : ∀ i, 0 ≤ lam i) {t : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)} :
    height g lam q = t ↔ q 2 ^ 2 = levelRegion g lam t ⟨q 0, q 1⟩ := by
  rw [height, div_eq_iff (zero_lt_one.trans_le (one_le_weight hlam _ _)).ne', levelRegion]
  constructor <;> intro h <;> linarith

/-- The region is the shadow of the sublevel. -/
theorem height_le_iff {lam : Fin g → ℝ} (hlam : ∀ i, 0 ≤ lam i) {t x y : ℝ} :
    height g lam !₂[x, y, 0] ≤ t ↔ 0 ≤ levelRegion g lam t ⟨x, y⟩ := by
  rw [height, div_le_iff₀ (zero_lt_one.trans_le (one_le_weight hlam _ _)), levelRegion]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub]
  constructor <;> intro h <;> linarith

/-- The function of the region is continuous. -/
theorem continuous_levelRegion (g : ℕ) (lam : Fin g → ℝ) (t : ℝ) :
    Continuous (levelRegion g lam t) := by
  have hc : Continuous fun z : ℂ => (z.re, z.im) :=
    Complex.continuous_re.prodMk Complex.continuous_im
  have h₁ : Continuous fun z : ℂ => planeProfile g (z.re, z.im) :=
    (contDiff_planeProfile (g := g) (n := 0)).continuous.comp hc
  have h₂ : Continuous fun z : ℂ => weight g lam z.re z.im :=
    ((contDiff_weight g lam (n := 0)).continuous.comp hc :)
  exact (h₁.add (continuous_const.mul h₂)).congr fun z => rfl

/-- The region of a negative level lies in the positive part of the profile. -/
theorem neg_le_profile {lam : Fin g → ℝ} (hlam : ∀ i, 0 ≤ lam i) {t : ℝ} (ht : t ≤ 0) {z : ℂ}
    (h : 0 ≤ levelRegion g lam t z) : -t ≤ profile g z.re z.im := by
  unfold levelRegion at h
  nlinarith [one_le_weight hlam z.re z.im]

/-- The region of a negative level is compact. -/
theorem isCompact_levelRegion {lam : Fin g → ℝ} (hlam : ∀ i, 0 ≤ lam i) {t : ℝ} (ht : t ≤ 0) :
    IsCompact {z | 0 ≤ levelRegion g lam t z} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le continuous_const (continuous_levelRegion g lam t))
    ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun z hz => ?_)
  have h := sq_add_sq_le_of_profile_nonneg
    (le_trans (neg_nonneg.2 ht) (neg_le_profile hlam ht hz))
  rw [mem_closedBall_zero_iff, Complex.norm_eq_sqrt_sq_add_sq]
  exact Real.sqrt_le_one.2 h

/-- The parts of the region on one side of the axis have intervals as slices. -/
theorem slice_between {lam : Fin g → ℝ} (hlam : ∀ i, 0 ≤ lam i) {t : ℝ} (ht : t < 0) {x y₁ y y₂ : ℝ}
    (hside : 0 ≤ y₁ ∨ y₂ ≤ 0) (h1 : y₁ ≤ y) (h2 : y ≤ y₂)
    (hy₁ : 0 ≤ levelRegion g lam t ⟨x, y₁⟩) (hy₂ : 0 ≤ levelRegion g lam t ⟨x, y₂⟩) :
    0 ≤ levelRegion g lam t ⟨x, y⟩ := by
  have p₁ := neg_le_profile hlam ht.le hy₁
  have p₂ := neg_le_profile hlam ht.le hy₂
  obtain ⟨hw₁, hw₂⟩ : weight g lam x y₁ = weight g lam x y ∧
      weight g lam x y₂ = weight g lam x y := by
    rcases hside with h | h
    · by_cases hs : ∀ i : Fin g, halfWidth g ≤ |x - centre g i|
      · simp only [weight_eq_one (Or.inr hs), and_self]
      · simp only [not_forall, not_le] at hs
        obtain ⟨i, hi⟩ := hs
        have hb : ∀ {s}, 0 ≤ s → -t ≤ profile g x s → halfWidth g < s := fun h0 hp => by
          have := (bridge_of_profile_nonneg hi.le (le_trans (by linarith) hp)).1
          rwa [abs_of_nonneg h0] at this
        have a1 := hb h p₁
        simp only [weight_eq_of_slab lam hi.le, cutoff_eq_one i a1.le,
          cutoff_eq_one i (a1.le.trans h1), cutoff_eq_one i (a1.le.trans (h1.trans h2)), and_self]
    · simp only [weight_eq_one (Or.inl h), weight_eq_one (Or.inl (h2.trans h)),
        weight_eq_one (Or.inl (h1.trans (h2.trans h))), and_self]
  simp only [levelRegion, hw₁, hw₂] at hy₁ hy₂ ⊢
  have hw : 0 < -t * weight g lam x y :=
    mul_pos (by linarith) (zero_lt_one.trans_le (one_le_weight hlam _ _))
  have key : -t * weight g lam x y ≤ profile g x y := by
    rcases hside with h | h
    · exact le_profile_between hw (y₁ := y₁) (y₂ := y₂) (by linarith) (by linarith)
        (by nlinarith) (by nlinarith)
    · exact le_profile_between hw (y₁ := y₂) (y₂ := y₁) (by linarith) (by linarith) (by nlinarith)
        (by nlinarith)
  linarith

/-- Slices with intervals are preconnected. -/
theorem isPreconnected_slice {S : Set ℂ} {x : ℝ}
    (h : ∀ y₁ y y₂ : ℝ, (⟨x, y₁⟩ : ℂ) ∈ S → (⟨x, y₂⟩ : ℂ) ∈ S → y₁ ≤ y → y ≤ y₂ →
      (⟨x, y⟩ : ℂ) ∈ S) :
    IsPreconnected (S ∩ Complex.re ⁻¹' {x}) := by
  have hc : Continuous fun y : ℝ => (⟨x, y⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
  convert (isPreconnected_iff_ordConnected.2 ⟨fun a ha b hb y hy => ?_⟩ :
    IsPreconnected {y : ℝ | (⟨x, y⟩ : ℂ) ∈ S}).image _ hc.continuousOn using 1
  · refine Set.ext fun z => ⟨fun hz => ⟨z.im, ?_, Complex.ext hz.2.symm rfl⟩, ?_⟩
    · show (⟨x, z.im⟩ : ℂ) ∈ S
      convert hz.1
      exact hz.2.symm
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, rfl⟩
  · exact h a y b ha hb hy.1 hy.2

/-- The derivative in a direction where the height is, up to the square of the last coordinate,
at most its value. -/
theorem fderiv_height_eq_zero {lam : Fin g → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q 2 = 0) {v : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), levelRegion g lam (height g lam q) ⟨q 0, q 1⟩ ≤
      levelRegion g lam (height g lam q) ⟨q 0 + s * v 0, q 1 + s * v 1⟩) :
    fderiv ℝ (height g lam) q v = 0 := by
  have hpos : ∀ a b, 0 < weight g lam a b := fun a b =>
    zero_lt_one.trans_le (one_le_weight hlam a b)
  have h0 : levelRegion g lam (height g lam q) ⟨q 0, q 1⟩ = 0 := by
    rw [← (height_eq_iff hlam).1 rfl, hq]
    simp
  rw [h0] at h
  let u : ℝ → ℝ := fun s => (s * v 2) ^ 2 / weight g lam (q 0 + s * v 0) (q 1 + s * v 1)
  have hw : DifferentiableAt ℝ (fun s => weight g lam (q 0 + s * v 0) (q 1 + s * v 1)) 0 :=
    (((contDiff_weight g lam (n := 1)).differentiable one_ne_zero).comp
      (f := fun s : ℝ => (q 0 + s * v 0, q 1 + s * v 1)) (by fun_prop)) 0
  have hu : HasDerivAt u 0 0 := by
    refine ((((hasDerivAt_id (0 : ℝ)).mul_const (v 2)).pow 2).div hw.hasDerivAt
      (hpos _ _).ne').congr_deriv ?_
    simp
  have hline : HasDerivAt (fun s : ℝ => height g lam (q + s • v))
      (fderiv ℝ (height g lam) q v) 0 :=
    ((contDiff_height hlam).differentiable (by simp) q).hasFDerivAt.hasLineDerivAt v
  have hmax : IsLocalMax (fun s => height g lam (q + s • v) - u s) 0 := by
    filter_upwards [h] with s hs
    have hval : height g lam (q + s • v) - u s =
        -profile g (q 0 + s * v 0) (q 1 + s * v 1) /
          weight g lam (q 0 + s * v 0) (q 1 + s * v 1) := by
      simp only [height, u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq, zero_add]
      ring
    have hval0 : height g lam (q + (0 : ℝ) • v) - u 0 = height g lam q := by simp [u]
    rw [hval, hval0, div_le_iff₀ (hpos _ _)]
    simp only [levelRegion] at hs
    linarith
  have := hmax.hasDerivAt_eq_zero (hline.sub hu)
  simpa using this

variable {lam : Fin g → ℝ} {t : ℝ}

/-- Below the axis the profile has no critical value between zero and minus the level. -/
theorem profile_regular (hlam : ∀ i, 0 ≤ lam i)
    (hbelow : ∀ q, height g lam q ∈ Icc t 0 → q 1 ≤ 0 → fderiv ℝ (height g lam) q ≠ 0)
    {x y : ℝ} (hy : y ≤ 0) (hP : profile g x y ∈ Ioo 0 (-t))
    (h : fderiv ℝ (planeProfile g) (x, y) = 0) : False := by
  have hw : weight g lam x y = 1 := weight_eq_one (Or.inl hy)
  have hval : height g lam !₂[x, y, 0] = -profile g x y := by simp [height, hw]
  refine hbelow !₂[x, y, 0] (hval ▸ ⟨by linarith [hP.2], by linarith [hP.1]⟩) hy
    (ContinuousLinearMap.ext fun v => ?_)
  have e := fderiv_height_apply hlam !₂[x, y, 0] v (w := 0)
    (hasDerivAt_weight_zero hlam (by simpa using hw) _ _)
  simpa [hw, h] using e

/-- **The lowest level is a sphere.** See the module's doc. -/
theorem exists_diffeomorph_sphere_lowestLevel (hlam : ∀ i, 0 ≤ lam i) (hg : 0 < g) (ht : t < 0)
    (hreg : ∀ q, height g lam q = t → fderiv ℝ (height g lam) q ≠ 0)
    (hbelow : ∀ q, height g lam q ∈ Icc t 0 → q 1 ≤ 0 → fderiv ℝ (height g lam) q ≠ 0)
    (hcut : ∀ (i : Fin g) q, q 0 = centre g i → height g lam q ≤ t → q 1 ≤ 0)
    (hhalf : ∀ (i : Fin g) (e : ℝ), e = 1 ∨ e = -1 → ∃ x₀ y₀,
      ∀ q : EuclideanSpace ℝ (Fin 3), e * (q 0 - centre g i) ∈ Icc 0 (halfWidth g) → 0 < q 1 →
        (height g lam q ≤ t → e * x₀ ≤ e * q 0) ∧
        (height g lam q = t → fderiv ℝ (height g lam) q (EuclideanSpace.single 1 1) = 0 →
          fderiv ℝ (height g lam) q (EuclideanSpace.single 2 1) = 0 → q = !₂[x₀, y₀, 0]))
    {S : ClosedOrientedManifold 2} {Ψ : S.carrier → EuclideanSpace ℝ (Fin 3)}
    (hΨ : Continuous Ψ) (hΨi : Function.Injective Ψ)
    (hΨr : range Ψ = {q | height g lam q = t}) :
    ∃ γ : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier,
      (ClosedOrientedManifold.sphere 2).orientation.Preserves S.orientation γ := by
  set F := levelRegion g lam t with hFdef
  let D : Set ℂ := {z | 0 ≤ F z}
  let A : Set ℂ := D ∩ {z | z.im ≤ 0}
  let B : Set ℂ := D ∩ {z | 0 ≤ z.im}
  have hD : IsCompact D := isCompact_levelRegion hlam ht.le
  have hA : IsCompact A := hD.inter_right (isClosed_le Complex.continuous_im continuous_const)
  have hB : IsCompact B := hD.inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hslA : ∀ x : ℝ, IsPreconnected (A ∩ Complex.re ⁻¹' {x}) := fun x =>
    isPreconnected_slice fun y₁ y y₂ h₁ h₂ a b =>
      ⟨slice_between hlam ht (Or.inr h₂.2) a b h₁.1 h₂.1, le_trans b h₂.2⟩
  have hslB : ∀ x : ℝ, IsPreconnected (B ∩ Complex.re ⁻¹' {x}) := fun x =>
    isPreconnected_slice fun y₁ y y₂ h₁ h₂ a b =>
      ⟨slice_between hlam ht (Or.inl h₁.2) a b h₁.1 h₂.1, le_trans h₁.2 a⟩
  have hP : ∀ z ∈ D, -t ≤ profile g z.re z.im := fun z hz => neg_le_profile hlam ht.le hz
  have hone : ∀ x y, (y ≤ 0 ∨ ∀ i : Fin g, halfWidth g ≤ |x - centre g i|) →
      -t ≤ profile g x y → (⟨x, y⟩ : ℂ) ∈ D := fun x y h hp => by
    show 0 ≤ levelRegion g lam t ⟨x, y⟩
    simp only [levelRegion, weight_eq_one h]
    linarith
  -- the shadow of the region is an interval
  have hlowpt : ∀ {z₁ z₃ : ℂ} {x : ℝ}, z₁ ∈ D → z₃ ∈ D → z₁.re ≤ x → x ≤ z₃.re →
      ∃ y ≤ 0, (⟨x, y⟩ : ℂ) ∈ A ∧ -t ≤ profile g x y := fun {z₁ z₃ x} h₁ h₃ hl hr => by
    by_contra hne
    have h₂ : ∀ y, profile g x y < -t := fun y => by
      by_contra hy
      rw [not_lt] at hy
      have hy' : -t ≤ profile g x (-|y|) := by
        rcases abs_choice y with h | h <;> simpa [h, profile_neg] using hy
      exact hne ⟨_, neg_nonpos.2 (abs_nonneg y),
        ⟨hone _ _ (Or.inl (neg_nonpos.2 (abs_nonneg y))) hy', neg_nonpos.2 (abs_nonneg y)⟩, hy'⟩
    obtain ⟨xm, y, hy, hm, hd⟩ :=
      exists_critical_between hl hr (neg_pos.2 ht) (hP _ h₁) (hP _ h₃) h₂
    exact profile_regular hlam hbelow hy hm hd
  -- a cut bridge is reached from its rim
  have hhalfline : ∀ (i : Fin g) (e : ℝ), e = 1 ∨ e = -1 → ∀ (z₁ : ℂ) (x₂ d₃ : ℝ), z₁ ∈ B →
      0 ≤ e * (z₁.re - centre g i) → e * (z₁.re - centre g i) ≤ e * (x₂ - centre g i) →
      e * (x₂ - centre g i) ≤ d₃ → d₃ ≤ halfWidth g →
      (∃ y, 0 ≤ y ∧ (⟨centre g i + e * d₃, y⟩ : ℂ) ∈ D) →
      ∃ y, 0 ≤ y ∧ (⟨x₂, y⟩ : ℂ) ∈ D := by
    intro i e he z₁ x₂ d₃ hz₁ h0 h12 h23 hd₃ h₃
    by_contra hne
    have hee : e * e = 1 := by rcases he with rfl | rfl <;> ring
    have hinv : ∀ x : ℝ, centre g i + e * (e * (x - centre g i)) = x := fun x => by
      linear_combination (x - centre g i) * hee
    obtain ⟨x₀, y₀, hx₀⟩ := hhalf i e he
    have hyB : ∀ {x y : ℝ}, |x - centre g i| ≤ halfWidth g → 0 ≤ y → (⟨x, y⟩ : ℂ) ∈ D →
        0 < y := fun {x y} hx hy hxy => by
      have := (bridge_of_profile_nonneg hx ((neg_nonneg.2 ht.le).trans (hP _ hxy))).1
      rw [abs_of_nonneg hy] at this
      linarith [halfWidth_pos i]
    have habs : ∀ {d : ℝ}, 0 ≤ d → d ≤ halfWidth g →
        |centre g i + e * d - centre g i| ≤ halfWidth g := fun h0 h1 => by
      rw [slab_point i he h0]
      exact h1
    let φ : ℂ → ℝ := fun z => e * (z.re - centre g i)
    have hφ : Continuous φ :=
      continuous_const.mul (Complex.continuous_re.sub continuous_const)
    have hK : IsCompact (B ∩ φ ⁻¹' Icc (e * (x₂ - centre g i)) d₃) :=
      hB.inter_right (isClosed_Icc.preimage hφ)
    have hφd : ∀ d y, φ ⟨centre g i + e * d, y⟩ = d := fun d y => by
      show e * (centre g i + e * d - centre g i) = d
      linear_combination d * hee
    obtain ⟨y₃, hy₃, hy₃D⟩ := h₃
    have h₃mem : (⟨centre g i + e * d₃, y₃⟩ : ℂ) ∈ B ∩ φ ⁻¹' Icc (e * (x₂ - centre g i)) d₃ :=
      ⟨⟨hy₃D, hy₃⟩, by rw [mem_preimage, hφd]; exact ⟨h23, le_rfl⟩⟩
    obtain ⟨z, ⟨hzB, hz⟩, hmin⟩ := hK.exists_isMinOn ⟨_, h₃mem⟩ hφ.continuousOn
    have hzre : centre g i + e * φ z = z.re := hinv z.re
    have hzlt : e * (x₂ - centre g i) < φ z := hz.1.lt_of_ne fun h => by
      refine hne ⟨z.im, hzB.2, ?_⟩
      have hzx : x₂ = z.re := by rw [← hinv x₂, h, hzre]
      rw [hzx]
      exact hzB.1
    have hφ0 : 0 ≤ φ z := (h0.trans h12).trans hz.1
    have hslab : |z.re - centre g i| ≤ halfWidth g := by
      rw [← hzre]
      exact habs hφ0 (hz.2.trans hd₃)
    have hzim : 0 < z.im := hyB hslab hzB.2 hzB.1
    have hmax : ∀ y, 0 ≤ y → F ⟨z.re, y⟩ ≤ 0 := fun y hy => not_lt.1 fun hpos => by
      have hc' : Continuous fun d : ℝ => (⟨centre g i + e * d, y⟩ : ℂ) :=
        Complex.equivRealProdCLM.symm.continuous.comp ((continuous_const.add
          (continuous_const.mul continuous_id)).prodMk continuous_const)
      have hev : ∀ᶠ d in 𝓝 (φ z), 0 < F ⟨centre g i + e * d, y⟩ :=
        continuousAt_const.eventually_lt
          ((continuous_levelRegion g lam t).comp hc').continuousAt
          (by simpa only [Function.comp_apply, hzre, id_eq] using hpos)
      obtain ⟨d, hd0, hd⟩ :=
        ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hzlt)).exists
      have hmem : (⟨centre g i + e * d, y⟩ : ℂ) ∈ B ∩ φ ⁻¹' Icc (e * (x₂ - centre g i)) d₃ :=
        ⟨⟨hd0.le, hy⟩, by rw [mem_preimage, hφd]; exact ⟨hd.1.le, hd.2.le.trans hz.2⟩⟩
      have hm : φ z ≤ φ ⟨centre g i + e * d, y⟩ := hmin hmem
      rw [hφd] at hm
      linarith [hd.2]
    have hzero : F z = 0 := le_antisymm (hmax z.im hzB.2) hzB.1
    let q : EuclideanSpace ℝ (Fin 3) := !₂[z.re, z.im, 0]
    have hqh : height g lam q = t := (height_eq_iff hlam).2 (by simpa [q] using hzero.symm)
    have hqd : e * (q 0 - centre g i) ∈ Icc 0 (halfWidth g) := ⟨hφ0, hz.2.trans hd₃⟩
    obtain ⟨-, huniq⟩ := hx₀ q hqd hzim
    have hy1 : fderiv ℝ (height g lam) q (EuclideanSpace.single 1 1) = 0 := by
      have hline : HasDerivAt (fun s : ℝ => height g lam (q + s • EuclideanSpace.single 1 1))
          (fderiv ℝ (height g lam) q (EuclideanSpace.single 1 1)) 0 :=
        ((contDiff_height hlam).differentiable (by simp) q).hasFDerivAt.hasLineDerivAt _
      refine IsLocalMin.hasDerivAt_eq_zero ?_ hline
      filter_upwards [Ioi_mem_nhds (neg_lt_zero.2 hzim)] with s hs
      have h := hmax (z.im + s) (by linarith [mem_Ioi.1 hs])
      simp only [hFdef, levelRegion] at h
      have he : height g lam (q + s • EuclideanSpace.single 1 1) =
          -profile g z.re (z.im + s) / weight g lam z.re (z.im + s) := by
        simp [height, q]
      rw [zero_smul, add_zero, hqh, he, le_div_iff₀ (zero_lt_one.trans_le (one_le_weight hlam _ _))]
      linarith
    have hy2 : fderiv ℝ (height g lam) q (EuclideanSpace.single 2 1) = 0 :=
      fderiv_height_eq_zero hlam (by simp [q])
        (Eventually.of_forall fun s => le_of_eq (by simp [q]))
    have hq := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) (huniq hqh hy1 hy2)
    simp only [q, Matrix.cons_val_zero] at hq
    have hz₁slab : |z₁.re - centre g i| ≤ halfWidth g := by
      rw [← hinv z₁.re]
      exact habs h0 (h12.trans (h23.trans hd₃))
    have hle := (hx₀ !₂[z₁.re, z₁.im, 0]
      ⟨by simpa using h0, by simpa using h12.trans (h23.trans hd₃)⟩
      (by simpa using hyB hz₁slab hz₁.2 hz₁.1)).1 ((height_le_iff hlam).2 hz₁.1)
    simp only [Matrix.cons_val_zero] at hle
    rw [← hq] at hle
    simp only [φ, mul_sub] at hzlt h12
    linarith
  -- the middles of the holes are not in the upper part
  have hmid : ∀ (i : Fin g) (z : ℂ), z ∈ B → z.re ≠ centre g i := fun i z hz h => by
    have h1 : z.im ≤ 0 := by
      have := hcut i !₂[z.re, z.im, 0] (by simpa using h) ((height_le_iff hlam).2 hz.1)
      simpa using this
    have hb := (bridge_of_profile_nonneg (x := z.re) (y := z.im) (i := i)
      (by simp [h, (halfWidth_pos i).le]) ((neg_nonneg.2 ht.le).trans (hP z hz.1))).1
    rw [le_antisymm h1 hz.2, abs_zero] at hb
    linarith [halfWidth_pos i]
  -- the teeth
  have hcent : ∀ {i j : Fin g}, i < j → centre g i < centre g j := fun {i j} h => by
    have hg' : (0 : ℝ) < g := Nat.cast_pos.2 hg
    have h' : (i : ℝ) < j := Nat.cast_lt.2 h
    unfold centre
    have := div_lt_div_of_pos_right (by linarith : 2 * (i : ℝ) + 1 < 2 * j + 1) hg'
    linarith
  let s : ℕ → ℝ := fun k => if k = 0 then -2 else if k ≤ g then centre g (k - 1) else 2
  let T : ℕ → Set ℂ := fun k => B ∩ Complex.re ⁻¹' Icc (s k) (s (k + 1))
  have hbox : ∀ z ∈ D, |z.re| ≤ 1 := fun z hz => abs_le_one_iff_mul_self_le_one.2 (by
    nlinarith [sq_add_sq_le_of_profile_nonneg ((neg_nonneg.2 ht.le).trans (hP z hz)),
      sq_nonneg z.im])
  have hcone : ∀ i : Fin g, |centre g i| ≤ 1 := fun i =>
    Bounds.abs_le_one_of_slab (i := i) (by simp [(halfWidth_pos i).le])
  have hcbox : ∀ i : Fin g, |centre g i| < 2 := fun i => (hcone i).trans_lt one_lt_two
  have hs0 : s 0 = -2 := by simp [s]
  have hsucc : ∀ i : Fin g, s (i + 1) = centre g i := fun i => by
    simp [s, Nat.succ_le_of_lt i.2]
  have hsg : s (g + 1) = 2 := by simp [s]
  have hsle : ∀ k ≤ g, s k ≤ s (k + 1) := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [hs0, hsucc ⟨0, hg⟩]
      linarith [(abs_lt.1 (hcbox ⟨0, hg⟩)).1]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rcases eq_or_lt_of_le hk with he | hlt
    · rw [he, hsg, ← he, hsucc ⟨j, hk⟩]
      linarith [(abs_lt.1 (hcbox ⟨j, hk⟩)).2]
    · rw [hsucc ⟨j, hk⟩, hsucc ⟨j + 1, hlt⟩]
      exact (hcent (Fin.mk_lt_mk.2 (Nat.lt_succ_self j))).le
  have hsideC : ∀ k ≤ g, ∀ i : Fin g, centre g i ≤ s k ∨ s (k + 1) ≤ centre g i := fun k hk i => by
    rcases lt_or_ge (i : ℕ) k with h | h
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [hsucc ⟨j, hk⟩]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ h) with he | hl
      · exact Or.inl (le_of_eq (congrArg (centre g) he))
      · exact Or.inl (hcent hl).le
    · rw [hsucc ⟨k, h.trans_lt i.2⟩]
      rcases eq_or_lt_of_le h with he | hl
      · exact Or.inr (le_of_eq (congrArg (centre g) he))
      · exact Or.inr (hcent hl).le
  have hTc : ∀ k, IsCompact (T k) := fun k =>
    hB.inter_right (isClosed_Icc.preimage Complex.continuous_re)
  have hTsl : ∀ k (x : ℝ), IsPreconnected (T k ∩ Complex.re ⁻¹' {x}) := fun k x => by
    by_cases hx : x ∈ Icc (s k) (s (k + 1))
    · convert hslB x using 1
      exact Set.ext fun z => ⟨fun hz => ⟨hz.1.1, hz.2⟩,
        fun hz => ⟨⟨hz.1, by rw [mem_preimage, hz.2]; exact hx⟩, hz.2⟩⟩
    · convert isPreconnected_empty using 1
      exact eq_empty_iff_forall_notMem.2 fun z hz => hx (hz.2 ▸ hz.1.2)
  have hTpre : ∀ k ≤ g, IsPreconnected (T k) := fun k hk => by
    refine isPreconnected_of_slices (hTc k) (hTsl k) (isPreconnected_iff_ordConnected.2 ⟨?_⟩)
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₃, hz₃, rfl⟩ x ⟨hl, hr⟩
    suffices ∃ y, 0 ≤ y ∧ (⟨x, y⟩ : ℂ) ∈ D by
      obtain ⟨y, hy, hyD⟩ := this
      exact ⟨⟨x, y⟩, ⟨⟨hyD, hy⟩, hz₁.2.1.trans hl, hr.trans hz₃.2.2⟩, rfl⟩
    have hout : ∀ x', (∀ i : Fin g, halfWidth g ≤ |x' - centre g i|) → z₁.re ≤ x' → x' ≤ z₃.re →
        ∃ y, 0 ≤ y ∧ (⟨x', y⟩ : ℂ) ∈ D := fun x' hx' a b => by
      obtain ⟨y, hy, -, hy'⟩ := hlowpt hz₁.1.1 hz₃.1.1 a b
      exact ⟨-y, by linarith, hone _ _ (Or.inr hx') (by rwa [profile_neg])⟩
    by_cases hout' : ∀ i : Fin g, halfWidth g ≤ |x - centre g i|
    · exact hout x hout' hl hr
    simp only [not_forall, not_le] at hout'
    obtain ⟨i, hi⟩ := hout'
    have ha := halfWidth_pos i
    have hrim : ∀ {e : ℝ}, e = 1 ∨ e = -1 → ∀ j : Fin g, halfWidth g ≤
        |centre g i + e * halfWidth g - centre g j| := fun {e} he j => by
      by_cases hij : i = j
      · subst hij
        rw [slab_point i he ha.le]
      · have := lt_abs_sub_centre hij (x := centre g i + e * halfWidth g)
          (by rw [slab_point i he ha.le])
        linarith
    rcases hsideC k hk i with hci | hci
    · refine hhalfline i 1 (Or.inl rfl) z₁ x (min (z₃.re - centre g i) (halfWidth g)) hz₁.1
        (by linarith [hz₁.2.1]) (by linarith) ?_ (min_le_right _ _) ?_
      · exact le_min (by linarith) (by linarith [(abs_lt.1 hi).2])
      rcases le_total (z₃.re - centre g i) (halfWidth g) with h | h
      · exact ⟨z₃.im, hz₃.1.2, by simpa [min_eq_left h] using hz₃.1.1⟩
      · rw [min_eq_right h]
        exact hout _ (hrim (Or.inl rfl)) (by linarith [(abs_lt.1 hi).2]) (by linarith)
    · refine hhalfline i (-1) (Or.inr rfl) z₃ x (min (centre g i - z₁.re) (halfWidth g)) hz₃.1
        (by linarith [hz₃.2.2]) (by linarith) ?_ (min_le_right _ _) ?_
      · exact le_min (by linarith) (by linarith [(abs_lt.1 hi).1])
      rcases le_total (centre g i - z₁.re) (halfWidth g) with h | h
      · exact ⟨z₁.im, hz₁.1.2, by simpa [min_eq_left h] using hz₁.1.1⟩
      · rw [min_eq_right h]
        exact hout _ (hrim (Or.inr rfl)) (by linarith) (by linarith [(abs_lt.1 hi).1])
  -- the segments of the axis
  have haxis : ∀ k ≤ g, IsPreconnected (A ∩ T k) := fun k hk => by
    have hc' : Continuous fun x : ℝ => (⟨x, 0⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
    convert (isPreconnected_iff_ordConnected.2 ⟨fun a ha b hb x hx => ?_⟩ :
      IsPreconnected {x : ℝ | (⟨x, 0⟩ : ℂ) ∈ A ∩ T k}).image _ hc'.continuousOn using 1
    · refine Set.ext fun z => ⟨fun hz => ⟨z.re, ?_, Complex.ext rfl
        (le_antisymm hz.2.1.2 hz.1.2)⟩, ?_⟩
      · show (⟨z.re, 0⟩ : ℂ) ∈ A ∩ T k
        rw [show (⟨z.re, 0⟩ : ℂ) = z from Complex.ext rfl (le_antisymm hz.2.1.2 hz.1.2)]
        exact hz
      · rintro ⟨x, hx, rfl⟩
        exact hx
    · have hp : -t ≤ profile g x 0 := not_lt.1 fun hlt => by
        obtain ⟨xm, hm, hd⟩ := exists_critical_axis hx.1 hx.2 (neg_pos.2 ht) (hP _ ha.1.1)
          (hP _ hb.1.1) hlt fun j => (hsideC k hk j).imp (le_trans · ha.2.2.1) hb.2.2.2.trans
        exact profile_regular hlam hbelow le_rfl hm hd
      have hxD := hone x 0 (Or.inl le_rfl) hp
      exact ⟨⟨hxD, le_refl (0 : ℝ)⟩, ⟨hxD, le_refl (0 : ℝ)⟩, ha.2.2.1.trans hx.1,
        hx.2.trans hb.2.2.2⟩
  have hgap : ∀ k ≤ g, (A ∩ T k).Nonempty := fun k hk => by
    let a := if k = 0 then (-1 : ℝ) else s k + radius g
    let b := if k = g then (1 : ℝ) else s (k + 1) - radius g
    have hr : 0 < radius g := by
      rw [radius_eq]
      linarith [halfWidth_pos (⟨0, hg⟩ : Fin g)]
    have hrad : ∀ i : Fin g, hole g i (centre g i + radius g) 0 = 0 ∧
        hole g i (centre g i - radius g) 0 = 0 := fun i => by
      simp only [hole_eq_halfWidth, ← radius_eq]
      constructor <;> ring
    have hends : profile g a 0 = 0 ∧ profile g b 0 = 0 ∧ s k ≤ a ∧ b ≤ s (k + 1) ∧ a < b := by
      have h1 : ∀ {x : ℝ}, x = -1 ∨ x = 1 → profile g x 0 = 0 := fun h => by
        rw [profile_eq]
        rcases h with rfl | rfl <;> norm_num
      have h2 : ∀ {i : Fin g} {x : ℝ}, hole g i x 0 = 0 → profile g x 0 = 0 := fun {i x} h =>
        profile_eq_zero_iff.2 (Or.inr ⟨i, h⟩)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [a]
        split_ifs with h
        · exact h1 (Or.inl rfl)
        · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          rw [hsucc ⟨j, hk⟩]
          exact h2 (hrad _).1
      · simp only [b]
        split_ifs with h
        · exact h1 (Or.inr rfl)
        · rw [hsucc ⟨k, lt_of_le_of_ne hk h⟩]
          exact h2 (hrad _).2
      · simp only [a]
        split_ifs with h
        · rw [h, hs0]
          norm_num
        · linarith
      · simp only [b]
        split_ifs with h
        · rw [h, hsg]
          norm_num
        · linarith
      · simp only [a, b]
        split_ifs with h h' h'
        · omega
        · subst h
          rw [hsucc ⟨0, hg⟩]
          linarith [neg_one_lt_centre_sub_radius (⟨0, hg⟩ : Fin g),
            show centre g (⟨0, hg⟩ : Fin g) - radius g = -1 + (2 * ((⟨0, hg⟩ : Fin g) : ℝ) + 1) / g
              -
              1 / (3 * (g : ℝ)) from rfl]
        · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          rw [hsucc ⟨j, hk⟩]
          linarith [centre_add_radius_lt_one (⟨j, hk⟩ : Fin g),
            show centre g (⟨j, hk⟩ : Fin g) + radius g = -1 + (2 * ((⟨j, hk⟩ : Fin g) : ℝ) + 1) / g
              +
              1 / (3 * (g : ℝ)) from rfl]
        · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          have hj : j + 1 < g := lt_of_le_of_ne hk h'
          rw [hsucc ⟨j, hk⟩, hsucc ⟨j + 1, hj⟩]
          have h3 := three_radius_lt_abs_centre_sub (g := g) (i := ⟨j + 1, hj⟩) (j := ⟨j, hk⟩)
            (by simp [Fin.ext_iff])
          replace h3 : 3 * radius g < |centre g (j + 1) - centre g j| := h3
          rw [abs_of_pos (sub_pos.2
            (hcent (i := ⟨j, hk⟩) (j := ⟨j + 1, hj⟩) (Nat.lt_succ_self j)))] at h3
          linarith
    obtain ⟨hPa, hPb, hsa, hbs, hab⟩ := hends
    have hcx : Continuous fun x => profile g x 0 :=
      ((contDiff_planeProfile (g := g) (n := 0)).continuous).comp
        (continuous_id.prodMk continuous_const)
    obtain ⟨x, hx, hmax⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMaxOn
      (nonempty_Icc.2 hab.le) hcx.continuousOn
    have hpos : 0 < profile g x 0 := by
      refine lt_of_lt_of_le ?_ (hmax (show (a + b) / 2 ∈ Icc a b from
        ⟨by linarith, by linarith⟩))
      show 0 < profile g ((a + b) / 2) 0
      rw [profile_eq]
      have ha1 : -1 ≤ a := by
        simp only [a]
        split_ifs with h
        · exact le_rfl
        · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          rw [hsucc ⟨j, hk⟩]
          linarith [(abs_le.1 (hcone ⟨j, hk⟩)).1]
      have hb1 : b ≤ 1 := by
        simp only [b]
        split_ifs with h
        · exact le_rfl
        · rw [hsucc ⟨k, lt_of_le_of_ne hk h⟩]
          linarith [(abs_le.1 (hcone ⟨k, lt_of_le_of_ne hk h⟩)).2]
      refine mul_pos (by nlinarith) (Finset.prod_pos fun i _ => ?_)
      rw [hole_eq_halfWidth, ← radius_eq]
      rcases hsideC k hk i with hi | hi
      · have : radius g ≤ a - centre g i := by
          simp only [a]
          split_ifs with h
          · exfalso
            rw [h, hs0] at hi
            linarith [(abs_lt.1 (hcbox i)).1]
          · linarith
        nlinarith
      · have : radius g ≤ centre g i - b := by
          simp only [b]
          split_ifs with h
          · exfalso
            rw [h, hsg] at hi
            linarith [(abs_lt.1 (hcbox i)).2]
          · linarith
        nlinarith
    have hp : -t ≤ profile g x 0 := not_lt.1 fun hlt => by
      have hxa : a < x := hx.1.lt_of_ne fun h => by rw [← h, hPa] at hpos; exact lt_irrefl _ hpos
      have hxb : x < b := hx.2.lt_of_ne fun h => by rw [h, hPb] at hpos; exact lt_irrefl _ hpos
      refine profile_regular hlam hbelow le_rfl ⟨hpos, hlt⟩
        (fderiv_planeProfile_eq_zero ((hmax.isLocalMax (Icc_mem_nhds hxa hxb)).hasDerivAt_eq_zero
          ((((contDiff_planeProfile (g := g) (n := 1)).differentiable one_ne_zero (x, 0)
            ).hasFDerivAt.comp_hasDerivAt x
              ((hasDerivAt_id x).prodMk (hasDerivAt_const x (0 : ℝ)))) :)) ?_)
      have hA' := (factors_pos_of_profile_pos hpos)
      exact (hasDerivAt_profile_snd hA'.1.ne' fun j => (hA'.2 j).ne').congr_deriv (by ring)
    have hxD := hone x 0 (Or.inl le_rfl) hp
    exact ⟨⟨x, 0⟩, ⟨hxD, le_refl (0 : ℝ)⟩, ⟨hxD, le_refl (0 : ℝ)⟩, hsa.trans hx.1,
      hx.2.trans hbs⟩
  have hApre : IsPreconnected A := by
    refine isPreconnected_of_slices hA hslA (isPreconnected_iff_ordConnected.2 ⟨?_⟩)
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₃, hz₃, rfl⟩ x ⟨hl, hr⟩
    obtain ⟨y, -, hyA, -⟩ := hlowpt hz₁.1 hz₃.1 hl hr
    exact ⟨_, hyA, rfl⟩
  -- the parts glued
  let E : ℕ → Set ℂ := fun k => A ∪ B ∩ Complex.re ⁻¹' Icc (s 0) (s k)
  have hmono : ∀ k ≤ g + 1, s 0 ≤ s k := fun k hk => by
    induction k with
    | zero => exact le_rfl
    | succ n ih => exact (ih (by omega)).trans (hsle n (by omega))
  have hEsucc : ∀ k ≤ g, E (k + 1) = E k ∪ T k := fun k hk => by
    simp only [E, T, union_assoc, ← inter_union_distrib_left, ← preimage_union,
      Icc_union_Icc_eq_Icc (hmono k (by omega)) (hsle k hk)]
  have hseam : ∀ k ≤ g, E k ∩ T k = A ∩ T k := fun k hk => Set.ext fun z => by
    refine ⟨fun ⟨hE, hT⟩ => hE.elim (fun h => ⟨h, hT⟩) fun h => ?_, fun h => ⟨Or.inl h.1, h.2⟩⟩
    exfalso
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · linarith [hT.2.1, h.2.2, hs0, (abs_le.1 (hbox z hT.1.1)).1]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact hmid ⟨j, hk⟩ z hT.1 (le_antisymm (h.2.2.trans_eq (hsucc ⟨j, hk⟩))
        ((hsucc ⟨j, hk⟩).ge.trans hT.2.1))
  have hE0 : E 0 = A := by
    refine union_eq_left.2 fun z hz => ?_
    exfalso
    linarith [hz.2.2, hs0, (abs_le.1 (hbox z hz.1.1)).1]
  have hEg : E (g + 1) = D := Set.ext fun z => ⟨fun h => h.elim (fun h => h.1) fun h => h.1.1,
    fun h => (le_total z.im 0).elim (fun h' => Or.inl ⟨h, h'⟩) fun h' => Or.inr ⟨⟨h, h'⟩,
      by rw [hs0]; linarith [(abs_le.1 (hbox z h)).1], by
        rw [hsg]; linarith [(abs_le.1 (hbox z h)).2]⟩⟩
  have hkey : ∀ k ≤ g + 1, IsLogTrivial (E k) ∧ IsPreconnected (E k) := fun k hk => by
    induction k with
    | zero => exact hE0 ▸ ⟨Normalisation.isLogTrivial_of_slices hA hslA, hApre⟩
    | succ n ih =>
      obtain ⟨hlog, hpre⟩ := ih (by omega)
      have hn : n ≤ g := by omega
      rw [hEsucc n hn]
      have hEc : IsClosed (E n) := hA.isClosed.union
        (hB.isClosed.inter (isClosed_Icc.preimage Complex.continuous_re))
      refine ⟨fun f hf hf0 => HasLogOn.union hEc (hTc n).isClosed
        (hseam n hn ▸ haxis n hn) (hlog f (hf.mono subset_union_left)
          fun z hz => hf0 z (Or.inl hz))
        (Normalisation.isLogTrivial_of_slices (hTc n) (hTsl n) f (hf.mono subset_union_right)
          fun z hz => hf0 z (Or.inr hz)), ?_⟩
      obtain ⟨z, hzA, hzT⟩ := hgap n hn
      exact hpre.union z (Or.inl hzA) hzT (hTpre n hn)
  obtain ⟨hlog, hpre⟩ := hkey (g + 1) le_rfl
  rw [hEg] at hlog hpre
  obtain ⟨z₀, hz₀, -⟩ := hgap 0 hg.le
  refine Normalisation.exists_diffeomorph_sphere_of_double (continuous_levelRegion g lam t) hD
    hlog ⟨⟨z₀, hz₀.1⟩, hpre⟩ (fun z hz => ?_) hΨ hΨi ?_
  · by_contra hz'
    have hev : ∀ᶠ w in 𝓝 z, 0 ≤ F w := by
      rw [mem_closure_iff_frequently, not_frequently] at hz'
      exact hz'.mono fun w hw => not_lt.1 hw
    let q : EuclideanSpace ℝ (Fin 3) := !₂[z.re, z.im, 0]
    have hqh : height g lam q = t := (height_eq_iff hlam).2 (by simpa [q] using hz.symm)
    refine hreg q hqh (ContinuousLinearMap.ext fun v => fderiv_height_eq_zero hlam (by simp [q]) ?_)
    rw [hqh]
    have hz0 : F ⟨q 0, q 1⟩ = 0 := by simpa [q] using hz
    rw [← hFdef, hz0]
    have hcont : Continuous fun s : ℝ => (⟨q 0 + s * v 0, q 1 + s * v 1⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        ((continuous_const.add (continuous_id.mul continuous_const)).prodMk
          (continuous_const.add (continuous_id.mul continuous_const)))
    have h0 : Tendsto (fun s : ℝ => (⟨q 0 + s * v 0, q 1 + s * v 1⟩ : ℂ)) (𝓝 0) (𝓝 z) := by
      have h := hcont.tendsto 0
      simpa [q] using h
    exact h0.eventually hev
  · exact hΨr.trans (Set.ext fun q => height_eq_iff hlam)

end FusionFieldTheory.Handles.Tower
