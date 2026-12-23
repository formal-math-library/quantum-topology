/-
A curve that enters the half-space from a boundary point is straightened by a homeomorphism.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.Basic
import Canon.Lemmas.Jordan.Arc

/-!
# Straightening the germ of a curve at the boundary

A regular curve which starts at a boundary point of the half-space `0 ≤ d` of `ℝ × ℂ`, possibly
tangent to the boundary plane, meets each small sphere about this point once.  On each of these
spheres a shear followed by the radial projection carries the point of the curve to the pole and
fixes the equator, so a homeomorphism with small support, which fixes the boundary plane, carries
the germ of the curve onto the normal line.

## Main statements

* `GermShear.exists_homeomorph`: the homeomorphism.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter

noncomputable section

namespace GermShear

/-- The Euclidean length of a point of `ℝ × ℂ`. -/
def length (p : ℝ × ℂ) : ℝ :=
  √(p.1 ^ 2 + ‖p.2‖ ^ 2)

theorem continuous_length : Continuous length := by
  unfold length
  fun_prop

theorem norm_le_length (p : ℝ × ℂ) : ‖p‖ ≤ length p := by
  rw [Prod.norm_def, max_le_iff]
  constructor
  · rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg ‖p.2‖])
  · exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg p.1])

theorem length_eq_zero_iff (p : ℝ × ℂ) : length p = 0 ↔ p = 0 := by
  refine ⟨fun h => norm_le_zero_iff.1 (h ▸ norm_le_length p), ?_⟩
  rintro rfl
  simp [length]

theorem length_pos {p : ℝ × ℂ} (hp : p ≠ 0) : 0 < length p :=
  lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm fun h => hp ((length_eq_zero_iff p).1 h))

theorem length_smul (k : ℝ) (p : ℝ × ℂ) : length (k • p) = |k| * length p := by
  simp only [length, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, smul_eq_mul]
  rw [show (k * p.1) ^ 2 + (|k| * ‖p.2‖) ^ 2 = |k| ^ 2 * (p.1 ^ 2 + ‖p.2‖ ^ 2) by
    rw [mul_pow, mul_pow, ← sq_abs k]; ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (abs_nonneg k)]

/-- On each sphere about the origin the shear by a multiple of the first coordinate, followed by
the radial projection to the sphere. -/
def shear (l : ℝ → ℂ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (length p / length (p.1, p.2 - p.1 • l (length p))) • (p.1, p.2 - p.1 • l (length p))

theorem shear_ne_zero (l : ℝ → ℂ) {p : ℝ × ℂ} (hp : p ≠ 0) :
    (p.1, p.2 - p.1 • l (length p)) ≠ 0 := by
  intro h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [Prod.fst_zero] at h1
  simp only [h1, zero_smul, sub_zero, Prod.snd_zero] at h2
  exact hp (Prod.ext h1 h2)

theorem length_shear (l : ℝ → ℂ) (p : ℝ × ℂ) : length (shear l p) = length p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [shear, length]
  have h := length_pos (shear_ne_zero l hp)
  rw [shear, length_smul, abs_div, abs_of_pos h, abs_of_pos (length_pos hp),
    div_mul_cancel₀ _ h.ne']

theorem shear_shear (l : ℝ → ℂ) (p : ℝ × ℂ) : shear (-l) (shear l p) = p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [shear, length]
  have h := length_pos (shear_ne_zero l hp)
  set k := length p / length (p.1, p.2 - p.1 • l (length p))
  have hk : 0 < k := div_pos (length_pos hp) h
  have hv : ((shear l p).1,
      (shear l p).2 - (shear l p).1 • (-l) (length (shear l p))) = k • p := by
    rw [length_shear]
    refine Prod.ext rfl ?_
    show k • (p.2 - p.1 • l (length p)) - (k • p.1) • (-l) (length p) = k • p.2
    simp only [Pi.neg_apply, smul_eq_mul, smul_sub, smul_neg, sub_neg_eq_add, mul_smul]
    abel
  show (length (shear l p) / length _) • _ = p
  rw [hv, length_shear, length_smul, abs_of_pos hk, smul_smul]
  rw [show length p / (k * length p) * k = 1 by
    field_simp [hk.ne', (length_pos hp).ne'], one_smul]

theorem shear_of_eq_zero (l : ℝ → ℂ) {p : ℝ × ℂ} (h : p.1 • l (length p) = 0) : shear l p = p := by
  simp only [shear, h, sub_zero]
  rcases eq_or_ne p 0 with rfl | hp
  · simp [length]
  · rw [div_self (length_pos hp).ne', one_smul]

theorem continuous_shear {l : ℝ → ℂ} (hl : ContinuousOn l (Ioi 0)) : Continuous (shear l) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  rcases eq_or_ne p 0 with rfl | hp
  · rw [ContinuousAt, shear_of_eq_zero l (by simp)]
    refine squeeze_zero_norm (fun q => (norm_le_length _).trans (length_shear l q).le) ?_
    exact (continuous_length.tendsto' 0 0 (by simp [length]))
  · have hL : ContinuousAt (fun q : ℝ × ℂ => l (length q)) p :=
      ContinuousAt.comp (g := l) (hl.continuousAt (Ioi_mem_nhds (length_pos hp)))
        continuous_length.continuousAt
    have hv : ContinuousAt (fun q : ℝ × ℂ => (q.1, q.2 - q.1 • l (length q))) p :=
      continuousAt_fst.prodMk (continuousAt_snd.sub (continuousAt_fst.smul hL))
    exact (continuous_length.continuousAt.div (continuous_length.continuousAt.comp hv)
      (length_pos (shear_ne_zero l hp)).ne').smul hv

/-- **Straightening a germ.**  A regular curve which starts at the origin and then runs in
`0 < d` has its germ carried onto the normal line by a homeomorphism of `ℝ × ℂ` which fixes the
boundary plane and the points of length at least `ε`, and keeps the half-space. -/
theorem exists_homeomorph {γ : ℝ → ℝ × ℂ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 t₀)) (h0 : γ 0 = 0) (hd : derivWithin γ (Icc 0 t₀) 0 ≠ 0)
    (hpos : ∀ t ∈ Ioc 0 t₀, 0 < (γ t).1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : ℝ × ℂ ≃ₜ ℝ × ℂ) (t₁ : ℝ), 0 < t₁ ∧ t₁ ≤ t₀ ∧
      (∀ p, ε ≤ length p ∨ p.1 = 0 → G p = p) ∧ (∀ p, length (G p) = length p) ∧
      (∀ p, 0 ≤ (G p).1 ↔ 0 ≤ p.1) ∧ (∀ p, (G p).1 = 0 → p.1 = 0) ∧
      ∀ t ∈ Icc 0 t₁, (G (γ t)).2 = 0 := by
  set v := derivWithin γ (Icc 0 t₀) 0
  have hu : UniqueDiffOn ℝ (Icc 0 t₀) := uniqueDiffOn_Icc ht₀
  have hD : ∀ t ∈ Icc 0 t₀,
      HasDerivWithinAt γ (derivWithin γ (Icc 0 t₀) t) (Icc 0 t₀) t := fun t ht =>
    ((hγ.differentiableOn (by simp)) t ht).hasDerivWithinAt
  have hD0 := hD 0 ⟨le_rfl, ht₀.le⟩
  -- the square of the length increases near `0`
  let D := fun t : ℝ => (γ t).1 * (derivWithin γ (Icc 0 t₀) t).1 +
    ⟪(γ t).2, (derivWithin γ (Icc 0 t₀) t).2⟫
  have hlim : Tendsto (fun t => t⁻¹ * D t) (𝓝[Ioc 0 t₀] 0) (𝓝 (v.1 * v.1 + ⟪v.2, v.2⟫)) := by
    have hs : Tendsto (fun t => t⁻¹ • γ t) (𝓝[Ioc 0 t₀] 0) (𝓝 v) := by
      have h := hasDerivWithinAt_iff_tendsto_slope.1 hD0
      rw [show Icc 0 t₀ \ {(0 : ℝ)} = Ioc 0 t₀ by
        ext t; simp [lt_iff_le_and_ne, eq_comm, and_assoc]] at h
      refine h.congr fun t => ?_
      simp [slope_def_module, h0]
    have hc : Tendsto (fun t => derivWithin γ (Icc 0 t₀) t) (𝓝[Ioc 0 t₀] 0) (𝓝 v) :=
      ((hγ.continuousOn_derivWithin hu le_rfl) 0 ⟨le_rfl, ht₀.le⟩).mono Ioc_subset_Icc_self
    refine (((continuous_fst.tendsto _).comp hs).mul ((continuous_fst.tendsto _).comp hc)).add
      (((continuous_snd.tendsto _).comp hs).inner ((continuous_snd.tendsto _).comp hc))
      |>.congr fun t => ?_
    simp only [Function.comp_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      real_inner_smul_left, D]
    ring
  have hv : 0 < v.1 * v.1 + ⟪v.2, v.2⟫ := by
    rw [real_inner_self_eq_norm_sq]
    rcases Prod.ext_iff.not.1 hd |> not_and_or.1 with h | h
    · nlinarith [mul_self_pos.2 h, sq_nonneg ‖v.2‖]
    · nlinarith [mul_self_nonneg v.1, norm_pos_iff.2 h]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hlim.eventually_const_lt hv)
  set t₂ := min (δ / 2) t₀
  have ht₂ : 0 < t₂ := lt_min (by linarith) ht₀
  have hsub : Icc 0 t₂ ⊆ Icc 0 t₀ := Icc_subset_Icc_right (min_le_right _ _)
  let f := fun t : ℝ => (γ t).1 ^ 2 + ‖(γ t).2‖ ^ 2
  have hfc : ContinuousOn f (Icc 0 t₂) :=
    (((continuous_fst.comp_continuousOn hγ.continuousOn).pow 2).add
      ((continuous_snd.comp_continuousOn hγ.continuousOn).norm.pow 2)).mono hsub
  have hmono : StrictMonoOn f (Icc 0 t₂) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t => 2 * D t) (convex_Icc _ _) hfc
      (fun t ht => ?_) fun t ht => ?_
    all_goals rw [interior_Icc] at ht
    · have htI : t ∈ Ioc 0 t₀ := ⟨ht.1, ht.2.le.trans (min_le_right _ _)⟩
      have h := hD t (Ioc_subset_Icc_self htI)
      have h1 : HasDerivWithinAt (fun t => (γ t).1) (derivWithin γ (Icc 0 t₀) t).1 (Icc 0 t₀) t :=
        (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivWithinAt t h
      have h2 : HasDerivWithinAt (fun t => (γ t).2) (derivWithin γ (Icc 0 t₀) t).2 (Icc 0 t₀) t :=
        (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivWithinAt t h
      refine ((((h1.mul h1).add h2.norm_sq).congr (fun u _ => by simp [f, sq]) (by simp [f, sq]))
        |>.congr_deriv ?_).mono ((interior_subset).trans hsub)
      simp only [D]
      ring
    · have h := hball (a := t) ⟨?_, ht.1, ht.2.le.trans (min_le_right _ _)⟩
      · have hD' : 0 < D t := (mul_pos_iff_of_pos_left (inv_pos.2 ht.1)).1 h
        linarith
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
        linarith [ht.2.trans_le (min_le_left (δ / 2) t₀)]
  set n := fun t => length (γ t)
  have hn : StrictMonoOn n (Icc 0 t₂) := fun a ha b hb hab =>
    Real.sqrt_lt_sqrt (by positivity) (hmono ha hb hab)
  have hnc : ContinuousOn n (Icc 0 t₂) :=
    continuous_length.comp_continuousOn (hγ.continuousOn.mono hsub)
  have hn0 : n 0 = 0 := by simp [n, h0, length]
  set r₀ := n t₂
  have hr₀ : 0 < r₀ := hn0 ▸ hn ⟨le_rfl, ht₂.le⟩ ⟨ht₂.le, le_rfl⟩ ht₂
  have himg : n '' Icc 0 t₂ = Icc 0 r₀ := by
    have h1 := hn.monotoneOn.image_Icc_subset
    have h2 := intermediate_value_Icc ht₂.le hnc
    rw [hn0] at h1 h2
    exact Subset.antisymm h1 h2
  let T := Function.invFunOn n (Icc 0 t₂)
  have hT : ∀ r ∈ Icc 0 r₀, T r ∈ Icc 0 t₂ ∧ n (T r) = r := fun r hr =>
    have hr' : ∃ t ∈ Icc 0 t₂, n t = r := by rwa [← himg] at hr
    ⟨Function.invFunOn_mem hr', Function.invFunOn_eq hr'⟩
  have hTc : ContinuousOn T (Icc 0 r₀) :=
    himg ▸ Jordan.continuousOn_invFunOn isCompact_Icc hnc hn.injOn
  set r₁ := min r₀ ε / 2
  have hm : 0 < min r₀ ε := lt_min hr₀ hε
  have hr₁ : 0 < r₁ := by positivity
  have hr₁' : 2 * r₁ ≤ r₀ ∧ 2 * r₁ ≤ ε :=
    ⟨by simp only [r₁]; linarith [min_le_left r₀ ε], by simp only [r₁]; linarith [min_le_right r₀ ε]⟩
  let l : ℝ → ℂ := fun r =>
    (max 0 (min 1 (2 - r / r₁)) / (γ (T (min r r₀))).1) • (γ (T (min r r₀))).2
  have hTpos : ∀ r, 0 < r → T (min r r₀) ∈ Ioc 0 t₂ := by
    intro r hr
    obtain ⟨h1, h2⟩ := hT (min r r₀) ⟨le_min hr.le hr₀.le, min_le_right _ _⟩
    refine ⟨lt_of_le_of_ne h1.1 fun e => ?_, h1.2⟩
    rw [← e, hn0] at h2
    exact (lt_min hr hr₀).ne h2
  have hl : ContinuousOn l (Ioi 0) := by
    have hc : ContinuousOn (fun r => γ (T (min r r₀))) (Ioi 0) :=
      (hγ.continuousOn.mono hsub).comp (hTc.comp (by fun_prop) fun r hr =>
        ⟨le_min (le_of_lt hr) hr₀.le, min_le_right _ _⟩) fun r hr => Ioc_subset_Icc_self (hTpos r hr)
    exact ((continuous_const.max (continuous_const.min (by fun_prop))).continuousOn.div
      (continuous_fst.comp_continuousOn hc) fun r hr =>
        (hpos _ ⟨(hTpos r hr).1, (hTpos r hr).2.trans (min_le_right _ _)⟩).ne').smul
      (continuous_snd.comp_continuousOn hc)
  let G : ℝ × ℂ ≃ₜ ℝ × ℂ :=
    { toFun := shear l
      invFun := shear (-l)
      left_inv := shear_shear l
      right_inv := fun p => by simpa using shear_shear (-l) p
      continuous_toFun := continuous_shear hl
      continuous_invFun := continuous_shear hl.neg }
  have hfst : ∀ p : ℝ × ℂ, (G p).1 =
      length p / length (p.1, p.2 - p.1 • l (length p)) * p.1 := fun p => rfl
  refine ⟨G, T r₁, ?_, ((hT r₁ ⟨hr₁.le, by linarith⟩).1.2).trans (min_le_right _ _),
    fun p hp => shear_of_eq_zero l ?_, length_shear l, fun p => ?_, fun p hp => ?_,
    fun t ht => ?_⟩
  · have := hTpos r₁ hr₁
    rw [min_eq_left (by linarith : r₁ ≤ r₀)] at this
    exact this.1
  · rcases hp with hp | hp
    · have : 2 - length p / r₁ ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hr₁]
        linarith [hr₁'.2]
      simp [l, max_eq_left (min_le_of_right_le this)]
    · rw [hp, zero_smul]
  · rcases eq_or_ne p 0 with rfl | hp0
    · rw [show G 0 = 0 from shear_of_eq_zero l (by simp)]
    · rw [hfst]
      exact mul_nonneg_iff_of_pos_left
        (div_pos (length_pos hp0) (length_pos (shear_ne_zero l hp0)))
  · by_contra h
    have hp0 : p ≠ 0 := fun e => h (by rw [e]; rfl)
    rw [hfst, mul_eq_zero] at hp
    exact hp.elim (div_pos (length_pos hp0) (length_pos (shear_ne_zero l hp0))).ne' h
  · obtain ⟨hT1, hT1'⟩ := hT r₁ ⟨hr₁.le, by linarith⟩
    have htI : t ∈ Icc 0 t₂ := ⟨ht.1, ht.2.trans hT1.2⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht'
    · rw [h0, show G 0 = 0 from shear_of_eq_zero l (by simp)]
      rfl
    have hle : n t ≤ r₁ := hT1' ▸ hn.monotoneOn htI hT1 ht.2
    have hTt : T (min (n t) r₀) = t := by
      rw [min_eq_left (by linarith)]
      exact hn.injOn.leftInvOn_invFunOn htI
    have hχ : max (0 : ℝ) (min 1 (2 - n t / r₁)) = 1 := by
      rw [min_eq_left, max_eq_right zero_le_one]
      have := (div_le_one hr₁).2 hle
      linarith
    show (shear l (γ t)).2 = 0
    have e : (γ t).1 • l (length (γ t)) = (γ t).2 := by
      show (γ t).1 • ((max 0 (min 1 (2 - n t / r₁)) / (γ (T (min (n t) r₀))).1) •
        (γ (T (min (n t) r₀))).2) = _
      rw [hTt, hχ, smul_smul, mul_one_div,
        div_self (hpos t ⟨ht', ht.2.trans (hT1.2.trans (min_le_right _ _))⟩).ne', one_smul]
    simp only [shear, e, sub_self, Prod.smul_snd, smul_zero]

end GermShear
