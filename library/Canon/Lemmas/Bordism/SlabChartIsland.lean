/-
Slab charts: adding an island.
-/
import Canon.Lemmas.Bordism.SlabChartPieces
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Adding an island to a slab chart

A slab chart of a part `Q` of a two-dimensional bordism whose height is a constant `c` on a
horizontal band of the strip, and an island chart of a disjoint part `Q'` whose height is `c`
outside the unit disc, fit together to a slab chart of `Q ∪ Q'`: the island is placed in the
band.

The placement needs no periodisation: the map `(t, u) ↦ ((u - u₀) + i sin t) / r` is periodic
in `t` by itself, and on the half `cos t > 0` of each period it is an orientation-preserving
diffeomorphism onto its image, which contains the unit disc when `r < 1`.

## Main definitions

* `BordismB.islandCoord u₀ r`: the placement map.

## Main results

* `BordismB.IsSlabChartOn.exists_add_island`: adding an island.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace BordismB

variable {M N : ClosedOrientedManifold 1}

/-- The placement map of an island at the height `u₀` of the strip, with scale `r`: the point
`(t, u)` of the plane of the parameters goes to the complex number `((u - u₀) + i sin t) / r`. -/
def islandCoord (u₀ r : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.equivRealProdCLM.symm (r⁻¹ * (p.2 - u₀), r⁻¹ * Real.sin p.1)

/-- The real part of the placement map. -/
theorem islandCoord_re (u₀ r : ℝ) (p : ℝ × ℝ) : (islandCoord u₀ r p).re = r⁻¹ * (p.2 - u₀) := by
  simp [islandCoord]

/-- The imaginary part of the placement map. -/
theorem islandCoord_im (u₀ r : ℝ) (p : ℝ × ℝ) : (islandCoord u₀ r p).im = r⁻¹ * Real.sin p.1 := by
  simp [islandCoord]

/-- The placement map is smooth. -/
theorem contDiff_islandCoord (u₀ r : ℝ) : ContDiff ℝ ∞ (islandCoord u₀ r) :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    ((contDiff_const.mul (contDiff_snd.sub contDiff_const)).prodMk
      (contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst)))

/-- The placement map is invariant under the deck translations. -/
theorem islandCoord_add_deck (u₀ r : ℝ) (p : ℝ × ℝ) (k : ℤ) :
    islandCoord u₀ r (p + Knot.deck k) = islandCoord u₀ r p := by
  have h1 : (p + Knot.deck k).1 = p.1 + k * (2 * Real.pi) := by
    rw [Prod.fst_add, Knot.deck_fst]
  have h2 : (p + Knot.deck k).2 = p.2 := by
    rw [Prod.snd_add, Knot.deck_snd, add_zero]
  unfold islandCoord
  rw [h1, h2, Real.sin_add_int_mul_two_pi]

/-- A point which the placement map sends into the closed unit disc lies in the band of
half-width `r` about the height `u₀`, and the sine of its first coordinate is at most `r` in
absolute value. -/
theorem abs_le_of_norm_islandCoord_le {u₀ r : ℝ} (hr : 0 < r) {p : ℝ × ℝ}
    (hp : ‖islandCoord u₀ r p‖ ≤ 1) : |p.2 - u₀| ≤ r ∧ |Real.sin p.1| ≤ r := by
  have h1 := (Complex.abs_re_le_norm (islandCoord u₀ r p)).trans hp
  have h2 := (Complex.abs_im_le_norm (islandCoord u₀ r p)).trans hp
  rw [islandCoord_re, abs_mul, abs_of_pos (inv_pos.2 hr), inv_mul_le_iff₀ hr, mul_one] at h1
  rw [islandCoord_im, abs_mul, abs_of_pos (inv_pos.2 hr), inv_mul_le_iff₀ hr, mul_one] at h2
  exact ⟨h1, h2⟩

/-- Where the cosine is positive, the placement map identifies only deck translates. -/
theorem exists_eq_add_deck_of_islandCoord_eq {u₀ r : ℝ} (hr : 0 < r) {p p' : ℝ × ℝ}
    (hp : 0 < Real.cos p.1) (hp' : 0 < Real.cos p'.1)
    (h : islandCoord u₀ r p = islandCoord u₀ r p') : ∃ k : ℤ, p = p' + Knot.deck k := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  rw [islandCoord_re, islandCoord_re] at h1
  rw [islandCoord_im, islandCoord_im] at h2
  have hu : p.2 = p'.2 := by
    have := mul_left_cancel₀ (inv_pos.2 hr).ne' h1
    linarith
  have hsin : Real.sin p.1 = Real.sin p'.1 := mul_left_cancel₀ (inv_pos.2 hr).ne' h2
  have hcos : Real.cos p.1 = Real.cos p'.1 := by
    have e1 := Real.sin_sq_add_cos_sq p.1
    have e2 := Real.sin_sq_add_cos_sq p'.1
    rw [hsin] at e1
    have e3 : Real.cos p.1 ^ 2 = Real.cos p'.1 ^ 2 := by linarith
    exact (sq_eq_sq₀ hp.le hp'.le).1 e3
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos hsin)
  refine ⟨k, Prod.ext ?_ ?_⟩
  · rw [Prod.fst_add, Knot.deck_fst]
    linarith
  · rw [Prod.snd_add, Knot.deck_snd, add_zero]
    exact hu

/-- Every point of the open unit disc is the image under the placement map of a point at which
the cosine is positive, when the scale is at most `1`. -/
theorem exists_islandCoord_eq {u₀ r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ p : ℝ × ℝ, 0 < Real.cos p.1 ∧ islandCoord u₀ r p = z := by
  have him : |r * z.im| < 1 := by
    rw [abs_mul, abs_of_pos hr]
    calc r * |z.im| ≤ 1 * |z.im| := mul_le_mul_of_nonneg_right hr1 (abs_nonneg _)
      _ = |z.im| := one_mul _
      _ ≤ ‖z‖ := Complex.abs_im_le_norm z
      _ < 1 := hz
  have him' := abs_lt.1 him
  refine ⟨(Real.arcsin (r * z.im), u₀ + r * z.re), ?_, ?_⟩
  · change 0 < Real.cos (Real.arcsin (r * z.im))
    rw [Real.cos_arcsin]
    apply Real.sqrt_pos.2
    nlinarith [him'.1, him'.2]
  · apply Complex.ext
    · rw [islandCoord_re]
      field_simp
      ring
    · rw [islandCoord_im]
      change r⁻¹ * Real.sin (Real.arcsin (r * z.im)) = z.im
      rw [Real.sin_arcsin him'.1.le him'.2.le]
      field_simp

/-- The determinant of a real linear map of the complex plane, from the images of `1` and
`i`. -/
theorem det_eq_re_mul_im_sub (L : ℂ →L[ℝ] ℂ) :
    L.det = (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im := by
  have h := LinearMap.det_toMatrix Complex.basisOneI (L : ℂ →ₗ[ℝ] ℂ)
  rw [ContinuousLinearMap.det, ← h, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]

/-- The derivative of the placement map, read in the complex coordinate `u + i t`. -/
theorem hasFDerivAt_islandCoord_comp (u₀ r : ℝ) (w : ℂ) :
    HasFDerivAt (fun w : ℂ => islandCoord u₀ r (stripCoord w))
      ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
        ((r⁻¹ • Complex.reCLM).prod (r⁻¹ • (Real.cos w.im • Complex.imCLM)))) w := by
  have h1 : HasFDerivAt (fun w : ℂ => r⁻¹ * (w.re - u₀)) (r⁻¹ • Complex.reCLM) w :=
    (Complex.reCLM.hasFDerivAt.sub_const u₀).const_mul r⁻¹
  have h2 : HasFDerivAt (fun w : ℂ => r⁻¹ * Real.sin w.im)
      (r⁻¹ • (Real.cos w.im • Complex.imCLM)) w :=
    ((Real.hasDerivAt_sin w.im).comp_hasFDerivAt w Complex.imCLM.hasFDerivAt).const_mul r⁻¹
  exact (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp w (h1.prodMk h2)

/-- The Jacobian determinant of the placement map, read in the complex coordinate `u + i t`, is
the cosine of `t` divided by the square of the scale. -/
theorem det_fderiv_islandCoord_comp (u₀ r : ℝ) (w : ℂ) :
    (fderiv ℝ (fun w : ℂ => islandCoord u₀ r (stripCoord w)) w).det =
      r⁻¹ * (r⁻¹ * Real.cos w.im) := by
  rw [(hasFDerivAt_islandCoord_comp u₀ r w).fderiv, det_eq_re_mul_im_sub]
  simp

/-- Two maps of the plane of the parameters which agree near a point are oriented local
diffeomorphisms there together. -/
theorem IsStripDiffeoAt.congr_of_eventuallyEq {W : BordismB M N}
    {o : Manifold.Orientation (𝓡∂ 2) W.carrier} {q q' : ℝ × ℝ → W.carrier} {p : ℝ × ℝ}
    (h : IsStripDiffeoAt o q p) (heq : q =ᶠ[𝓝 p] q') : IsStripDiffeoAt o q' p := by
  rw [isStripDiffeoAt_iff] at h ⊢
  have h1 : Tendsto stripCoord (𝓝 (stripCoord.symm p)) (𝓝 p) := by
    have := stripCoord.continuous.continuousAt (x := stripCoord.symm p)
    rwa [ContinuousAt, ContinuousLinearEquiv.apply_symm_apply] at this
  have heq' : q ∘ stripCoord =ᶠ[𝓝 (stripCoord.symm p)] q' ∘ stripCoord := h1.eventually heq
  exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h.1 heq',
    h.2.congr_of_eventuallyEq heq'⟩

/-- **Adding an island.**  Let `(g, ψ)` be a slab chart of the part `Q` whose height is the
constant `c`, not strictly between `a` and `b`, on the band `v < u < v'` inside the strip, and
let `(G, d)` be an island chart of a part `Q'` disjoint from `Q`, with the height `c` outside
the unit disc.  Then there is a slab chart of `Q ∪ Q'` whose height is `g` off the lower half
`v < u < (v + v') / 2` of the band. -/
theorem IsSlabChartOn.exists_add_island {W : BordismB M N} {f : W.carrier → ℝ} {a b c : ℝ}
    {Q Q' : Set W.carrier} {g : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → W.carrier} {G : ℂ → ℝ}
    {d : ℂ → W.carrier} (h : IsSlabChartOn W f a b Q g ψ) (hc : c ∉ Ioo a b) {v v' : ℝ}
    (hv : 0 < v) (hvv' : v < v') (hv' : v' < 1) (hfree : ∀ p : ℝ × ℝ, p.2 ∈ Ioo v v' → g p = c)
    (h' : IsIslandChart W f a b c Q' G d) (hQ : Disjoint Q Q') :
    ∃ (g' : ℝ × ℝ → ℝ) (ψ' : ℝ × ℝ → W.carrier), IsSlabChartOn W f a b (Q ∪ Q') g' ψ' ∧
      ∀ p : ℝ × ℝ, p.2 ∉ Ioo v ((v + v') / 2) → g' p = g p := by
  classical
  -- the centre and the scale of the island
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : ℝ, u₀ = v + (v' - v) / 4 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (v' - v) / 8 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; linarith
  have hr1 : r < 1 / 8 := by rw [hr]; linarith
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ × ℝ → ℂ, Z = islandCoord u₀ r := ⟨_, rfl⟩
  have hZs : ContDiff ℝ ∞ Z := hZ ▸ contDiff_islandCoord u₀ r
  have hZc : Continuous Z := hZs.continuous
  have hcosc : Continuous fun p : ℝ × ℝ => Real.cos p.1 := Real.continuous_cos.comp continuous_fst
  -- the island lies in the lower half of the band, in the half periods where the cosine is
  -- positive
  have hband : ∀ p : ℝ × ℝ, ‖Z p‖ ≤ 1 → p.2 ∈ Ioo v ((v + v') / 2) := fun p hp => by
    rw [hZ] at hp
    have h1 := abs_le.1 (abs_le_of_norm_islandCoord_le hr0 hp).1
    constructor <;> linarith [h1.1, h1.2]
  have hcos : ∀ p : ℝ × ℝ, 0 ≤ Real.cos p.1 → ‖Z p‖ ≤ 1 → 0 < Real.cos p.1 := fun p hp0 hp => by
    rw [hZ] at hp
    have h1 := abs_le.1 (abs_le_of_norm_islandCoord_le hr0 hp).2
    have h2 := Real.sin_sq_add_cos_sq p.1
    have h3 : Real.sin p.1 ^ 2 ≤ r ^ 2 := sq_le_sq' h1.1 h1.2
    have h4 : Real.cos p.1 ≠ 0 := fun h0 => by
      rw [h0] at h2
      nlinarith
    exact lt_of_le_of_ne hp0 (Ne.symm h4)
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Set (ℝ × ℝ), Ω = {p | 0 < Real.cos p.1 ∧ ‖Z p‖ < 1} := ⟨_, rfl⟩
  have hΩo : IsOpen Ω := by
    rw [hΩ]
    exact (isOpen_lt continuous_const hcosc).inter (isOpen_lt hZc.norm continuous_const)
  have hΩband : ∀ p ∈ Ω, p.2 ∈ Ioo v ((v + v') / 2) := fun p hp => by
    rw [hΩ] at hp
    exact hband p hp.2.le
  have hΩfree : ∀ p ∈ Ω, g p = c := fun p hp =>
    hfree p ⟨(hΩband p hp).1, by linarith [(hΩband p hp).2]⟩
  have hΩdeck : ∀ (p : ℝ × ℝ) (k : ℤ), p + Knot.deck k ∈ Ω ↔ p ∈ Ω := fun p k => by
    have h1 : (p + Knot.deck k).1 = p.1 + k * (2 * Real.pi) := by
      rw [Prod.fst_add, Knot.deck_fst]
    rw [hΩ, mem_ofPred_eq, mem_ofPred_eq, h1, Real.cos_add_int_mul_two_pi, hZ,
      islandCoord_add_deck]
  -- the two open sets on which the new chart is the island chart, resp. the old chart
  obtain ⟨O₁, hO₁⟩ : ∃ O₁ : Set (ℝ × ℝ), O₁ = {p | 0 < Real.cos p.1 ∧ p.2 ∈ Ioo v v'} :=
    ⟨_, rfl⟩
  obtain ⟨O₂, hO₂⟩ : ∃ O₂ : Set (ℝ × ℝ), O₂ = {p | Real.cos p.1 < 0 ∨ 1 < ‖Z p‖} := ⟨_, rfl⟩
  have hO₁o : IsOpen O₁ := by
    rw [hO₁]
    exact (isOpen_lt continuous_const hcosc).inter (isOpen_Ioo.preimage continuous_snd)
  have hO₂o : IsOpen O₂ := by
    rw [hO₂]
    exact (isOpen_lt hcosc continuous_const).union (isOpen_lt continuous_const hZc.norm)
  have hcover : ∀ p, p ∈ O₁ ∨ p ∈ O₂ := fun p => by
    by_cases h1 : Real.cos p.1 < 0
    · exact Or.inr (hO₂ ▸ Or.inl h1)
    by_cases h2 : 1 < ‖Z p‖
    · exact Or.inr (hO₂ ▸ Or.inr h2)
    · have h3 := hband p (not_lt.1 h2)
      exact Or.inl (hO₁ ▸ ⟨hcos p (not_lt.1 h1) (not_lt.1 h2), h3.1, by linarith [h3.2]⟩)
  have hO₂Ω : ∀ p ∈ O₂, p ∉ Ω := fun p hp hpΩ => by
    rw [hO₂] at hp
    rw [hΩ] at hpΩ
    rcases hp with hp | hp
    · exact absurd hpΩ.1 (not_lt.2 hp.le)
    · exact absurd hpΩ.2 (not_lt.2 hp.le)
  -- the new height and the new chart
  obtain ⟨g', hg'⟩ : ∃ g' : ℝ × ℝ → ℝ, g' = fun p => if p ∈ Ω then G (Z p) else g p := ⟨_, rfl⟩
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : ℝ × ℝ → W.carrier, ψ' = fun p => if p ∈ Ω then d (Z p) else ψ p :=
    ⟨_, rfl⟩
  have hg'Ω : ∀ p ∈ Ω, g' p = G (Z p) := fun p hp => by rw [hg']; exact if_pos hp
  have hg'n : ∀ p, p ∉ Ω → g' p = g p := fun p hp => by rw [hg']; exact if_neg hp
  have hψ'Ω : ∀ p ∈ Ω, ψ' p = d (Z p) := fun p hp => by rw [hψ']; exact if_pos hp
  have hψ'n : ∀ p, p ∉ Ω → ψ' p = ψ p := fun p hp => by rw [hψ']; exact if_neg hp
  have hg'O₁ : ∀ p ∈ O₁, g' p = G (Z p) := fun p hp => by
    by_cases hpΩ : p ∈ Ω
    · exact hg'Ω p hpΩ
    · rw [hg'n p hpΩ]
      rw [hO₁] at hp
      rw [hfree p hp.2]
      refine (h'.eq_of_le (Z p) (not_lt.1 fun hlt => hpΩ ?_)).symm
      rw [hΩ]
      exact ⟨hp.1, hlt⟩
  -- the points of the window of the new height
  have hwin : ∀ p, g' p ∈ Ioo a b →
      (p ∈ Ω ∧ G (Z p) ∈ Ioo a b) ∨ (p ∉ Ω ∧ g p ∈ Ioo a b ∧ p ∈ O₂) := fun p hp => by
    by_cases hpΩ : p ∈ Ω
    · rw [hg'Ω p hpΩ] at hp
      exact Or.inl ⟨hpΩ, hp⟩
    · rw [hg'n p hpΩ] at hp
      refine Or.inr ⟨hpΩ, hp, ?_⟩
      rcases hcover p with h1 | h2
      · rw [hO₁] at h1
        rw [hfree p h1.2] at hp
        exact absurd hp hc
      · exact h2
  have hdQ' : ∀ z, G z ∈ Ioo a b → d z ∈ Q' ∩ f ⁻¹' Ioo a b := fun z hz =>
    h'.image_eq ▸ mem_image_of_mem d hz
  have hψQ : ∀ p, g p ∈ Ioo a b → ψ p ∈ Q ∩ f ⁻¹' Ioo a b := fun p hp =>
    h.image_eq ▸ mem_image_of_mem ψ hp
  have hdeckg' : ∀ (p : ℝ × ℝ) (k : ℤ), g' (p + Knot.deck k) = g' p := fun p k => by
    by_cases hpΩ : p ∈ Ω
    · rw [hg'Ω p hpΩ, hg'Ω _ ((hΩdeck p k).2 hpΩ), hZ, islandCoord_add_deck]
    · rw [hg'n p hpΩ, hg'n _ fun hk => hpΩ ((hΩdeck p k).1 hk)]
      exact h.isAnnulusHeight.apply_add_deck p k
  refine ⟨g', ψ', ⟨⟨?_, fun t u => ?_, ?_, ?_, fun t u hu0 hu1 => ?_⟩, fun p k => ?_,
    fun p hp => ?_, fun p p' hp hp' heq => ?_, ?_, fun p hp => ?_⟩, fun p hp => ?_⟩
  · -- smoothness
    rw [contDiff_iff_contDiffAt]
    intro p
    rcases hcover p with h1 | h2
    · have heq : g' =ᶠ[𝓝 p] fun q => G (Z q) :=
        Filter.eventually_of_mem (hO₁o.mem_nhds h1) fun q hq => hg'O₁ q hq
      exact (h'.contDiff.comp hZs).contDiffAt.congr_of_eventuallyEq heq
    · have heq : g' =ᶠ[𝓝 p] g :=
        Filter.eventually_of_mem (hO₂o.mem_nhds h2) fun q hq => hg'n q (hO₂Ω q hq)
      exact h.isAnnulusHeight.contDiff.contDiffAt.congr_of_eventuallyEq heq
  · -- periodicity
    have h1 : ((t + 2 * Real.pi, u) : ℝ × ℝ) = (t, u) + Knot.deck 1 := by
      ext <;> simp [Knot.deck]
    rw [h1]
    exact hdeckg' (t, u) 1
  · -- near the lower edge
    obtain ⟨ε, hε, hb⟩ := h.isAnnulusHeight.bottom
    refine ⟨min ε v, lt_min hε hv, fun t u hu => ?_⟩
    rw [hg'n (t, u) fun hΩ' => ?_]
    · exact hb t u (hu.trans_le (min_le_left _ _))
    · have h1 := (hΩband (t, u) hΩ').1
      have h2 : u < v := hu.trans_le (min_le_right _ _)
      exact absurd h1 (not_lt.2 h2.le)
  · -- near the upper edge
    obtain ⟨ε, hε, ht⟩ := h.isAnnulusHeight.top
    refine ⟨min ε (1 - v'), lt_min hε (by linarith), fun t u hu => ?_⟩
    have h1 : 1 - ε < u := by linarith [min_le_left ε (1 - v')]
    have h2 : v' < u := by linarith [min_le_right ε (1 - v')]
    rw [hg'n (t, u) fun hΩ' => ?_]
    · exact ht t u h1
    · have h3 := (hΩband (t, u) hΩ').2
      change u < (v + v') / 2 at h3
      linarith
  · -- the values in the strip
    by_cases hpΩ : (t, u) ∈ Ω
    · rw [hg'Ω _ hpΩ]
      exact h'.mem_Ioo _
    · rw [hg'n _ hpΩ]
      exact h.isAnnulusHeight.mem_Ioo t u hu0 hu1
  · -- invariance of the chart
    by_cases hpΩ : p ∈ Ω
    · rw [hψ'Ω p hpΩ, hψ'Ω _ ((hΩdeck p k).2 hpΩ), hZ, islandCoord_add_deck]
    · rw [hψ'n p hpΩ, hψ'n _ fun hk => hpΩ ((hΩdeck p k).1 hk)]
      exact h.apply_add_deck p k
  · -- the chart carries the height to the function
    rcases hwin p hp with ⟨hpΩ, hG⟩ | ⟨hpΩ, hgp, -⟩
    · rw [hψ'Ω p hpΩ, hg'Ω p hpΩ]
      exact h'.apply_eq _ hG
    · rw [hψ'n p hpΩ, hg'n p hpΩ]
      exact h.apply_eq p hgp
  · -- injectivity up to deck translations
    rcases hwin p hp with ⟨hpΩ, hG⟩ | ⟨hpΩ, hgp, -⟩ <;>
      rcases hwin p' hp' with ⟨hpΩ', hG'⟩ | ⟨hpΩ', hgp', -⟩
    · rw [hψ'Ω p hpΩ, hψ'Ω p' hpΩ'] at heq
      have hZeq : Z p = Z p' := h'.injOn hG hG' heq
      rw [hΩ] at hpΩ hpΩ'
      rw [hZ] at hZeq
      exact exists_eq_add_deck_of_islandCoord_eq hr0 hpΩ.1 hpΩ'.1 hZeq
    · rw [hψ'Ω p hpΩ, hψ'n p' hpΩ'] at heq
      exact (Set.disjoint_left.1 hQ (hψQ p' hgp').1 (heq ▸ (hdQ' _ hG).1)).elim
    · rw [hψ'n p hpΩ, hψ'Ω p' hpΩ'] at heq
      exact (Set.disjoint_left.1 hQ (hψQ p hgp).1 (heq ▸ (hdQ' _ hG').1)).elim
    · rw [hψ'n p hpΩ, hψ'n p' hpΩ'] at heq
      exact h.exists_eq_add_deck p p' hgp hgp' heq
  · -- the image of the window
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨p, hp, rfl⟩
      rcases hwin p hp with ⟨hpΩ, hG⟩ | ⟨hpΩ, hgp, -⟩
      · rw [hψ'Ω p hpΩ]
        exact ⟨Or.inr (hdQ' _ hG).1, (hdQ' _ hG).2⟩
      · rw [hψ'n p hpΩ]
        exact ⟨Or.inl (hψQ p hgp).1, (hψQ p hgp).2⟩
    · rintro x ⟨hx | hx, hfx⟩
      · obtain ⟨p, hp, rfl⟩ : x ∈ ψ '' {p | g p ∈ Ioo a b} := h.image_eq ▸ ⟨hx, hfx⟩
        have hpΩ : p ∉ Ω := fun hpΩ => hc (hΩfree p hpΩ ▸ hp)
        exact ⟨p, by rw [mem_ofPred_eq, hg'n p hpΩ]; exact hp, hψ'n p hpΩ⟩
      · obtain ⟨z, hz, rfl⟩ : x ∈ d '' {z | G z ∈ Ioo a b} := h'.image_eq ▸ ⟨hx, hfx⟩
        have hz1 : ‖z‖ < 1 := by
          by_contra hcon
          rw [mem_ofPred_eq, h'.eq_of_le z (not_lt.1 hcon)] at hz
          exact hc hz
        obtain ⟨p, hpc, hpz⟩ := exists_islandCoord_eq (u₀ := u₀) hr0 (by linarith) hz1
        have hpΩ : p ∈ Ω := by
          rw [hΩ, hZ]
          exact ⟨hpc, by rw [hpz]; exact hz1⟩
        have hZp : Z p = z := by rw [hZ]; exact hpz
        exact ⟨p, by rw [mem_ofPred_eq, hg'Ω p hpΩ, hZp]; exact hz, by rw [hψ'Ω p hpΩ, hZp]⟩
  · -- the chart is an oriented local diffeomorphism
    rcases hwin p hp with ⟨hpΩ, hG⟩ | ⟨hpΩ, hgp, hpO₂⟩
    · have heq : (fun q => d (Z q)) =ᶠ[𝓝 p] ψ' :=
        Filter.eventually_of_mem (hΩo.mem_nhds hpΩ) fun q hq => (hψ'Ω q hq).symm
      refine IsStripDiffeoAt.congr_of_eventuallyEq ?_ heq
      rw [isStripDiffeoAt_iff]
      have hfun : (fun q => d (Z q)) ∘ stripCoord =
          d ∘ fun w : ℂ => islandCoord u₀ r (stripCoord w) := by
        funext w
        simp only [Function.comp_apply, hZ]
      rw [hfun]
      have hpt : islandCoord u₀ r (stripCoord (stripCoord.symm p)) = Z p := by
        rw [ContinuousLinearEquiv.apply_symm_apply, hZ]
      have him : (stripCoord.symm p).im = p.1 := by
        rw [stripCoord_symm_apply]
        simp
      refine IsPlaneDiffeoAt.comp (hpt ▸ h'.isPlaneDiffeoAt (Z p) hG)
        (Eventually.of_forall fun y =>
          ((contDiff_islandCoord u₀ r).comp stripCoord.contDiff).contDiffAt) ?_
      rw [det_fderiv_islandCoord_comp, him]
      rw [hΩ] at hpΩ
      have := inv_pos.2 hr0
      exact mul_pos this (mul_pos this hpΩ.1)
    · have heq : ψ =ᶠ[𝓝 p] ψ' :=
        Filter.eventually_of_mem (hO₂o.mem_nhds hpO₂) fun q hq => (hψ'n q (hO₂Ω q hq)).symm
      exact IsStripDiffeoAt.congr_of_eventuallyEq (h.isStripDiffeoAt p hgp) heq
  · -- off the lower half of the band nothing has changed
    exact hg'n p fun hpΩ => hp (hΩband p hpΩ)

end BordismB
