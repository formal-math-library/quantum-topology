/-
The collapse of the window of a finger onto the arch, its core and the end.
-/
import Canon.DGGPR.Proofs.Spanning.Finger.Squash

/-!
# Collapsing the window of a finger

The core of a finger is the vertical segment from the end to the lowest point of its arch.  A
diffeomorphism of space with compact support, which fixes a neighbourhood of the arch and the
heights near the end, carries the part of the window below height `1` over a disc into any given
neighbourhood of the core and the arch, or close to the end.

In coordinates in which the arch is the parabola `z = g y`, this is a vertical squeeze off the
membrane under the arch, then a squeeze of the points above the parabola onto it, then a
horizontal squeeze of the membrane along the curves of constant `z / g y` onto the core.

## Main results

* `DGGPR.Finger.exists_collapse`: the collapse.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace DGGPR.Finger

/-- An increasing map of the line with positive derivative which fixes what is outside `[a, b]`
and carries what is below `c` below `d`. -/
theorem exists_lineSqueeze {a d c b : ℝ} (had : a < d) (hdc : d < c) (hcb : c < b) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧ (∀ t, t ≤ a ∨ b ≤ t → f t = t) ∧
      ∀ t, t ≤ c → f t ≤ d := by
  obtain ⟨P, hPm, hPd, hPl, hPr, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := a) (b := c) (α₀ := 1) (β₀ := 0) (α₁ := 1) (β₁ := d - c) (had.trans hdc) one_pos
    one_pos (by linarith)
  obtain ⟨Q, hQm, hQd, hQl, hQr, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := d) (b := b + (d - c)) (α₀ := 1) (β₀ := 0) (α₁ := 1) (β₁ := c - d) (by linarith)
    one_pos one_pos (by linarith)
  refine ⟨Q ∘ P, Q.contMDiff.contDiff.comp P.contMDiff.contDiff, fun t => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · rw [((Q.contMDiff.contDiff.differentiable (by simp) (P t)).hasDerivAt.comp t
      (P.contMDiff.contDiff.differentiable (by simp) t).hasDerivAt).deriv]
    exact mul_pos (hQd _) (hPd _)
  · show Q (P t) = t
    rcases ht with ht | ht
    · rw [hPl t ht, hQl _ (by linarith)]
      ring
    · rw [hPr t (by linarith), hQr _ (by linarith)]
      ring
  · show Q (P t) ≤ d
    refine (hQm.monotone (hPm.monotone ht)).trans_eq ?_
    rw [hPr c le_rfl, show 1 * c + (d - c) = d by ring, hQl d le_rfl]
    ring

/-- An increasing map of the line with positive derivative which fixes what is outside `[-b, b]`
and carries `[-a, a]` into `[-d, d]`. -/
theorem exists_lineContract {d a b : ℝ} (hd : 0 < d) (hda : d < a) (hab : a < b) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧ (∀ t, b ≤ |t| → f t = t) ∧
      ∀ t, |t| ≤ a → |f t| ≤ d := by
  obtain ⟨f, hf, hfd, hfix, hfc⟩ :=
    exists_lineSqueeze (a := d / 2) (show d / 2 < d by linarith) hda hab
  have hfm := strictMono_of_deriv_pos hfd
  set g : ℝ → ℝ := fun t => -f (-t) with hg
  have hgm : Monotone g := fun s t h => neg_le_neg (hfm.monotone (neg_le_neg h))
  have hgd : ∀ t, HasDerivAt g (deriv f (-t)) t := fun t => by
    simpa [hg, comp_def, Pi.neg_def] using
      (((hf.differentiable (by simp) (-t)).hasDerivAt).comp t (hasDerivAt_neg t)).neg
  refine ⟨f ∘ g, hf.comp (hf.comp contDiff_neg).neg, fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [((hf.differentiable (by simp) (g t)).hasDerivAt.comp t (hgd t)).deriv]
    exact mul_pos (hfd _) (hfd _)
  · show f (g t) = t
    have hout : -t ≤ d / 2 ∨ b ≤ -t := by
      rcases le_abs.1 ht with h | h <;> [left; right] <;> linarith
    rw [show g t = t by simp [hg, hfix _ hout], hfix t]
    rcases le_abs.1 ht with h | h <;> [right; left] <;> linarith
  · obtain ⟨h1, h2⟩ := abs_le.1 ht
    show |f (g t)| ≤ d
    have hga : g a = a := by simp [hg, hfix (-a) (.inl (by linarith))]
    have hlow : -d ≤ g t := neg_le_neg (hfc (-t) (by linarith))
    refine abs_le.2 ⟨?_, hfc _ ((hgm h2).trans_eq hga)⟩
    refine le_of_eq_of_le ?_ (hfm.monotone hlow)
    rw [hfix (-d) (.inl (by linarith))]

/-- A change of the heights which is affine in each line over a value of the second coordinate. -/
theorem exists_columnDiffeomorph {A B : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hB0 : ∀ y, 0 < B y) :
    ∃ T : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3,
      ∀ q, T q = !₂[q 0, q 1, A (q 1) + q 2 * B (q 1)] := by
  refine ⟨⟨⟨fun q => !₂[q 0, q 1, A (q 1) + q 2 * B (q 1)],
    fun q => !₂[q 0, q 1, (q 2 - A (q 1)) / B (q 1)], fun q => ?_, fun q => ?_⟩, ?_, ?_⟩,
    fun q => rfl⟩
  · have := (hB0 (q 1)).ne'
    ext i; fin_cases i <;> simp [this]
  · have := (hB0 (q 1)).ne'
    ext i; fin_cases i <;> simp [this]
  · refine (contDiff_euclidean.2 fun i => ?_).contMDiff
    fin_cases i <;> simp <;> fun_prop
  · refine (contDiff_euclidean.2 fun i => ?_).contMDiff
    have := fun q : E3 => (hB0 (q 1)).ne'
    fin_cases i <;> simp <;> fun_prop (disch := assumption)

/-- **A partial squeeze of one coordinate**, read in other coordinates `T`: the coordinate `j` is
moved towards its value under `f` by the weight `ρ`, which does not depend on it. -/
theorem exists_blend (T : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (j : Fin 3) {ρ : E3 → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ01 : ∀ q, ρ q ∈ Icc (0 : ℝ) 1)
    (hρj : ∀ q (s : ℝ), ρ (q + s • EuclideanSpace.single j 1) = ρ q) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfd : ∀ t, 0 < deriv f t) {K : Set E3} (hK : IsCompact K)
    (hoff : ∀ q, ρ q ≠ 0 → f (q j) ≠ q j → q ∈ K) :
    ∃ Γ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3,
      (∀ q, Γ (T q) = T (q + (ρ q * (f (q j) - q j)) • EuclideanSpace.single j 1)) ∧
      (∀ q, (ρ q = 0 ∨ f (q j) = q j) → Γ (T q) = T q) ∧ ∀ p ∉ T '' K, Γ p = p := by
  set v : E3 := EuclideanSpace.single j 1
  set w : E3 → ℝ := fun q => ρ q * (f (q j) - q j) with hw
  have hws : ContDiff ℝ ∞ w :=
    hρ.mul ((hf.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).sub
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)
  have hoff' : ∀ q ∉ K, w q = 0 := fun q hq => by
    by_contra h
    exact hq (hoff q (left_ne_zero_of_mul h) (sub_ne_zero.1 (right_ne_zero_of_mul h)))
  have hline : ∀ q, fderiv ℝ w q v = ρ q * (deriv f (q j) - 1) := fun q => by
    have h1 : HasDerivAt (fun s : ℝ => q + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
    refine ((hws.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1
      (by simp)).unique ?_
    have e : w ∘ (fun s : ℝ => q + s • v) = fun s => ρ q * (f (q j + s) - (q j + s)) := by
      funext s
      simp [hw, hρj, v]
    rw [e]
    simpa using ((((hf.differentiable (by simp) (q j + 0)).hasDerivAt).comp_const_add (q j) 0).sub
      ((hasDerivAt_id' (0 : ℝ)).const_add (q j))).const_mul (ρ q)
  obtain ⟨E, hE, -, -⟩ := exists_axisDiffeomorph j hws (HasCompactSupport.intro hK hoff')
    fun q => by
      rw [hline]
      rcases (hρ01 q).1.eq_or_lt with h | h
      · simp [← h]
      · nlinarith [(hρ01 q).2, mul_pos h (hfd (q j))]
  have hstep : ∀ q, (T.symm.trans (E.trans T)) (T q) = T (q + w q • v) := fun q => by
    simp [hE, v]
  refine ⟨T.symm.trans (E.trans T), hstep, fun q hq => ?_, fun p hp => ?_⟩
  · rcases hq with h | h <;> simp [hstep, hw, h]
  · obtain ⟨q, rfl⟩ : ∃ q, T q = p := ⟨_, T.apply_symm_apply p⟩
    rw [hstep, hoff' q fun h => hp (mem_image_of_mem T h), zero_smul, add_zero]

/-- A diffeomorphism with compact support has positive Jacobian. -/
theorem det_fderiv_pos_of_compactSupport {Γ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3} {K : Set E3}
    (hK : IsCompact K) (h : ∀ p ∉ K, Γ p = p) (p : E3) : 0 < (fderiv ℝ Γ p).det := by
  have hne : ∀ q, (fderiv ℝ Γ q).det ≠ 0 := fun q e => by
    have hc := fderiv_comp q (Γ.symm.contDiff.differentiable (by simp) (Γ q))
      (Γ.contDiff.differentiable (by simp) q)
    rw [show (⇑Γ.symm ∘ ⇑Γ) = id from funext Γ.symm_apply_apply, fderiv_id] at hc
    have h1 : (fderiv ℝ Γ.symm (Γ q)).det * (fderiv ℝ Γ q).det = 1 :=
      (LinearMap.det_comp _ _).symm.trans
        ((congrArg (fun L : E3 →L[ℝ] E3 => L.det) hc).symm.trans LinearMap.det_id)
    simp [e] at h1
  obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem K).1 hK.ne_univ
  have hq1 : (fderiv ℝ Γ q).det = 1 := by
    rw [Filter.EventuallyEq.fderiv_eq (eventually_of_mem
      (hK.isClosed.isOpen_compl.mem_nhds hq) h : ⇑Γ =ᶠ[𝓝 q] id), fderiv_id]
    exact LinearMap.det_id
  have hc : Continuous fun x => (fderiv ℝ Γ x).det :=
    ContinuousLinearMap.continuous_det.comp (Γ.contDiff.continuous_fderiv (by simp))
  by_contra! hle
  obtain ⟨x, -, hx⟩ := (isPreconnected_univ (α := E3)).intermediate_value
    (mem_univ p) (mem_univ q) hc.continuousOn ⟨hle, hq1 ▸ zero_le_one⟩
  exact hne x hx

/-- A closed box in space is compact. -/
theorem isCompact_box (lo hi : Fin 3 → ℝ) :
    IsCompact {q : E3 | ∀ i, q i ∈ Icc (lo i) (hi i)} := by
  convert (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.2
    (isCompact_univ_pi fun i => (isCompact_Icc : IsCompact (Icc (lo i) (hi i))))
  ext q
  simp [Pi.le_def, forall_and]

/-- The distance of two points is at most the sum over their coordinates. -/
theorem dist_le_abs_add (p q : E3) :
    dist p q ≤ |p 0 - q 0| + |p 1 - q 1| + |p 2 - q 2| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  simp only [Real.dist_eq, sq_abs]
  nlinarith [abs_nonneg (p 0 - q 0), abs_nonneg (p 1 - q 1), abs_nonneg (p 2 - q 2),
    sq_abs (p 0 - q 0), sq_abs (p 1 - q 1), sq_abs (p 2 - q 2)]

/-- The coordinates in which the arch is a parabola. -/
theorem exists_shapeDiffeomorph :
    ∃ Φ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3, ⇑Φ = shape := by
  have hcoord : ∀ G : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, ContMDiff (𝓡 3) (𝓡 3) ∞
      fun q : E3 => (!₂[q 0, q 1, G (q 2)] : E3) := fun G => by
    refine (contDiff_euclidean.2 fun i => ?_).contMDiff
    have := G.contMDiff.contDiff
    fin_cases i <;> simp <;> fun_prop
  refine ⟨straighten.trans ⟨⟨fun q => !₂[q 0, q 1, rise (q 2)],
    fun q => !₂[q 0, q 1, rise.symm (q 2)], fun q => ?_, fun q => ?_⟩, hcoord rise,
      hcoord rise.symm⟩, rfl⟩
  all_goals ext i; fin_cases i <;> simp

theorem roundArch_eq (b : ℝ) : roundArch b = !₂[0, b, (1 + b ^ 2) / 2] := by
  ext i; fin_cases i <;> simp [roundArch, Canon.Arch.height]; ring

/-- The parabola of the arch grows with the distance from the middle. -/
theorem parabola_mono {y r : ℝ} (h : |y| ≤ r) : (1 + y ^ 2) / 2 ≤ (1 + r ^ 2) / 2 := by
  nlinarith [abs_nonneg y, sq_abs y]

/-- An open set which contains the core and the arch up to height `3 / 4` contains a collar of
both of some breadth. -/
theorem exists_nearCollar {N : Set E3} (hN : IsOpen N)
    (hcore : ∀ t ∈ Icc (0 : ℝ) (1 / 2), !₂[0, 0, t] ∈ N)
    (harch : ∀ b : ℝ, b ^ 2 ≤ 1 / 2 → roundArch b ∈ N) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 / 100 ∧
      (∀ q : E3, |q 0| < δ → |q 1| ≤ δ → 0 ≤ q 2 → q 2 ≤ 1 / 2 + δ → q ∈ N) ∧
      ∀ q : E3, |q 0| < δ → |q 1| ≤ √(1 / 2) + δ → |q 2 - (1 + q 1 ^ 2) / 2| ≤ 2 * δ → q ∈ N := by
  have hr2 : √(1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  set r₀ : ℝ := √(1 / 2)
  have hr0 : 0 ≤ r₀ := Real.sqrt_nonneg _
  have hr1 : r₀ ≤ 1 := by nlinarith
  have hcomp : IsCompact
      ((fun t : ℝ => (!₂[0, 0, t] : E3)) '' Icc 0 (1 / 2) ∪ roundArch '' Icc (-r₀) r₀) := by
    refine (isCompact_Icc.image ?_).union (isCompact_Icc.image ?_)
    · exact (contDiff_euclidean (n := ∞).2 fun i => by
        fin_cases i <;> simp <;> fun_prop).continuous
    · rw [funext roundArch_eq]
      exact (contDiff_euclidean (n := ∞).2 fun i => by
        fin_cases i <;> simp <;> fun_prop).continuous
  obtain ⟨δ₀, hδ₀, hthick⟩ := hcomp.exists_thickening_subset_open hN (by
    rintro q (⟨t, ht, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact hcore t ht
    · exact harch b (by nlinarith [hb.1, hb.2]))
  obtain ⟨δ, hδ, hδ8, hδ100⟩ : ∃ δ, 0 < δ ∧ 8 * δ ≤ δ₀ ∧ δ ≤ 1 / 100 :=
    ⟨min (δ₀ / 8) (1 / 100), by positivity, by linarith [min_le_left (δ₀ / 8) (1 / 100)],
      min_le_right _ _⟩
  refine ⟨δ, hδ, hδ100, fun q h0 h1 h2 h2' => ?_, fun q h0 h1 h2 => ?_⟩
  · refine hthick (mem_thickening_iff.2
      ⟨_, Or.inl ⟨min (q 2) (1 / 2), ⟨le_min h2 (by norm_num), min_le_right _ _⟩, rfl⟩, ?_⟩)
    have : |q 2 - min (q 2) (1 / 2)| ≤ δ := by
      rw [abs_of_nonneg (by linarith [min_le_left (q 2) (1 / 2)])]
      rcases min_choice (q 2) (1 / 2) with e | e <;> rw [e] <;> linarith
    refine (dist_le_abs_add _ _).trans_lt ?_
    simp at this ⊢
    linarith
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  obtain ⟨b, hb, hbd⟩ : ∃ b ∈ Icc (-r₀) r₀, |q 1 - b| ≤ δ := by
    rcases le_or_gt (q 1) (-r₀) with h | h
    · exact ⟨-r₀, ⟨le_rfl, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    rcases le_or_gt r₀ (q 1) with h' | h'
    · exact ⟨r₀, ⟨by linarith, le_rfl⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · exact ⟨q 1, ⟨h.le, h'.le⟩, by simp [hδ.le]⟩
  have hsum : |q 1 + b| ≤ 4 := abs_le.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hgb : |(1 + q 1 ^ 2) / 2 - (1 + b ^ 2) / 2| ≤ 2 * δ := by
    rw [show (1 + q 1 ^ 2) / 2 - (1 + b ^ 2) / 2 = (q 1 - b) * (q 1 + b) / 2 by ring, abs_div,
      abs_mul, abs_two]
    linarith [mul_le_mul hbd hsum (abs_nonneg _) hδ.le]
  refine hthick (mem_thickening_iff.2 ⟨_, Or.inr ⟨b, hb, rfl⟩, ?_⟩)
  refine (dist_le_abs_add _ _).trans_lt ?_
  rw [roundArch_eq]
  simp
  linarith [abs_sub_le (q 2) ((1 + q 1 ^ 2) / 2) ((1 + b ^ 2) / 2)]

/-- The squeeze of the window down to the end, off the membrane under the arch. -/
theorem exists_floorSqueeze (R : ℝ) {η δ a₁ a : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hδ : 0 < δ)
    (ha₁ : 0 ≤ a₁) (ha : a₁ < a) (hlo : 3 / 4 < (1 + a₁ ^ 2) / 2)
    (hhi : (1 + a₁ ^ 2) / 2 ≤ 39 / 50) :
    ∃ (V : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (K : Set E3), IsCompact K ∧
      (∀ q ∈ K, q 2 ∈ Icc (η / 2) (39 / 50)) ∧ (∀ q ∉ K, V q = q) ∧
      (∀ b, ∀ᶠ q in 𝓝 (roundArch b), V q = q) ∧
      ∀ q : E3, |q 0| ≤ R → |q 1| ≤ R → q 2 ≤ 3 / 4 → V q 0 = q 0 ∧ V q 1 = q 1 ∧
        (V q 2 ≤ 3 * η / 5 ∨ |q 0| < δ ∧ |q 1| < a ∧ V q 2 ≤ 3 / 4) := by
  obtain ⟨c, hc, hc', hc''⟩ : ∃ c, 3 / 4 < c ∧ c < (1 + a₁ ^ 2) / 2 ∧ c ≤ 39 / 50 :=
    ⟨(3 / 4 + (1 + a₁ ^ 2) / 2) / 2, by linarith, by linarith, by linarith⟩
  obtain ⟨α, hαs, hα, hα1, hα0, -⟩ := Canon.exists_plateau (a' := -δ) (a := -(δ / 2))
    (b := δ / 2) (b' := δ) (by linarith) (by linarith)
  obtain ⟨β, hβs, hβ, hβ1, hβ0, -⟩ := Canon.exists_plateau (a' := -a) (a := -a₁) (b := a₁)
    (b' := a) (by linarith) (by linarith)
  obtain ⟨χ, hχs, hχ, hχ1, hχ0, -⟩ := Canon.exists_plateau (a' := -(|R| + 1)) (a := -|R|)
    (b := |R|) (b' := |R| + 1) (by linarith) (by linarith)
  obtain ⟨f, hf, hfd, hffix, hfc⟩ := exists_lineSqueeze (a := η / 2) (d := 3 * η / 5)
    (c := 3 / 4) (b := c) (by linarith) (by linarith) hc
  set ρ : E3 → ℝ := fun q => χ (q 0) * χ (q 1) * (1 - α (q 0) * β (q 1)) with hρ
  have hρ01 : ∀ q, ρ q ∈ Icc (0 : ℝ) 1 := fun q => by
    have hp : α (q 0) * β (q 1) ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (hα _).1 (hβ _).1, mul_le_one₀ (hα _).2 (hβ _).1 (hβ _).2⟩
    refine ⟨mul_nonneg (mul_nonneg (hχ _).1 (hχ _).1) (sub_nonneg.2 hp.2), mul_le_one₀
      (mul_le_one₀ (hχ _).2 (hχ _).1 (hχ _).2) (sub_nonneg.2 hp.2) (by linarith [hp.1])⟩
  have hbox := isCompact_box ![-(|R| + 1), -(|R| + 1), η / 2] ![|R| + 1, |R| + 1, c]
  obtain ⟨V, hV, hVfix, hVoff⟩ := exists_blend (Diffeomorph.refl (𝓡 3) E3 ∞) 2 (ρ := ρ)
    (by fun_prop) hρ01 (fun q s => by simp [hρ]) hf hfd hbox (fun q hρq hfq => by
      have hx : ¬(q 0 ≤ -(|R| + 1) ∨ |R| + 1 ≤ q 0) := fun h => hρq (by simp [hρ, hχ0 _ h])
      have hy : ¬(q 1 ≤ -(|R| + 1) ∨ |R| + 1 ≤ q 1) := fun h => hρq (by simp [hρ, hχ0 _ h])
      have hz : ¬(q 2 ≤ η / 2 ∨ c ≤ q 2) := fun h => hfq (hffix _ h)
      simp only [not_or, not_le] at hx hy hz
      intro i
      fin_cases i
      exacts [⟨hx.1.le, hx.2.le⟩, ⟨hy.1.le, hy.2.le⟩, ⟨hz.1.le, hz.2.le⟩])
  refine ⟨V, _, hbox, fun q hq => ?_, fun q hq => hVoff q (by simpa using hq), fun b => ?_,
    fun q hq0 hq1 hq2 => ?_⟩
  · obtain ⟨h1, h2⟩ := hq 2
    simp at h1 h2 ⊢
    constructor <;> linarith
  · have hc0 : ∀ i : Fin 3, Continuous fun q : E3 => q i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    have hopen : IsOpen {q : E3 | |q 0| < δ / 2 ∧ (|q 1| < a₁ ∨ c < q 2)} :=
      (isOpen_lt (hc0 0).abs continuous_const).inter
        ((isOpen_lt (hc0 1).abs continuous_const).union (isOpen_lt continuous_const (hc0 2)))
    refine eventually_of_mem (hopen.mem_nhds ?_) fun q hq => hVfix q ?_
    · refine ⟨by simp [roundArch_eq, hδ], ?_⟩
      rcases lt_or_ge |b| a₁ with h | h
      · exact .inl (by simpa [roundArch_eq] using h)
      · refine .inr ?_
        have := parabola_mono (y := a₁) (r := |b|) (by rwa [abs_of_nonneg ha₁])
        rw [sq_abs] at this
        simp [roundArch_eq]
        linarith
    · rcases hq.2 with h | h
      · exact .inl (by simp [hρ, hα1 _ (abs_le.1 hq.1.le), hβ1 _ (abs_le.1 h.le)])
      · exact .inr (hffix _ (.inr h.le))
  have hRx := abs_le.1 (hq0.trans (le_abs_self R))
  have hRy := abs_le.1 (hq1.trans (le_abs_self R))
  have e : V q = q + (ρ q * (f (q 2) - q 2)) • EuclideanSpace.single 2 1 := by simpa using hV q
  refine ⟨by simp [e], by simp [e], ?_⟩
  have e2 : V q 2 = q 2 + ρ q * (f (q 2) - q 2) := by simp [e]
  rw [e2]
  by_cases h : |q 0| < δ ∧ |q 1| < a
  · refine .inr ⟨h.1, h.2, ?_⟩
    have h4 : f (q 2) ≤ 3 / 4 := by linarith [hfc _ hq2]
    nlinarith [mul_nonneg (hρ01 q).1 (sub_nonneg.2 h4),
      mul_nonneg (sub_nonneg.2 (hρ01 q).2) (sub_nonneg.2 hq2)]
  · have hone : ρ q = 1 := by
      simp only [hρ, hχ1 _ hRx, hχ1 _ hRy, one_mul]
      rcases not_and_or.1 h with h | h <;> rw [not_lt] at h
      · rw [hα0 (q 0) (by rcases le_abs.1 h with h | h <;> [right; left] <;> linarith)]
        ring
      · rw [hβ0 (q 1) (by rcases le_abs.1 h with h | h <;> [right; left] <;> linarith)]
        ring
    refine .inl ?_
    rw [hone, one_mul, add_sub_cancel]
    exact hfc _ hq2

/-- The squeeze of the membrane above the parabola onto it. -/
theorem exists_membraneSqueeze {η δ a : ℝ} (hη1 : η ≤ 1 / 4) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 100) (ha : a < 37 / 50) :
    ∃ (V : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (K : Set E3), IsCompact K ∧
      (∀ q ∈ K, q 2 ∈ Icc (η / 2) (39 / 50)) ∧ (∀ q ∉ K, V q = q) ∧
      (∀ b, ∀ᶠ q in 𝓝 (roundArch b), V q = q) ∧
      ∀ u : E3, (u 2 ≤ 3 * η / 5 ∨ |u 0| < δ ∧ |u 1| < a ∧ u 2 ≤ 3 / 4) →
        V u 0 = u 0 ∧ V u 1 = u 1 ∧ (V u 2 ≤ 3 * η / 5 ∨
          |u 0| < δ ∧ |u 1| < a ∧ V u 2 ≤ (1 + u 1 ^ 2) / 2 + δ) := by
  obtain ⟨α, hαs, hα, hα1, hα0, -⟩ := Canon.exists_plateau (a' := -1) (a := -δ)
    (b := δ) (b' := 1) (by linarith) (by linarith)
  obtain ⟨β, hβs, hβ, hβ1, hβ0, -⟩ := Canon.exists_plateau (a' := -(37 / 50)) (a := -a)
    (b := a) (b' := 37 / 50) (by linarith) (by linarith)
  obtain ⟨κ, hκs, hκ, hκ1, hκ0, -⟩ := Canon.exists_plateau (a' := -(149 / 200))
    (a := -(37 / 50)) (b := 37 / 50) (b' := 149 / 200) (by norm_num) (by norm_num)
  set D : ℝ → ℝ := fun y => κ y * (39 / 50 - (1 + y ^ 2) / 2) + (1 - κ y) with hD
  have hDs : ContDiff ℝ ∞ D := by fun_prop
  have hD0 : ∀ y, 0 < D y := fun y => by
    by_cases h : y ≤ -(149 / 200) ∨ 149 / 200 ≤ y
    · simp [hD, hκ0 y h]
    simp only [not_or, not_le] at h
    have hy : (1 + y ^ 2) / 2 ≤ 39 / 50 - 1 / 1000 := by nlinarith [h.1, h.2]
    simp only [hD]
    nlinarith [(hκ y).1, (hκ y).2]
  have hD1 : ∀ y, |y| ≤ 37 / 50 → D y = 39 / 50 - (1 + y ^ 2) / 2 := fun y hy => by
    simp [hD, hκ1 y (abs_le.1 hy)]
  obtain ⟨T, hT⟩ := exists_columnDiffeomorph (A := fun y => (1 + y ^ 2) / 2) (by fun_prop) hDs hD0
  obtain ⟨f, hf, hfd, hffix, hfc⟩ := exists_lineSqueeze (a := δ / 2) (d := δ)
    (c := 25 / 28) (b := 1) (by linarith) (by linarith) (by norm_num)
  set ρ : E3 → ℝ := fun q => α (q 0) * β (q 1) with hρ
  have hbox := isCompact_box ![-1, -(37 / 50), δ / 2] ![1, 37 / 50, 1]
  obtain ⟨V, hV, hVfix, hVoff⟩ := exists_blend T 2 (ρ := ρ) (by fun_prop)
    (fun q => ⟨mul_nonneg (hα _).1 (hβ _).1, mul_le_one₀ (hα _).2 (hβ _).1 (hβ _).2⟩)
    (fun q s => by simp [hρ]) hf hfd hbox (fun q hρq hfq => by
      have hx : ¬(q 0 ≤ -1 ∨ 1 ≤ q 0) := fun h => hρq (by simp [hρ, hα0 _ h])
      have hy : ¬(q 1 ≤ -(37 / 50) ∨ 37 / 50 ≤ q 1) := fun h => hρq (by simp [hρ, hβ0 _ h])
      have hz : ¬(q 2 ≤ δ / 2 ∨ 1 ≤ q 2) := fun h => hfq (hffix _ h)
      simp only [not_or, not_le] at hx hy hz
      intro i
      fin_cases i
      exacts [⟨hx.1.le, hx.2.le⟩, ⟨hy.1.le, hy.2.le⟩, ⟨hz.1.le, hz.2.le⟩])
  refine ⟨V, _, hbox.image T.continuous, ?_, hVoff, fun b => ?_, fun u hu => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨h1, h2⟩ := hq 2
    obtain ⟨h3, h4⟩ := hq 1
    simp at h1 h2 h3 h4
    have hy : |q 1| ≤ 37 / 50 := abs_le.2 ⟨by linarith, by linarith⟩
    have hgy := parabola_mono hy
    have e : T q 2 = (1 + q 1 ^ 2) / 2 + q 2 * (39 / 50 - (1 + q 1 ^ 2) / 2) := by
      simp [hT, hD1 _ hy]
    rw [e]
    have hD' : 0 ≤ 39 / 50 - (1 + q 1 ^ 2) / 2 := by norm_num at hgy ⊢; linarith
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ q 2 by linarith) hD', sq_nonneg (q 1)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h2) hD']
  · have hopen : IsOpen {q : E3 | T.symm q 2 < δ / 2} :=
      isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp T.symm.continuous)
        continuous_const
    refine eventually_of_mem (hopen.mem_nhds ?_) fun q hq => ?_
    · show T.symm (roundArch b) 2 < δ / 2
      rw [show roundArch b = T !₂[0, b, 0] by simp [hT, roundArch_eq], T.symm_apply_apply]
      simp [hδ]
    · simpa using hVfix (T.symm q) (.inr (hffix _ (.inl (le_of_lt hq))))
  obtain ⟨p, rfl⟩ : ∃ p, T p = u := ⟨_, T.apply_symm_apply u⟩
  have e0 : T p 0 = p 0 := by simp [hT]
  have e1 : T p 1 = p 1 := by simp [hT]
  have e2 : T p 2 = (1 + p 1 ^ 2) / 2 + p 2 * D (p 1) := by simp [hT]
  rw [e0, e1] at hu
  rcases hu with h | ⟨hx, hy, hz⟩
  · rw [e2] at h
    have hp : p 2 ≤ δ / 2 := by
      by_contra! hcon
      nlinarith [mul_pos (show 0 < p 2 by linarith) (hD0 (p 1)), sq_nonneg (p 1)]
    rw [hVfix p (.inr (hffix _ (.inl hp)))]
    exact ⟨rfl, rfl, .inl (e2 ▸ h)⟩
  have hone : ρ p = 1 := by simp [hρ, hα1 _ (abs_le.1 hx.le), hβ1 _ (abs_le.1 hy.le)]
  have hy37 : |p 1| ≤ 37 / 50 := by linarith
  have hDy : D (p 1) ≤ 1 := by rw [hD1 _ hy37]; nlinarith [sq_nonneg (p 1)]
  have ht : p 2 ≤ 25 / 28 := by
    rw [e2, hD1 _ hy37] at hz
    by_contra! hcon
    have := parabola_mono hy37
    norm_num at this
    nlinarith [sq_nonneg (p 1)]
  rw [hV p, hone, one_mul, e0, e1]
  refine ⟨by simp [hT], by simp [hT], .inr ⟨hx, hy, ?_⟩⟩
  simp [hT]
  nlinarith [mul_le_mul_of_nonneg_right (hfc _ ht) (hD0 (p 1)).le,
    mul_le_mul_of_nonneg_left hDy hδ.le]

/-- The squeeze of the membrane onto the core, along the curves of constant `z / g y`. -/
theorem exists_coreSqueeze {η δ a : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 100) (hδa : δ < a) (ha : a < 37 / 50) (hlo : 3 / 5 ≤ (1 + a ^ 2) / 2)
    (hhi : (1 + a ^ 2) / 2 ≤ 19 / 25) :
    ∃ (V : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (K : Set E3), IsCompact K ∧
      (∀ q ∈ K, q 2 ∈ Icc (η / 2) (39 / 50)) ∧ (∀ q ∉ K, V q = q) ∧
      (∀ b, ∀ᶠ q in 𝓝 (roundArch b), V q = q) ∧
      ∀ v : E3, (v 2 ≤ 3 * η / 5 ∨ |v 0| < δ ∧ |v 1| < a ∧ v 2 ≤ (1 + v 1 ^ 2) / 2 + δ) →
        V v 2 < η ∨ |V v 0| < δ ∧
          (|V v 1| ≤ δ ∧ 0 ≤ V v 2 ∧ V v 2 ≤ 1 / 2 + δ ∨
            |V v 1| ≤ a ∧ |V v 2 - (1 + V v 1 ^ 2) / 2| ≤ 2 * δ) := by
  obtain ⟨α, hαs, hα, hα1, hα0, -⟩ := Canon.exists_plateau (a' := -1) (a := -δ)
    (b := δ) (b' := 1) (by linarith) (by linarith)
  obtain ⟨μ, hμs, hμ, hμ1, hμ0, -⟩ := Canon.exists_plateau (a' := η) (a := 6 * η / 5)
    (b := 1 - δ) (b' := 1 - δ / 2) (by linarith) (by linarith)
  obtain ⟨T, hT⟩ := exists_columnDiffeomorph (A := fun _ => 0) (B := fun y => (1 + y ^ 2) / 2)
    contDiff_const (by fun_prop) fun y => by positivity
  obtain ⟨f, hf, hfd, hffix, hfc⟩ := exists_lineContract (a := a) (b := 37 / 50) hδ hδa ha
  set ρ : E3 → ℝ := fun q => α (q 0) * μ (q 2) with hρ
  have hρ01 : ∀ q, ρ q ∈ Icc (0 : ℝ) 1 := fun q =>
    ⟨mul_nonneg (hα _).1 (hμ _).1, mul_le_one₀ (hα _).2 (hμ _).1 (hμ _).2⟩
  have hbox := isCompact_box ![-1, -(37 / 50), η] ![1, 37 / 50, 1 - δ / 2]
  obtain ⟨V, hV, hVfix, hVoff⟩ := exists_blend T 1 (ρ := ρ) (by fun_prop) hρ01
    (fun q s => by simp [hρ]) hf hfd hbox (fun q hρq hfq => by
      have hx : ¬(q 0 ≤ -1 ∨ 1 ≤ q 0) := fun h => hρq (by simp [hρ, hα0 _ h])
      have hz : ¬(q 2 ≤ η ∨ 1 - δ / 2 ≤ q 2) := fun h => hρq (by simp [hρ, hμ0 _ h])
      have hy : |q 1| < 37 / 50 := not_le.1 fun h => hfq (hffix _ h)
      simp only [not_or, not_le] at hx hz
      intro i
      fin_cases i
      exacts [⟨hx.1.le, hx.2.le⟩, abs_le.1 hy.le, ⟨hz.1.le, hz.2.le⟩])
  refine ⟨V, _, hbox.image T.continuous, ?_, hVoff, fun b => ?_, fun v hv => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨h1, h2⟩ := hq 2
    obtain ⟨h3, h4⟩ := hq 1
    simp at h1 h2 h3 h4
    have hgy := parabola_mono (abs_le.2 (show -(37 / 50 : ℝ) ≤ q 1 ∧ q 1 ≤ 37 / 50 from
      ⟨by linarith, by linarith⟩))
    norm_num at hgy
    have e : T q 2 = q 2 * ((1 + q 1 ^ 2) / 2) := by simp [hT]
    rw [e]
    constructor <;> nlinarith [sq_nonneg (q 1)]
  · have hopen : IsOpen {q : E3 | 1 - δ / 2 < T.symm q 2} :=
      isOpen_lt continuous_const
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp T.symm.continuous)
    refine eventually_of_mem (hopen.mem_nhds ?_) fun q hq => ?_
    · show 1 - δ / 2 < T.symm (roundArch b) 2
      rw [show roundArch b = T !₂[0, b, 1] by simp [hT, roundArch_eq], T.symm_apply_apply]
      simp [hδ]
    · simpa using hVfix (T.symm q) (.inl (by simp [hρ, hμ0 _ (.inr (le_of_lt hq))]))
  obtain ⟨p, rfl⟩ : ∃ p, T p = v := ⟨_, T.apply_symm_apply v⟩
  have e0 : T p 0 = p 0 := by simp [hT]
  have e1 : T p 1 = p 1 := by simp [hT]
  have e2 : T p 2 = p 2 * ((1 + p 1 ^ 2) / 2) := by simp [hT]
  rw [e0, e1, e2] at hv
  obtain ⟨Y, hY⟩ : ∃ Y, Y = p 1 + ρ p * (f (p 1) - p 1) := ⟨_, rfl⟩
  have hV' : V (T p) = !₂[p 0, Y, p 2 * ((1 + Y ^ 2) / 2)] := by
    rw [hV]
    ext i; fin_cases i <;> simp [hT, hY]
  have hYa : |p 1| ≤ a → (1 + Y ^ 2) / 2 ≤ 19 / 25 ∧ |Y| ≤ a := fun h => by
    obtain ⟨h1, h2⟩ := abs_le.1 h
    obtain ⟨h4, h5⟩ := abs_le.1 ((hfc _ h).trans hδa.le)
    have hY' : |Y| ≤ a := by
      rw [abs_le, hY]
      constructor
      · nlinarith [mul_nonneg (hρ01 p).1 (sub_nonneg.2 h4),
          mul_nonneg (sub_nonneg.2 (hρ01 p).2) (sub_nonneg.2 h1)]
      · nlinarith [mul_nonneg (hρ01 p).1 (sub_nonneg.2 h5),
          mul_nonneg (sub_nonneg.2 (hρ01 p).2) (sub_nonneg.2 h2)]
    exact ⟨(parabola_mono hY').trans hhi, hY'⟩
  have hgpos : 0 < (1 + Y ^ 2) / 2 := by positivity
  have hlowend : p 2 ≤ 6 * η / 5 → |p 1| ≤ a → p 2 * ((1 + Y ^ 2) / 2) < η := fun hl hy => by
    rcases le_or_gt (p 2) 0 with h0 | h0
    · linarith [mul_nonpos_of_nonpos_of_nonneg h0 hgpos.le]
    · linarith [mul_le_mul hl (hYa hy).1 hgpos.le (by linarith)]
  rcases hv with h | ⟨hx, hy, hz⟩
  · left
    rcases le_or_gt (p 2) η with hl | hl
    · rw [hVfix p (.inl (by simp [hρ, hμ0 _ (.inl hl)])), e2]
      linarith
    have hs : p 2 ≤ 6 * η / 5 := by nlinarith [sq_nonneg (p 1)]
    have hyp : |p 1| ≤ a := by
      by_contra! hcon
      have := parabola_mono (y := a) (r := |p 1|) (by rw [abs_of_nonneg (by linarith)]; linarith)
      rw [sq_abs] at this
      nlinarith
    simpa [hV'] using hlowend hs hyp
  rcases lt_or_ge (p 2) (6 * η / 5) with hl | hl
  · exact .inl (by simpa [hV'] using hlowend hl.le hy.le)
  right
  rw [hV']
  refine ⟨by simpa using hx, ?_⟩
  have hlam : p 2 ≤ 1 + 2 * δ := by nlinarith [sq_nonneg (p 1)]
  rcases le_or_gt (p 2) (1 - δ) with hl' | hl'
  · have hYd : |Y| ≤ δ := by
      have : ρ p = 1 := by simp [hρ, hα1 _ (abs_le.1 hx.le), hμ1 _ ⟨hl, hl'⟩]
      simpa [hY, this] using hfc _ hy.le
    have hgd := parabola_mono hYd
    refine .inl ⟨by simpa using hYd, ?_, ?_⟩ <;> simp
    · exact mul_nonneg (by linarith) hgpos.le
    · linarith [mul_le_mul (hl'.trans (sub_le_self 1 hδ.le)) hgd hgpos.le zero_le_one,
        mul_le_mul hδ1 le_rfl hδ.le (by norm_num : (0 : ℝ) ≤ 1 / 100)]
  · refine .inr ⟨by simpa using (hYa hy.le).2, ?_⟩
    simp
    rw [show p 2 * ((1 + Y ^ 2) / 2) - (1 + Y ^ 2) / 2 = (p 2 - 1) * ((1 + Y ^ 2) / 2) by ring,
      abs_mul, abs_of_pos hgpos]
    exact (mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩ : |p 2 - 1| ≤ 2 * δ)
      ((hYa hy.le).1.trans (by norm_num : (19 / 25 : ℝ) ≤ 1)) hgpos.le (by linarith)).trans_eq
      (mul_one _)

/-- The collapse in the coordinates in which the arch is the parabola `z = (1 + y ^ 2) / 2`. -/
theorem exists_roundCollapse {N : Set E3} (hN : IsOpen N)
    (hcore : ∀ t ∈ Icc (0 : ℝ) (1 / 2), !₂[0, 0, t] ∈ N)
    (harch : ∀ b : ℝ, b ^ 2 ≤ 1 / 2 → roundArch b ∈ N) (R : ℝ) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1 / 4) :
    ∃ (Γ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (K : Set E3), IsCompact K ∧
      (∀ q ∈ K, q 2 ∈ Icc (η / 2) (39 / 50)) ∧ (∀ q ∉ K, Γ q = q) ∧
      (∀ b, ∀ᶠ q in 𝓝 (roundArch b), Γ q = q) ∧
      ∀ q : E3, |q 0| ≤ R → |q 1| ≤ R → q 2 ≤ 3 / 4 → Γ q ∈ N ∨ Γ q 2 < η := by
  obtain ⟨δ, hδ, hδ1, hnearCore, hnearArch⟩ := exists_nearCollar hN hcore harch
  have hr2 : √(1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ √(1 / 2 : ℝ) := Real.sqrt_nonneg _
  set r₀ : ℝ := √(1 / 2)
  have hrlo : 7 / 10 < r₀ := by nlinarith
  have hrhi : r₀ < 71 / 100 := by nlinarith
  obtain ⟨V₁, K₁, hK₁, hh₁, hoff₁, hn₁, hm₁⟩ := exists_floorSqueeze R (a₁ := r₀ + δ / 2)
    (a := r₀ + δ) hη hη1 hδ (by linarith) (by linarith) (by nlinarith) (by nlinarith)
  obtain ⟨V₂, K₂, hK₂, hh₂, hoff₂, hn₂, hm₂⟩ := exists_membraneSqueeze (η := η) (a := r₀ + δ) hη1 hδ
    hδ1 (by linarith)
  obtain ⟨V₃, K₃, hK₃, hh₃, hoff₃, hn₃, hm₃⟩ := exists_coreSqueeze (a := r₀ + δ) hη hδ
    hδ1 (by linarith) (by linarith) (by nlinarith) (by nlinarith)
  refine ⟨V₁.trans (V₂.trans V₃), K₁ ∪ (K₂ ∪ K₃), hK₁.union (hK₂.union hK₃),
    fun q hq => hq.elim (hh₁ q) (Or.rec (hh₂ q) (hh₃ q)), fun q hq => ?_, fun b => ?_,
    fun q hq0 hq1 hq2 => ?_⟩
  · simp only [mem_union, not_or] at hq
    simp [hoff₁ q hq.1, hoff₂ q hq.2.1, hoff₃ q hq.2.2]
  · filter_upwards [hn₁ b, hn₂ b, hn₃ b] with q e1 e2 e3
    simp [e1, e2, e3]
  obtain ⟨e0, e1, hu⟩ := hm₁ q hq0 hq1 hq2
  obtain ⟨f0, f1, hv⟩ := hm₂ _ (by rw [e0, e1]; exact hu)
  simp only [Diffeomorph.coe_trans, comp_apply]
  rcases hm₃ _ (by rw [f0, f1]; exact hv) with h | ⟨hx, h | h⟩
  · exact .inr h
  · exact .inl (hnearCore _ hx h.1 h.2.1 h.2.2)
  · exact .inl (hnearArch _ hx h.1 h.2)

/-- **The collapse.**  For a neighbourhood `N` of the core and of the arch up to height `1`, a
diffeomorphism of space with compact support between the heights `η / 2` and `2`, which fixes a
neighbourhood of the whole arch, carries the points over the disc of radius `R` below height `1`
into `N` or below height `η`. -/
theorem exists_collapse {N : Set E3} (hN : IsOpen N)
    (hcore : ∀ h ∈ Icc (0 : ℝ) (2 / 3), !₂[0, 0, h] ∈ N)
    (harch : ∀ b : ℝ, b ^ 2 ≤ 1 / 2 → arch b ∈ N) (R : ℝ) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1 / 4) :
    ∃ (Γ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (K : Set E3), IsCompact K ∧
      (∀ p ∈ K, p 2 ∈ Icc (η / 2) 2) ∧ (∀ p ∉ K, Γ p = p) ∧
      (∀ p, 0 < (fderiv ℝ Γ p).det) ∧ (∀ b, ∀ᶠ p in 𝓝 (arch b), Γ p = p) ∧
      ∀ p : E3, ‖planePart p‖ ≤ R → p 2 ≤ 1 → Γ p ∈ N ∨ Γ p 2 < η := by
  obtain ⟨Φ, hΦ⟩ := exists_shapeDiffeomorph
  have hΦ2 : ∀ q, Φ q 2 = rise (q 2) := fun q => by simp [hΦ, shape, straighten_apply_two]
  have hlow : ∀ t ≤ (3 / 10 : ℝ), rise t = t := fun t => rise_of_le
  -- the bound on the window
  obtain ⟨R', hR'⟩ : ∃ R', ∀ p : E3, ‖planePart p‖ ≤ R → p 2 ∈ Icc (0 : ℝ) 1 →
      ‖Φ.symm p‖ ≤ R' := by
    obtain ⟨B, hB⟩ := ((isCompact_box ![-|R|, -|R|, 0] ![|R|, |R|, 1]).image
      Φ.symm.continuous).isBounded.exists_norm_le
    refine ⟨B, fun p hp hp2 => hB _ (mem_image_of_mem _ fun i => ?_)⟩
    have h0 := (PiLp.norm_apply_le (planePart p) 0).trans (hp.trans (le_abs_self R))
    have h1 := (PiLp.norm_apply_le (planePart p) 1).trans (hp.trans (le_abs_self R))
    simp only [Real.norm_eq_abs, planePart_apply_zero, planePart_apply_one, abs_le] at h0 h1
    fin_cases i <;> simp [h0, h1, hp2.1, hp2.2]
  have hcore' : ∀ t ∈ Icc (0 : ℝ) (1 / 2), Φ !₂[0, 0, t] ∈ N := fun t ht => by
    obtain ⟨K, -, hKh, hK⟩ := exists_support_straighten
    have e : straighten (!₂[0, 0, t] : E3) = !₂[0, 0, t] := hK _ fun hm => by
      have := (hKh _ hm).1
      simp at this
      linarith [ht.2]
    rw [hΦ, shape, e]
    simp
    refine hcore _ ⟨(hlow 0 (by norm_num)).symm.trans_le (strictMono_rise.monotone ht.1),
      (strictMono_rise.monotone ht.2).trans_eq ?_⟩
    rw [rise_of_mem ⟨by norm_num, by norm_num⟩]
    norm_num
  obtain ⟨Γ, K, hK, hKh, hoff, hnear, hmain⟩ := exists_roundCollapse (hN.preimage Φ.continuous)
    hcore' (fun b hb => by simpa [hΦ, arch] using harch b hb) R' hη hη1
  have hfix : ∀ p ∉ Φ '' K, (Φ.symm.trans (Γ.trans Φ)) p = p := fun p hp => by
    simp [hoff (Φ.symm p) fun h => hp ⟨_, h, Φ.apply_symm_apply p⟩]
  refine ⟨Φ.symm.trans (Γ.trans Φ), Φ '' K, hK.image Φ.continuous, ?_, hfix,
    det_fderiv_pos_of_compactSupport (hK.image Φ.continuous) hfix, fun b => ?_,
    fun p hp hp1 => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨h1, h2⟩ := hKh q hq
    rw [hΦ2]
    refine ⟨(hlow _ (by linarith)).symm.trans_le (strictMono_rise.monotone h1),
      (strictMono_rise.monotone h2).trans ?_⟩
    rw [rise_of_mem ⟨by norm_num, le_rfl⟩]
    norm_num
  · have e : Φ.symm (arch b) = roundArch b := by
      rw [arch, ← hΦ, Φ.symm_apply_apply]
    have hn : ∀ᶠ p in 𝓝 (arch b), Γ (Φ.symm p) = Φ.symm p :=
      Φ.symm.continuous.continuousAt.eventually (e.symm ▸ hnear b)
    filter_upwards [hn] with p hp
    simp [hp]
  rcases lt_or_ge (p 2) (η / 2) with hlo | hlo
  · refine .inr ?_
    rw [hfix p fun ⟨q, hq, e⟩ => ?_]
    · linarith
    · have h1 := strictMono_rise.monotone (hKh q hq).1
      rw [hlow _ (by linarith), ← hΦ2, e] at h1
      linarith
  set q := Φ.symm p with hq
  have hqn := hR' p hp ⟨by linarith, hp1⟩
  have hp2 : rise (q 2) = p 2 := by rw [← hΦ2, hq, Φ.apply_symm_apply]
  have hq2 : q 2 ≤ 3 / 4 := strictMono_rise.le_iff_le.1 (by rw [hp2, rise_three_quarters]; exact hp1)
  refine (hmain q ((PiLp.norm_apply_le q 0).trans hqn) ((PiLp.norm_apply_le q 1).trans hqn)
    hq2).imp (fun h => by simpa [hq] using h) fun h => ?_
  show (Φ.symm.trans (Γ.trans Φ)) p 2 < η
  simp only [Diffeomorph.coe_trans, comp_apply, hΦ2, ← hq]
  exact (strictMono_rise h).trans_eq (hlow η (by linarith))

end DGGPR.Finger

end
