/-
The normal chart of a pair of orbits at the source of a node.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotNodeOfCharts.CapProfile
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotNodeOfCharts.DiameterBand

/-!
# A diameter at the source has a normal chart

A diameter at the source, pushed vertically a little in the coordinates of the basin, lies in the
band of directions over the middle surface as a profile.  So the source with the orbits over the
two ends of a segment of the surface has a normal chart over this segment.

## Main results

* `FloerAnalysis.MOV.exists_normalChart_source`: the chart.
-/

noncomputable section

open Set Function Filter Real Topology Metric
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

open Canon Canon.MorseDynamics

/-- The plane of Euclidean coordinates. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Space of Euclidean coordinates. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A small vertical push near the origin, downwards on the first axis, has a smooth inverse
which is the identity off a ball. -/
theorem exists_axisPush {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∃ K : E3 → E3, ContDiff ℝ ∞ K ∧
      (∃ P : E3 → E3, ContDiff ℝ ∞ P ∧ LeftInverse P K ∧ RightInverse P K) ∧
      (∀ y ∉ closedBall (0 : E3) r, K y = y) ∧
      ∀ w : ℝ, K !₂[w, 0, -(ε * smoothTransition (r ^ 2 - w ^ 2))] = !₂[w, 0, 0] := by
  set G : E3 → E3 := fun y => smoothTransition (r ^ 2 - ‖y‖ ^ 2) • EuclideanSpace.single 2 1
  have hG : ContDiff ℝ ∞ G := (smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_id.norm_sq ℝ))).smul contDiff_const
  have hout : ∀ y ∉ closedBall (0 : E3) r, G y = 0 := fun y hy => by
    rw [mem_closedBall_zero_iff, not_le] at hy
    simp [G, smoothTransition.zero_of_nonpos (show r ^ 2 - ‖y‖ ^ 2 ≤ 0 by nlinarith)]
  obtain ⟨B, hB⟩ := ((HasCompactSupport.intro (isCompact_closedBall 0 r) hout).fderiv
    ℝ).exists_bound_of_continuous (hG.continuous_fderiv (by simp))
  set ε : ℝ := 1 / (2 * (max B 0 + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨K, hK, hl, hr'⟩ := IsotopyExtension.exists_contDiff_inverse_id_add (n := ∞) (by simp)
    (g := fun y => (-ε) • G y) (hG.const_smul (-ε)) (c := 1 / 2) (by norm_num) fun y => by
      rw [← NNReal.coe_le_coe, coe_nnnorm,
        show fderiv ℝ (fun y => (-ε) • G y) y = (-ε) • fderiv ℝ G y from
          fderiv_const_smul (hG.differentiable (by simp) y) (-ε), norm_smul, Real.norm_eq_abs,
        abs_neg, abs_of_pos hε]
      calc ε * ‖fderiv ℝ G y‖ ≤ ε * (max B 0 + 1) := by
            gcongr
            linarith [hB y, le_max_left B 0]
        _ = _ := by
            simp only [ε]
            have : max B 0 + 1 ≠ 0 := by positivity
            field_simp
            norm_num
  refine ⟨ε, hε, K, hK, ⟨fun y => y + (-ε) • G y, contDiff_id.add (hG.const_smul (-ε)), hr', hl⟩,
    fun y hy => ?_, fun w => ?_⟩
  · conv_rhs => rw [← hl y]
    simp [hout y hy]
  · conv_rhs => rw [← hl !₂[w, 0, 0]]
    congr 1
    have hn : ‖(!₂[w, 0, 0] : E3)‖ ^ 2 = w ^ 2 := by
      rw [Cone.norm_sq_eq_sum]; simp
    ext l
    fin_cases l <;> simp [G, hn]

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M}

/-- The source and the orbits over the two ends of a suitable segment of the middle surface have
a normal chart over this segment. -/
theorem exists_normalChart_source (m : H.MiddleSurface) :
    ∃ (σ : E2 → m.surface.carrier) (η : ℝ) (ψ : E3 → M.carrier),
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ σ ∧ Injective σ ∧
      IsNormalChart m.collar (closure m.lowSide) σ η
        (insert H.source (m.collar '' ({σ !₂[1, 0], σ !₂[-1, 0]} ×ˢ Iic 0))) ψ ∧
      ∀ p ∈ ({σ !₂[1, 0], σ !₂[-1, 0]} : Set m.surface.carrier),
        Tendsto (fun t => m.collar (p, t)) atBot (𝓝 H.source) := by
  obtain ⟨E, σ, τ, hE, hσ, hσi, hτ, hχ, hχi, hband⟩ := exists_diameterBand m
  set χ : E3 → M.carrier := fun q => m.collar (σ !₂[q 0, q 1], q 2)
  set τp := τ !₂[1, 0]
  set τm := τ !₂[-1, 0]
  -- the axis
  have haxis : ∀ z : ℝ, E !₂[exp z, 0, 0] = m.collar (σ !₂[1, 0], z + τp) ∧
      E !₂[-exp z, 0, 0] = m.collar (σ !₂[-1, 0], z + τm) := fun z => by
    constructor <;> rw [← hband] <;> congr 1 <;> ext l <;> fin_cases l <;>
      simp [Cone.coneMap] <;> ring
  -- a ball about the origin which goes deep below the surface
  set N : Set M.carrier := m.lowSide \ m.collar '' (univ ×ˢ Icc (-1) 0)
  have hN : IsOpen N := m.isOpen_lowSide.sdiff
    ((isCompact_univ.prod isCompact_Icc).image m.isLocalDiffeomorph.contMDiff.continuous).isClosed
  have h0N : E 0 ∈ N := by
    rw [hE.map_zero]
    exact ⟨.inl (.inl (H.mem_zeros_zero_iff.2 rfl)),
      fun h => m.source_notMem_range_collar (image_subset_range _ _ h)⟩
  obtain ⟨r₀, hr₀, hr₀N⟩ := Metric.isOpen_iff.1
    (hN.preimage hE.isLocalDiffeomorph.contMDiff.continuous) 0 h0N
  set r : ℝ := min (r₀ / 2) (exp (-2 - max τp τm))
  have hr : 0 < r := lt_min (half_pos hr₀) (exp_pos _)
  have hlog : ∀ a ≤ max τp τm, log r + a ≤ -2 := fun a ha => by
    have := log_le_log hr (min_le_right (r₀ / 2) (exp (-2 - max τp τm)))
    rw [log_exp] at this
    linarith
  have hballN : ∀ y ∈ closedBall (0 : E3) r, E y ∈ N := fun y hy =>
    hr₀N (closedBall_subset_ball (by linarith [min_le_left (r₀ / 2) (exp (-2 - max τp τm))]) hy)
  obtain ⟨ε, hε, K, hK, ⟨P, hP, hPK, hKP⟩, hKout, hKaxis⟩ := exists_axisPush hr
  -- the push in the manifold
  have hEinv :=
    (hE.isLocalDiffeomorph.toPartialDiffeomorphOfInjective hE.injective).contMDiffOn_invFun
  obtain ⟨D, -, hDv⟩ := Manifold.exists_diffeomorph_implant (I := 𝓡 3) (V := ℝ)
    hE.isLocalDiffeomorph.contMDiff hE.isLocalDiffeomorph.isOpen_range
    (g := invFun E) (leftInverse_invFun hE.injective)
    (fun x hx => hEinv.contMDiffAt (hE.isLocalDiffeomorph.isOpen_range.mem_nhds hx))
    (isCompact_closedBall (0 : E3) r) (h := fun p : ℝ × E3 => K p.2) (hK.comp contDiff_snd)
    (fun _ y hy => hKout y hy) fun _ => ⟨P, hP, hPK, hKP⟩
  have hDE : ∀ y, D 0 (E y) = E (K y) := fun y => by
    rw [hDv, Manifold.implant_apply (leftInverse_invFun hE.injective)]
  have hDfix : ∀ x, x ∉ N → D 0 x = x := fun x hx => by
    rw [hDv]
    refine Manifold.implant_of_notMem_image (leftInverse_invFun hE.injective)
      (C := closedBall (0 : E3) r) (fun y hy => hKout y hy) ?_
    rintro ⟨y, hy, rfl⟩
    exact hx (hballN y hy)
  have hDmem : ∀ x, D 0 x ∈ closure m.lowSide ↔ x ∈ closure m.lowSide := fun x => by
    by_cases hx : x ∈ N
    · refine iff_of_true ?_ (subset_closure hx.1)
      by_contra hn
      have e : D 0 x = x := (D 0).injective (hDfix _ fun h => hn (subset_closure h.1))
      rw [e] at hn
      exact hn (subset_closure hx.1)
    · rw [hDfix x hx]
  -- the pushed axis in the band
  set h : ℝ → ℝ := fun w => ε * smoothTransition (r ^ 2 - w ^ 2)
  set n : ℝ → ℝ := fun w => Real.sqrt (w ^ 2 + h w ^ 2)
  have hh : ContDiff ℝ ∞ h :=
    contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2)))
  have hh0 : ∀ w, 0 ≤ h w := fun w => mul_nonneg hε.le (smoothTransition.nonneg _)
  have hhpos : ∀ w, |w| < r → 0 < h w := fun w hw =>
    mul_pos hε (smoothTransition.pos_of_pos (by nlinarith [sq_abs w, abs_nonneg w]))
  have hhzero : ∀ w, r ≤ |w| → h w = 0 := fun w hw => by
    simp [h, smoothTransition.zero_of_nonpos
      (show r ^ 2 - w ^ 2 ≤ 0 by nlinarith [sq_abs w, abs_nonneg w])]
  have hsum : ∀ w, 0 < w ^ 2 + h w ^ 2 := fun w => by
    rcases lt_or_ge |w| r with hw | hw
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (hhpos w hw) 2)
    · exact add_pos_of_pos_of_nonneg (by nlinarith [sq_abs w, abs_nonneg w]) (sq_nonneg _)
  have hn0 : ∀ w, 0 < n w := fun w => Real.sqrt_pos.2 (hsum w)
  have hn : ContDiff ℝ ∞ n :=
    ((contDiff_id.pow 2).add (hh.pow 2)).sqrt fun w => (hsum w).ne'
  have hden : ∀ w, 0 < n w + h w := fun w => add_pos_of_pos_of_nonneg (hn0 w) (hh0 w)
  set x : ℝ → ℝ := fun w => w / (n w + h w)
  have hx : ContDiff ℝ ∞ x := contDiff_id.div (hn.add hh) fun w => (hden w).ne'
  have hpush : ∀ w, E !₂[w, 0, -h w] = m.collar (σ !₂[x w, 0], log (n w) + τ !₂[x w, 0]) := by
    intro w
    have hnorm : ‖(!₂[w, 0, -h w] : E3)‖ = n w := by
      rw [← Real.sqrt_sq (norm_nonneg _), Cone.norm_sq_eq_sum]
      simp [n]
    have hray : (!₂[w, 0, -h w] : E3) ∈ Cone.offRay := by
      show (!₂[w, 0, -h w] : E3) 2 < ‖(!₂[w, 0, -h w] : E3)‖
      rw [hnorm]
      simp only [Matrix.cons_val]
      linarith [hn0 w, hh0 w]
    rw [← hband, ← Cone.coneMap_coneCoord hray]
    congr 2
    ext l
    fin_cases l <;> simp [Cone.coneCoord, hnorm, x]
  -- its profile
  set X : ℝ → ℝ := fun s => x (r * s)
  set T : ℝ → ℝ := fun s => log (n (r * s)) + τ !₂[X s, 0]
  have hrs : ∀ s : ℝ, |r * s| = r * |s| := fun s => by rw [abs_mul, abs_of_pos hr]
  have hnend : ∀ s, 1 ≤ |s| → h (r * s) = 0 ∧ n (r * s) = r * |s| := fun s hs => by
    have h0 := hhzero (r * s) (by rw [hrs]; nlinarith)
    exact ⟨h0, by simp only [n, h0]; rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, hrs]⟩
  have hl : ∀ s ≤ -1, X s = -1 := fun s hs => by
    have hs0 : |s| = -s := abs_of_neg (by linarith)
    simp only [X, x, (hnend s (by rw [hs0]; linarith)).1, (hnend s (by rw [hs0]; linarith)).2, hs0]
    have : s ≠ 0 := by linarith
    field_simp
    ring
  have hr1 : ∀ s, 1 ≤ s → X s = 1 := fun s hs => by
    have hs0 : |s| = s := abs_of_pos (by linarith)
    simp only [X, x, (hnend s (by rw [hs0]; exact hs)).1, (hnend s (by rw [hs0]; exact hs)).2, hs0,
      add_zero]
    exact div_self (mul_ne_zero hr.ne' (by linarith))
  have hXs : ContDiff ℝ ∞ X := hx.comp (contDiff_const.mul contDiff_id)
  have hTs : ContDiff ℝ ∞ T :=
    ((hn.comp (contDiff_const.mul contDiff_id)).log fun s => (hn0 _).ne').add
      (hτ.comp ((contDiff_piLp 2).2 fun l => by
        fin_cases l
        exacts [hXs, contDiff_const]))
  have hpos : ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < deriv X s := fun s hs => by
    set w := r * s
    have hw : |w| < r := by
      rw [hrs]
      exact mul_lt_of_lt_one_right hr (abs_lt.2 hs)
    set e := deriv smoothTransition (r ^ 2 - w ^ 2)
    have he : 0 ≤ e := smoothTransition.monotone.deriv_nonneg
    set h' := ε * (e * (-2 * w))
    have hhd : HasDerivAt h h' w := by
      have h1 : HasDerivAt smoothTransition e (r ^ 2 - w ^ 2) :=
        ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
      have h2 : HasDerivAt (fun v : ℝ => r ^ 2 - v ^ 2) (-2 * w) w := by
        simpa using (hasDerivAt_pow 2 w).const_sub (r ^ 2)
      exact (h1.comp w h2).const_mul ε
    have hnd : HasDerivAt n ((w + h w * h') / n w) w := by
      refine (((hasDerivAt_pow 2 w).add (hhd.pow 2)).sqrt (hsum w).ne').congr_deriv ?_
      simp only [n, Pi.add_apply, Pi.pow_apply]
      push_cast
      field_simp
    have hxd : HasDerivAt x (((n w + h w) - w * ((w + h w * h') / n w + h')) / (n w + h w) ^ 2) w :=
      ((hasDerivAt_id w).div (hnd.add hhd) (hden w).ne').congr_deriv (by simp)
    have hX : HasDerivAt X ((((n w + h w) - w * ((w + h w * h') / n w + h')) / (n w + h w) ^ 2) *
        r) s := hxd.comp s (((hasDerivAt_id s).const_mul r).congr_deriv (mul_one r))
    rw [hX.deriv]
    refine mul_pos (div_pos ?_ (pow_pos (hden w) 2)) hr
    have hnum : (n w + h w) - w * ((w + h w * h') / n w + h') =
        (n w + h w) * (h w - w * h') / n w := by
      have := hn0 w
      have hsq : n w ^ 2 = w ^ 2 + h w ^ 2 := Real.sq_sqrt (hsum w).le
      field_simp
      linear_combination hsq
    rw [hnum]
    have hwh : 0 ≤ -(w * h') := by
      have : -(w * h') = 2 * (ε * e) * w ^ 2 := by simp only [h']; ring
      rw [this]
      positivity
    exact div_pos (mul_pos (hden w) (by linarith [hhpos w hw])) (hn0 w)
  have hTend : ∀ s, 1 ≤ |s| → T s = log r + log |s| + (if 0 ≤ s then τp else τm) := by
    intro s hs
    have : |s| ≠ 0 := by linarith [abs_nonneg s]
    simp only [T, (hnend s hs).2, log_mul hr.ne' this]
    rcases le_abs.1 hs with h1 | h1
    · rw [hr1 s h1, if_pos (by linarith)]
    · rw [hl s (by linarith), if_neg (by linarith)]
  have hTd : ∀ s, HasDerivAt T (deriv T s) s := fun s =>
    (hTs.differentiable (by simp) s).hasDerivAt
  have hTmid : ∀ s, |s| ≤ 1 → T s < -1 := fun s hs => by
    have hy : (!₂[r * s, 0, -h (r * s)] : E3) ∈ closedBall 0 r := by
      by_contra hout
      have e := hKout _ hout
      rw [show h (r * s) = ε * smoothTransition (r ^ 2 - (r * s) ^ 2) from rfl] at hout e
      rw [hKaxis] at e
      refine hout (e ▸ ?_)
      rw [mem_closedBall_zero_iff]
      refine (sq_le_sq₀ (norm_nonneg _) hr.le).1 ?_
      rw [Cone.norm_sq_eq_sum]
      simp only [Matrix.cons_val]
      nlinarith [sq_abs s, abs_nonneg s, mul_le_mul_of_nonneg_left hs (abs_nonneg s)]
    obtain ⟨hlow, hcol⟩ := hballN _ hy
    rw [hpush] at hlow hcol
    have hneg : T s < 0 := (Bridge.collar_mem_lowSide_iff m _ _).1 hlow
    exact lt_of_not_ge fun hge => hcol ⟨(_, T s), ⟨mem_univ _, hge, hneg.le⟩, rfl⟩
  obtain ⟨c, hc, hcx, hcz⟩ := exists_isArcProfile_blend hXs hTs hl hr1 hpos
    (fun s hs => by
      have hev : ∀ v ∈ Ici (1 : ℝ), T v = log r + log v + τp := fun v (hv : 1 ≤ v) => by
        rw [hTend v (by rw [abs_of_pos (by linarith)]; exact hv), if_pos (by linarith),
          abs_of_pos (by linarith)]
      have hd : HasDerivWithinAt T s⁻¹ (Ici 1) s :=
        ((((Real.hasDerivAt_log (by linarith [hs.1] : s ≠ 0)).const_add (log r)).add_const
          τp).hasDerivWithinAt).congr hev (hev s hs.1)
      rw [(uniqueDiffOn_Ici (1 : ℝ) s hs.1).eq_deriv _ (hTd s).hasDerivWithinAt hd]
      exact inv_pos.2 (by linarith [hs.1]))
    (fun s hs => by
      have hev : ∀ v ∈ Iic (-1 : ℝ), T v = log r + log v + τm := fun v (hv : v ≤ -1) => by
        rw [hTend v (by rw [abs_of_neg (by linarith)]; linarith), if_neg (by linarith), log_abs]
      have hd : HasDerivWithinAt T s⁻¹ (Iic (-1)) s :=
        ((((Real.hasDerivAt_log (by linarith [hs.2] : s ≠ 0)).const_add (log r)).add_const
          τm).hasDerivWithinAt).congr hev (hev s hs.2)
      rw [(uniqueDiffOn_Iic (-1 : ℝ) s hs.2).eq_deriv _ (hTd s).hasDerivWithinAt hd]
      exact inv_lt_zero.2 (by linarith [hs.2]))
    (fun s h1 h2 => by
      rw [hTend s h1]
      have := log_le_sub_one_of_pos (show 0 < |s| by linarith)
      split_ifs <;> linarith [hlog τp (le_max_left _ _), hlog τm (le_max_right _ _)])
    (fun s hs => by
      rcases le_or_gt |s| 1 with h1 | h1
      · linarith [hTmid s h1]
      · rw [hTend s h1.le]
        have := log_le_sub_one_of_pos (show 0 < |s| by linarith)
        split_ifs <;> linarith [hlog τp (le_max_left _ _), hlog τm (le_max_right _ _)])
  obtain ⟨c₀, hc₀, hc₀P⟩ := exists_isArcProfile_image_eq
  obtain ⟨Q, C, hC, hC0, hQout, hQ⟩ := hc₀.exists_diffeomorph hc
  obtain ⟨η, hη, hη1, hCη⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ q ∈ C, q 2 ≤ -η := by
    rcases C.eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, le_rfl, by simp [h0]⟩
    obtain ⟨q₀, hq₀, hmax⟩ := hC.exists_isMaxOn hne (PiLp.continuous_apply 2 _ 2).continuousOn
    exact ⟨min 1 (-(q₀ 2)), lt_min one_pos (neg_pos.2 (hC0 q₀ hq₀)), min_le_left _ _,
      fun q hq => by linarith [show q 2 ≤ q₀ 2 from hmax hq, min_le_right 1 (-(q₀ 2))]⟩
  set ψ : E3 → M.carrier := fun q => D 0 (χ (Q q))
  have hψ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ := fun q =>
    ((Q.isLocalDiffeomorph q).comp (K := 𝓡 3) (P := M.carrier) (hχ (Q q))).comp (K := 𝓡 3)
      (P := M.carrier) ((D 0).isLocalDiffeomorph _)
  have hψi : Injective ψ := (D 0).injective.comp (hχi.comp Q.injective)
  -- the images of the points of the profile
  have hmid : ∀ s, |s| ≤ 1 → D 0 (χ (c s)) = E !₂[r * s, 0, 0] := fun s hs => by
    have e : χ (c s) = E !₂[r * s, 0, -h (r * s)] := by
      rw [hpush]
      simp only [χ, hcx, hc.planar, hcz s (by linarith)]
      rfl
    rw [e, hDE, hKaxis]
  have hends : ∀ s ∈ Icc (-2 : ℝ) 2, 1 ≤ |s| → D 0 (χ (c s)) = χ (c s) := fun s _ h1 => by
    have hKfix : ∀ w, r ≤ |w| → K !₂[w, 0, 0] = !₂[w, 0, 0] := fun w hw => by
      have e := hKaxis w
      rwa [show ε * smoothTransition (r ^ 2 - w ^ 2) = 0 from hhzero w hw, neg_zero] at e
    -- the point is the image of a point of the axis outside the ball
    rcases le_abs.1 h1 with h | h
    · have e : χ (c s) = E !₂[exp (c s 2 - τp), 0, 0] := by
        rw [(haxis _).1, sub_add_cancel]
        simp only [χ, hc.right s h, hc.planar]
      have hge : r ≤ exp (c s 2 - τp) := by
        rw [← exp_log hr, exp_le_exp]
        have h2 : c 1 2 ≤ c s 2 := hc.strictMonoOn_height.2.monotoneOn (mem_Ici.2 le_rfl) h h
        rw [hcz 1 (by norm_num), hTend 1 (by norm_num), abs_one, log_one, if_pos zero_le_one] at h2
        linarith
      rw [e, hDE, hKfix _ (by rwa [abs_of_pos (exp_pos _)])]
    · have hs1 : s ≤ -1 := by linarith
      have e : χ (c s) = E !₂[-exp (c s 2 - τm), 0, 0] := by
        rw [(haxis _).2, sub_add_cancel]
        simp only [χ, hc.left s hs1, hc.planar]
      have hge : r ≤ exp (c s 2 - τm) := by
        rw [← exp_log hr, exp_le_exp]
        have h2 : c (-1) 2 ≤ c s 2 :=
          hc.strictMonoOn_height.1.antitoneOn hs1 (mem_Iic.2 le_rfl) hs1
        rw [hcz (-1) (by norm_num), hTend (-1) (by norm_num), abs_neg, abs_one, log_one,
          if_neg (by norm_num : ¬ (0 : ℝ) ≤ -1)] at h2
        linarith
      rw [e, hDE, hKfix _ (by rwa [abs_neg, abs_of_pos (exp_pos _)])]
  have hlim : ∀ (b a : ℝ) (p : m.surface.carrier),
      (∀ z, E !₂[b * exp z, 0, 0] = m.collar (p, z + a)) →
      Tendsto (fun t => m.collar (p, t)) atBot (𝓝 H.source) := fun b a p hp => by
    have e : Tendsto (fun z => (!₂[b * exp z, 0, 0] : E3)) atBot (𝓝 0) := by
      have hc : Continuous fun v : ℝ => (!₂[b * v, 0, 0] : E3) :=
        (PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun l => by fin_cases l <;> simp <;> fun_prop)
      have hb0 : (!₂[b * 0, 0, 0] : E3) = 0 := by ext l; fin_cases l <;> simp
      exact (hc.tendsto' 0 0 hb0).comp Real.tendsto_exp_atBot
    have := (hE.isLocalDiffeomorph.contMDiff.continuous.tendsto 0).comp e
    rw [hE.map_zero] at this
    refine (this.comp (tendsto_atBot_add_const_right _ (-a) tendsto_id)).congr fun t => ?_
    simp only [comp_apply, id, hp, neg_add_cancel_right]
  refine ⟨σ, η, ψ, hσ, hσi, ⟨hη, hψ.contMDiff, hψ.isOpen_range,
    ⟨invFun ψ, leftInverse_invFun hψi, fun y hy =>
      (hψ.toPartialDiffeomorphOfInjective hψi).contMDiffOn_invFun.contMDiffAt
        (hψ.isOpen_range.mem_nhds hy)⟩, fun q => ?_, fun q _ _ hq => ?_, ?_⟩, ?_⟩
  rotate_left 3
  · rintro p (rfl | rfl)
    exacts [hlim 1 τp _ fun z => by rw [one_mul]; exact (haxis z).1,
      hlim (-1) τm _ fun z => by rw [neg_one_mul]; exact (haxis z).2]
  · show D 0 (χ (Q q)) ∈ _ ↔ _
    rw [hDmem, Bridge.collar_mem_closure_lowSide_iff m]
    by_cases hq : q ∈ C
    · refine iff_of_true (le_of_lt ?_) (hC0 q hq).le
      by_contra hn
      have e : Q q = q := Q.injective (hQout _ fun hh => hn (hC0 _ hh))
      exact hn (by rw [e]; exact hC0 q hq)
    · rw [hQout q hq]
  · have hQq : Q q = q := hQout q fun hh => by linarith [hCη q hh, (abs_lt.1 hq).1]
    show D 0 (χ (Q q)) = _
    rw [hQq]
    refine hDfix _ fun hmem => ?_
    exact hmem.2 ⟨(_, q 2), ⟨mem_univ _, by linarith [(abs_lt.1 hq).1],
      ((Bridge.collar_mem_lowSide_iff m _ _).1 hmem.1).le⟩, rfl⟩
  have himg : ψ '' arcProfile = (fun s => D 0 (χ (c s))) '' Icc (-2) 2 := by
    rw [← hc₀P, image_image]
    exact image_congr fun s hs => by simp only [ψ, hQ s hs]
  rw [himg]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    show D 0 (χ (c s)) ∈ _
    rcases le_or_gt |s| 1 with h1 | h1
    · rw [hmid s h1]
      rcases lt_trichotomy s 0 with h0 | h0 | h0
      · refine .inr ⟨(σ !₂[-1, 0], log (r * -s) + τm), ⟨.inr rfl, ?_⟩, ?_⟩
        · have : log (r * -s) ≤ log r := log_le_log (mul_pos hr (neg_pos.2 h0))
            (mul_le_of_le_one_right hr.le (by linarith [neg_le_abs s]))
          show log (r * -s) + τm ≤ 0
          linarith [hlog τm (le_max_right _ _)]
        · rw [← (haxis _).2, exp_log (mul_pos hr (neg_pos.2 h0)), mul_neg, neg_neg]
      · left
        rw [h0, mul_zero, show (!₂[0, 0, 0] : E3) = 0 by ext l; fin_cases l <;> simp, hE.map_zero]
      · refine .inr ⟨(σ !₂[1, 0], log (r * s) + τp), ⟨.inl rfl, ?_⟩, ?_⟩
        · have : log (r * s) ≤ log r := log_le_log (mul_pos hr h0)
            (mul_le_of_le_one_right hr.le (by linarith [le_abs_self s]))
          show log (r * s) + τp ≤ 0
          linarith [hlog τp (le_max_left _ _)]
        · rw [← (haxis _).1, exp_log (mul_pos hr h0)]
    · have hz : c s 2 ≤ 0 := by
        rcases le_or_gt |s| (3 / 2) with h | h
        · exact (hc.below s h).le
        · rw [hc.ends s h.le]; linarith [abs_le.2 hs]
      simp only [hends s hs h1.le]
      refine .inr ⟨(σ !₂[c s 0, 0], c s 2), ⟨?_, hz⟩, ?_⟩
      · rcases lt_abs.1 h1 with h | h
        · exact .inl (by rw [hc.right s h.le])
        · exact .inr (by rw [hc.left s (by linarith)]; rfl)
      · simp only [χ, hc.planar]
  · have hzc : Continuous fun s => c s 2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hc.contDiff.continuous
    rintro _ (rfl | ⟨⟨p, t⟩, ⟨hp, ht : t ≤ 0⟩, rfl⟩)
    · refine ⟨0, by norm_num, ?_⟩
      show D 0 (χ (c 0)) = H.source
      rw [hmid 0 (by simp), mul_zero, show (!₂[0, 0, 0] : E3) = 0 by ext l; fin_cases l <;> simp,
        hE.map_zero]
    · rcases hp with rfl | rfl
      · by_cases htr : t ≤ log r + τp
        · have hw0 : 0 < exp (t - τp) / r := div_pos (exp_pos _) hr
          have hw1 : exp (t - τp) / r ≤ 1 := by
            rw [div_le_one hr, ← exp_log hr, exp_le_exp]; linarith
          refine ⟨exp (t - τp) / r, ⟨by linarith, by linarith⟩, ?_⟩
          show D 0 (χ _) = _
          rw [hmid _ (by rw [abs_of_pos hw0]; exact hw1), mul_div_cancel₀ _ hr.ne', (haxis _).1,
            sub_add_cancel]
        · obtain ⟨s, hs, hst⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hzc.continuousOn
            (show t ∈ Icc (c 1 2) (c 2 2) by
              rw [hcz 1 (by norm_num), hTend 1 (by norm_num), hc.ends 2 (by norm_num)]
              simp only [abs_one, log_one, if_pos zero_le_one, add_zero]
              norm_num
              exact ⟨(not_le.1 htr).le, ht⟩)
          refine ⟨s, ⟨by linarith [hs.1], hs.2⟩, ?_⟩
          show D 0 (χ _) = _
          rw [hends s ⟨by linarith [hs.1], hs.2⟩
            (by rw [abs_of_pos (by linarith [hs.1])]; exact hs.1)]
          simp only [χ, hc.right s hs.1, hc.planar]
          rw [show c s 2 = t from hst]
      · by_cases htr : t ≤ log r + τm
        · have hw0 : 0 < exp (t - τm) / r := div_pos (exp_pos _) hr
          have hw1 : exp (t - τm) / r ≤ 1 := by
            rw [div_le_one hr, ← exp_log hr, exp_le_exp]; linarith
          refine ⟨-(exp (t - τm) / r), ⟨by linarith, by linarith⟩, ?_⟩
          show D 0 (χ _) = _
          rw [hmid _ (by rw [abs_neg, abs_of_pos hw0]; exact hw1), mul_neg,
            mul_div_cancel₀ _ hr.ne', (haxis _).2, sub_add_cancel]
        · obtain ⟨s, hs, hst⟩ := intermediate_value_Icc' (by norm_num : (-2 : ℝ) ≤ -1)
            hzc.continuousOn (show t ∈ Icc (c (-1) 2) (c (-2) 2) by
              rw [hcz (-1) (by norm_num), hTend (-1) (by norm_num), hc.ends (-2) (by norm_num)]
              simp only [abs_neg, abs_one, log_one, add_zero,
                if_neg (show ¬ (0 : ℝ) ≤ -1 by norm_num)]
              norm_num
              exact ⟨(not_le.1 htr).le, ht⟩)
          refine ⟨s, ⟨hs.1, by linarith [hs.2]⟩, ?_⟩
          show D 0 (χ _) = _
          rw [hends s ⟨hs.1, by linarith [hs.2]⟩
            (by rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.2])]
          simp only [χ, hc.left s hs.2, hc.planar]
          rw [show c s 2 = t from hst]

end FloerAnalysis.MOV

end
