/-
Curves which leave a knot tangentially are straightened.
-/
import Canon.Lemmas.Checks.Tunnels.KnotTwist
import Canon.Lemmas.Checks.Tunnels.Proofs.AlignedSystem

/-!
# Curves which leave a knot tangentially

A smooth curve in a closed three-manifold which starts on a knot and is tangent to it there is made
transverse to the knot by a homeomorphism which fixes the knot, is a local diffeomorphism off it and
moves only points near the start.

Route: in the coordinates of a tube the curve is a graph over the knot, and the homeomorphism turns
and stretches the meridian discs until this graph is a straight line.

## Main result

* `Checks.Tunnels.exists_homeomorph_straight`: the homeomorphism.
-/

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace Checks.Tunnels

/-- A curve which starts in the direction of the axis of `ℝ × ℂ` is the graph of a function over
it. -/
theorem exists_eq_graph {P : ℝ → ℝ × ℂ} {V : Set ℝ} (hV : IsOpen V) (hV0 : 0 ∈ V)
    (hP : ContDiffOn ℝ ∞ P V) {a c : ℝ} (h0 : P 0 = (a, 0)) (hc : c ≠ 0)
    (hd : HasDerivAt P (c, 0) 0) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (ς ε : ℝ) (ζ : ℝ → ℂ), ς ^ 2 = 1 ∧ 0 < ε ∧ ContDiffOn ℝ ∞ ζ (Ioo (-ε) ε) ∧
      HasDerivAt (fun u => ς * ((P u).1 - a)) |c| 0 ∧
      (∀ᶠ u in 𝓝 0, ζ (ς * ((P u).1 - a)) = (P u).2) ∧
      ∀ s ∈ Ioo 0 ε, ‖ζ s‖ ≤ κ * s ∧ ∃ u ∈ V, 0 < u ∧ P u = (a + ς * s, ζ s) := by
  have hc0 : 0 < |c| := abs_pos.2 hc
  set ς := c / |c| with hςdef
  have hς : ς ^ 2 = 1 := by rw [hςdef, div_pow, sq_abs, div_self (pow_ne_zero 2 hc)]
  have hςc : ς * c = |c| := by
    rw [hςdef, div_mul_eq_mul_div, ← sq, ← sq_abs, sq, mul_div_cancel_right₀ _ hc0.ne']
  set x : ℝ → ℝ := fun u => ς * ((P u).1 - a) with hxdef
  have hx0 : x 0 = 0 := by simp [hxdef, h0]
  have hdf : HasDerivAt (fun u => (P u).1) c 0 := by
    simpa using hd.hasFDerivAt.fst.hasDerivAt
  have hd2 : HasDerivAt (fun u => (P u).2) 0 0 := by
    simpa using hd.hasFDerivAt.snd.hasDerivAt
  have hd1 : HasDerivAt x |c| 0 := by
    rw [← hςc]
    exact HasDerivAt.const_mul ς (HasDerivAt.sub_const a hdf)
  have hxV : ContDiffOn ℝ ∞ x V :=
    contDiffOn_const.mul ((contDiff_fst.comp_contDiffOn hP).sub contDiffOn_const)
  have hx : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ x 0 := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [hV.mem_nhds hV0] with u hu
      exact (hxV.contDiffAt (hV.mem_nhds hu)).contMDiffAt
    · rw [mfderiv_eq_fderiv, hd1.hasFDerivAt.fderiv]
      exact (mulRight_bijective₀ |c| hc0.ne' : Bijective fun v : ℝ => v * |c|)
  have hU0 : hx.localInverse 0 = 0 := by
    have h1 := hx.localInverse_left_inv hx.localInverse_mem_target
    rwa [hx0] at h1
  have hsrc : (0 : ℝ) ∈ hx.localInverse.source := by
    have h1 := hx.localInverse_mem_source
    rwa [hx0] at h1
  have hUc : ContinuousOn hx.localInverse hx.localInverse.source :=
    hx.contmdiffOn_localInverse.continuousOn
  have hsmall : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < x u → u ∈ V ∧ 0 < u ∧ ‖(P u).2‖ ≤ κ * x u := by
    filter_upwards [(hasDerivAt_iff_isLittleO.1 hd1).def (half_pos hc0),
      (hasDerivAt_iff_isLittleO.1 hd2).def (show 0 < κ * (|c| / 2) by positivity),
      hV.mem_nhds hV0] with u h1 h2 hu hxu
    simp only [hx0, h0, sub_zero, smul_eq_mul, smul_zero, Real.norm_eq_abs] at h1 h2
    have h3 := abs_le.1 h1
    have hu0 : 0 < u := by
      by_contra hu0
      rw [abs_of_nonpos (not_lt.1 hu0)] at h3
      nlinarith [h3.2]
    rw [abs_of_pos hu0] at h2 h3
    exact ⟨hu, hu0, h2.trans (by nlinarith [h3.1])⟩
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ hx.localInverse.source ∧
      hx.localInverse s ∈ V ∧ (0 < s → 0 < hx.localInverse s ∧
        ‖(P (hx.localInverse s)).2‖ ≤ κ * s) := by
    have h1 : ContinuousAt hx.localInverse 0 :=
      hUc.continuousAt (hx.localInverse_open_source.mem_nhds hsrc)
    filter_upwards [hx.localInverse_open_source.mem_nhds hsrc,
      h1.eventually (by rw [hU0]; exact hsmall),
      h1.eventually (by rw [hU0]; exact hV.mem_nhds hV0)] with s h2 h3 h4
    have h5 : x (hx.localInverse s) = s := hx.localInverse_right_inv h2
    rw [h5] at h3
    exact ⟨h2, h4, fun hs => (h3 hs).2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  refine ⟨ς, ε, fun s => (P (hx.localInverse s)).2, hς, hε, ?_, hd1, ?_, fun s hs => ?_⟩
  · exact contDiff_snd.comp_contDiffOn (hP.comp (contMDiffOn_iff_contDiffOn.1
      (hx.contmdiffOn_localInverse.mono fun s hs => (hball s hs).1)) fun s hs => (hball s hs).2.1)
  · filter_upwards [hx.localInverse_eventuallyEq_left] with u hu
    exact congrArg (fun v => (P v).2) hu
  · have h1 := hball s ⟨by linarith [hs.1], hs.2⟩
    refine ⟨(h1.2.2 hs.1).2, _, h1.2.1, (h1.2.2 hs.1).1, Prod.ext ?_ rfl⟩
    have h2 : ς * ((P (hx.localInverse s)).1 - a) = s := hx.localInverse_right_inv h1.1
    show (P (hx.localInverse s)).1 = a + ς * s
    linear_combination ς * h2 - ((P (hx.localInverse s)).1 - a) * hς

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Knot.Link (𝓡 3) M 1}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The direction of the knot in the coordinates of a tube. -/
theorem mfderiv_apply_one_eq (T : Knot.Tube K) (a : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K 0) a (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (a, 0) ((1, 0) : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3)) :=
  mfderiv_apply_one_of_eventuallyEq (κ := fun s => (s, (0 : ℂ)))
    ((T.contMDiff_self 0).mdifferentiableAt (by simp))
    ((hasDerivAt_id a).prodMk (hasDerivAt_const a (0 : ℂ)))
    (Eventually.of_forall fun s => (T.core 0 s).symm)

/-- **Straightening a curve which leaves a knot tangentially.**  A homeomorphism `g`, which fixes
the knot and is a local diffeomorphism off it, carries the curve near its start to a smooth curve
`γ'` which is not tangent to the knot. -/
theorem exists_homeomorph_straight [T2Space M] [CompactSpace M] (T : Knot.Tube K) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) {a c : ℝ} (h0 : γ 0 = K 0 a) (hc : c ≠ 0)
    (hv : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      c • (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K 0) a (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) {δ : ℝ}
    (hδ : 0 < δ) (hK : ∀ u ∈ Ioo 0 δ, γ u ∉ range (K 0)) {O : Set M} (hO : O ∈ 𝓝 (γ 0)) :
    ∃ (g : M ≃ₜ M) (γ' : ℝ → M), (∀ s, g (K 0 s) = K 0 s) ∧
      (∀ x ∉ range (K 0), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x) ∧
      (∀ x ∉ O, ∀ᶠ y in 𝓝 x, g y = y) ∧ (∀ᶠ u in 𝓝[≥] 0, g (γ u) = γ' u) ∧
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ' 0 ∧ ∀ c' : ℝ,
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ' 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) ≠
          c' • (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K 0) a (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := by
  have hT := T.isLocalDiffeomorphAt_self 0 (a, 0)
  have hTa : T 0 (a, 0) = γ 0 := (T.core 0 a).trans h0.symm
  set P : ℝ → ℝ × ℂ := fun u => hT.localInverse (γ u)
  set V : Set ℝ := γ ⁻¹' hT.localInverse.source ∩ Ioo (-δ) δ
  have hV : IsOpen V := (hT.localInverse_open_source.preimage hγ.continuous).inter isOpen_Ioo
  have hV0 : 0 ∈ V := ⟨by
    show γ 0 ∈ hT.localInverse.source
    rw [← hTa]
    exact hT.localInverse_mem_source, by simpa using hδ⟩
  have hPV : ContDiffOn ℝ ∞ P V := contMDiffOn_iff_contDiffOn.1
    (hT.contmdiffOn_localInverse.comp hγ.contMDiffOn fun u hu => hu.1)
  have hTP : ∀ u ∈ V, T 0 (P u) = γ u := fun u hu => hT.localInverse_right_inv hu.1
  have hP0 : P 0 = (a, 0) := by
    show hT.localInverse (γ 0) = _
    rw [← hTa]
    exact hT.localInverse_left_inv hT.localInverse_mem_target
  have hPd : HasDerivAt P (deriv P 0) 0 :=
    ((hPV.contDiffAt (hV.mem_nhds hV0)).differentiableAt (by simp)).hasDerivAt
  have hPd0 : deriv P 0 = (c, 0) := by
    refine T.mfderiv_self_injective 0 (a, 0) ?_
    have h1 := mfderiv_apply_one_of_eventuallyEq (f := T 0) (κ := P) (γ := γ)
      ((T.contMDiff_self 0).mdifferentiableAt (by simp)) hPd
      (by filter_upwards [hV.mem_nhds hV0] with u hu using (hTP u hu).symm)
    rw [hP0] at h1
    refine h1.symm.trans (hv.trans ?_)
    rw [mfderiv_apply_one_eq T]
    have h2 := (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (a, 0)).map_smul c ((1, 0) : ℝ × ℂ)
    refine h2.symm.trans (congrArg _ (Prod.ext (mul_one c) (smul_zero c)))
  rw [hPd0] at hPd
  obtain ⟨ς, ε, ζ, hς, hε, hζ, hx, hζx, hζs⟩ :=
    exists_eq_graph hV hV0 hPV hP0 hc hPd (Real.exp_pos (-2))
  set x : ℝ → ℝ := fun u => ς * ((P u).1 - a)
  have hx0 : x 0 = 0 := by simp [x, hP0]
  have hq : Continuous fun p : ℝ × ℂ => T 0 (a + ς * p.1, p.2) :=
    (T.contMDiff_self 0).continuous.comp (by fun_prop)
  obtain ⟨ε', hε', hball⟩ := Metric.eventually_nhds_iff_ball.1 (hq.continuousAt.eventually
    (show O ∈ 𝓝 (T 0 (a + ς * (0 : ℝ × ℂ).1, (0 : ℝ × ℂ).2)) by simpa [hTa] using hO))
  obtain ⟨η, hη, hηm⟩ := exists_between (show 0 < min (min ε 1) ε' / 2 by positivity)
  have hη1 : 2 * η < min (min ε 1) ε' := by linarith
  obtain ⟨⟨hη2, hη3⟩, hη4⟩ := (lt_min_iff.1 hη1).imp_left lt_min_iff.1
  obtain ⟨μ, ϑ, h, h00, htw⟩ := exists_isTwisting hη
    (hζ.mono (Ioo_subset_Ioo (by linarith) hη2.le)) fun s hs => by
      obtain ⟨h1, u, hu, hu0, hPu⟩ := hζs s ⟨hs.1, hs.2.trans hη2⟩
      refine ⟨fun h2 => hK u ⟨hu0, hu.2.2⟩ ⟨a + ς * s, ?_⟩, h1⟩
      rw [← hTP u hu, hPu, h2, T.core]
  obtain ⟨g, hgK, hg, hgT, hgC⟩ := exists_homeomorph_twist T a hς h hη3.le h00
  have hxc : ContinuousAt x 0 := hx.continuousAt
  have hax : ∀ u, a + ς * x u = (P u).1 := fun u => by
    simp only [x]
    linear_combination ((P u).1 - a) * hς
  set κ : ℝ → ℝ × ℂ := fun u => ((P u).1, ((Real.exp (-2) * x u : ℝ) : ℂ))
  have hκ : ContDiffAt ℝ ∞ κ 0 := by
    have h1 := hPV.contDiffAt (hV.mem_nhds hV0)
    exact h1.fst.prodMk (Complex.ofRealCLM.contDiff.contDiffAt.comp 0
      (contDiffAt_const.mul (contDiffAt_const.mul (h1.fst.sub contDiffAt_const))))
  have hκ0 : κ 0 = (a, 0) := by simp [κ, hx0, hP0]
  have hκd : HasDerivAt κ (c, ((Real.exp (-2) * |c| : ℝ) : ℂ)) 0 := by
    refine HasDerivAt.prodMk ?_ (hx.const_mul _).ofReal_comp
    simpa using hPd.hasFDerivAt.fst.hasDerivAt
  refine ⟨g, fun u => T 0 (κ u), hgK, hg, fun y hy => ?_, ?_, ?_, fun c' hc' => ?_⟩
  · have hyC : y ∉ (fun p : ℝ × ℂ => T 0 (a + ς * p.1, p.2)) ''
        {p | 0 ≤ p.1 ∧ p.1 ≤ 2 * η ∧ ‖p.2‖ ≤ p.1} := fun ⟨p, hp, hpy⟩ => hy ?_
    · filter_upwards [((isCompact_cone (2 * η)).image hq).isClosed.isOpen_compl.mem_nhds hyC]
        with z hz using hgC z hz
    rw [← hpy]
    refine hball p (mem_ball_zero_iff.2 ?_)
    rw [Prod.norm_def, Real.norm_of_nonneg hp.1, max_eq_left hp.2.2]
    exact hp.2.1.trans_lt hη4
  · have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos
      (hx.deriv.symm ▸ abs_pos.2 hc : deriv x 0 > 0) hx0
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hsign, hζx, hV.mem_nhds hV0, hxc.eventually (by
      rw [hx0]
      exact Iio_mem_nhds hη)] with u h1 h2 h3 h4 (h5 : 0 ≤ u)
    have h6 : 0 ≤ x u := by
      rcases h5.eq_or_lt with rfl | h5
      · exact hx0.ge
      · rw [sub_zero, sign_pos h5] at h1
        exact (sign_eq_one_iff.1 h1).le
    have h7 := hgT (x u, ζ (x u)) (by
      rw [abs_of_nonneg h6]
      linarith)
    simp only [hax] at h7
    rw [← hTP u h3, show P u = ((P u).1, ζ (x u)) from Prod.ext rfl h2.symm, h7]
    refine congrArg (fun w => T 0 ((P u).1, w)) ?_
    rcases h6.eq_or_lt with h6 | h6
    · have h8 : ζ 0 = 0 := by
        have h9 : ζ (x 0) = (P 0).2 := hζx.self_of_nhds
        rwa [hx0, hP0] at h9
      simp [twist, ← h6, h8]
    · exact congrArg Prod.snd (htw (x u) ⟨h6, le_of_lt h4⟩)
  · exact ((T.contMDiff_self 0) _).comp 0 hκ.contMDiffAt
  · rw [mfderiv_apply_one_of_eventuallyEq (f := T 0) (κ := κ)
      ((T.contMDiff_self 0).mdifferentiableAt (by simp)) hκd EventuallyEq.rfl, hκ0,
      mfderiv_apply_one_eq T] at hc'
    have h1 := (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (a, 0)).map_smul c' ((1, 0) : ℝ × ℂ)
    have h2 : ((Real.exp (-2) * |c| : ℝ) : ℂ) = (c' • ((1, 0) : ℝ × ℂ)).2 :=
      congrArg Prod.snd (T.mfderiv_self_injective 0 (a, 0) (hc'.trans h1.symm))
    rw [Prod.smul_snd, smul_zero, Complex.ofReal_eq_zero] at h2
    exact (mul_pos (Real.exp_pos _) (abs_pos.2 hc)).ne' h2

end Checks.Tunnels
