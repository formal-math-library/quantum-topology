import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Crossing
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Minimal.HalfDiscPush
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Minimal.Plane
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Trace
import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.LoopRegion
import Canon.Other.Proofs.Lemmas.Manifold.StripBlend
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleReparam
import Canon.Other.Proofs.Lemmas.Topology.Plane.LogBranch

/-!
# A minimal dual sphere leaves no trivial arc

A trivial arc on a sphere in the source gives a half disc in the target whose diameter is an arc of
the dual core between two of its points on the dual sphere: the disc of the arc in polar coordinates
about the knot, with the band between it and the dual core. Sliding the core over it removes points,
so there is none when the dual sphere is minimal.

## Main results

* `Canon.SpherePair.Gluing.not_isTrivialArc`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff Real

attribute [local instance] finrank_real_complex_fact'

namespace Canon.SpherePair

open PropertyR (exists_exp_eq_of_im_nonpos)

/-- Polar coordinates: the abscissa is the angle and the ordinate the radius. -/
private def polar (z : ℂ) : ℂ := (z.im : ℂ) * Complex.exp (z.re * Complex.I)

private lemma polar_eq (z : ℂ) : polar z = (z.im : ℂ) * Circle.exp z.re := rfl

private lemma norm_polar {z : ℂ} (hz : 0 ≤ z.im) : ‖polar z‖ = z.im := by
  rw [polar_eq, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hz]

private lemma exp_re_eq {y z : ℂ} (hy : 0 < y.im) (hz : 0 ≤ z.im) (h : polar y = polar z) :
    y.im = z.im ∧ Circle.exp y.re = Circle.exp z.re := by
  have h1 : y.im = z.im := by rw [← norm_polar hy.le, h, norm_polar hz]
  refine ⟨h1, Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hy.ne') ?_)⟩
  rw [← polar_eq, h, polar_eq, h1]

private lemma contDiff_polar : ContDiff ℝ ∞ polar :=
  (Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul
    (((Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).mul contDiff_const).cexp)

private lemma injective_fderiv_polar {z : ℂ} (hz : z.im ≠ 0) : Injective (fderiv ℝ polar z) := by
  have hd : HasFDerivAt polar ((z.im : ℂ) • (Complex.exp (z.re * Complex.I) •
      (Complex.I • Complex.ofRealCLM.comp Complex.reCLM)) +
      Complex.exp (z.re * Complex.I) • Complex.ofRealCLM.comp Complex.imCLM) z :=
    (Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt.mul
      ((((Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt).mul_const Complex.I).cexp)
  rw [hd.fderiv, injective_iff_map_eq_zero]
  intro x hx
  have hx' : Complex.exp (z.re * Complex.I) * ((x.im : ℂ) + (z.im : ℂ) * (Complex.I * x.re)) = 0 :=
      by
    rw [← hx]
    simp
    ring
  have h2 := (mul_eq_zero.1 hx').resolve_left (Complex.exp_ne_zero _)
  have h3 := congrArg Complex.re h2
  have h4 := congrArg Complex.im h2
  simp at h3 h4
  exact Complex.ext (h4.resolve_left hz) h3

/-- A disc about the puncture of the plane that meets a circle in its lower half circle, in
polar coordinates. -/
private lemma exists_lift {q : ℂ → ℂ} (hq : ContinuousOn q (closedBall 0 1))
    (hi : InjOn q (closedBall 0 1)) (hlow : ∀ w : ℂ, ‖w‖ = 1 → w.im ≤ 0 → ‖q w‖ = 1 / 2)
    (habove : ∀ w ∈ closedBall (0 : ℂ) 1, ¬(‖w‖ = 1 ∧ w.im ≤ 0) → 1 / 2 < ‖q w‖) :
    ∃ ℓ : ℂ → ℂ, ContinuousOn ℓ (closedBall 0 1) ∧ InjOn ℓ (closedBall 0 1) ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, polar (ℓ w) = q w ∧ (ℓ w).im = ‖q w‖) ∧
      (∀ w : ℂ, ‖w‖ = 1 → w.im ≤ 0 → (ℓ w).re ∈ uIcc (ℓ (-1)).re (ℓ 1).re) ∧
      |(ℓ 1).re - (ℓ (-1)).re| < 2 * π := by
  have hne : ∀ w ∈ closedBall (0 : ℂ) 1, 1 / 2 ≤ ‖q w‖ := fun w hw => by
    by_cases hl : ‖w‖ = 1 ∧ w.im ≤ 0
    · exact (hlow w hl.1 hl.2).ge
    · exact (habove w hw hl).le
  obtain ⟨θ, hθ, hθe⟩ := hasLogOn_of_convex (convex_closedBall (0 : ℂ) 1) hq fun w hw h0 => by
    have := hne w hw
    rw [h0, norm_zero] at this
    norm_num at this
  set ℓ : ℂ → ℂ := fun w => ((θ w).im : ℂ) + (‖q w‖ : ℂ) * Complex.I with hℓ
  have hre : ∀ w, (ℓ w).re = (θ w).im := fun w => by simp [hℓ]
  have him : ∀ w, (ℓ w).im = ‖q w‖ := fun w => by simp [hℓ]
  have hpol : ∀ w ∈ closedBall (0 : ℂ) 1, polar (ℓ w) = q w := fun w hw => by
    rw [polar, hre, him, ← hθe w hw, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add,
      Complex.re_add_im]
  have hℓi : InjOn ℓ (closedBall 0 1) := fun a ha b hb hab =>
    hi ha hb (by rw [← hpol a ha, hab, hpol b hb])
  have hℓc : ContinuousOn ℓ (closedBall 0 1) :=
    ((Complex.continuous_ofReal.comp Complex.continuous_im).comp_continuousOn hθ).add
      ((Complex.continuous_ofReal.comp_continuousOn hq.norm).mul continuousOn_const)
  set lam : ℝ → ℂ := fun s => Complex.exp ((-(π * s) : ℝ) * Complex.I) with hlam
  have hl : ∀ s ∈ Icc (0 : ℝ) 1, ‖lam s‖ = 1 ∧ (lam s).im ≤ 0 := fun s hs => by
    refine ⟨Complex.norm_exp_ofReal_mul_I _, ?_⟩
    rw [show (lam s).im = Real.sin (-(π * s)) from Complex.exp_ofReal_mul_I_im _, Real.sin_neg]
    exact neg_nonpos.2 (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_nonneg hs.1)
      (mul_le_of_le_one_right Real.pi_nonneg hs.2))
  have hmaps : MapsTo lam (Icc 0 1) (closedBall 0 1) := fun s hs =>
    mem_closedBall_zero_iff.2 (hl s hs).1.le
  have hl0 : lam 0 = 1 := by simp [hlam]
  have hl1 : lam 1 = -1 := by
    simp only [hlam, mul_one, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  set f : ℝ → ℝ := fun s => (ℓ (lam s)).re with hf
  have hfc : ContinuousOn f (Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn (hℓc.comp (by fun_prop) hmaps)
  have hfi : InjOn f (Icc 0 1) := fun s hs t ht hst => by
    have h1 : lam s = lam t := hℓi (hmaps hs) (hmaps ht) (Complex.ext hst (by
      rw [him, him, hlow _ (hl s hs).1 (hl s hs).2, hlow _ (hl t ht).1 (hl t ht).2]))
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    have h2 := congrArg Complex.im hn
    simp at h2
    have h3 : -s = -t + 2 * (n : ℝ) := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    have hn0 : (n : ℝ) = 0 := by
      have : |(n : ℝ)| < 1 := abs_lt.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    linarith
  have hf01 : f 0 = (ℓ 1).re ∧ f 1 = (ℓ (-1)).re := by simp [hf, hl0, hl1]
  refine ⟨ℓ, hℓc, hℓi, fun w hw => ⟨hpol w hw, him w⟩, fun w hw hwi => ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := exists_exp_eq_of_im_nonpos hw hwi
    rw [← hf01.1, ← hf01.2, mem_uIcc]
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    rcases hfc.strictMonoOn_of_injOn_Icc' zero_le_one hfi with hm | hm
    · exact .inr ⟨hm.monotoneOn h0 hs hs.1, hm.monotoneOn hs h1 hs.2⟩
    · exact .inl ⟨hm.antitoneOn hs h1 hs.2, hm.antitoneOn h0 hs hs.1⟩
  · by_contra! hbig
    rw [← hf01.1, ← hf01.2] at hbig
    obtain ⟨c, hc, hcm, hc1⟩ : ∃ c, c ∈ uIcc (f 0) (f 1) ∧
        Circle.exp c = Circle.exp (f 1) ∧ c ≠ f 1 := by
      have := Real.two_pi_pos
      rcases le_total (f 1) (f 0) with h | h
      · rw [abs_of_nonneg (by linarith)] at hbig
        exact ⟨f 1 + 2 * π, mem_uIcc.2 (.inr ⟨by linarith, by linarith⟩),
          Circle.exp_add_two_pi _, by linarith⟩
      · rw [abs_of_nonpos (by linarith)] at hbig
        exact ⟨f 1 - 2 * π, mem_uIcc.2 (.inl ⟨by linarith, by linarith⟩),
          Circle.exp_sub_two_pi _, by linarith⟩
    obtain ⟨s, hs, hsc⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1)
      (by rwa [uIcc_of_le zero_le_one]) hc
    rw [uIcc_of_le zero_le_one] at hs
    refine hc1 (hsc.symm.trans (congrArg f (?_ : s = 1)))
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    refine hfi hs h1 (congrArg (fun w => (ℓ w).re) (hi (hmaps hs) (hmaps h1) ?_))
    rw [← hpol _ (hmaps hs), ← hpol _ (hmaps h1), polar_eq, polar_eq, him, him,
      hlow _ (hl s hs).1 (hl s hs).2, hlow _ (hl 1 h1).1 (hl 1 h1).2,
      show (ℓ (lam s)).re = c from hsc, hcm]

/-- The height over a sphere, read through a local diffeomorphism, has a nonzero differential. -/
private lemma fderiv_side_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {f : Circle × ℂ → M} (L : SphereLevel f) {G : E → M} {p : E}
    (hG : IsLocalDiffeomorphAt 𝓘(ℝ, E) (𝓡 3) ∞ G p) (hp : G p ∈ range L.collar) :
    DifferentiableAt ℝ (fun x => L.side (G x)) p ∧ fderiv ℝ (fun x => L.side (G x)) p ≠ 0 := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hh : DifferentiableAt ℝ (fun x => L.side (G x)) p :=
    (contMDiffAt_iff_contDiffAt.1 ((L.contMDiffAt_side hp).comp p hG.contMDiffAt)).differentiableAt
        hn
  obtain ⟨⟨y, s⟩, hys⟩ := hp
  refine ⟨hh, fun h0 => ?_⟩
  set γ : ℝ → M := fun t => L.collar (y, s + t) with hγ
  have hγ0 : γ 0 = G p := by simp [hγ, hys]
  have hγs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ := L.collar_isLocalDiffeomorph.contMDiff.comp
    (contMDiff_const.prodMk (contDiff_const.add contDiff_id).contMDiff)
  have hk : DifferentiableAt ℝ (hG.localInverse ∘ γ) 0 := by
    refine (contMDiffAt_iff_contDiffAt.1 ?_).differentiableAt hn
    have h2 := hG.localInverse_contMDiffAt
    rw [← hγ0] at h2
    exact h2.comp 0 (hγs 0)
  have hev : (fun x => L.side (G x)) ∘ (hG.localInverse ∘ γ) =ᶠ[𝓝 0] fun t => s + t := by
    have ht : Tendsto γ (𝓝 0) (𝓝 (G p)) := hγ0 ▸ hγs.continuous.continuousAt
    filter_upwards [ht.eventually hG.localInverse_eventuallyEq_right] with t ht
    show L.side (G (hG.localInverse (γ t))) = s + t
    rw [show G (hG.localInverse (γ t)) = γ t from ht, hγ, SphereLevel.side_collar]
  have hp0 : (hG.localInverse ∘ γ) 0 = p := by
    show hG.localInverse (γ 0) = p
    rw [hγ0]
    exact hG.localInverse_left_inv hG.localInverse_mem_target
  have := (hh.hasFDerivAt.comp_hasDerivAt_of_eq 0 hk.hasDerivAt hp0.symm).congr_of_eventuallyEq
    hev.symm |>.unique ((hasDerivAt_id (0 : ℝ)).const_add s)
  rw [h0] at this
  simp at this

/-- A point of the circle other than one is the exponential of an angle inside a turn. -/
private lemma exists_angle_mem_Ioo {u : Circle} (hu : u ≠ 1) :
    ∃ θ ∈ Ioo (0 : ℝ) (2 * π), Circle.exp θ = u := by
  set θ := toIcoMod Real.two_pi_pos 0 (Complex.arg (u : ℂ))
  have hθ : Circle.exp θ = u := by
    simp only [θ, ← self_sub_toIcoDiv_zsmul Real.two_pi_pos 0 (Complex.arg (u : ℂ)), zsmul_eq_mul,
      Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, Circle.exp_arg]
  have h := toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg (u : ℂ))
  rw [zero_add] at h
  exact ⟨θ, ⟨h.1.lt_of_ne fun h0 => hu (by rw [← hθ, show θ = 0 from h0.symm, Circle.exp_zero]),
    h.2⟩, hθ⟩

/-- An interval whose image under a line of slope `-n` meets none of a set of two or more points of
the circle is shorter than a turn over `|n|`. -/
private lemma mul_abs_sub_lt {n : ℤ} (hn : n ≠ 0) {φ a b : ℝ} {Z : Finset Circle}
    (hZ : 1 < Z.card) (hfree : ∀ x ∈ Ioo (min a b) (max a b), Circle.exp (φ - n * x) ∉ Z) :
    |(n : ℝ)| * |b - a| < 2 * π := by
  by_contra! hbig
  obtain ⟨v, hv, hne⟩ : ∃ v ∈ Z, v ≠ Circle.exp (φ - n * min a b) := by
    obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.1 hZ
    by_cases h : v = Circle.exp (φ - n * min a b)
    · exact ⟨w, hw, fun h' => hvw (h.trans h'.symm)⟩
    · exact ⟨v, hv, h⟩
  have hlen : max a b - min a b = |b - a| := max_sub_min_eq_abs a b
  have hn0 : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
  rcases lt_or_gt_of_ne hn0 with hneg | hpos
  · obtain ⟨θ, hθ, he⟩ := exists_angle_mem_Ioo (u := v / Circle.exp (φ - n * min a b))
      fun h => hne (div_eq_one.1 h)
    refine hfree (min a b + θ / -(n : ℝ)) ⟨lt_add_of_pos_right _ (div_pos hθ.1 (neg_pos.2 hneg)),
      ?_⟩ ?_
    · rw [← lt_sub_iff_add_lt', hlen, div_lt_iff₀ (neg_pos.2 hneg)]
      rw [abs_of_neg hneg] at hbig
      linarith [hθ.2]
    · rw [show φ - n * (min a b + θ / -(n : ℝ)) = φ - n * min a b + θ by field_simp; ring,
        Circle.exp_add, he, mul_div_cancel]
      exact hv
  · obtain ⟨θ, hθ, he⟩ := exists_angle_mem_Ioo (u := Circle.exp (φ - n * min a b) / v)
      fun h => hne (div_eq_one.1 h).symm
    refine hfree (min a b + θ / n) ⟨lt_add_of_pos_right _ (div_pos hθ.1 hpos), ?_⟩ ?_
    · rw [← lt_sub_iff_add_lt', hlen, div_lt_iff₀ hpos]
      rw [abs_of_pos hpos] at hbig
      linarith [hθ.2]
    · rw [show φ - n * (min a b + θ / n) = φ - n * min a b - θ by field_simp; ring,
        Circle.exp_sub, he, div_div_cancel]
      exact hv

namespace Gluing

variable (S : Gluing) {L : SphereLevel S.tube} {Q : SphereLevel S.dualTube}

/-- A trivial arc ends over points of the dual knot on its sphere. -/
private lemma mem_points_of_upper {D : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : L.IsTrivialArc ((coreCircle S.tube)ᶜ ∩ {x | Q.side (S.map x) = 0}) D)
    (hoff : ∀ v ∈ closedBall (0 : ℂ) 1, L.collar (D v, 0) ∉ coreCircle S.tube) {z₀ : Circle}
    {θ : ℝ} {w : ℂ} (hw : w = 1 ∨ w = -1)
    (hD : L.collar (D w, 0) = S.tube (z₀, ((1 / 2 : ℝ) : ℂ) * Circle.exp θ)) :
    z₀ * Circle.exp θ ^ (-S.framing) ∈ Q.points := by
  set γ : ℝ → ℂ := fun s => Complex.exp (s * Complex.I)
  have hγb : ∀ s, γ s ∈ closedBall (0 : ℂ) 1 := fun s =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I s).le
  have hmap : ContinuousOn (fun s => S.map (L.collar (D (γ s), 0))) (Icc 0 π) :=
    S.contMDiffOn_map.continuousOn.comp
      ((L.collar_isOpenEmbedding.continuous.comp_continuousOn
        (h.continuousOn.prodMk continuousOn_const)).comp (by fun_prop) fun s _ => hγb s)
      fun s _ => hoff _ (hγb s)
  have hsub : MapsTo (fun s => S.map (L.collar (D (γ s), 0))) (Ioo 0 π)
      (range fun y => Q.collar (y, 0)) := fun s hs =>
    (Q.side_eq_zero_iff _).1 (h.upper (γ s) (Complex.norm_exp_ofReal_mul_I s) (by
      rw [show (γ s).im = Real.sin s from Complex.exp_ofReal_mul_I_im s]
      exact Real.sin_pos_of_mem_Ioo hs)).2
  have hcl := hsub.closure_of_continuousOn (by rwa [closure_Ioo Real.pi_ne_zero.symm])
  rw [closure_Ioo Real.pi_ne_zero.symm, Q.isClosed_middle.closure_eq] at hcl
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Icc (0 : ℝ) π, γ s = w := by
    rcases hw with rfl | rfl
    · exact ⟨0, by simp [Real.pi_nonneg], by simp [γ]⟩
    · exact ⟨π, by simp [Real.pi_nonneg], by simp [γ]⟩
  refine (Q.tube_mem_middle_iff _ (((1 / 2 : ℝ) : ℂ) * Circle.exp θ) ?_).1 ?_
  · rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
    norm_num
  · rw [← S.map_tube_exp _ _ one_half_pos, ← hD]
    exact hcl hs

/-- Transversality of the level and the trace in the coordinates of the plane of the level. -/
private lemma fderiv_coordinate_ne_zero {P : ℂ × ℝ → S.source.carrier}
    (hP : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ P) (hside : ∀ v, L.side (P (v, 0)) = 0) {u : ℂ}
    (hu : P (u, 0) ∈ (coreCircle S.tube)ᶜ ∩ {x | Q.side (S.map x) = 0})
    (htrans : ∀ x ∉ coreCircle S.tube, L.side x = 0 → Q.side (S.map x) = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (L.side y, Q.side (S.map y))) x)) :
    DifferentiableAt ℝ (fun v => Q.side (S.map (P (v, 0)))) u ∧
      fderiv ℝ (fun v => Q.side (S.map (P (v, 0)))) u ≠ 0 := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hT := htrans _ hu.1 (hside u) hu.2
  have hmd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (L.side y, Q.side (S.map y)))
      (P (u, 0)) := by
    by_contra hno
    rw [mfderiv_zero_of_not_mdifferentiableAt hno] at hT
    obtain ⟨e, he⟩ := hT (1, 0)
    exact one_ne_zero (congrArg Prod.fst he).symm
  set F : ℂ × ℝ → ℝ × ℝ := fun q => (L.side (P q), Q.side (S.map (P q)))
  have hF : DifferentiableAt ℝ F (u, 0) := mdifferentiableAt_iff_differentiableAt.1
    (hmd.comp _ (hP.mdifferentiable hn _))
  have hFs : Surjective (fderiv ℝ F (u, 0)) := by
    rw [← mfderiv_eq_fderiv, show F = (fun y => (L.side y, Q.side (S.map y))) ∘ P from rfl,
      mfderiv_comp _ hmd (hP.mdifferentiable hn _)]
    exact hT.comp ((hP _).mfderivToContinuousLinearEquiv hn).surjective
  have hsl : HasFDerivAt (fun v : ℂ => F (v, 0))
      ((fderiv ℝ F (u, 0)).comp (.inl ℝ ℂ ℝ)) u :=
    HasFDerivAt.comp (f := fun v : ℂ => (v, (0 : ℝ))) u hF.hasFDerivAt
      (hasFDerivAt_prodMk_left u (0 : ℝ))
  refine ⟨hsl.differentiableAt.snd, fun h0 => ?_⟩
  have h1 : ∀ a : ℂ, fderiv ℝ F (u, 0) (a, 0) = 0 := fun a => by
    refine Prod.ext ?_ ?_
    · have := (hsl.fst).unique ((hasFDerivAt_const (0 : ℝ) u).congr_of_eventuallyEq
        (.of_eq (funext hside)))
      exact DFunLike.congr_fun this a
    · have := hsl.snd.fderiv
      rw [show (fun v : ℂ => (F (v, 0)).2) = fun v => Q.side (S.map (P (v, 0))) from rfl,
        h0] at this
      exact (DFunLike.congr_fun this a).symm
  have hlin : ∀ a : ℂ, ∀ t : ℝ, fderiv ℝ F (u, 0) (a, t) = t • fderiv ℝ F (u, 0) (0, 1) :=
    fun a t => by
      rw [show ((a, t) : ℂ × ℝ) = (a, 0) + t • (0, 1) by simp, map_add, h1, zero_add, map_smul]
  obtain ⟨⟨a, t⟩, hat⟩ := hFs (1, 0)
  obtain ⟨⟨b, r⟩, hbr⟩ := hFs (0, 1)
  rw [hlin] at hat hbr
  have e1 : t * (fderiv ℝ F (u, 0) (0, 1)).1 = 1 := congrArg Prod.fst hat
  have e2 : t * (fderiv ℝ F (u, 0) (0, 1)).2 = 0 := congrArg Prod.snd hat
  have e3 : r * (fderiv ℝ F (u, 0) (0, 1)).2 = 1 := congrArg Prod.snd hbr
  rcases mul_eq_zero.1 e2 with ht | hB
  · simp [ht] at e1
  · simp [hB] at e3

/-- A minimal dual sphere that crosses the trace of a sphere in the source transversally leaves no
trivial arc on it. -/
theorem not_isTrivialArc (hQ : Q.IsMinimal)
    (htrans : ∀ x ∉ coreCircle S.tube, L.side x = 0 → Q.side (S.map x) = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (L.side y, Q.side (S.map y))) x))
    (D : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ L.IsTrivialArc ((coreCircle S.tube)ᶜ ∩ {x | Q.side (S.map x) = 0}) D := by
  classical
  intro h
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨z₀, hz₀, hlow⟩ := h.exists_vertex S.tube_isOpenEmbedding
  obtain ⟨P, hP, hPl, hPs, hPt, hPD⟩ :=
    h.exists_plane S.tube_isOpenEmbedding S.tube_isLocalDiffeomorph hz₀
  -- the disc of the arc in the plane
  choose! q hq using hPD
  replace hq : ∀ w ∈ closedBall (0 : ℂ) 1, P (q w, 0) = L.collar (D w, 0) := hq
  have hqc : ContinuousOn q (closedBall 0 1) := by
    refine (continuous_fst (X := ℂ) (Y := ℝ)).comp_continuousOn
      (f := fun w => (q w, (0 : ℝ))) (hP.isInducing.continuousOn_iff.2 ?_)
    exact (L.collar_isOpenEmbedding.continuous.comp_continuousOn
      (h.continuousOn.prodMk continuousOn_const)).congr hq
  have hqi : InjOn q (closedBall 0 1) := fun a ha b hb hab =>
    h.injOn ha hb (congrArg Prod.fst (L.collar_isOpenEmbedding.injective
      (show L.collar (D a, 0) = L.collar (D b, 0) by rw [← hq a ha, hab, hq b hb])))
  have hqu : ∀ w ∈ closedBall (0 : ℂ) 1, ¬(‖w‖ = 1 ∧ w.im ≤ 0) → 1 / 2 < ‖q w‖ := fun w hw hl => by
    by_contra! hle
    refine hl ((h.mem_tube_iff w hw).1 ⟨(z₀, q w), ?_, ?_⟩)
    · exact ⟨mem_univ _, mem_closedBall_zero_iff.2 hle⟩
    · rw [← hPt _ hle, hq w hw]
  have hql : ∀ w : ℂ, ‖w‖ = 1 → w.im ≤ 0 → ‖q w‖ = 1 / 2 := fun w hw hwi => by
    obtain ⟨v, hv, hvD⟩ := hlow w hw hwi
    have hwb : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw.le
    have hqv : q w = v := congrArg Prod.fst (hP.injective (show P (q w, 0) = P (v, 0) by
      rw [hq w hwb, hvD, hPt v hv]))
    refine (hqv ▸ hv).antisymm (not_lt.1 fun hlt => ?_)
    have ht : Tendsto (fun t : ℝ => (t : ℂ) * w) (𝓝[<] 1) (𝓝[closedBall 0 1] w) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun t : ℝ => (t : ℂ) * w)
        |>.tendsto' 1 w (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ⟨h0, h1⟩
      simp [hw, abs_of_pos h0, h1.le]
    obtain ⟨t, htn, htl, ht1⟩ := ((((hqc w hwb).norm.tendsto.comp ht).eventually
      (gt_mem_nhds hlt)).and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
    have hin : ‖(t : ℂ) * w‖ = t := by simp [hw, abs_of_pos htl]
    have h2 := hqu _ (mem_closedBall_zero_iff.2 (hin.trans_le ht1.le)) fun hh => by linarith [hh.1]
    exact lt_irrefl _ (h2.trans htn)
  obtain ⟨ℓ, hℓc, hℓi, hℓq, hℓlow, hℓab⟩ := exists_lift hqc hqi hql hqu
  set a := (ℓ (-1)).re
  set b := (ℓ 1).re
  set R := PlaneCurves.loopRegion ℓ (1 / 2)
  have h1b : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hm1b : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  -- the points over the ends of the arc are on the dual sphere
  have hoff : ∀ w ∈ closedBall (0 : ℂ) 1, L.collar (D w, 0) ∉ coreCircle S.tube := by
    rintro w hw ⟨y, hy⟩
    obtain ⟨hw1, hwi⟩ := (h.mem_tube_iff w hw).1 ⟨(y, 0), by simp, hy⟩
    rw [← hq w hw, hPt _ (hql w hw1 hwi).le] at hy
    have h0 : (0 : ℂ) = q w := congrArg Prod.snd (S.tube_isOpenEmbedding.injective hy)
    have := hql w hw1 hwi
    rw [← h0, norm_zero] at this
    norm_num at this
  set φ₀ : ℝ := Complex.arg (z₀ : ℂ)
  set n := S.framing with hn_def
  have hn0 : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 S.framing_ne_zero
  have hzexp : ∀ x : ℝ, z₀ * Circle.exp x ^ (-n) = Circle.exp (φ₀ - n * x) := fun x => by
    rw [zpow_neg, ← Circle.exp_intCast_mul, ← Circle.exp_neg, Circle.exp_sub, Circle.exp_arg,
      Circle.exp_neg, div_eq_mul_inv]
  have hlowpt : ∀ w : ℂ, ‖w‖ = 1 → w.im ≤ 0 →
      L.collar (D w, 0) = S.tube (z₀, ((1 / 2 : ℝ) : ℂ) * Circle.exp (ℓ w).re) := fun w hw hwi => by
    have hwb : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw.le
    rw [← hq w hwb, hPt _ (hql w hw hwi).le, ← (hℓq w hwb).1, polar_eq, (hℓq w hwb).2,
      hql w hw hwi]
  have hmark : Circle.exp (φ₀ - n * a) ∈ Q.points ∧ Circle.exp (φ₀ - n * b) ∈ Q.points := by
    have : ∀ w : ℂ, w = 1 ∨ w = -1 → Circle.exp (φ₀ - n * (ℓ w).re) ∈ Q.points := fun w hw => by
      have hw1 : ‖w‖ = 1 ∧ w.im ≤ 0 := by rcases hw with rfl | rfl <;> simp
      rw [← hzexp]
      exact S.mem_points_of_upper h hoff hw (hlowpt w hw1.1 hw1.2)
    exact ⟨this _ (.inr rfl), this _ (.inl rfl)⟩
  -- the open corner winds less than once along the dual knot
  have hspan : |(n : ℝ)| * |b - a| < 2 * π := by
    refine mul_abs_sub_lt (φ := φ₀) S.framing_ne_zero Q.one_lt_card_points fun x hx hxQ => ?_
    set lam : ℝ → ℂ := fun s => Complex.exp ((-(π * s) : ℝ) * Complex.I) with hlam
    have hlb : ∀ s, lam s ∈ closedBall (0 : ℂ) 1 := fun s =>
      mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le
    have hl0 : lam 0 = 1 := by simp [hlam]
    have hl1 : lam 1 = -1 := by
      simp only [hlam, mul_one, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
        Complex.exp_pi_mul_I]
      norm_num
    have hfc : ContinuousOn (fun s => (ℓ (lam s)).re) (uIcc (0 : ℝ) 1) :=
      Complex.continuous_re.comp_continuousOn (hℓc.comp (by fun_prop) fun s _ => hlb s)
    obtain ⟨s, hs, hsx⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1) hfc
      (show x ∈ uIcc _ _ by
        simp only [hl0, hl1]
        rw [uIcc_comm]
        exact Ioo_subset_Icc_self hx)
    rw [uIcc_of_le zero_le_one] at hs
    have hs0 : 0 < s := hs.1.lt_of_ne fun e => by
      subst e; simp only [hl0] at hsx
      rcases max_choice a b with e | e <;> rcases min_choice a b with e' | e' <;>
        linarith [hx.1, hx.2]
    have hs1 : s < 1 := hs.2.lt_of_ne fun e => by
      subst e; simp only [hl1] at hsx
      rcases max_choice a b with e | e <;> rcases min_choice a b with e' | e' <;>
        linarith [hx.1, hx.2]
    have him : (lam s).im < 0 := by
      rw [show (lam s).im = Real.sin (-(π * s)) from Complex.exp_ofReal_mul_I_im _, Real.sin_neg,
        neg_lt_zero]
      exact Real.sin_pos_of_mem_Ioo ⟨mul_pos Real.pi_pos hs0, by nlinarith [Real.pi_pos]⟩
    refine h.lower _ (Complex.norm_exp_ofReal_mul_I _) him ⟨hoff _ (hlb s), ?_⟩
    rw [mem_ofPred_eq, hlowpt _ (Complex.norm_exp_ofReal_mul_I _) him.le,
      S.map_tube_exp _ _ one_half_pos, ← hn_def, hzexp, Q.tube_mem_iff _ _ (by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]; norm_num)]
    rwa [show (ℓ (lam s)).re = x from hsx]
  have hR : ∀ z ∈ R, 0 ≤ z.im ∧ (z.im ≤ 1 / 2 → z.re ∈ uIcc a b) ∧
      (1 / 2 < z.im → ∃ w ∈ closedBall (0 : ℂ) 1, ℓ w = z) := by
    rintro z (hz | ⟨w, hw, rfl⟩)
    · exact ⟨hz.2.1, fun _ => hz.1, fun hgt => absurd hz.2.2 hgt.not_ge⟩
    · by_cases hl : ‖w‖ = 1 ∧ w.im ≤ 0
      · exact ⟨by rw [(hℓq w hw).2]; positivity, fun _ => hℓlow w hl.1 hl.2,
          fun _ => ⟨w, hw, rfl⟩⟩
      · refine ⟨by rw [(hℓq w hw).2]; positivity, fun hle => absurd hle ?_, fun _ => ⟨w, hw, rfl⟩⟩
        rw [(hℓq w hw).2]
        exact (hqu w hw hl).not_ge
  -- the two thickenings
  set turn : ℂ × ℝ → ℝ × ℂ := fun p =>
    (φ₀ - n * p.1.re, ((p.1.im : ℂ) + p.2 * Complex.I) * Complex.exp (p.1.re * Complex.I))
  let back : ℝ × ℂ → ℂ × ℝ := fun p =>
    (((φ₀ - p.1) / n : ℝ) +
      ((p.2 * Complex.exp (-(((φ₀ - p.1) / n : ℝ) * Complex.I))).re : ℂ) * Complex.I,
      (p.2 * Complex.exp (-(((φ₀ - p.1) / n : ℝ) * Complex.I))).im)
  let turnDiffeo : (ℂ × ℝ) ≃ₘ⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ) :=
    { toEquiv :=
        { toFun := turn
          invFun := back
          left_inv := fun p => by
            have e : (φ₀ - (φ₀ - n * p.1.re)) / n = p.1.re := by field_simp; ring
            have e' : ((p.1.im : ℂ) + p.2 * Complex.I) * Complex.exp (p.1.re * Complex.I) *
                Complex.exp (-((p.1.re : ℂ) * Complex.I)) = (p.1.im : ℂ) + p.2 * Complex.I := by
              rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
            refine Prod.ext ?_ ?_ <;> simp only [turn, back, e, e']
            · apply Complex.ext <;> simp
            · simp
          right_inv := fun p => by
            refine Prod.ext ?_ ?_ <;> simp only [turn, back, Complex.add_re, Complex.add_im,
              Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
              Complex.I_im, mul_zero, mul_one, zero_add, add_zero, sub_self]
            · field_simp
              ring
            · rw [← Complex.mul_re, ← Complex.mul_im, Complex.re_add_im, mul_assoc, ←
                Complex.exp_add, neg_add_cancel,
                Complex.exp_zero, mul_one] }
      contMDiff_toFun := by
        refine ContDiff.contMDiff ?_
        have hre : ContDiff ℝ ∞ fun p : ℂ × ℝ => (p.1.re : ℂ) :=
          Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp contDiff_fst)
        exact (contDiff_const.sub (contDiff_const.mul (Complex.reCLM.contDiff.comp
            contDiff_fst))).prodMk
          (((Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp contDiff_fst)).add
            ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).mul
            ((hre.mul contDiff_const).cexp))
      contMDiff_invFun := by
        refine ContDiff.contMDiff ?_
        have ha : ContDiff ℝ ∞ fun p : ℝ × ℂ => (((φ₀ - p.1) / n : ℝ) : ℂ) :=
          Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub contDiff_fst).div_const _)
        have hu : ContDiff ℝ ∞ fun p : ℝ × ℂ =>
            p.2 * Complex.exp (-((((φ₀ - p.1) / n : ℝ) : ℂ) * Complex.I)) :=
          contDiff_snd.mul ((ha.mul contDiff_const).neg.cexp)
        exact (ha.add ((Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp hu)).mul
          contDiff_const)).prodMk (Complex.imCLM.contDiff.comp hu) }
  set G : ℝ × ℂ → S.target.carrier := fun p => S.dualTube (Circle.exp p.1, p.2)
  have hG : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ G := by
    intro p
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
        (Prod.map Circle.exp id) p := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact (TQFT.isLocalDiffeomorph_circleExp p.1).prodMap
        ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph p.2)
    exact h1.comp _ _ (S.dualTube_isLocalDiffeomorph _)
  set A : ℂ × ℝ → S.target.carrier := fun p => G (turn p)
  have hAd : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ A := fun p =>
    (turnDiffeo.isLocalDiffeomorph p).comp _ _ (hG _)
  have hA0 : ∀ z : ℂ, A (z, 0) = S.dualTube (Circle.exp (φ₀ - n * z.re), polar z) := fun z => by
    simp [A, G, turn, polar]
  have hAcore : ∀ p, A p ∈ coreCircle S.dualTube ↔ p.1.im = 0 ∧ p.2 = 0 := fun p => by
    constructor
    · rintro ⟨z, hz⟩
      have := congrArg Prod.snd (S.dualTube_isOpenEmbedding.injective hz)
      have h2 := (mul_eq_zero.1 this.symm).resolve_right (Complex.exp_ne_zero _)
      exact ⟨by simpa using congrArg Complex.re h2, by simpa using congrArg Complex.im h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Circle.exp (φ₀ - n * p.1.re), by simp [A, G, turn, h1, h2]⟩
  set W₀ : Set (ℂ × ℝ) := P ⁻¹' (coreCircle S.tube)ᶜ
  set B : ℂ × ℝ → S.target.carrier := fun p => S.map (P p)
  have hW₀ : IsOpen W₀ := S.isOpen_compl_coreCircle.preimage hP.continuous
  have hBd : ∀ p ∈ W₀, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ B p := fun p hp =>
    (hPl p).comp _ _ (S.isLocalDiffeomorphAt_map _ hp)
  have hAB : ∀ z : ℂ, 0 < z.im → z.im ≤ 1 / 2 →
      (polar z, (0 : ℝ)) ∈ W₀ ∧ A (z, 0) = B (polar z, 0) := fun z hz hz' => by
    have hPz : P (polar z, 0) = S.tube (z₀, (z.im : ℂ) * Circle.exp z.re) :=
      hPt _ (by rwa [norm_polar hz.le])
    refine ⟨fun hc => ?_, ?_⟩
    · rw [hPz] at hc
      exact S.tube_notMem_coreCircle _ _ hz hc
    · rw [hA0, show B (polar z, 0) = S.map (P (polar z, 0)) from rfl, hPz,
        S.map_tube_exp _ _ hz, ← hn_def, hzexp, polar_eq]
  obtain ⟨Ψ, hΨ₁, hΨ₂, hΨ₃⟩ := exists_stripBlend (F := EuclideanSpace ℝ (Fin 3)) (A := A) hW₀
    (fun x hx y hy e => hP.injective (S.injOn_map hx hy e)) hBd contDiff_polar
    (show (1 / 8 : ℝ) < 1 / 4 by norm_num)
    (fun z hz => injective_fderiv_polar (lt_trans (by norm_num) hz).ne')
    (fun z _ => hAd _) fun z hz => hAB z (lt_trans (by norm_num) hz.1) (hz.2.le.trans (by norm_num))
  have hΨA : ∀ z : ℂ, z.im ≤ 1 / 2 → Ψ (z, 0) = A (z, 0) := fun z hz => by
    rcases lt_or_ge z.im (1 / 4) with h4 | h4
    · exact hΨ₂ z h4
    · have h0 : 0 < z.im := lt_of_lt_of_le (by norm_num) h4
      rw [(hΨ₃ z (lt_of_lt_of_le (by norm_num) h4) (hAB z h0 hz).1).1, (hAB z h0 hz).2]
  have hW : ∀ z ∈ R, 0 < z.im → (polar z, (0 : ℝ)) ∈ W₀ := fun z hz hz0 => by
    rcases le_or_gt z.im (1 / 2) with hle | hgt
    · exact (hAB z hz0 hle).1
    · obtain ⟨w, hw, rfl⟩ := (hR z hz).2.2 hgt
      intro hc
      rw [(hℓq w hw).1, hq w hw] at hc
      obtain ⟨y, hy⟩ := hc
      have hl := (h.mem_tube_iff w hw).1 ⟨(y, 0), by simp, hy⟩
      rw [(hℓq w hw).2, hql w hl.1 hl.2] at hgt
      exact lt_irrefl _ hgt
  have hΨB : ∀ z ∈ R, 0 < z.im → Ψ (z, 0) = B (polar z, 0) := fun z hz hz0 => by
    rcases le_or_gt z.im (1 / 2) with hle | hgt
    · rw [hΨA z hle, (hAB z hz0 hle).2]
    · exact (hΨ₃ z (lt_trans (by norm_num) hgt) (hW z hz hz0)).1
  have hΨd : ∀ z : ℂ, z.im ≤ 1 / 2 ∨ z ∈ R →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ Ψ (z, 0) := fun z hz => by
    rcases le_or_gt z.im (1 / 8) with hle | hgt
    · exact (hAd _).congr_of_eventuallyEq (hΨ₁ z hle)
    · have hz0 : 0 < z.im := lt_trans (by norm_num) hgt
      exact (hΨ₃ z hgt (hz.elim (fun h' => (hAB z hz0 h').1) fun h' => hW z h' hz0)).2
  have hΨcore : ∀ z ∈ R, (Ψ (z, 0) ∈ coreCircle S.dualTube ↔ z.im = 0) := fun z hz => by
    rcases (hR z hz).1.eq_or_lt with h0 | h0
    · rw [hΨA z (by linarith), hAcore]
      simp [h0.symm]
    · refine iff_of_false (fun hc => ?_) h0.ne'
      rw [hΨB z hz h0] at hc
      exact (S.image_map.subset (mem_image_of_mem S.map (hW z hz h0))) hc
  have hΨi : ∀ y ∈ R, ∀ z ∈ R, Ψ (y, 0) = Ψ (z, 0) → y = z := fun y hy z hz e => by
    have hn1 : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs S.framing_ne_zero
    have hre : ∀ c : ℤ, c ≠ 0 → |(c : ℝ)| ≤ |(n : ℝ)| → y.im = z.im → z.im ≤ 1 / 2 →
        Circle.exp (c * y.re) = Circle.exp (c * z.re) → y = z := fun c hc0 hcn him hle he => by
      refine Complex.ext ?_ him
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
      have h1 := abs_sub_le_of_uIcc_subset_uIcc
        (uIcc_subset_uIcc ((hR y hy).2.1 (him ▸ hle)) ((hR z hz).2.1 hle))
      have h2 : |(c : ℝ) * (y.re - z.re)| < 2 * π := by
        refine lt_of_le_of_lt ?_ hspan
        rw [abs_mul, abs_sub_comm y.re]
        exact mul_le_mul hcn h1 (abs_nonneg _) (abs_nonneg _)
      rw [show (c : ℝ) * (y.re - z.re) = m * (2 * π) by rw [mul_sub, hm]; ring, abs_mul,
        abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at h2
      rw [show m = 0 from Int.abs_lt_one_iff.1 (by exact_mod_cast h2)] at hm
      simpa [hc0] using hm
    rcases (hR y hy).1.eq_or_lt with h0 | h0
    · have hz0 : z.im = 0 := (hΨcore z hz).1 (e ▸ (hΨcore y hy).2 h0.symm)
      rw [hΨA y (by linarith), hΨA z (by linarith), hA0, hA0] at e
      have he := congrArg Prod.fst (S.dualTube_isOpenEmbedding.injective e)
      simp only [Circle.exp_sub, div_right_inj] at he
      exact hre n S.framing_ne_zero le_rfl (by linarith) (by linarith) he
    · have hz0 : 0 < z.im := (hR z hz).1.lt_of_ne fun hz0 =>
        h0.ne' ((hΨcore y hy).1 (e ▸ (hΨcore z hz).2 hz0.symm))
      rw [hΨB y hy h0, hΨB z hz hz0] at e
      have hpol : polar y = polar z :=
        congrArg Prod.fst (hP.injective (S.injOn_map (hW y hy h0) (hW z hz hz0) e))
      obtain ⟨him, he⟩ := exp_re_eq h0 hz0.le hpol
      rcases le_or_gt z.im (1 / 2) with hle | hgt
      · exact hre 1 one_ne_zero (by simpa using hn1) him hle (by simpa using he)
      · obtain ⟨w, hw, rfl⟩ := (hR y hy).2.2 (him ▸ hgt)
        obtain ⟨w', hw', rfl⟩ := (hR z hz).2.2 hgt
        rw [(hℓq w hw).1, (hℓq w' hw').1] at hpol
        rw [hqi hw hw' hpol]
  -- the height over the sphere, cut off away from the arcs
  set κ : S.target.carrier → ℝ := Q.side
  have hκ : ∀ x ∈ (range fun y => Q.collar (y, 0)), κ x = 0 := by
    rintro _ ⟨y, rfl⟩
    exact Q.side_collar (y, 0)
  have hcarr : (range fun y => Q.collar (y, 0)) ⊆ range Q.collar := by
    rintro _ ⟨y, rfl⟩
    exact mem_range_self _
  set O : Set ℂ := {z | IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ Ψ (z, 0) ∧
    Ψ (z, 0) ∈ range Q.collar}
  have hO : IsOpen O := isOpen_iff_mem_nhds.2 fun z ⟨⟨Φ, hΦ, heq⟩, hzc⟩ => by
    have h1 : ∀ᶠ y in 𝓝 z, (y, (0 : ℝ)) ∈ Φ.source :=
      ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (Φ.open_source.mem_nhds hΦ))
    have h2 : ∀ᶠ y in 𝓝 z, Ψ (y, 0) ∈ range Q.collar :=
      ((show ContinuousAt (fun y : ℂ => Ψ (y, 0)) z from
        (show IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ Ψ (z, 0) from
          ⟨Φ, hΦ, heq⟩).contMDiffAt.continuousAt.comp (f := fun y : ℂ => (y, (0 : ℝ)))
            (by fun_prop)).preimage_mem_nhds (Q.collar_isOpenEmbedding.isOpen_range.mem_nhds hzc))
    filter_upwards [h1, h2] with y hy hy'
    exact ⟨⟨Φ, hy, heq⟩, hy'⟩
  set V : Set ℂ := ({a, b} : Set ℝ) ×ℂ Icc (-(1 / 2)) (1 / 2)
  set U : Set ℂ := ℓ '' ({w | ‖w‖ = 1} ∩ {w | 0 ≤ w.im})
  have hend : ∀ z : ℂ, z.re = a ∨ z.re = b → |z.im| ≤ 1 / 2 →
      Ψ (z, 0) ∈ (range fun y => Q.collar (y, 0)) := fun z hz hzi => by
    rw [hΨA z ((le_abs_self _).trans hzi), hA0]
    refine (Q.tube_mem_middle_iff _ _ ?_).2 (by
      rcases hz with e | e <;> rw [e]
      exacts [hmark.1, hmark.2])
    rw [polar_eq, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hUc : ∀ w : ℂ, ‖w‖ = 1 → 0 < w.im →
      ℓ w ∈ R ∧ 1 / 2 < (ℓ w).im ∧ P (polar (ℓ w), 0) ∈ (coreCircle S.tube)ᶜ ∩ {x | Q.side (S.map
          x) = 0} ∧
        Ψ (ℓ w, 0) ∈ (range fun y => Q.collar (y, 0)) := fun w hw hwi => by
    have hwb : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw.le
    have hgt : 1 / 2 < (ℓ w).im := (hℓq w hwb).2 ▸ hqu w hwb fun hl => hl.2.not_gt hwi
    have hpl : P (polar (ℓ w), 0) ∈ (coreCircle S.tube)ᶜ ∩ {x | Q.side (S.map x) = 0} := by
      rw [(hℓq w hwb).1, hq w hwb]
      exact h.upper w hw hwi
    have hwR : ℓ w ∈ R := .inr (mem_image_of_mem ℓ hwb)
    refine ⟨hwR, hgt, hpl, ?_⟩
    rw [hΨB _ hwR (lt_trans (by norm_num) hgt)]
    exact (Q.side_eq_zero_iff _).1 hpl.2
  have hC : IsCompact (V ∪ U) := by
    refine ((Set.toFinite _).isCompact.reProdIm isCompact_Icc).union
      (IsCompact.image_of_continuousOn ?_ (hℓc.mono fun w hw =>
        mem_closedBall_zero_iff.2 (le_of_eq hw.1)))
    refine (isCompact_sphere (0 : ℂ) 1).of_isClosed_subset ?_
      fun w hw => mem_sphere_zero_iff_norm.2 hw.1
    exact (isClosed_eq continuous_norm continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_im)
  have hCO : V ∪ U ⊆ O := by
    rintro z (hz | ⟨w, ⟨hw : ‖w‖ = 1, hwi : 0 ≤ w.im⟩, rfl⟩)
    · exact ⟨hΨd z (.inl hz.2.2), hcarr (hend z hz.1 (abs_le.2 hz.2))⟩
    · have hwb : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw.le
      refine ⟨hΨd _ (.inr (.inr (mem_image_of_mem ℓ hwb))), hcarr ?_⟩
      rcases hwi.eq_or_lt with h0 | h0
      · refine hend _ ?_ (by rw [(hℓq w hwb).2, hql w hw h0.ge]; norm_num)
        have hre : w.re = 1 ∨ w.re = -1 := by
          have hsq := Complex.normSq_eq_norm_sq w
          rw [hw, Complex.normSq_apply, ← h0] at hsq
          exact mul_self_eq_one_iff.1 (by linarith)
        rcases hre with e | e
        · exact .inr (congrArg (fun x => (ℓ x).re) (Complex.ext e h0.symm : w = 1))
        · exact .inl (congrArg (fun x => (ℓ x).re)
            (Complex.ext (by simpa using e) (by simpa using h0.symm) : w = -1))
      · exact (hUc w hw h0).2.2.2
  obtain ⟨χ, hχ, hχ1, hχc, hχO⟩ := exists_contDiff_bump hC hO hCO
  set g₀ : ℂ → ℝ := fun z => κ (Ψ (z, 0))
  have hg₀ : ∀ z ∈ O, ContDiffAt ℝ ∞ g₀ z := fun z hz => by
    have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ κ (Ψ (z, 0)) := Q.contMDiffAt_side hz.2
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun y : ℂ => Ψ (y, 0)) z :=
      hz.1.contMDiffAt.comp z (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt
    have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ g₀ z :=
      ContMDiffAt.comp (g := κ) (f := fun y : ℂ => Ψ (y, 0)) z h1 h2
    exact contMDiffAt_iff_contDiffAt.1 h3
  set g : ℂ → ℝ := fun z => χ z * g₀ z
  have hg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ tsupport χ
    · exact hχ.contDiffAt.mul (hg₀ z (hχO hz))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
      simp [g, hy]
  have hg0 : ∀ z : ℂ, Ψ (z, 0) ∈ (range fun y => Q.collar (y, 0)) → g z = 0 := fun z hz => by simp
      [g, g₀, hκ _ hz]
  have hgeq : ∀ z ∈ V ∪ U, g =ᶠ[𝓝 z] g₀ := fun z hz => by
    filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hz)] with y hy
    simp [g, hy]
  -- the height increases across the sides
  have hside : ∀ c, Circle.exp (φ₀ - n * c) ∈ Q.points → (c = a ∨ c = b) →
      ∀ y ∈ Icc (0 : ℝ) (1 / 2), fderiv ℝ g ⟨c, y⟩ 1 ≠ 0 := fun c hc hcab y hy => by
    have hmem : (⟨c, y⟩ : ℂ) ∈ V ∪ U :=
      .inl ⟨hcab, le_trans (by norm_num) hy.1, hy.2⟩
    set E : ℂ := Complex.exp ((c : ℂ) * Complex.I)
    set p₀ : ℝ × ℂ := (φ₀ - n * c, (y : ℂ) * E)
    have hp₀ : ‖p₀.2‖ < 1 := by
      show ‖(y : ℂ) * E‖ < 1
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hy.1]
      linarith [hy.2]
    have hslice : ∀ᶠ u in 𝓝 p₀.2, Q.side (G (p₀.1, u)) = 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hp₀] with u hu
      exact (Q.tube_mem_iff _ _ hu.le).2 hc
    obtain ⟨hFd, hF0⟩ := fderiv_side_ne_zero Q (hG p₀)
      (Q.mem_range_of_side_eq_zero hslice.self_of_nhds)
    set F : ℝ × ℂ → ℝ := fun p => Q.side (G p)
    have hv : ∀ u, fderiv ℝ F p₀ (0, u) = 0 := fun u => by
      have := (hFd.hasFDerivAt.comp p₀.2 (hasFDerivAt_prodMk_right p₀.1 _)).unique
        ((hasFDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hslice)
      exact DFunLike.congr_fun this u
    have h10 : fderiv ℝ F p₀ (1, 0) ≠ 0 := fun h10 => hF0 <| by
      refine ContinuousLinearMap.ext fun ⟨t, u⟩ => ?_
      rw [show ((t, u) : ℝ × ℂ) = t • (1, 0) + (0, u) by simp, map_add, map_smul, h10, hv]
      simp
    have hline : HasDerivAt (fun x : ℝ => (x : ℂ) + y * Complex.I) 1 c :=
      (Complex.ofRealCLM.hasDerivAt (x := c)).add_const _ |>.congr_deriv (by simp)
    have hpt : (c : ℂ) + y * Complex.I = ⟨c, y⟩ := by apply Complex.ext <;> simp
    have h1 : HasDerivAt (fun x : ℝ => g ((x : ℂ) + y * Complex.I)) (fderiv ℝ g ⟨c, y⟩ 1) c :=
      (hg.differentiable hn _).hasFDerivAt.comp_hasDerivAt_of_eq c hline hpt.symm
    have hexp : HasDerivAt (fun x : ℝ => (y : ℂ) * Complex.exp ((x : ℂ) * Complex.I))
        ((y : ℂ) * (E * Complex.I)) c := by
      simpa using (((hasDerivAt_id c).ofReal_comp.mul_const Complex.I).cexp).const_mul (y : ℂ)
    have h2 : HasDerivAt (fun x : ℝ => g ((x : ℂ) + y * Complex.I))
        (fderiv ℝ F p₀ (-(n : ℝ), (y : ℂ) * (E * Complex.I))) c := by
      have hfst : HasDerivAt (fun x : ℝ => φ₀ - n * x) (-(n : ℝ)) c := by
        simpa using ((hasDerivAt_id c).const_mul (n : ℝ)).const_sub φ₀
      refine (hFd.hasFDerivAt.comp_hasDerivAt_of_eq c (hfst.prodMk hexp) rfl).congr_of_eventuallyEq
          ?_
      filter_upwards [hline.continuousAt.preimage_mem_nhds (hpt ▸ hgeq _ hmem)] with x hx
      rw [show g _ = g₀ _ from hx]
      show κ (Ψ (_, 0)) = F (φ₀ - n * x, _)
      rw [hΨA _ (by simpa using hy.2), hA0]
      simp [F, G, κ, polar]
    rw [h1.unique h2, show ((-(n : ℝ), (y : ℂ) * (E * Complex.I)) : ℝ × ℂ) =
      (-(n : ℝ)) • (1, 0) + (0, (y : ℂ) * (E * Complex.I)) by simp, map_add, map_smul, hv,
      add_zero, smul_eq_mul]
    exact mul_ne_zero (neg_ne_zero.2 hn0) h10
  have hup : ∀ w : ℂ, ‖w‖ = 1 → 0 < w.im → g (ℓ w) = 0 ∧ fderiv ℝ g (ℓ w) ≠ 0 := fun w hw hwi => by
    obtain ⟨hwR, hgt, hpl, hc⟩ := hUc w hw hwi
    have h0 : 0 < (ℓ w).im := lt_trans (by norm_num) hgt
    refine ⟨hg0 _ hc, ?_⟩
    obtain ⟨hcd, hc0⟩ := S.fderiv_coordinate_ne_zero hPl hPs hpl htrans
    have hev : g =ᶠ[𝓝 (ℓ w)] (fun v => Q.side (S.map (P (v, 0)))) ∘ polar := by
      filter_upwards [hgeq _ (.inr ⟨w, ⟨hw, hwi.le⟩, rfl⟩),
        Complex.continuous_im.continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds (lt_trans (by norm_num) hgt : (1 / 8 : ℝ) < (ℓ w).im)),
        ((contDiff_polar.continuous.prodMk continuous_const).continuousAt.preimage_mem_nhds
          (hW₀.mem_nhds (hW _ hwR h0)))] with z hz hzi hzW
      rw [hz]
      show κ (Ψ (z, 0)) = _
      rw [(hΨ₃ z hzi hzW).1]
      rfl
    have hbij : Surjective (fderiv ℝ polar (ℓ w)) :=
      (fderiv ℝ polar (ℓ w)).toLinearMap.surjective_of_injective (injective_fderiv_polar h0.ne')
    rw [hev.fderiv_eq, fderiv_comp _ hcd (contDiff_polar.differentiable hn _)]
    exact fun hz => hc0 (ContinuousLinearMap.ext fun x => by
      obtain ⟨x', rfl⟩ := hbij x
      exact DFunLike.congr_fun hz x')
  obtain ⟨Γ, hΓ, hΓb, hΓi, hΓ0, hΓpos, hΓR, hΓ1, hΓiso⟩ :=
    PlaneCurves.exists_straightened_loopRegion hg one_half_pos hℓc hℓi
      (fun w hw hwi => (hℓq w (mem_closedBall_zero_iff.2 hw.le)).2.trans (hql w hw hwi))
      (fun w hw hl => (hℓq w hw).2 ▸ hqu w hw hl)
      (fun y hy => ⟨hg0 _ (hend _ (.inl rfl) (abs_le.2 hy)), hg0 _ (hend _ (.inr rfl) (abs_le.2
          hy))⟩)
      (fun y hy => ⟨hside a hmark.1 (.inl rfl) y hy, hside b hmark.2 (.inr rfl) y hy⟩) hup
  -- the half disc
  set Φ : ℂ × ℝ → S.target.carrier := fun p => Ψ (Γ p.1, p.2)
  obtain ⟨w, hwi, hw, hfreq⟩ := hQ.exists_near_semicircle S.dualTube_isOpenEmbedding.continuous (Φ
      := Φ)
    (fun w hwi hw => by
      have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞
          (Prod.map Γ (id : ℝ → ℝ)) (w, 0) := by
        rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
        refine (isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ hΓ.contMDiff.contMDiffOn
          (mem_univ w) ?_).prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph 0)
        rw [mfderiv_eq_fderiv]
        exact hΓb w
      exact h1.comp _ _ (hΨd _ (.inr (hΓR w hwi hw))))
    (by
      rintro ⟨x, s⟩ ⟨⟨hxi, hx⟩, rfl : s = 0⟩ ⟨y, t⟩ ⟨⟨hyi, hy⟩, rfl : t = 0⟩ e
      rw [mem_closedBall_zero_iff] at hx hy
      rw [hΓi (hΨi _ (hΓR x hxi hx) _ (hΓR y hyi hy) e)])
    (fun w hwi hw => by
      rcases hwi.eq_or_lt with h0 | h0
      · have hev := hΨ₁ (Γ w) (by rw [(hΓ0 w).2 h0.symm]; norm_num)
        have hcont : ContinuousAt (fun p : ℂ × ℝ => (Γ p.1, p.2)) (w, 0) :=
          ((hΓ.continuous.comp continuous_fst).prodMk continuous_snd).continuousAt
        filter_upwards [hcont.eventually hev] with p hp
        show Ψ (Γ p.1, p.2) ∈ _ ↔ _
        rw [hp, hAcore, hΓ0]
      · have hne : Φ (w, 0) ∉ coreCircle S.dualTube := fun hc =>
          ((hΓpos w).2 h0).ne' ((hΨcore _ (hΓR w hwi hw)).1 hc)
        have hcl : IsClosed (coreCircle S.dualTube) := isOpen_compl_iff.1
            S.symm.isOpen_compl_coreCircle
        have hcont : ContinuousAt Φ (w, 0) :=
          (hΨd _ (.inr (hΓR w hwi hw))).contMDiffAt.continuousAt.comp_of_eq
            ((hΓ.continuous.comp continuous_fst).prodMk continuous_snd).continuousAt rfl
        filter_upwards [hcont.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds hne),
          (Complex.continuous_im.comp continuous_fst).continuousAt.preimage_mem_nhds
            (Ioi_mem_nhds (show (0 : ℝ) < (w, (0 : ℝ)).1.im from h0))] with p hp (hp0 : 0 < p.1.im)
        exact iff_of_false hp fun hh => hp0.ne' hh.1)
    (hend _ (by rcases hΓ1 with e | e <;> simp [e, a, b]) (by
      rcases hΓ1 with e | e <;> simp [e]))
  obtain ⟨v, ⟨hvi, hv, hvS⟩, hvz⟩ := (hfreq.and_eventually (hΓiso w hwi hw)).exists
  exact hv.ne' (hvz hvi (hg0 _ hvS))

end Gluing

end Canon.SpherePair

end
