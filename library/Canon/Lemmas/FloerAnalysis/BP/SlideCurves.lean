/-
Parametrised circles, crossing curves and crossing radii for handleslides along arcs.
-/
import Canon.Lemmas.FloerAnalysis.BP.CircleCollar
import Canon.Lemmas.FloerAnalysis.BP.EyeglassChart
import Canon.Lemmas.FloerAnalysis.BP.EyeglassSqueeze
import Canon.Lemmas.FloerAnalysis.BP.SignedArea
import Canon.Lemmas.FloerAnalysis.HS.SmallTranslate
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Diagram
import Canon.Lemmas.HeegaardFloer.SmoothCircle

/-!
# Crossing curves for a slide along an arc

A handleslide along an arc is the eyeglass of two circles and the arc, squeezed.  Here are the
parametrisations that orient the eyeglass, the finiteness of transverse crossings, and the
behaviour of the squeezed outer circle on the radius of a crossing.

## Main results

* `FloerAnalysis.BP.exists_circleParam`: a circle parametrised through a given point, crossing a
  given vector with positive area.
* `FloerAnalysis.BP.finite_transverse_crossings`: transverse crossings are finite in number.
* `FloerAnalysis.BP.exists_rayCrossing`: the squeezed outer circle meets a radius once, inside.
* `FloerAnalysis.BP.signedArea_squeeze_ne_zero`: it does so transversally.
-/

open Set Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.BP

/-- An injective linear map keeps two vectors independent. -/
theorem signedArea_linearMap_ne_zero {L : ℂ →L[ℝ] ℂ} (hL : Injective L) {u v : ℂ}
    (h : signedArea u v ≠ 0) : signedArea (L u) (L v) ≠ 0 := fun h0 => by
  have hu : L u ≠ 0 := fun e => h <| by
    rw [hL (e.trans (map_zero L).symm)]
    simp [signedArea]
  obtain ⟨c, hc⟩ := exists_smul_of_signedArea_eq_zero hu h0
  rw [← map_smul] at hc
  exact h (by rw [hL hc, signedArea_smul_snd, signedArea_self, mul_zero])

/-- A nonzero area gets either sign from a small factor. -/
theorem exists_factor_pos {A : ℝ} (hA : A ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ m : ℝ, m ≠ 0 ∧ |m| ≤ ρ ∧ 0 < m * A := by
  rcases hA.lt_or_gt with h | h
  · exact ⟨-ρ, neg_ne_zero.2 hρ.ne', by rw [abs_neg, abs_of_pos hρ], by nlinarith⟩
  · exact ⟨ρ, hρ.ne', (abs_of_pos hρ).le, mul_pos hρ h⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The velocity of an affinely reparametrised curve. -/
theorem curveVelocity_affine {g : ℝ → S} {a m t : ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g (a + m * t)) :
    curveVelocity (fun s => g (a + m * s)) t = m • curveVelocity g (a + m * t) := by
  have hd : HasDerivAt (fun s : ℝ => a + m * s) m t := by
    simpa using ((hasDerivAt_id t).const_mul m).const_add a
  have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (g ∘ fun s : ℝ => a + m * s) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g (a + m * t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => a + m * s) t (1 : ℝ)) :=
    mfderiv_comp_apply t hg hd.differentiableAt.mdifferentiableAt _
  rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv] at h
  refine h.trans ?_
  obtain ⟨L, hL⟩ : ∃ L : ℝ →L[ℝ] ℂ, L = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g (a + m * t) := ⟨_, rfl⟩
  show (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g (a + m * t) : ℝ →L[ℝ] ℂ) ((1 : ℝ) • m) = m • _
  rw [← hL, one_smul, show curveVelocity g (a + m * t) = L 1 by rw [hL]; rfl]
  exact (congrArg L (mul_one m).symm).trans (L.map_smul m 1)

omit [ChartedSpace ℂ S] in
/-- Near a point of an injective arc the arc consists of the nearby parameters. -/
theorem eventually_mem_image_inter [T2Space S] {α : Type*} [TopologicalSpace α] {g : α → S}
    {K : Set α} (hK : IsCompact K) (hg : ContinuousOn g K) (hinj : InjOn g K) {N : Set α}
    (hN : IsOpen N) {t₀ : α} (ht : t₀ ∈ K) (htN : t₀ ∈ N) :
    ∀ᶠ x in 𝓝 (g t₀), x ∈ g '' K → x ∈ g '' (K ∩ N) := by
  have hc : IsClosed (g '' (K \ N)) :=
    ((hK.diff hN).image_of_continuousOn (hg.mono sdiff_subset)).isClosed
  have hnot : g t₀ ∉ g '' (K \ N) := fun ⟨t, ht', e⟩ => ht'.2 (hinj ht'.1 ht e ▸ htN)
  filter_upwards [hc.isOpen_compl.mem_nhds hnot] with x hx
  rintro ⟨t, ht', rfl⟩
  exact ⟨t, ⟨ht', by_contra fun h => hx ⟨t, ⟨ht', h⟩, rfl⟩⟩, rfl⟩

variable [RiemannSurface S]

/-- **A circle parametrised to order.**  It runs through a given point at a given parameter and
there makes positive area with a given vector transverse to it. -/
theorem exists_circleParam {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {s₀ : Circle} (r₀ : ℝ) {v : ℂ}
    (h : signedArea (HeegaardFloer.velocity c s₀) v ≠ 0) :
    ∃ γ : ℝ → S, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ ∧ Periodic γ (2 * Real.pi) ∧
      (∀ s, curveVelocity γ s ≠ 0) ∧
      (∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧ range γ = range c ∧
      γ r₀ = c s₀ ∧ 0 < signedArea (curveVelocity γ r₀) v ∧
      (∀ t, ∃ m : ℝ, m ≠ 0 ∧ ∃ u, γ t = c u ∧
        curveVelocity γ t = m • HeegaardFloer.velocity c u) ∧
      ∀ δ > 0, ∀ᶠ x in 𝓝 (c s₀), x ∈ range c → x ∈ γ '' Ioo (r₀ - δ) (r₀ + δ) := by
  obtain ⟨hinj, hsm, hvel⟩ := TorusChart.circle_facts hc
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective s₀
  obtain ⟨m, hm', hmA⟩ : ∃ m : ℝ, (m = 1 ∨ m = -1) ∧
      0 < m * signedArea (HeegaardFloer.velocity c (Circle.exp θ₀)) v := by
    rcases h.lt_or_gt with h' | h'
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hm : m ≠ 0 := by rcases hm' with rfl | rfl <;> norm_num
  have ha : θ₀ - m * r₀ + m * r₀ = θ₀ := by ring
  have hvm : ∀ t, curveVelocity (fun t : ℝ => c (Circle.exp (θ₀ - m * r₀ + m * t))) t =
      m • HeegaardFloer.velocity c (Circle.exp (θ₀ - m * r₀ + m * t)) := fun t => by
    rw [curveVelocity_affine (g := fun θ : ℝ => c (Circle.exp θ))
      (hsm.mdifferentiableAt (by simp)),
      RegionIndex.curveVelocity_comp_exp (hsm.of_le (by simp))]
  refine ⟨fun t => c (Circle.exp (θ₀ - m * r₀ + m * t)),
    hsm.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff, fun t => ?_,
    fun t => ?_, fun s t e => ?_, ?_, ?_, ?_, fun t => ⟨m, hm, _, rfl, hvm t⟩, fun δ hδ => ?_⟩
  · dsimp only
    congr 1
    rcases hm' with rfl | rfl
    · rw [show θ₀ - 1 * r₀ + 1 * (t + 2 * Real.pi) = θ₀ - 1 * r₀ + 1 * t + 2 * Real.pi by ring,
        Circle.periodic_exp]
    · rw [show θ₀ - -1 * r₀ + -1 * (t + 2 * Real.pi) = θ₀ - -1 * r₀ + -1 * t - 2 * Real.pi by ring,
        Circle.periodic_exp.sub_eq]
  · rw [hvm]
    exact smul_ne_zero hm (hvel _)
  · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hinj e)
    rcases hm' with rfl | rfl
    · exact ⟨k, by linarith⟩
    · exact ⟨-k, by push_cast; linarith⟩
  · refine subset_antisymm (range_comp_subset_range _ c) ?_
    rintro _ ⟨u, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    refine ⟨(θ - θ₀ + m * r₀) / m, ?_⟩
    show c (Circle.exp (θ₀ - m * r₀ + m * ((θ - θ₀ + m * r₀) / m))) = _
    rw [mul_div_cancel₀ _ hm]
    congr 2
    ring
  · dsimp only
    rw [ha]
  · rw [hvm, signedArea_smul_left, ha]
    exact hmA
  · have hope : IsOpen (Circle.exp '' Ioo (θ₀ - δ) (θ₀ + δ)) :=
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _ isOpen_Ioo
    filter_upwards [eventually_mem_image_inter isCompact_univ hc.isEmbedding.continuous.continuousOn
      hinj.injOn hope (mem_univ (Circle.exp θ₀))
      ⟨θ₀, ⟨by linarith, by linarith⟩, rfl⟩] with x hx hxc
    obtain ⟨u, ⟨-, θ, hθ, rfl⟩, rfl⟩ := hx (by rw [image_univ]; exact hxc)
    refine ⟨r₀ + (θ - θ₀) / m, ?_, ?_⟩
    · rcases hm' with rfl | rfl
      · exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      · exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    · show c (Circle.exp (θ₀ - m * r₀ + m * (r₀ + (θ - θ₀) / m))) = _
      rw [mul_add, mul_div_cancel₀ _ hm]
      congr 2
      ring

omit [RiemannSurface S] in
/-- Transverse crossing parameters of two curves are isolated. -/
theorem eventually_eq_of_transverse {f g : ℝ → S} {a b : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) f a) (hg : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g b)
    (h : f a = g b) (hne : signedArea (curveVelocity f a) (curveVelocity g b) ≠ 0) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (a, b), f z.1 = g z.2 → z = (a, b) := by
  set φ := chartAt ℂ (f a) with hφ
  have hd : ∀ {k : ℝ → S} {t : ℝ}, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) k t → k t = f a →
      HasDerivAt (fun s => φ (k s)) (curveVelocity k t) t := fun {k t} hk hkt => by
    have hd' := hk.differentiableWithinAt_writtenInExtChartAt
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, Function.comp_id, modelWithCornersSelf_coe, Set.range_id,
      differentiableWithinAt_univ, id] at hd'
    simp only [mfld_simps, hkt] at hd'
    refine hd'.hasDerivAt.congr_deriv ?_
    symm
    show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) k t (1 : ℝ) = _
    rw [hk.mfderiv]
    simp [writtenInExtChartAt, comp_def, chartAt_self_eq, hkt]
    exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := fun x => chartAt ℂ (f a) (k x)) (x := t)
  set A := curveVelocity f a
  set B := curveVelocity g b
  set L : ℝ × ℝ →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight A - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight B
    with hL
  have hF : HasFDerivAt (fun z : ℝ × ℝ => φ (f z.1) - φ (g z.2)) L (a, b) := by
    have h₁ := (hd hf rfl).hasFDerivAt.comp (f := Prod.fst) (a, b) (hasFDerivAt_fst (𝕜 := ℝ))
    have h₂ := (hd hg h.symm).hasFDerivAt.comp (f := Prod.snd) (a, b) (hasFDerivAt_snd (𝕜 := ℝ))
    refine (h₁.sub h₂).congr_fderiv ?_
    ext <;> simp [hL, A, B]
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, v⟩ huv
    have huv' : u • A = v • B := by simpa [hL, sub_eq_zero] using huv
    have h₁ : u * signedArea A B = 0 := by
      rw [← signedArea_smul_left, huv', signedArea_smul_left, signedArea_self, mul_zero]
    have h₂ : v * signedArea A B = 0 := by
      rw [← signedArea_smul_snd, ← huv', signedArea_smul_snd,
        signedArea_self, mul_zero]
    exact Prod.ext ((mul_eq_zero.1 h₁).resolve_right hne) ((mul_eq_zero.1 h₂).resolve_right hne)
  obtain ⟨C, -, hC⟩ := L.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)
  have hev := hF.eventually_ne (c := (0 : ℂ)) ⟨C, hC⟩
  rw [eventually_nhdsWithin_iff] at hev
  filter_upwards [hev] with z hz heq
  by_contra hne'
  exact hz hne' (by rw [heq, sub_self])

/-- Transverse crossings of two curves in compact sets of parameters are finite in number. -/
theorem finite_transverse_crossings {f g : ℝ → S} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ g) {I J : Set ℝ} (hI : IsCompact I) (hJ : IsCompact J)
    (h : ∀ s ∈ I, ∀ t ∈ J, f s = g t → signedArea (curveVelocity f s) (curveVelocity g t) ≠ 0)
    : {z ∈ I ×ˢ J | f z.1 = g z.2}.Finite := by
  have hK : IsCompact {z ∈ I ×ˢ J | f z.1 = g z.2} :=
    (hI.prod hJ).inter_right (isClosed_eq (hf.continuous.comp continuous_fst)
      (hg.continuous.comp continuous_snd))
  obtain ⟨T, -, hT⟩ := hK.elim_nhds_subcover
    (fun w => {z | f z.1 = g z.2 → z = w}) fun w hw =>
      eventually_eq_of_transverse (hf.mdifferentiableAt (by simp))
        (hg.mdifferentiableAt (by simp)) hw.2 (h _ hw.1.1 _ hw.1.2 hw.2)
  refine T.finite_toSet.subset fun z hz => ?_
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (hT hz)
  exact (hzw hz.2) ▸ hw

omit [RiemannSurface S] in
/-- **The outer circle on a radius.**  A squeeze of the round pants into `W` puts one point of
the outer circle on each short radius that leaves `W`, inside the segment of the radius. -/
theorem exists_rayCrossing {W : Set ℂ} (χ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ)
    (hfix : ∀ z, normSq z ≤ 1 / 16 ∨ normSq (z - 1) ≤ 1 / 16 → χ z = z)
    (hsub : χ '' Manifold3.discWithHoles 2 ⊆ W)
    (hray : ∀ w ∈ ({0, 1} : Set ℂ), ∀ u : ℂ, normSq u = 1 →
      (∀ r ∈ Ioc (1 / 4 : ℝ) (3 / 10), normSq (χ.symm (w + r * u)) = 9 →
        0 < deriv (fun s : ℝ => normSq (χ.symm (w + s * u))) r) ∧
      (w + (3 / 10 : ℝ) * u ∉ W → ∃! r, r ∈ Ioo (1 / 4 : ℝ) (3 / 10) ∧
        normSq (χ.symm (w + r * u)) = 9))
    {w : ℂ} (hw : w ∈ ({0, 1} : Set ℂ)) {r : ℝ} (hout : rayPoint w r (1 / 20) ∉ W) :
    ∃ τ ∈ Ioo (0 : ℝ) (1 / 20), rayPoint w r τ ∈ W ∧ normSq (χ.symm (rayPoint w r τ)) = 9 ∧
      0 < deriv (fun s : ℝ => normSq (χ.symm (w + s * exp (r * I)))) (1 / 4 + τ) ∧
      ∀ τ' ∈ Icc (-(1 / 20) : ℝ) (1 / 20), rayPoint w r τ' ∈ W →
        normSq (χ.symm (rayPoint w r τ')) = 9 → τ' = τ := by
  have hu : normSq (exp (r * I)) = 1 := by
    rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
  obtain ⟨hd, hex⟩ := hray w hw _ hu
  obtain ⟨ρ, ⟨hρ, hρ9⟩, huniq⟩ := hex (by
    rwa [show (3 / 10 : ℝ) = 1 / 4 + 1 / 20 by norm_num])
  have e : rayPoint w r (ρ - 1 / 4) = w + (ρ : ℂ) * exp (r * I) := by
    simp [rayPoint]
  refine ⟨ρ - 1 / 4, ⟨by linarith [hρ.1], by linarith [hρ.2]⟩, ?_, by rw [e]; exact hρ9, ?_, ?_⟩
  · rw [e]
    refine hsub ⟨χ.symm (w + ρ * exp (r * I)), mem_discWithHoles_two_normSq.2
      ⟨hρ9.le, ?_, ?_⟩, χ.apply_symm_apply _⟩
    all_goals
      by_contra hlt
      push Not at hlt
      have h := hfix (χ.symm (w + ρ * exp (r * I))) (by first
        | exact Or.inl hlt.le
        | exact Or.inr hlt.le)
      rw [χ.apply_symm_apply] at h
      rw [← h] at hρ9 hlt
      rw [normSq_apply] at hρ9 hlt
      try simp only [sub_re, sub_im, one_re, one_im] at hlt
      nlinarith [mul_self_nonneg ((w + ρ * exp (r * I)).re - 1 - 1 / 4)]
  · rw [show 1 / 4 + (ρ - 1 / 4) = ρ by ring]
    exact hd ρ ⟨hρ.1, hρ.2.le⟩ hρ9
  · intro τ' hτ' hW h9
    rcases le_or_gt τ' 0 with hneg | hpos
    · have hin : normSq (rayPoint w r τ' - w) ≤ 1 / 16 := by
        rw [normSq_eq_norm_sq, norm_rayPoint_sub w r (by linarith [hτ'.1])]
        nlinarith [hτ'.1]
      have hfx : χ (rayPoint w r τ') = rayPoint w r τ' := by
        rcases hw with rfl | rfl
        · exact hfix _ (Or.inl (by rwa [sub_zero] at hin))
        · exact hfix _ (Or.inr hin)
      rw [← hfx, χ.symm_apply_apply] at h9
      have h3 : ‖rayPoint w r τ'‖ = 3 := by
        rw [normSq_eq_norm_sq] at h9
        nlinarith [norm_nonneg (rayPoint w r τ')]
      have h1 : ‖w‖ ≤ 1 := by rcases hw with rfl | rfl <;> simp
      have := norm_le_norm_add_norm_sub' (rayPoint w r τ') w
      rw [norm_rayPoint_sub w r (by linarith [hτ'.1])] at this
      linarith [hτ'.2]
    · rcases hτ'.2.lt_or_eq with hlt | rfl
      · have := huniq (1 / 4 + τ') ⟨⟨by linarith, by linarith⟩, h9⟩
        linarith
      · exact absurd hW hout

omit [RiemannSurface S] in
/-- **The crossing is transverse.**  If the image of the radius is the curve `b` near the point
of the squeezed outer circle, the image of that circle crosses `b` transversally there. -/
theorem signedArea_squeeze_ne_zero {W : Set ℂ} (hW : IsOpen W) {Φ : ℂ → S}
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ W)
    (hd : ∀ z ∈ W, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z))
    (χ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) {w : ℂ} {r τ θ : ℝ} (hτW : rayPoint w r τ ∈ W)
    (hpos : 0 < deriv (fun s : ℝ => normSq (χ.symm (w + s * exp (r * I)))) (1 / 4 + τ))
    (hθ : χ (circleMap 0 3 θ) = rayPoint w r τ) {b : ℝ → S}
    (hb : ∀ᶠ τ' in 𝓝 τ, rayPoint w r τ' ∈ W → Φ (rayPoint w r τ') = b τ') :
    signedArea (curveVelocity (fun φ => Φ (χ (circleMap 0 3 φ))) θ) (curveVelocity b τ) ≠ 0 := by
  set z := rayPoint w r τ with hz
  have hΦ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z :=
    ((hsm z hτW).contMDiffAt (hW.mem_nhds hτW)).mdifferentiableAt (by simp)
  have hχ : Differentiable ℝ χ :=
    (contMDiff_iff_contDiff.1 χ.contMDiff).differentiable (by simp)
  have hχs : Differentiable ℝ χ.symm :=
    (contMDiff_iff_contDiff.1 χ.symm.contMDiff).differentiable (by simp)
  have hcm : HasDerivAt (fun φ => χ (circleMap 0 3 φ))
      (fderiv ℝ χ (circleMap 0 3 θ) (circleMap 0 3 θ * I)) θ :=
    (hχ _).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_circleMap 0 3 θ)
  set v := fderiv ℝ χ (circleMap 0 3 θ) (circleMap 0 3 θ * I)
  have hray' : HasDerivAt (fun τ' => rayPoint w r τ') (exp (r * I)) τ := by
    show HasDerivAt (fun t : ℝ => w + ((1 / 4 + t : ℝ) : ℂ) * exp (r * I)) (exp (r * I)) τ
    have h1 := ((((hasDerivAt_id τ).const_add (1 / 4)).ofReal_comp).mul_const
      (exp (r * I))).const_add w
    simp only [id, ofReal_one, one_mul] at h1
    exact h1
  set N : ℂ → ℝ := fun y => normSq (χ.symm y)
  have hN : DifferentiableAt ℝ N z := by
    have : Differentiable ℝ fun y : ℂ => normSq y := by
      simp only [normSq_apply]
      exact (reCLM.differentiable.mul reCLM.differentiable).add
        (imCLM.differentiable.mul imCLM.differentiable)
    exact (this _).comp z (hχs z)
  have hNv : fderiv ℝ N z v = 0 := by
    have h1 : HasDerivAt (N ∘ fun φ => χ (circleMap 0 3 φ)) (fderiv ℝ N z v) θ :=
      HasFDerivAt.comp_hasDerivAt θ (show HasFDerivAt N (fderiv ℝ N z) (χ (circleMap 0 3 θ)) by
        rw [hθ]; exact hN.hasFDerivAt) hcm
    refine h1.unique ((hasDerivAt_const θ (9 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun φ => ?_))
    simp [N, normSq_eq_norm_sq]
    norm_num
  have hNu : 0 < fderiv ℝ N z (exp (r * I)) := by
    have h1 : HasDerivAt (fun s : ℝ => w + (s : ℂ) * exp (r * I)) (exp (r * I)) (1 / 4 + τ) := by
      simpa using (((hasDerivAt_id (1 / 4 + τ)).ofReal_comp).mul_const (exp (r * I))).const_add w
    have h2 := hN.hasFDerivAt.comp_hasDerivAt (1 / 4 + τ) h1
    rwa [show deriv (fun s : ℝ => normSq (χ.symm (w + s * exp (r * I)))) (1 / 4 + τ) =
      fderiv ℝ N z (exp (r * I)) from h2.deriv] at hpos
  have hv : v ≠ 0 := by
    intro h0
    have h1 : HasDerivAt (fun φ => χ.symm (χ (circleMap 0 3 φ)))
        (fderiv ℝ χ.symm (χ (circleMap 0 3 θ)) v) θ :=
      (hχs _).hasFDerivAt.comp_hasDerivAt θ hcm
    simp only [Diffeomorph.symm_apply_apply, h0, map_zero] at h1
    exact mul_ne_zero (by simp [circleMap]) I_ne_zero
      ((hasDerivAt_circleMap 0 3 θ).unique h1)
  have harea : signedArea v (exp (r * I)) ≠ 0 := fun h0 => by
    obtain ⟨c, hc⟩ := exists_smul_of_signedArea_eq_zero hv h0
    rw [hc, map_smul, hNv, smul_zero] at hNu
    exact lt_irrefl _ hNu
  rw [show curveVelocity (fun φ => Φ (χ (circleMap 0 3 φ))) θ = _ from
      curveVelocity_comp (g := fun φ => χ (circleMap 0 3 φ)) (hθ ▸ hΦ) hcm,
    ← curveVelocity_congr (f := fun τ' => Φ (rayPoint w r τ')) (by
      filter_upwards [hb, (continuous_rayPoint w r).continuousAt.preimage_mem_nhds
        (hW.mem_nhds hτW)] with τ' h1 h2 using h1 h2),
    show curveVelocity (fun τ' => Φ (rayPoint w r τ')) τ = _ from
      curveVelocity_comp (g := fun τ' => rayPoint w r τ') hΦ hray', hθ]
  exact signedArea_linearMap_ne_zero (hd z hτW) harea

end FloerAnalysis.BP

end
