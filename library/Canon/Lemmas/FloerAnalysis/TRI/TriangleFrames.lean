/-
Frames along the punctured strip of a triangle.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.DiscCoordinates
import Canon.Lemmas.FloerAnalysis.GLUA.ChartOfCoordinates
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChart
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedMeasure

/-!
# Ingredients of frames with three boundary conditions

A frame along the strip without the origin, whose boundary condition changes at the origin, is
put together from frames on the whole strip: the upper one is made constant near the origin, is
switched there by a linear path of injective maps, and is continued downwards from the time zero.

## Main results

* `FloerAnalysis.exists_switch`: the path that makes a subspace disjoint from the real one real.
* `FloerAnalysis.exists_static_frame`: frames that are static far out.
* `FloerAnalysis.exists_constant_near`, `FloerAnalysis.exists_seam`: the two corrections near the
  origin.
* `FloerAnalysis.exists_switchParameter`: the parameter of the switch.
-/

open Set Filter Metric
open scoped ContDiff Topology
open HeegaardFloer (strip realVectors)

noncomputable section

namespace FloerAnalysis

variable {d : ℕ}

/-- A subspace that meets the real vectors in zero is made real by the end of a path of injective
maps that starts at the identity. -/
theorem exists_switch {Y : Submodule ℝ (Fin d → ℂ)} (hY : Disjoint Y (CR.realSubspace d)) :
    ∃ γ : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ContDiff ℝ ∞ γ ∧
      (∀ τ, Function.Injective (γ τ)) ∧ (∀ v, γ 0 v = v) ∧ ∀ v ∈ Y, γ 1 v ∈ CR.realSubspace d := by
  set im' : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℝ) :=
    LinearMap.pi fun k => Complex.imLm.comp (LinearMap.proj k)
  set re' : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ) := LinearMap.pi fun k =>
    (Complex.ofRealCLM.toLinearMap.comp (Complex.reLm.comp (LinearMap.proj k)))
  have hker : LinearMap.ker (im'.comp Y.subtype) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv => Subtype.ext ?_
    exact Submodule.disjoint_def.1 hY _ v.2 fun k => by simpa [im'] using congrFun hv k
  obtain ⟨g, hg⟩ := (im'.comp Y.subtype).exists_leftInverse_of_injective hker
  set K : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    (re'.comp (Y.subtype.comp (g.comp im'))).toContinuousLinearMap
  set c : ℝ → ℂ := fun τ => Complex.exp (-((Real.pi / 2 * τ : ℝ) * Complex.I))
  have hc : ContDiff ℝ ∞ c :=
    (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      contDiff_const).neg).cexp
  refine ⟨fun τ => c τ • (ContinuousLinearMap.id ℝ (Fin d → ℂ) - τ • K),
    hc.smul (contDiff_const.sub (contDiff_id.smul contDiff_const)), fun τ => ?_,
    fun v => by simp [c], fun v hv k => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h0 : v = τ • K v := by
      have h : v - τ • K v = 0 :=
        (smul_eq_zero.1 (show c τ • (v - τ • K v) = 0 from hv)).resolve_left (Complex.exp_ne_zero _)
      exact sub_eq_zero.1 h
    have him : im' v = 0 := by
      rw [h0, map_smul, show im' (K v) = 0 from funext fun k => by simp [im', re', K], smul_zero]
    rw [h0, show K v = 0 by simp [K, him], smul_zero]
  · have hgv : g (im' v) = ⟨v, hv⟩ := congrArg (fun f : Y →ₗ[ℝ] Y => f ⟨v, hv⟩) hg
    have h1 : c 1 = -Complex.I := by
      simp [c, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    simp [h1, K, re', hgv, Complex.mul_im]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- A linear map is injective on the fixed vectors of another exactly when the pair with the
complement is injective. -/
theorem injective_prod_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : V →L[ℝ] F)
    (P : V →L[ℝ] V) :
    Function.Injective (L.prod (ContinuousLinearMap.id ℝ V - P)) ↔
      ∀ v, P v = v → L v = 0 → v = 0 := by
  rw [injective_iff_map_eq_zero]
  simp only [ContinuousLinearMap.prod_apply, sub_apply, ContinuousLinearMap.id_apply,
    Prod.mk_eq_zero, sub_eq_zero]
  exact forall_congr' fun v => ⟨fun h h1 h2 => h ⟨h2, h1.symm⟩, fun h h1 => h h1.2.symm h1.1⟩

omit [FiniteDimensional ℝ V] in
/-- A weighted mean of two linear maps that carry a set into a subspace does so. -/
theorem mapsTo_mix {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {W : Set V}
    {S : Submodule ℝ F} {A B : V →L[ℝ] F} {a : ℝ} (hA : a ≠ 0 → MapsTo A W S)
    (hB : a ≠ 1 → MapsTo B W S) : MapsTo ⇑(a • A + (1 - a) • B) W S := fun v hv => by
  show a • A v + (1 - a) • B v ∈ S
  refine S.add_mem ?_ ?_
  · rcases eq_or_ne a 0 with h | h
    · simp [h]
    · exact S.smul_mem _ (hA h hv)
  · rcases eq_or_ne a 1 with h | h
    · simp [h]
    · exact S.smul_mem _ (hB h hv)

/-- Injectivity on the fixed vectors at the times of a segment extends to nearby abscissae. -/
theorem exists_injective_nearby {Λ : ℝ × ℝ → V →L[ℝ] (Fin d → ℂ)} {t₀ : ℝ} {P : V →L[ℝ] V}
    (hΛ : Continuous fun s : ℝ => Λ (s, t₀))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, P v = v → Λ (s, t₀) v = 0 → v = 0) :
    ∃ δ > 0, ∀ s ∈ Ioo (-δ) (1 + δ), ∀ v, P v = v → Λ (s, t₀) v = 0 → v = 0 := by
  obtain ⟨δ, hδ, hsub⟩ := GLUA.exists_Ioo_subset
    (ContinuousLinearMap.isOpen_injective.preimage
      (show Continuous fun s : ℝ => (Λ (s, t₀)).prod (ContinuousLinearMap.id ℝ V - P) from
        (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (hΛ.prodMk continuous_const)))
    fun s hs => (injective_prod_iff _ _).2 (h s hs)
  exact ⟨δ, hδ, fun s hs => (injective_prod_iff _ _).1 (hsub hs)⟩

omit [FiniteDimensional ℝ V] in
/-- A smooth frame on the plane, static far out, from a frame at the time `b` of the range of a
field of idempotents that is static far out. -/
theorem exists_static_frame {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {N : ℝ × ℝ → V →L[ℝ] V}
    (hN : ContDiffOn ℝ ∞ N strip) (hid : ∀ p ∈ strip, ∀ v, N p (N p v) = N p v) {R : ℝ}
    (hR : 0 ≤ R) (hclN : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, N (s, GLUA.clampTime R t) = N (s, t))
    {a b : ℝ} {L₀ : ℝ → V →L[ℝ] E} (hL₀ : ContDiff ℝ ∞ L₀)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, N (s, b) v = v → L₀ s v = 0 → v = 0) :
    ∃ U : ℝ × ℝ → V →L[ℝ] E, ContDiff ℝ ∞ U ∧
      (∀ s t t' : ℝ, R + 1 ≤ t → R + 1 ≤ t' → U (s, t) = U (s, t')) ∧
      (∀ s t t' : ℝ, t ≤ -(R + 1) → t' ≤ -(R + 1) → U (s, t) = U (s, t')) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t, GLUA.clampTime R t ∈ Icc a b →
        ∀ v, N (s, t) v = v → U (s, t) v = 0 → v = 0) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t, ∀ (W : Set V) (S : Set E),
        (∀ t' ∈ uIcc (GLUA.clampTime R t) b, MapsTo (N (s, t')) W W) → MapsTo (L₀ s) W S →
        MapsTo (U (s, t)) W S) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t v, U (s, t) v = U (s, t) (N (s, t) v)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t v, (∀ t' ∈ uIcc (GLUA.clampTime R t) b, N (s, t') v = v) →
        U (s, t) v = L₀ s v := by
  have hmem : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ t : ℝ, ((s, t) : ℝ × ℝ) ∈ strip :=
    fun hs t => ⟨hs, mem_univ _⟩
  obtain ⟨A, hA, hAinj, hAmaps, hAfix⟩ := GLUA.exists_frame hN hid (a := a) hL₀ hinj
  obtain ⟨A', hA', hA'e⟩ := TR.exists_extension_strip (hA.clm_comp hN)
  have hval : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t v,
      A' (s, GLUA.clampTime R t) v = A (s, GLUA.clampTime R t) (N (s, t) v) := fun s hs t v => by
    rw [(hA'e _ (hmem hs _)).1]
    show A _ (N (s, GLUA.clampTime R t) v) = _
    rw [hclN s hs]
  refine ⟨fun p => A' (p.1, GLUA.clampTime R p.2),
    hA'.comp (contDiff_fst.prodMk ((GLUA.contDiff_clampTime R).comp contDiff_snd)),
    fun s t t' ht ht' => by
      simp [(GLUA.clampTime_eq hR).2.2.1 ht, (GLUA.clampTime_eq hR).2.2.1 ht'],
    fun s t t' ht ht' => by
      simp [(GLUA.clampTime_eq hR).2.2.2.2 ht, (GLUA.clampTime_eq hR).2.2.2.2 ht'],
    fun s hs t ht v hv h => ?_, fun s hs t W S hW hS v hv => ?_, fun s hs t v => ?_,
    fun s hs t v hv => ?_⟩
  · rw [hval s hs, hv] at h
    exact hAinj s hs _ ht v (by rw [hclN s hs]; exact hv) h
  · show A' (s, GLUA.clampTime R t) v ∈ S
    rw [hval s hs]
    refine hAmaps s _ W S hW hS ?_
    rw [← hclN s hs]
    exact hW _ left_mem_uIcc hv
  · show A' (s, GLUA.clampTime R t) v = A' (s, GLUA.clampTime R t) (N (s, t) v)
    rw [hval s hs, hval s hs, hid _ (hmem hs t)]
  · show A' (s, GLUA.clampTime R t) v = _
    rw [hval s hs, ← hclN s hs, hv _ left_mem_uIcc]
    exact hAfix s _ v hv

/-- A family of maps can be made constant near the origin, keeping it injective on the fixed
vectors of `P` where it is so. -/
theorem exists_constant_near {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : ℝ × ℝ → V →L[ℝ] E} (hU : ContDiff ℝ ∞ U) {P : V →L[ℝ] V}
    (hinj : ∀ v, P v = v → U 0 v = 0 → v = 0) {r : ℝ} (hr : 0 < r) :
    ∃ (U' : ℝ × ℝ → V →L[ℝ] E) (χ : ℝ × ℝ → ℝ) (r₁ : ℝ), 0 < r₁ ∧ r₁ ≤ r ∧ ContDiff ℝ ∞ U' ∧
      (∀ p, U' p = χ p • U 0 + (1 - χ p) • U p) ∧ (∀ p, ‖p‖ ≤ r₁ → χ p = 1) ∧
      (∀ p, r ≤ ‖p‖ → χ p = 0) ∧
      ∀ p v, (U p v = 0 → v = 0) → (‖p‖ < r → P v = v) → U' p v = 0 → v = 0 := by
  have hev : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ∀ c ∈ Icc (0 : ℝ) 1,
      Function.Injective ((c • U 0 + (1 - c) • U p).prod (ContinuousLinearMap.id ℝ V - P)) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun c hc => ?_
    have hcont : Continuous fun q : (ℝ × ℝ) × ℝ =>
        (q.2 • U 0 + (1 - q.2) • U q.1).prod (ContinuousLinearMap.id ℝ V - P) :=
      (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
        (((continuous_snd.smul continuous_const).add ((continuous_const.sub continuous_snd).smul
          (hU.continuous.comp continuous_fst))).prodMk continuous_const)
    refine hcont.continuousAt.preimage_mem_nhds
      (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
    refine (injective_prod_iff _ _).2 fun v hv h => hinj v hv ?_
    have h' : c • U 0 v + (1 - c) • U 0 v = 0 := h
    rwa [← add_smul, add_sub_cancel, one_smul] at h'
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set r₀ := min ρ r
  have hr₀ : 0 < r₀ := lt_min hρ hr
  have hab : r₀ ^ 2 / 4 < r₀ ^ 2 / 2 := by nlinarith
  set χ : ℝ × ℝ → ℝ := fun p => profile (r₀ ^ 2 / 4) (r₀ ^ 2 / 2) (p.1 ^ 2 + p.2 ^ 2)
  have hsupp : ∀ p : ℝ × ℝ, χ p ≠ 0 → ‖p‖ < r₀ := fun p hp => by
    have h : p.1 ^ 2 + p.2 ^ 2 < r₀ ^ 2 / 2 := not_le.1 fun h => hp (profile_of_ge hab h)
    simp only [Prod.norm_def, Real.norm_eq_abs, max_lt_iff]
    exact ⟨abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg p.2]) hr₀.le,
      abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg p.1]) hr₀.le⟩
  have hχs : ContDiff ℝ ∞ χ :=
    (contDiff_profile _ _).comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))
  refine ⟨fun p => χ p • U 0 + (1 - χ p) • U p, χ, r₀ / 4, by positivity,
    by linarith [min_le_right ρ r, hr₀], (hχs.smul contDiff_const).add
      ((contDiff_const.sub hχs).smul hU), fun p => rfl, fun p hp => ?_, fun p hp => ?_,
    fun p v hv hP h => ?_⟩
  · refine profile_of_le hab ?_
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le] at hp
    nlinarith
  · by_contra hc
    linarith [hsupp p hc, min_le_right ρ r]
  · rcases eq_or_ne (χ p) 0 with hc | hc
    · exact hv (by simpa [hc] using h)
    · have hlt := hsupp p hc
      have hI : χ p ∈ Icc (0 : ℝ) 1 := by
        show 1 - Real.smoothTransition _ ∈ Icc (0 : ℝ) 1
        constructor <;> linarith [Real.smoothTransition.nonneg
          ((p.1 ^ 2 + p.2 ^ 2 - r₀ ^ 2 / 4) / (r₀ ^ 2 / 2 - r₀ ^ 2 / 4)),
          Real.smoothTransition.le_one
            ((p.1 ^ 2 + p.2 ^ 2 - r₀ ^ 2 / 4) / (r₀ ^ 2 / 2 - r₀ ^ 2 / 4))]
      exact (injective_prod_iff _ _).1
        (hball (by rw [dist_zero_right]; exact hlt.trans_le (min_le_left _ _)) _ hI) v
        (hP (hlt.trans_le (min_le_right _ _))) h

/-- Two families that agree at time zero on the fixed vectors, where they are injective, have
means injective there at nearby times. -/
theorem exists_seam {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D D' : ℝ × ℝ → V →L[ℝ] E} (hD : Continuous D) (hD' : Continuous D')
    {N : ℝ × ℝ → V →L[ℝ] V} (hN : ContDiffOn ℝ ∞ N strip)
    (heq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, N (s, 0) v = v → D (s, 0) v = D' (s, 0) v)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, N (s, 0) v = v → D' (s, 0) v = 0 → v = 0) :
    ∃ η > 0, ∀ t : ℝ, |t| < η → ∀ s ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1, ∀ v,
      N (s, t) v = v → c • D (s, t) v + (1 - c) • D' (s, t) v = 0 → v = 0 := by
  obtain ⟨N', hN', hN'e⟩ := TR.exists_extension_strip hN
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Function.Injective
      ((q.2 • D (q.1, t) + (1 - q.2) • D' (q.1, t)).prod
        (ContinuousLinearMap.id ℝ V - N' (q.1, t))) := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun q hq => ?_
    have hpt : Continuous fun a : ℝ × ℝ × ℝ => ((a.2.1, a.1) : ℝ × ℝ) := by fun_prop
    have hcont : Continuous fun a : ℝ × ℝ × ℝ =>
        (a.2.2 • D (a.2.1, a.1) + (1 - a.2.2) • D' (a.2.1, a.1)).prod
          (ContinuousLinearMap.id ℝ V - N' (a.2.1, a.1)) :=
      (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
        ((((continuous_snd.comp continuous_snd).smul (hD.comp hpt)).add
          ((continuous_const.sub (continuous_snd.comp continuous_snd)).smul
            (hD'.comp hpt))).prodMk (continuous_const.sub (hN'.continuous.comp hpt)))
    refine hcont.continuousAt.preimage_mem_nhds
      (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
    refine (injective_prod_iff _ _).2 fun v hv h => ?_
    replace hv : N (q.1, 0) v = v := by rw [← (hN'e (q.1, 0) ⟨hq.1, mem_univ _⟩).1]; exact hv
    have h' : q.2 • D (q.1, 0) v + (1 - q.2) • D' (q.1, 0) v = 0 := h
    rw [heq _ hq.1 v hv, ← add_smul, add_sub_cancel, one_smul] at h'
    exact hinj _ hq.1 v hv h'
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨ρ, hρ, fun t ht s hs c hc v hv => (injective_prod_iff _ _).1
    (hball (by rwa [dist_zero_right, Real.norm_eq_abs]) (s, c) ⟨hs, hc⟩) v
    (by rw [(hN'e _ ⟨hs, mem_univ _⟩).1]; exact hv)⟩

/-- The parameter of the switch: the profile of the abscissa below `-η`, zero from `2 η` on, and
a given function `κ` near the origin, which is one on the lower and zero on the upper part of the
left edge. -/
theorem exists_switchParameter {O : Set (ℝ × ℝ)} {κ : ℝ × ℝ → ℝ} (hO : IsOpen O)
    (hOsub : triangleStrip ⊆ O) (hκ : ContDiffOn ℝ ∞ κ O) (hlow : ∀ t < (0 : ℝ), κ (0, t) = 1)
    (hup : ∀ t > (0 : ℝ), κ (0, t) = 0) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    ∃ (τ : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)), IsOpen Ω ∧ triangleStrip ⊆ Ω ∧
      (∀ p : ℝ × ℝ, 2 * η < |p.2| → p ∈ Ω) ∧ ContDiffOn ℝ ∞ τ Ω ∧ (∀ t, τ (1, t) = 0) ∧
      (∀ t < (0 : ℝ), τ (0, t) = 1) ∧ (∀ t > (0 : ℝ), τ (0, t) = 0) ∧
      (∀ s t : ℝ, t ≤ -η → τ (s, t) = profile (1 / 3) (2 / 3) s) ∧
      (∀ s t : ℝ, 2 * η ≤ t → τ (s, t) = 0) ∧
      ∀ p : ℝ × ℝ, ‖p‖ < η / 4 → τ p = κ p := by
  set σ : ℝ → ℝ := profile (1 / 3) (2 / 3)
  set a : ℝ → ℝ := profile (-η) (-(η / 2))
  set c : ℝ → ℝ := profile η (2 * η)
  have hσ₁ : ∀ s ≤ (1 : ℝ) / 3, σ s = 1 := fun s hs => profile_of_le (by norm_num) hs
  have hσ₀ : σ 1 = 0 := profile_of_ge (by norm_num) (by norm_num)
  have ha₁ : ∀ t ≤ -η, a t = 1 := fun t ht => profile_of_le (by linarith) ht
  have ha₀ : ∀ t, -(η / 2) ≤ t → a t = 0 := fun t ht => profile_of_ge (by linarith) ht
  have hc₁ : ∀ t ≤ η, c t = 1 := fun t ht => profile_of_le (by linarith) ht
  have hc₀ : ∀ t, 2 * η ≤ t → c t = 0 := fun t ht => profile_of_ge (by linarith) ht
  set τ : ℝ × ℝ → ℝ := fun p => σ p.1 * (a p.2 + (1 - a p.2) * c p.2 * κ p)
  have hΩ₁ : IsOpen {p : ℝ × ℝ | p.2 < -η ∨ 2 * η < p.2} :=
    (isOpen_lt continuous_snd continuous_const).union (isOpen_lt continuous_const continuous_snd)
  refine ⟨τ, O ∪ {p | p.2 < -η ∨ 2 * η < p.2}, hO.union hΩ₁, fun p hp => Or.inl (hOsub hp),
    fun p hp => Or.inr ?_, ?_, fun t => by simp [τ, hσ₀], fun t ht => ?_, fun t ht => ?_,
    fun s t ht => by simp [τ, σ, ha₁ t ht], fun s t ht => ?_, fun z hz => ?_⟩
  · rcases lt_abs.1 hp with h | h
    · exact Or.inr h
    · exact Or.inl (by linarith)
  · have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 := (contDiff_profile _ _).comp contDiff_fst
    have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => a p.2 := (contDiff_profile _ _).comp contDiff_snd
    have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.2 := (contDiff_profile _ _).comp contDiff_snd
    refine ContDiffOn.union_of_isOpen
      (hs.contDiffOn.mul (ha.contDiffOn.add (((contDiff_const.sub ha).mul hc).contDiffOn.mul
        hκ))) ?_ hO hΩ₁
    refine (hs.mul ha).contDiffOn.congr fun p hp => ?_
    rcases hp with hp | hp
    · simp [τ, ha₁ _ hp.le]
    · simp [τ, hc₀ _ hp.le]
  · simp [τ, hσ₁ 0 (by norm_num), hc₁ t (by linarith), hlow t ht]
  · simp [τ, ha₀ t (by linarith), hup t ht]
  · simp [τ, hc₀ t ht, ha₀ t (by linarith)]
  · simp only [Prod.norm_def, Real.norm_eq_abs, max_lt_iff, abs_lt] at hz
    simp [τ, hσ₁ z.1 (by linarith), ha₀ z.2 (by linarith), hc₁ z.2 (by linarith)]

end FloerAnalysis
