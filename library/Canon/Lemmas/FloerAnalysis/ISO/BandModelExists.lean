/-
A short step has band models with an arbitrarily small third wave.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandModel
import Canon.Lemmas.FloerAnalysis.ISO.Segment

/-!
# Band models of short steps

Near the core of a band every small wave has a graph transverse to given transverse curves.  So
for a short step, whose circles are the cores and the graphs of `r sin`, a third small wave
`η sin (t - φ)` with a general phase makes a band model for every small `η`.

## Main results

* `FloerAnalysis.Isotopy.IsBand.eventually_transverse_wave`: small waves are transverse.
* `FloerAnalysis.Isotopy.exists_isBandModel`: the band models of a short step.
-/

open Set Function Filter Topology Manifold3 HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Isotopy

/-- The small sine with a phase is a wave. -/
theorem wave_phase (η φ t : ℝ) :
    wave (η * Real.cos φ, -(η * Real.sin φ)) t = η * Real.sin (t - φ) := by
  simp [wave, Real.sin_sub]
  ring

/-- A wave is continuous in its coefficients and the angle. -/
theorem continuous_wave : Continuous fun p : (ℝ × ℝ) × ℝ => wave p.1 p.2 := by
  unfold wave
  fun_prop

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- An angle is determined by a point of the core up to the period, so countably many points are
met at countably many angles. -/
theorem IsBand.countable_preimage_core {G : ℝ × ℝ → S} (hG : IsBand G) {P : Set S}
    (hP : P.Countable) : {t : ℝ | G (t, 0) ∈ P}.Countable := by
  have h : {t : ℝ | G (t, 0) ∈ P} = ⋃ x ∈ P, {t : ℝ | G (t, 0) = x} := by
    ext t; simp
  rw [h]
  refine hP.biUnion fun x _ => ?_
  rcases eq_empty_or_nonempty {t : ℝ | G (t, 0) = x} with he | ⟨t₀, ht₀⟩
  · simp [he]
  · refine (countable_range fun k : ℤ => t₀ + k * (2 * π)).mono fun t ht => ?_
    obtain ⟨-, k, hk⟩ := hG.injective (t, 0) (t₀, 0) (by simp) (by simp)
      ((show G (t, 0) = x from ht).trans (show G (t₀, 0) = x from ht₀).symm)
    exact ⟨k, by simp only at hk ⊢; linarith⟩

variable [T2Space S]

/-- **Small waves are transverse** to a periodic curve that is transverse to the core. -/
theorem IsBand.eventually_transverse_wave {G : ℝ × ℝ → S} (hG : IsBand G) {α : ℝ → S}
    (hα : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ α) (hαp : Periodic α (2 * π))
    (h : ∀ σ θ, α σ = G (θ, 0) →
      signedArea (curveVelocity α σ) (curveVelocity (fun t => G (t, 0)) θ) ≠ 0) :
    ∀ᶠ u in 𝓝 (0 : ℝ × ℝ), ∀ σ θ, α σ = G (θ, wave u θ) →
      signedArea (curveVelocity α σ) (curveVelocity (fun t => G (t, wave u t)) θ) ≠ 0 := by
  have key : ∀ᶠ u in 𝓝 (0 : ℝ × ℝ), ∀ p ∈ Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π),
      α p.1 = G (p.2, wave u p.2) →
        signedArea (curveVelocity α p.1) (curveVelocity (fun t => G (t, wave u t)) p.2) ≠ 0 := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      (P := fun u (p : ℝ × ℝ) => α p.1 = G (p.2, wave u p.2) →
        signedArea (curveVelocity α p.1) (curveVelocity (fun t => G (t, wave u t)) p.2) ≠ 0)
      fun ⟨σ₀, θ₀⟩ _ => ?_
    have hw : Continuous fun p : (ℝ × ℝ) × ℝ × ℝ => wave p.1 p.2.2 :=
      continuous_wave.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    have hw0 : wave (0 : ℝ × ℝ) θ₀ = 0 := by simp [wave]
    by_cases he : α σ₀ = G (θ₀, 0)
    · obtain ⟨Q, hQ, hQσ, hev, -⟩ := hG.exists_lift (g := fun _ => (0 : ℝ)) (fun _ => rfl) hα
        (q := (θ₀, 0)) (by simp) he.symm
      set v := deriv Q σ₀
      have hv : v.2 ≠ 0 := fun hv0 => h σ₀ θ₀ he (by
        rw [hG.curveVelocity_eq (hQ.differentiableAt (by simp)).hasDerivAt hev,
          hG.curveVelocity_eq (γ := fun t => G (t, 0)) (q := fun t => (t, 0))
            ((hasDerivAt_id θ₀).prodMk (hasDerivAt_const θ₀ (0 : ℝ))) EventuallyEq.rfl, hQσ,
          signedArea_map]
        simp [hv0, v])
      have hev1 : ∀ᶠ σ in 𝓝 σ₀, α σ = G (Q σ) ∧ α =ᶠ[𝓝 σ] G ∘ Q ∧ DifferentiableAt ℝ Q σ := by
        filter_upwards [hev, hev.eventuallyEq_nhds,
          (hQ.of_le (show ((1 : ℕ) : WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top)).eventually
            (by simp)] with σ h1 h2 h3
        exact ⟨h1, h2, h3.differentiableAt (by simp)⟩
      have hdQ : ContinuousAt (deriv Q) σ₀ := by
        have := (hQ.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
          (continuousAt_const (y := (1 : ℝ)))
        exact this
      have hc1 : ContinuousAt (fun p : (ℝ × ℝ) × ℝ × ℝ => Q p.2.1) (0, (σ₀, θ₀)) :=
        ContinuousAt.comp (g := Q) (f := fun p : (ℝ × ℝ) × ℝ × ℝ => p.2.1) hQ.continuousAt
          (continuous_fst.comp continuous_snd).continuousAt
      have hc2 : ContinuousAt (fun p : (ℝ × ℝ) × ℝ × ℝ => deriv Q p.2.1) (0, (σ₀, θ₀)) :=
        ContinuousAt.comp (g := deriv Q) (f := fun p : (ℝ × ℝ) × ℝ × ℝ => p.2.1) hdQ
          (continuous_fst.comp continuous_snd).continuousAt
      have hrot : Continuous fun p : (ℝ × ℝ) × ℝ × ℝ => wave (-p.1.2, p.1.1) p.2.2 :=
        continuous_wave.comp (((continuous_snd.comp continuous_fst).neg.prodMk
          (continuous_fst.comp continuous_fst)).prodMk (continuous_snd.comp continuous_snd))
      have e1 : ∀ᶠ p : (ℝ × ℝ) × ℝ × ℝ in 𝓝 (0, (σ₀, θ₀)), |(Q p.2.1).2| < 1 :=
        (continuous_abs.continuousAt.comp (continuous_snd.continuousAt.comp hc1)).eventually_lt
          continuousAt_const (by simp [hQσ])
      have e2 : ∀ᶠ p : (ℝ × ℝ) × ℝ × ℝ in 𝓝 (0, (σ₀, θ₀)), |wave p.1 p.2.2| < 1 :=
        (continuous_abs.comp hw).continuousAt.eventually_lt continuousAt_const (by simp [hw0])
      have e3 : ∀ᶠ p : (ℝ × ℝ) × ℝ × ℝ in 𝓝 (0, (σ₀, θ₀)), |(Q p.2.1).1 - p.2.2| < 2 * π :=
        (continuous_abs.continuousAt.comp ((continuous_fst.continuousAt.comp hc1).sub
          (continuous_snd.comp continuous_snd).continuousAt)).eventually_lt continuousAt_const
          (by simp [hQσ, Real.pi_pos])
      have e4 : ∀ᶠ p : (ℝ × ℝ) × ℝ × ℝ in 𝓝 (0, (σ₀, θ₀)),
          (deriv Q p.2.1).1 * wave (-p.1.2, p.1.1) p.2.2 - (deriv Q p.2.1).2 * 1 ≠ 0 :=
        (((continuous_fst.continuousAt.comp hc2).mul hrot.continuousAt).sub
          ((continuous_snd.continuousAt.comp hc2).mul continuousAt_const)).eventually_ne
          (by simpa [wave, v] using hv)
      filter_upwards [e1, e2, e3, e4, (continuous_fst.comp continuous_snd).continuousAt.eventually
        hev1] with ⟨u, σ, θ⟩ h1 h2 h3 h4 h5 hmeet
      obtain ⟨h5a, h5b, h5c⟩ := h5
      have hQe : Q σ = (θ, wave u θ) := hG.eq_of_abs_lt h1 h2 (h5a.symm.trans hmeet) h3
      exact hG.signedArea_curveVelocity_ne_zero h5c.hasDerivAt
        ((hasDerivAt_id θ).prodMk (hasDerivAt_wave u θ)) h5b EventuallyEq.rfl hQe h1 h4
    · have hne : ∀ᶠ p : (ℝ × ℝ) × ℝ × ℝ in 𝓝 (0, (σ₀, θ₀)), α p.2.1 ≠ G (p.2.2, wave p.1 p.2.2) :=
        (isOpen_ne_fun (hα.continuous.comp (continuous_fst.comp continuous_snd))
          (hG.contMDiff.continuous.comp ((continuous_snd.comp continuous_snd).prodMk hw))).mem_nhds
          (by simpa [hw0] using he)
      filter_upwards [hne] with p hp hmeet
      exact absurd hmeet hp
  filter_upwards [key] with u hu σ θ hmeet
  set g : ℝ → S := fun t => G (t, wave u t) with hg
  have hgs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ g :=
    hG.contMDiff.comp (contDiff_id.prodMk (contDiff_wave u)).contMDiff
  have hgp : Periodic g (2 * π) := fun t => by simp only [hg, periodic_wave u t, hG.periodic]
  obtain ⟨σ', hσ', eσ⟩ := (show Periodic (fun t => (α t, curveVelocity α t)) (2 * π) from
    fun t => by simp only [hαp t, periodic_curveVelocity hα hαp t]).exists_mem_Ico₀
      Real.two_pi_pos σ
  obtain ⟨θ', hθ', eθ⟩ := (show Periodic (fun t => (g t, curveVelocity g t)) (2 * π) from
    fun t => by simp only [hgp t, periodic_curveVelocity hgs hgp t]).exists_mem_Ico₀
      Real.two_pi_pos θ
  simp only [Prod.mk.injEq] at eσ eθ
  rw [eσ.2, eθ.2]
  exact hu (σ', θ') ⟨Ico_subset_Icc_self hσ', Ico_subset_Icc_self hθ'⟩
    (eσ.1.symm.trans (hmeet.trans eθ.1))

omit [T2Space S] in
/-- Near zero a small wave meets the graph of another wave off a closed set that misses its
zeros on the core. -/
theorem IsBand.eventually_notMem_of_wave_eq {G : ℝ × ℝ → S} (hG : IsBand G) {A : Set S}
    (hA : IsClosed A) {v : ℝ × ℝ} (h : ∀ t, wave v t = 0 → G (t, 0) ∉ A) :
    ∀ᶠ u in 𝓝 (0 : ℝ × ℝ), ∀ t, wave v t = wave u t → G (t, wave v t) ∉ A := by
  have key : ∀ᶠ u in 𝓝 (0 : ℝ × ℝ), ∀ t ∈ Icc (0 : ℝ) (2 * π), wave v t = wave u t →
      G (t, wave v t) ∉ A := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun u t => wave v t = wave u t → G (t, wave v t) ∉ A) fun t₀ _ => ?_
    have hv : Continuous fun p : (ℝ × ℝ) × ℝ => wave v p.2 :=
      (contDiff_wave v).continuous.comp continuous_snd
    by_cases h0 : wave v t₀ = 0
    · have hmem : ∀ᶠ p : (ℝ × ℝ) × ℝ in 𝓝 (0, t₀), G (p.2, wave v p.2) ∈ Aᶜ :=
        (hA.isOpen_compl.preimage (hG.contMDiff.continuous.comp
          (continuous_snd.prodMk hv))).mem_nhds (by simpa [h0] using h t₀ h0)
      filter_upwards [hmem] with p hp _
      exact hp
    · filter_upwards [(isOpen_ne_fun hv continuous_wave).mem_nhds
        (show (0, t₀) ∈ {p : (ℝ × ℝ) × ℝ | wave v p.2 ≠ wave p.1 p.2} by
          simpa [wave] using h0)] with p hp he
      exact absurd he hp
  filter_upwards [key] with u hu t he
  obtain ⟨t', ht', e⟩ := (show Periodic (fun s => (wave v s, wave u s, G (s, wave v s))) (2 * π)
    from fun s => by simp only [periodic_wave _ s, hG.periodic]).exists_mem_Ico₀ Real.two_pi_pos t
  simp only [Prod.mk.injEq] at e
  rw [e.2.2]
  exact hu t' (Ico_subset_Icc_self ht') (e.1.symm.trans (he.trans e.2.1))

variable {D : PointedDiagram}

/-- A diagram family is one when given by other smooth circles with the same point sets. -/
theorem IsDiagramFamily.of_range_eq {c b : Fin D.d → Circle → D.Surface}
    (hc : IsDiagramFamily D c) (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (h : ∀ i, range (b i) = range (c i)) : IsDiagramFamily D b := by
  have hu : circleSet b = circleSet c := iUnion_congr h
  refine ⟨hb, fun i j hij => ?_, fun k => by rw [hu]; exact hc.w_notMem k, fun p hp => ?_⟩
  · show Disjoint (range (b i)) (range (b j))
    rw [h, h]; exact hc.disjoint hij
  · rw [hu] at hp ⊢
    exact hc.component p hp

/-- A witness depends on the point sets of the circles only. -/
theorem IsCircleWitness.of_range_eq {S : Type*} [TopologicalSpace S] {b Q : Set S} {n m : ℕ}
    {a : Fin n → Circle → S} {c c' : Fin m → Circle → S} (h : IsCircleWitness b Q a c)
    (hc : ∀ i, range (c' i) = range (c i)) : IsCircleWitness b Q a c' := by
  obtain ⟨hd, F, G, hF, hG, hw⟩ := h
  exact ⟨by rwa [show circleSet c' = circleSet c from iUnion_congr hc], F, G, hF,
    hG.trans (congrArg range (funext hc)).symm, hw⟩

/-- **Band models of a short step.**  If `c` and `c'` are the cores and the graphs of `r sin` in
bands, meeting off the lower circles, then for a general phase `φ` every small `η` gives a band
model with the third wave `η sin (t - φ)`. -/
theorem exists_isBandModel {z Q : Set D.Surface} {c c' : Fin D.d → Circle → D.Surface}
    (hc : IsDiagramFamily D c) (hc' : IsDiagramFamily D c')
    (hx : CurveFamily.Crosses D.lower c) (hx' : CurveFamily.Crosses D.lower c')
    {G : Fin D.d → ℝ × ℝ → D.Surface} (hQ : Q.Finite)
    (hwit : IsCircleWitness (range D.w) Q D.lower c)
    (hG : IsBandFamily (range D.w ∪ z ∪ Q) G)
    (h0 : ∀ i, range (c i) = range fun t => G i (t, 0)) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (h1 : ∀ i, range (c' i) = range fun t => G i (t, r * Real.sin t))
    (hoff : ∀ i t, Real.sin t = 0 → G i (t, 0) ∉ circleSet D.lower) :
    ∃ φ η₀ : ℝ, 0 < η₀ ∧ Real.sin φ ≠ 0 ∧ ∀ η ∈ Ioo 0 η₀,
      IsBandModel D z Q G ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))] := by
  classical
  have hlow : IsCircleSystem (∅ : Set D.Surface) fun i => D.lower i ∘ Circle.exp :=
    isCircleSystem_comp_exp D.lower_isSmoothEmbedding D.lower_disjoint fun i => disjoint_empty _
  have hA : IsClosed (circleSet D.lower) :=
    isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).1
  have hz : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 := by simp
  have hv : |((r, 0) : ℝ × ℝ).1| + |((r, 0) : ℝ × ℝ).2| < 1 := by simp [abs_of_pos hr, hr1]
  have hcross : ∀ {u : ℝ × ℝ}, |u.1| + |u.2| < 1 →
      IsTransverse (fun i => D.lower i ∘ Circle.exp) (waveGraph G u) →
      CurveFamily.Crosses D.lower (bandCurve G u) := fun {u} hu h j i s t hst => by
    have := h.velocity_circleDescent hlow (hG.isCircleSystem_waveGraph hu) j i s t
    rw [Manifold.circleDescent_comp_exp] at this
    exact this hst
  have hsame : ∀ {u : ℝ × ℝ} {e : Fin D.d → Circle → D.Surface}, |u.1| + |u.2| < 1 →
      IsDiagramFamily D e → CurveFamily.Crosses D.lower e →
      (∀ i, range (e i) = range fun t => G i (t, wave u t)) →
      IsTransverse (fun i => D.lower i ∘ Circle.exp) (waveGraph G u) := fun {u e} hu he hxe hre =>
    (isTransverse_comp_exp D.lower_isSmoothEmbedding he.isSmoothEmbedding hxe).of_range_eq
      (isCircleSystem_comp_exp he.isSmoothEmbedding he.disjoint (K := ∅) fun i => disjoint_empty _)
      (hG.isCircleSystem_waveGraph hu) fun i => ⟨i, by
        rw [Circle.exp_surjective.range_comp, hre]
        rfl⟩
  have hT0 : IsTransverse (fun i => D.lower i ∘ Circle.exp) (waveGraph G 0) :=
    hsame hz hc hx fun i => by simp [h0, wave]
  have hT1 : IsTransverse (fun i => D.lower i ∘ Circle.exp) (waveGraph G (r, 0)) :=
    hsame hv hc' hx' fun i => by simp [h1, wave]
  have hw0 : waveGraph G 0 = fun i t => G i (t, 0) := by funext i t; simp [waveGraph, wave]
  -- the phase: the two zeros on the core are off the lower circles
  set P : Fin D.d → Set D.Surface := fun j =>
    ⋃ i, (D.lower j ∘ Circle.exp) '' {σ | ∃ θ, D.lower j (Circle.exp σ) = G i (θ, 0)}
  have hP : ∀ j, (P j).Countable := fun j => countable_iUnion fun i =>
    ((hG.isBand i).countable_setOf_mem_graph (g := fun _ => 0) contDiff_const (fun _ => rfl)
      (fun _ => by simp) (hlow.contMDiff j) fun σ θ h => by
        have := hT0 j i σ θ (by rw [hw0]; exact h)
        rwa [hw0] at this).image _
  set B : Set ℝ := ⋃ i, {t | G i (t, 0) ∈ ⋃ j, P j}
  have hB : B.Countable := countable_iUnion fun i =>
    (hG.isBand i).countable_preimage_core (countable_iUnion hP)
  have hZ : {t : ℝ | Real.sin t = 0}.Countable :=
    (countable_range fun k : ℤ => (k : ℝ) * π).mono fun t ht =>
      Real.sin_eq_zero_iff.1 ht
  obtain ⟨φ, hφ⟩ := ((hZ.union (countable_iUnion fun k : ℤ =>
    hB.image fun t => t - k * π)).dense_compl ℝ).nonempty
  simp only [mem_compl_iff, mem_union, mem_ofPred_eq, mem_iUnion, mem_image, not_or, not_exists,
    not_and] at hφ
  have hphase : ∀ i (k : ℤ), G i (φ + k * π, 0) ∉ circleSet D.lower := by
    intro i k hmem
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 hmem
    obtain ⟨σ, rfl⟩ : ∃ σ, Circle.exp σ = s := ⟨_, Circle.exp_arg s⟩
    refine hφ.2 k (φ + k * π) (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨i, σ, ?_, ?_⟩⟩⟩)
      (by ring)
    · exact ⟨_, hs⟩
    · exact hs
  -- small third waves
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ × ℝ), |u.1| + |u.2| < 1 ∧
      IsTransverse (fun i => D.lower i ∘ Circle.exp) (waveGraph G u) ∧
      ∀ i t, wave (r, 0) t = wave u t → G i (t, wave (r, 0) t) ∉ circleSet D.lower := by
    refine ((continuous_fst.abs.add continuous_snd.abs).continuousAt.eventually_lt
      continuousAt_const hz).and (Eventually.and ?_ (eventually_all.2 fun i =>
        (hG.isBand i).eventually_notMem_of_wave_eq hA fun t ht => hoff i t ?_))
    · refine eventually_all.2 fun j => eventually_all.2 fun i => ?_
      refine (hG.isBand i).eventually_transverse_wave (hlow.contMDiff j) (hlow.periodic j)
        fun σ θ h => ?_
      have := hT0 j i σ θ (by rw [hw0]; exact h)
      rwa [hw0] at this
    · simpa [wave, hr.ne'] using ht
  have htend : Tendsto (fun η : ℝ => (η * Real.cos φ, -(η * Real.sin φ))) (𝓝 0) (𝓝 0) := by
    have : Continuous fun η : ℝ => (η * Real.cos φ, -(η * Real.sin φ)) := by fun_prop
    exact this.tendsto' 0 0 (by simp)
  obtain ⟨η₀, hη₀, hη⟩ := Metric.eventually_nhds_iff.1 (htend.eventually hev)
  refine ⟨φ, η₀, hη₀, hφ.1, fun η hη' => ?_⟩
  obtain ⟨husmall, huT, huoff⟩ := hη (show dist η 0 < η₀ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη'.1]; exact hη'.2)
  set u : ℝ × ℝ := (η * Real.cos φ, -(η * Real.sin φ))
  have hcore : ∀ i, range (bandCurve G 0 i) = range (c i) := fun i =>
    (hG.range_bandCurve_zero i).trans (h0 i).symm
  -- a common point of two graphs is off the lower circles
  have hpair : ∀ {v v' : ℝ × ℝ}, |v.1| + |v.2| < 1 → |v'.1| + |v'.2| < 1 →
      (∀ i t, wave v t = wave v' t → G i (t, wave v t) ∉ circleSet D.lower) →
      circleSet D.lower ∩ circleSet (bandCurve G v) ∩ circleSet (bandCurve G v') = ∅ := by
    intro v v' hv hv' hoff'
    refine eq_empty_of_forall_notMem fun x ⟨⟨hx, hxv⟩, hxv'⟩ => ?_
    simp only [circleSet, mem_iUnion, hG.range_bandCurve, mem_range] at hxv hxv'
    obtain ⟨i, s, rfl⟩ := hxv
    obtain ⟨j, t, ht⟩ := hxv'
    obtain ⟨rfl, ⟨k, rfl⟩, he⟩ := hG.exists_eq_of_mem hv hv' ht.symm
    rw [wave_sub] at he
    rw [(periodic_wave v).int_mul k t, (hG.isBand i).periodic_int] at hx
    exact hoff' i t (by linarith) hx
  have h01 : circleSet D.lower ∩ circleSet (bandCurve G 0) ∩
      circleSet (bandCurve G (r, 0)) = ∅ := hpair hz hv fun i t ht => by
    have hs : Real.sin t = 0 := by simpa [wave, hr.ne'] using ht
    simpa [wave] using hoff i t hs
  have h02 : circleSet D.lower ∩ circleSet (bandCurve G 0) ∩ circleSet (bandCurve G u) = ∅ :=
    hpair hz husmall fun i t ht => by
      have hs : Real.sin (t - φ) = 0 := by
        rw [wave_phase] at ht
        simpa [wave, hη'.1.ne'] using ht.symm
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hs
      have := hphase i k
      rw [show φ + k * π = t by linarith] at this
      simpa [wave] using this
  have h12 : circleSet D.lower ∩ circleSet (bandCurve G (r, 0)) ∩
      circleSet (bandCurve G u) = ∅ := hpair hv husmall huoff
  refine ⟨hG, hQ, fun l => ?_, ?_, fun l => ?_, fun l l' hl => ?_,
    hc.of_range_eq (hG.isCircleSystem_waveGraph hz).isSmoothEmbedding_circleDescent hcore,
    hwit.of_range_eq hcore⟩
  · fin_cases l
    · exact hz
    · exact hv
    · exact husmall
  · simpa [u, hr.ne', hη'.1.ne'] using hφ.1
  · fin_cases l
    · exact hcross hz hT0
    · exact hcross hv hT1
    · exact hcross husmall huT
  · fin_cases l <;> fin_cases l'
    all_goals first
      | exact absurd rfl hl
      | exact h01
      | exact h02
      | exact h12
      | (rw [inter_right_comm]; exact h01)
      | (rw [inter_right_comm]; exact h02)
      | (rw [inter_right_comm]; exact h12)

end FloerAnalysis.Isotopy
