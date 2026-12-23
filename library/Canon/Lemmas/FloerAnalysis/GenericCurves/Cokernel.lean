/-
The linearised equation of a disc and the motions of the circles near flat crossings together are
onto.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.ConstantFunctional
import Canon.Lemmas.FloerAnalysis.GenericCurves.MovingFunctional
import Canon.Lemmas.FloerAnalysis.GenericCurves.PuncturedCokernel
import Canon.Lemmas.FloerAnalysis.GenericCurves.StrandFrame

/-!
# No functional annihilates the linearised equation and all motions

A functional on `L^p` of the strip that annihilates the linearised equation of a disc and the
motions of the circles near the flat crossings vanishes on the fields along each strand near the
first end.  These fields span all fields there, so the functional vanishes there, and by unique
continuation it is zero.

## Main results

* `FloerAnalysis.GenericCurves.eq_zero_of_tests`: unique continuation for the functional.
* `FloerAnalysis.GenericCurves.eq_zero_of_motions`: the functional is zero.
-/

open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis.TR Complex SymmetricProductSpace
open FloerAnalysis.NICE (planePoint)
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FloerAnalysis.GenericCurves

section General

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {Tα Tβ : Set X} {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, X)} {ξ : StripSections d p}

/-- A functional that kills the linearised equation of a disc at the sections that vanish near a
point, and all tests near the end at `x`, is zero. -/
theorem eq_zero_of_tests (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) (hξ : IsSectionOf Φ ρ ξ u) {q₀ : ℝ × ℝ}
    {l : Lp (Fin d → ℂ) p (volume.restrict strip) →L[ℝ] ℝ}
    (hl : ∀ η : StripSections d p, (∀ᶠ q in 𝓝[strip] q₀, CR.rep η q = 0) →
      l (linearisation Φ (complexStructurePath X) ξ η) = 0) {T : ℝ}
    (hT : ∀ f : ℝ × ℝ → Fin d → ℂ, Continuous f → HasCompactSupport f →
      tsupport f ⊆ openStrip ∩ {q | q.2 < T} →
      ∀ hm : MemLp f p (volume.restrict strip), l (hm.toLp f) = 0) : l = 0 := by
  have hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath X) :=
    ComplexStructurePath.isAlmostComplexPath_smul_I
  have hcoeff := FloerTheory.BorderedUniqueness.isSmoothStripCoeff_chart h
    (P := EuclideanSpace ℝ (Fin 0)) hJ
  obtain ⟨hξs, hξ0⟩ := NICE.section_smooth_and_decay h hsm hends hξ
  have hξ1 : ContDiffOn ℝ 1 (CR.rep ξ) strip := hξs.of_le (by simp)
  have hso : openStrip ⊆ strip := fun q hq => ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩
  set ζ : ℝ × ℝ → Fin d → ℂ := fun q => fderivWithin ℝ (CR.rep ξ) strip q (0, 1) with hζ
  have hζc : ContinuousOn ζ strip :=
    (hξ1.continuousOn_fderivWithin TR.uniqueDiffOn_strip le_rfl).clm_apply continuousOn_const
  set z : EuclideanSpace ℝ (Fin 0) × StripSections d p := (0, ξ)
  have hz : z ∈ TR.stripDomain univ ρ := ⟨mem_univ _, hξ.1⟩
  obtain ⟨-, hB, -, -⟩ := hcoeff.linCoeff_props hp hp' hz hζc hξ0
  have ha : ContDiffOn ℝ 1 (fun q => GLUB.chartA Φ (complexStructurePath X) (q, CR.rep ξ q))
      openStrip :=
    (hcoeff.contDiffOn_lead.comp (contDiffOn_id.prodMk
      ((contDiffOn_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk (hξs.mono hso)))
      fun q hq => ⟨hso hq, mem_univ _, hξ.mem_ball q⟩).of_le (by simp)
  refine eq_zero_of_punctured_cokernel (q₀ := q₀) hp.le hp' ha ?_ (hB.mono hso) ?_ hT
  · intro q hq w
    have hqV : (q, CR.rep ξ q) ∈ V := h.subset_source ⟨hso hq, hξ.mem_ball q⟩
    have hinv := h.isInvertible _ hqV
    simp only [GLUB.chartA, ContinuousLinearMap.comp_apply, hinv.self_apply_inverse]
    rw [show GLUB.flatPath (complexStructurePath X) q.1 (Φ (q, CR.rep ξ q))
        (GLUB.flatPath (complexStructurePath X) q.1 (Φ (q, CR.rep ξ q))
          (GLUB.fibreDeriv Φ (q, CR.rep ξ q) w)) = -GLUB.fibreDeriv Φ (q, CR.rep ξ q) w from
      hJ.1 q.1 (hso hq).1 _ _, map_neg, hinv.inverse_apply_self]
  · intro σ hσ hσc hσs hm
    have hzero : ∀ q ∉ tsupport σ, σ =ᶠ[𝓝 q] fun _ => 0 := fun q hq =>
      notMem_tsupport_iff_eventuallyEq.1 hq
    obtain ⟨T', hT'⟩ := hσc.isCompact.isBounded.subset_closedBall 0
    have hedge : ∀ q ∉ openStrip, σ q ∈ CR.realSubspace d := fun q hq => by
      rw [(hzero q fun h => hq (hσs h).1).eq_of_nhds]
      exact zero_mem _
    have hσT : ∀ q ∈ strip, T' + 1 ≤ |q.2| → σ q = 0 := fun q _ hqT =>
      (hzero q fun h => by
        have h1 := (norm_snd_le q).trans (mem_closedBall_zero_iff.1 (hT' h))
        rw [Real.norm_eq_abs] at h1
        linarith).eq_of_nhds
    obtain ⟨hm', hlm⟩ := apply_linearExpr_eq_zero h hp hp' hsm hends hξ hl hσ.contDiffOn hσT
      (fun t => ⟨hedge _ fun h => lt_irrefl _ h.1.1, hedge _ fun h => lt_irrefl _ h.1.2⟩)
      (nhdsWithin_le_nhds (hzero q₀ fun h => (hσs h).2 rfl))
    refine Eq.trans (congrArg l (MemLp.toLp_congr hm hm' ?_)) hlm
    have hint : interior strip = openStrip := by
      rw [strip, interior_prod_eq, interior_univ, interior_Icc, openStrip]
    have hae : ∀ᵐ q ∂(volume.restrict strip), q ∈ openStrip := by
      rw [← restrict_interior_strip, ← hint]
      exact ae_restrict_mem isOpen_interior.measurableSet
    filter_upwards [hae] with q hq
    have h1 := NICE.linZero_chart_apply h hJ hξ ζ hq (σ q)
    have hζq : ζ q = fderiv ℝ (CR.rep ξ) q (0, 1) := by
      rw [hζ]
      simp only [fderivWithin_of_mem_nhds (mem_of_superset (isOpen_openStrip.mem_nhds hq) hso)]
    rw [hζq] at h1
    rw [linearExpr, add_assoc (_ + _)]
    exact congrArg₂ HAdd.hAdd rfl h1

end General

/-- A field of linear maps applied to a function with support in an open set where it is
continuous. -/
private lemma continuous_clm_apply_of_tsupport {α E F : Type*} [TopologicalSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Set α}
    (hO : IsOpen O) {B : α → E →L[ℝ] F} (hB : ContinuousOn B O) {f : α → E} (hf : Continuous f)
    (hs : tsupport f ⊆ O) : Continuous fun z => B z (f z) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ tsupport f
  · exact (hB.continuousAt (hO.mem_nhds (hs hz))).clm_apply hf.continuousAt
  · refine continuousAt_const.congr (f := fun _ => (0 : F)) ?_
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hz] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, map_zero]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {d : ℕ} {a b : Fin d → Circle → S} {φ : OpenPartialHomeomorph S ℂ}

/-- A functional that kills everything along the strands of a disc near its end at `x` kills all
tests near this end. -/
theorem exists_tests_eq_zero (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hφ : IsFlat a b φ) {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u)
    {l : Lp (Fin d → ℂ) p (volume.restrict strip) →L[ℝ] ℝ}
    (hl : ∀ c ∈ points x, ∃ T : ℝ, ∀ f : ℂ → ℂ, Continuous f → HasCompactSupport f →
      tsupport f ⊆ {ζ | ζ.im < T} → ∀ hm : MemLp (fun q => strandField Ψ
        (fun q z => moveIn φ (φ c) (7 / 8) z (stripForm u q)) q (f (planePoint q))) p
          (volume.restrict strip), l (hm.toLp _) = 0) :
    ∃ T : ℝ, ∀ f : ℝ × ℝ → Fin d → ℂ, Continuous f → HasCompactSupport f →
      tsupport f ⊆ openStrip ∩ {q | q.2 < T} →
      ∀ hm : MemLp f p (volume.restrict strip), l (hm.toLp f) = 0 := by
  obtain ⟨f, hf, hfx⟩ := hx.1
  have hfp : ∀ k, f k ∈ points x := fun k => by
    rw [← hfx]
    exact mem_points_mk.2 ⟨k, rfl⟩
  have hcr : ∀ k, f k ∈ crossings a b := fun k => mem_crossings_of_mem_points hx (hfp k)
  have hinj : Function.Injective f := fun j k hjk => by
    by_contra hne
    exact disjoint_left.1 (ha.disjoint hne) (hf j) (hjk ▸ hf k)
  choose T hT using fun k => hl (f k) (hfp k)
  choose T' hT' using fun k => (exists_subset_strandSet (q₀ := (2, 0))
    (hφ.closedBall_subset _ (hcr k)) hu).1 (hφ.mem_lonePoint ha hx (hfp k)).1
  obtain ⟨T₀, hT₀⟩ := (finite_range fun k => min (T k) (T' k)).bddBelow
  have hTk : ∀ k, T₀ ≤ T k ∧ T₀ ≤ T' k := fun k => le_min_iff.1 (hT₀ (mem_range_self k))
  have hlone : ∀ q ∈ strip, q.2 < T₀ → ∀ k, planePoint q ∈ strandSet u φ (φ (f k)) (2, 0) :=
    fun q _ hqT k => hT' k (by
      have h1 : (planePoint q).im = q.2 := by simp
      exact (h1.trans_lt (hqT.trans_le (hTk k).2)))
  set O : Set (ℝ × ℝ) := openStrip ∩ {q | q.2 < T₀} with hO
  have hOo : IsOpen O := isOpen_openStrip.inter (isOpen_Iio.preimage continuous_snd)
  have hOs : O ⊆ strip := fun q hq => ⟨Ioo_subset_Icc_self hq.1.1, mem_univ _⟩
  have hfield : ∀ k, ContinuousOn (strandField Ψ
      (fun q z => moveIn φ (φ (f k)) (7 / 8) z (stripForm u q))) O := fun k =>
    ((isStrand_moveIn ha hb hφ (hcr k) hu hhol hsm (2, 0)).contDiffOn_strandField h
      hξ).continuousOn.mono fun q hq => ⟨hOs hq, hlone q (hOs hq) hq.2 k⟩
  set N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    ∑ k, (strandField Ψ (fun q z => moveIn φ (φ (f k)) (7 / 8) z (stripForm u q)) q).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) k) with hN
  have hNi : ∀ q ∈ O, (N q).IsInvertible := fun q hq =>
    isInvertible_sum_strandField hφ hcr hinj h hξ (hOs hq) fun k =>
      stripForm_mem_of_mem_strandSet (hOs hq) (hlone q (hOs hq) hq.2 k)
  have hNc : ContinuousOn (fun q => (N q).inverse) O := fun q hq => by
    have h1 : ContinuousOn N O := continuousOn_finsetSum _ fun k _ =>
      (hfield k).clm_comp continuousOn_const
    exact ((hNi q hq).contDiffAt_map_inverse (n := 0)).continuousAt.comp_continuousWithinAt
      (h1 q hq)
  refine ⟨T₀, fun g hg hgc hgs hm => ?_⟩
  -- the coefficients of the test in the frame
  set v : ℝ × ℝ → Fin d → ℂ := fun q => (N q).inverse (g q) with hv
  have hvc : Continuous v := continuous_clm_apply_of_tsupport hOo hNc hg hgs
  have hv0 : ∀ q ∉ tsupport g, v q = 0 := fun q hq => by
    rw [hv]
    simp only [image_eq_zero_of_notMem_tsupport hq, map_zero]
  have hvs : ∀ k, tsupport (fun q => v q k) ⊆ tsupport g := fun k =>
    closure_minimal
      (fun q hq => by_contra fun h => Function.mem_support.1 hq (by rw [hv0 q h]; rfl))
      (isClosed_tsupport g)
  have hsum : ∀ q, g q = ∑ k, strandField Ψ
      (fun q z => moveIn φ (φ (f k)) (7 / 8) z (stripForm u q)) q (v q k) := fun q => by
    have h1 : N q (v q) = ∑ k, strandField Ψ
        (fun q z => moveIn φ (φ (f k)) (7 / 8) z (stripForm u q)) q (v q k) := by
      simp only [hN, sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    rw [← h1]
    by_cases hq : q ∈ tsupport g
    · exact ((hNi q (hgs hq)).self_apply_inverse _).symm
    · rw [hv0 q hq, map_zero, image_eq_zero_of_notMem_tsupport hq]
  have hmk : ∀ k, MemLp (fun q => strandField Ψ
      (fun q z => moveIn φ (φ (f k)) (7 / 8) z (stripForm u q)) q (v q k)) p
        (volume.restrict strip) := fun k => by
    have h1 : Continuous fun q => strandField Ψ
        (fun q z => moveIn φ (φ (f k)) (7 / 8) z (stripForm u q)) q (v q k) :=
      continuous_clm_apply_of_tsupport hOo (hfield k) ((continuous_apply k).comp hvc)
        ((hvs k).trans hgs)
    refine (h1.memLp_of_hasCompactSupport (HasCompactSupport.intro hgc fun q hq => ?_)).restrict _
    rw [hv0 q hq, Pi.zero_apply, map_zero]
  have hlk : ∀ k, l ((hmk k).toLp _) = 0 := fun k => by
    have hre : Continuous fun ζ : ℂ => (ζ.re, ζ.im) := continuous_re.prodMk continuous_im
    have he : ∀ q : ℝ × ℝ, ((planePoint q).re, (planePoint q).im) = q := fun q => by simp
    have h1 := hT k (fun ζ => v (ζ.re, ζ.im) k) ((continuous_apply k).comp (hvc.comp hre))
      ((HasCompactSupport.intro (f := fun q => v q k) hgc fun q hq => by
        rw [hv0 q hq, Pi.zero_apply]).comp_homeomorph Complex.equivRealProdCLM.toHomeomorph)
      (fun ζ hζ => by
        have h2 : (ζ.re, ζ.im) ∈ tsupport g := closure_minimal
          (t := (fun ζ : ℂ => (ζ.re, ζ.im)) ⁻¹' tsupport g) (fun ζ hζ => by_contra fun h =>
            Function.mem_support.1 hζ (by rw [hv0 _ h, Pi.zero_apply]))
          ((isClosed_tsupport g).preimage hre) hζ
        exact (hgs h2).2.trans_le (hTk k).1)
    simp only [he] at h1
    exact h1 (hmk k)
  have htot : hm.toLp g = ∑ k, (hmk k).toLp _ := by
    refine Lp.ext (hm.coeFn_toLp.trans ?_)
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun k => (hmk k).toLp _,
      eventually_all.2 fun k => (hmk k).coeFn_toLp] with q hq hq'
    rw [hq, hsum q, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => (hq' k).symm
  rw [htot, map_sum]
  exact Finset.sum_eq_zero fun k _ => hlk k

/-- **No cokernel.**  A functional that kills the linearised equation of a disc and all motions of
the circles `a` near the flat crossings is zero.  With a point `q₀` of the open strip only sections
that vanish near `q₀` are used; a point outside the strip gives the statement for all sections. -/
theorem eq_zero_of_motions (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hφ : IsFlat a b φ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {x y : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u) {q₀ : ℝ × ℝ}
    (hq₀ : q₀ ∉ strip ∨
      q₀ ∈ openStrip ∧ ∀ c ∈ points x, ∃ q ∈ strip, c ∉ points (stripForm u q))
    {l : Lp (Fin d → ℂ) p (volume.restrict strip) →L[ℝ] ℝ}
    (hl : ∀ η : StripSections d p, (∀ᶠ q in 𝓝[strip] q₀, CR.rep η q = 0) →
      l (linearisation Φ (complexStructurePath _) ξ η) = 0)
    (hmotion : ∀ c ∈ crossings a b, ∀ ε : ℤˣ, ∀ᶠ n : ℕ in atTop, ∃ σ : ℝ × ℝ → Fin d → ℂ,
      ContDiffOn ℝ ∞ σ strip ∧ (∃ T, ∀ q ∈ strip, T ≤ |q.2| → σ q = 0) ∧
      (∀ᶠ q in 𝓝[strip] q₀, σ q = 0) ∧ (∀ t : ℝ, σ (0, t) = 0) ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ => Ψ ((1, t), SymmetricProductSpace.map
        (shift φ fun z => s * motion (φ c) ε n z) (stripForm u (1, t)))) (σ (1, t)) 0) ∧
      ∀ hm : MemLp (linearExpr Φ (complexStructurePath _) (CR.rep ξ) σ) p (volume.restrict strip),
        l (hm.toLp _) = 0) :
    l = 0 := by
  obtain ⟨T, hT⟩ := exists_tests_eq_zero ha hb hφ hx hu hhol hsm h hξ (l := l) fun c hc => by
    by_cases hmove : ∃ q ∈ strip, c ∉ points (stripForm u q)
    · exact exists_eq_zero_of_moving ha hb hφ hp hp' hx hy hu hhol hsm hends h hξ
        (hq₀.imp_right And.left) hl hc hmove (hmotion c (mem_crossings_of_mem_points hx hc))
    · push Not at hmove
      refine exists_eq_zero_of_constant ha hb hφ hp hp' hx hy hu hhol hsm hends h hξ
        (hq₀.resolve_right fun h0 => ?_) hl hc hmove
      obtain ⟨q, hq, hqc⟩ := h0.2 c hc
      exact hqc (hmove q hq)
  exact eq_zero_of_tests h hp hp' hsm hends hξ hl hT

end FloerAnalysis.GenericCurves
