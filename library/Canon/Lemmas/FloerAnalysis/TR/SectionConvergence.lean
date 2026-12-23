/-
Sections of converging discs converge in the Sobolev norm.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.DiscInChart
import Canon.Lemmas.FloerAnalysis.TR.CoefficientContinuity
import Canon.Lemmas.FloerAnalysis.TR.DiagramSetting
import Canon.Lemmas.FloerAnalysis.TR.NearbySections
import Canon.Lemmas.FloerAnalysis.TR.SectionSpace.Decay
import Canon.Lemmas.FloerAnalysis.TR.StripCoeffBridge

/-!
# Sections of converging discs

In a chart family the section of a holomorphic disc is a zero of the strip equation.  If the
paths converge to `J₀` and their discs converge, in the compact-open topology, to a disc `u` of
`J₀` at which the linearisation is Fredholm, then the sections of these discs converge to that of
`u` in the Sobolev norm.

## Main results

* `FloerAnalysis.TR.stripMap_eq_zero_of_isSectionOf`: a section of a disc is a zero.
* `FloerAnalysis.TR.tendsto_section_of_tendsto_disc`: the convergence.
* `FloerAnalysis.TR.eventually_exists_section_mem`: the same as a neighbourhood statement.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis.TR

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- On the open strip a weak derivative in `L^p` of a map of class `C¹` is its derivative. -/
theorem ae_eq_fderiv_of_hasWeakPartial {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {v : ℝ × ℝ} {f g : ℝ × ℝ → V}
    (hf : ContDiffOn ℝ 1 f (interior strip)) (h : HasWeakPartial strip v f g)
    (hg : MemLp g p (volume.restrict strip)) :
    g =ᵐ[volume.restrict strip] fun x => fderiv ℝ f x v := by
  have h' := hasWeakPartial_fderiv (v := v) hf
  have hcont : ContinuousOn (fun x => fderiv ℝ f x v) (interior strip) :=
    (hf.continuousOn_fderiv_of_isOpen isOpen_interior le_rfl).clm_apply continuousOn_const
  have hli : LocallyIntegrableOn (g - fun x => fderiv ℝ f x v) (interior strip) :=
    (locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hg.mono_measure (Measure.restrict_mono interior_subset le_rfl)).locallyIntegrable
        Fact.out)).sub (hcont.locallyIntegrableOn isOpen_interior.measurableSet)
  have key := isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero hli fun w hw hc hs => by
    obtain ⟨h₁, -, he⟩ := h w hw hc hs
    obtain ⟨h₁', -, he'⟩ := h' w hw hc hs
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := strip) fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport fun hm => hx (interior_subset (hs hm))]]
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub h₁ h₁', he, he', sub_self]
  rw [← restrict_interior_strip]
  refine (ae_restrict_iff' isOpen_interior.measurableSet).2 ?_
  filter_upwards [key] with x hx hm
  exact sub_eq_zero.1 (hx hm)

/-- A section whose representative is of class `C¹` inside the strip has the classical jet. -/
theorem jet_ae_eq_of_interior (ξ : StripSections d p) {f : ℝ × ℝ → Fin d → ℂ}
    (hf : ContDiffOn ℝ 1 f (interior strip)) (he : EqOn (CR.rep ξ) f (interior strip)) :
    ∀ᵐ x ∂volume.restrict strip,
      CR.jet ξ x = (f x, fderiv ℝ f x (1, 0), fderiv ℝ f x (0, 1)) := by
  have hval : (fun x => (CR.jet ξ x).1) =ᵐ[volume.restrict strip] f := by
    refine (CR.rep_ae_eq ξ).trans ?_
    change CR.rep ξ =ᵐ[volume.restrict strip] f
    rw [← restrict_interior_strip]
    exact eventuallyEq_of_mem (self_mem_ae_restrict isOpen_interior.measurableSet) he
  obtain ⟨⟨hs, ht⟩, -⟩ := ξ.2
  let P₁ := (ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))
  let P₂ := (ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))
  filter_upwards [hval,
    ae_eq_fderiv_of_hasWeakPartial (p := p) hf (hs.congr hval EventuallyEq.rfl)
      (P₁.comp_memLp' (Lp.memLp (CR.jet ξ))),
    ae_eq_fderiv_of_hasWeakPartial (p := p) hf (ht.congr hval EventuallyEq.rfl)
      (P₂.comp_memLp' (Lp.memLp (CR.jet ξ)))] with x h₀ h₁ h₂
  exact Prod.ext h₀ (Prod.ext h₁ h₂)

section General

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ : Set X} {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ}

/-- **The section of a holomorphic disc is a zero of the equation in the chart.** -/
theorem stripMap_eq_zero_of_isSectionOf (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {J : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {c : P}
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (z : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) z),
      J c s z (J c s z w) = -w)
    {v : C(closedBall (0 : ℂ) 1, X)} (hv : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (J c) v)
    {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ v) :
    stripMap (chartLead Φ J) (chartZero Φ J) (c, ξ) = 0 := by
  obtain ⟨-, hsm, -, heq⟩ := GLUB.exists_section_of_disc hJ h.isOpen_source h.contMDiffOn
    h.isInvertible h.contMDiffOn_inverse h.right_inv hv fun q hq => (hξ.eq_inverse h hq).1
  have hint : interior strip = Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := CR.interior_strip
  have hjet := jet_ae_eq_of_interior ξ (f := fun q => Ψ (q, stripForm v q))
    (hint ▸ hsm.of_le (by simp)) fun q hq => (hξ.eq_inverse h (interior_subset hq)).2.symm
  have hzero : (fun q => jetExpr (chartLead Φ J) (chartZero Φ J) q (c, CR.jet ξ q))
      =ᵐ[volume.restrict strip] fun _ => (0 : Fin d → ℂ) := by
    have hio : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)).restrict strip, q ∈ interior strip := by
      rw [← restrict_interior_strip]
      exact ae_restrict_mem isOpen_interior.measurableSet
    filter_upwards [hjet, hio] with q hq hqi
    rw [hint] at hqi
    rw [hq]
    exact heq q hqi.1
  have hm := (MemLp.zero' (ε := Fin d → ℂ) (p := p) (μ := volume.restrict strip)).ae_eq hzero.symm
  rw [stripMap, dif_pos hm]
  exact Lp.eq_zero_iff_ae_eq_zero.2 (hm.coeFn_toLp.trans hzero)

/-- Where the equation at the path is differentiable in the section, the linearisation is that
derivative. -/
theorem linearisation_eq_fderiv (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (ξ : StripSections d p)
    (hd : DifferentiableAt ℝ (fun η => stripMap (chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
      ((0 : EuclideanSpace ℝ (Fin 0)), η)) ξ) :
    linearisation Φ J ξ =
      fderiv ℝ (fun η => stripMap (chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
        (chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
        ((0 : EuclideanSpace ℝ (Fin 0)), η)) ξ := by
  rw [linearisation]
  set F := stripMap (d := d) (p := p) (chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
    (chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
  have he : F = (fun η => F (0, η)) ∘ Prod.snd := funext fun z =>
    congrArg F (Prod.ext (Subsingleton.elim _ _) rfl)
  have hF : HasFDerivAt F ((fderiv ℝ (fun η => F (0, η)) ξ).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 0)) (StripSections d p))) (0, ξ) := by
    rw (config := { occs := .pos [1] }) [he]
    exact hd.hasFDerivAt.comp _ hasFDerivAt_snd
  rw [hF.fderiv]
  exact ContinuousLinearMap.ext fun η => rfl

end General

variable {D : PointedDiagram} {A : AnalyticData D}

variable {x y : D.Generator}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
  {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A section of a disc of a path of the data is a zero of the equation at that path. -/
theorem IsDisc.stripMap_eq_zero
    (h : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {F : P → A.PathsOf} {c : P}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : IsDisc A (F c) x y v) {ξ : StripSections D.d p} (hξ : IsSectionOf Φ ρ ξ v) :
    stripMap (chartLead Φ fun c => (F c).1) (chartZero Φ fun c => (F c).1) (c, ξ) = 0 :=
  stripMap_eq_zero_of_isSectionOf (J := fun c => (F c).1) h
    (isAlmostComplexPath_iff_contDiffOn_coefficients.1 (F c).2.1).1 hv.2 hξ

/-- **Convergence in the Sobolev norm.**  The paths converge to `J₀` and their discs to a disc of
`J₀` with Fredholm linearisation: then the sections converge to its section. -/
theorem tendsto_section_of_tendsto_disc
    (h : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hindex : HasDiscIndex A p) {J₀ : A.PathsOf}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsDisc A J₀ x y u) {ξ₀ : StripSections D.d p} (hξ₀ : IsSectionOf Φ ρ ξ₀ u)
    {ι : Type*} {l : Filter ι} {J : ι → A.PathsOf} (hJ : Tendsto J l (𝓝 J₀))
    {v : ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : Tendsto v l (𝓝 u)) (hvd : ∀ᶠ i in l, IsDisc A (J i) x y (v i))
    {ξ : ι → StripSections D.d p} (hξ : ∀ᶠ i in l, IsSectionOf Φ ρ (ξ i) (v i)) :
    Tendsto ξ l (𝓝 ξ₀) := by
  set E₀ := EuclideanSpace ℝ (Fin 0)
  obtain ⟨r, hr, hle⟩ := hξ₀.1
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hle 0)
  set r' := (r + ρ) / 2 with hr'
  have hr'ρ : r' < ρ := by rw [hr']; linarith
  have hr₀ : 0 < (ρ - r) / 2 := by linarith
  have hsc := fun J' : A.PathsOf => isStripCoeff_const h E₀ J'
  obtain ⟨Jt, -, hJt⟩ := exists_stripJets (d := D.d) hp hp'
  obtain ⟨C, hCr, hCa, hCb, -⟩ :=
    exists_coefficients_of_isStripCoeff p (hsc J₀) (mem_univ (0 : E₀))
      (show 0 < r' by rw [hr']; linarith) hr'ρ
  have hmargin : ∀ᵐ q ∂volume.restrict strip, ‖Jt.val ξ₀ q‖ + (ρ - r) / 2 ≤ C.radius := by
    filter_upwards [hJt ξ₀, CR.rep_ae_eq ξ₀] with q hq hq'
    rw [hq.1, hq', hCr, hr']
    linarith [hle q]
  have hin : C.InBall Jt ξ₀ := hmargin.mono fun q hq => by
    rw [mem_closedBall_zero_iff]; linarith
  have hlin := linearisation_eq_fderiv Φ J₀.1 ξ₀
    (fderiv_stripMap_slice Jt hJt hCa hCb hin hr₀ hmargin).differentiableAt
  obtain ⟨hfred, -⟩ := hindex J₀ x y u hu Φ Ψ V W ρ R h ξ₀ hξ₀
  rw [hlin] at hfred
  have := hfred.finite_ker
  refine tendsto_section_of_stripMap_eq_zero (c := (0 : E₀)) hp hp' (hsc J₀)
    (fun i => hsc (J i)) (mem_univ _) hr'ρ hr₀ (fun q _ => by rw [hr']; linarith [hle q])
    (IsDisc.stripMap_eq_zero (F := fun _ : E₀ => J₀) h hu hξ₀) hfred.isClosed_range
    (fun ε hε => ?_) (fun m hm => ?_) ?_
  · exact h.eventually_chart_close (0 : E₀) (fun i => (J i).2.1) J₀.2.1
      ((continuous_subtype_val.tendsto J₀).comp hJ) (by rw [hr']; linarith) hr'ρ hε
  · filter_upwards [hv.eventually (eventually_norm_repBounded_sub_le h hp hp' hu.1 hξ₀ hm), hξ]
      with i hi hi' q hq
    refine le_trans ?_ (hi (ξ i) hi')
    simpa only [BoundedContinuousFunction.sub_apply, repBounded_apply] using
      (repBounded hp hp' (ξ i) - repBounded hp hp' ξ₀).norm_coe_le_norm ⟨q, hq⟩
  · filter_upwards [hvd, hξ] with i hi hi'
    exact IsDisc.stripMap_eq_zero (F := fun _ : E₀ => J i) h hi hi'

/-- **The neighbourhood statement.**  Discs near `u` of paths near `J₀` have sections, and all of
these lie in a given neighbourhood of the section of `u`; `hreg` is the regularity of discs. -/
theorem eventually_exists_section_mem
    (h : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hindex : HasDiscIndex A p) {J₀ : A.PathsOf}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsDisc A J₀ x y u) {ξ₀ : StripSections D.d p} (hξ₀ : IsSectionOf Φ ρ ξ₀ u)
    (hreg : ∀ (J : A.PathsOf) (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      IsDisc A J x y v → IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) v ∧
        HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) v x.1 y.1)
    {O : Set (StripSections D.d p)} (hO : O ∈ 𝓝 ξ₀) :
    ∀ᶠ i : A.PathsOf × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)
        in 𝓝 (J₀, u), IsDisc A i.1 x y i.2 →
      (∃ ξ : StripSections D.d p, IsSectionOf Φ ρ ξ i.2) ∧ ∀ ξ : StripSections D.d p,
          IsSectionOf Φ ρ ξ i.2 → ξ ∈ O := by
  have hsec : ∀ᶠ i : A.PathsOf × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)
      in 𝓝 (J₀, u), IsDisc A i.1 x y i.2 → ∃ ξ : StripSections D.d p, IsSectionOf Φ ρ ξ i.2 :=
    ((continuous_snd.tendsto (J₀, u)).eventually
      (eventually_exists_section h hp hp' hu.1 hξ₀)).mono fun i hi hd =>
        (hi hd.1 (hreg _ _ hd).1 (hreg _ _ hd).2).imp fun ξ hξ => hξ.1
  have hall : ∀ᶠ i : A.PathsOf × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)
      in 𝓝 (J₀, u), IsDisc A i.1 x y i.2 → ∀ ξ : StripSections D.d p, IsSectionOf Φ ρ ξ i.2 →
          ξ ∈ O := by
    by_contra hcon
    rw [not_eventually] at hcon
    set s := {i : A.PathsOf × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) |
      ¬(IsDisc A i.1 x y i.2 → ∀ ξ : StripSections D.d p, IsSectionOf Φ ρ ξ i.2 → ξ ∈ O)}
    have : NeBot (𝓝 (J₀, u) ⊓ 𝓟 s) := frequently_mem_iff_neBot.1 hcon
    have hs : ∀ i ∈ s, IsDisc A i.1 x y i.2 ∧ ∃ ξ : StripSections D.d p, IsSectionOf Φ ρ ξ i.2 ∧
        ξ ∉ O := by
      intro i hi
      simpa [s] using hi
    let η : A.PathsOf × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) →
        StripSections D.d p := fun i =>
      Classical.epsilon fun ξ => IsSectionOf Φ ρ ξ i.2 ∧ ξ ∉ O
    have hη : ∀ i ∈ s, IsSectionOf Φ ρ (η i) i.2 ∧ η i ∉ O := fun i hi =>
      Classical.epsilon_spec (hs i hi).2
    have hev : ∀ᶠ i in 𝓝 (J₀, u) ⊓ 𝓟 s, i ∈ s :=
      mem_inf_of_right (mem_principal_self s)
    have hlim := tendsto_section_of_tendsto_disc h hp hp' hindex hu hξ₀
      ((continuous_fst.tendsto (J₀, u)).mono_left inf_le_left)
      ((continuous_snd.tendsto (J₀, u)).mono_left inf_le_left)
      (hev.mono fun i hi => (hs i hi).1) (hev.mono fun i hi => (hη i hi).1)
    obtain ⟨i, hi, hiO⟩ := (hev.and (hlim.eventually hO)).exists
    exact (hη i hi).2 hiO
  filter_upwards [hsec, hall] with i h₁ h₂ hd using ⟨h₁ hd, h₂ hd⟩

end FloerAnalysis.TR
