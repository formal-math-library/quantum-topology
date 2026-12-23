/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.TR.DiagramSetting
import Canon.Lemmas.FloerAnalysis.TR.SectionConvergence

/-!
# Sections of converging discs, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.TR.SectionConvergence`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FarFloer.Based.TR

open FloerAnalysis
open FloerAnalysis.TR

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable {D : BasedDiagram} {A : AnalyticData D}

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

end FarFloer.Based.TR
