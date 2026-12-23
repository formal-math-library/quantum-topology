/-
The spaces of continuation disks near a regular one.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberRegular
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Regularity
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Canon.Lemmas.FloerAnalysis.TR.SectionChart
import Canon.Lemmas.FloerAnalysis.TR.SectionConvergence
import Canon.Lemmas.FloerAnalysis.TR.ZeroRegular

/-!
# Moduli spaces of continuation disks

In a chart family along a disk of the continuation moduli space of a class, the sections of disks
of that moduli space are the zeros of the equation of the family, and every zero is the section of
a disk of the same class.  So at a disk where the linearised equation is onto with an
`n`-dimensional kernel the moduli space has a chart in `ℝ^n`; for `n = 0` the disk is isolated,
and a moduli space of isolated disks in which every sequence has a convergent subsequence is
finite.

## Main results

* `FloerAnalysis.Continuation.equation_eq_zero_of_isSectionOf`: a section of a disk is a zero.
* `FloerAnalysis.Continuation.exists_disc_of_equation_eq_zero`: a zero is the section of a disk
  of the class.
* `FloerAnalysis.Continuation.exists_chart_of_surjective`: the chart at a regular disk.
* `FloerAnalysis.Continuation.exists_chart_of_isRegularMember`: the same for a diagram.
* `FloerAnalysis.Continuation.finite_of_zero_dimensional`: finiteness in dimension zero.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis.Continuation

open TR

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The equation of a joining family in a chart, as a map of the sections. -/
def equation (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (ξ : StripSections d p) : Lp (Fin d → ℂ) p (volume.restrict strip) :=
  stripMap (familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
    (familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) ((0 : EuclideanSpace ℝ (Fin 0)), ξ)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ} {Tα Tβ : Set X} {x y : X}
  {φ : WhitneyClass Tα Tβ x y} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R R' : ℝ} {u v : C(closedBall (0 : ℂ) 1, X)}

/-- **The section of a disk is a zero.** -/
theorem equation_eq_zero_of_isSectionOf (h : IsPathJoining K J₀ J₁ T)
    (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hv : v ∈ discs K Tα Tβ x y φ)
    {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ v) : equation Φ K ξ = 0 := by
  obtain ⟨-, -, hsm, heq⟩ := (mem_discs_iff h).1 hv
  have hU : IsOpen (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hUs : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ⊆ strip := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hd : ContDiffOn ℝ ∞ (CR.rep ξ) (Ioo (0 : ℝ) 1 ×ˢ univ) :=
    (contMDiffOn_iff_contDiffOn.1 (hc.contMDiffOn_inverse.comp (contMDiffOn_id.prodMk hsm)
      fun q hq => (hξ.eq_inverse hc (hUs hq)).1)).congr fun q hq =>
        (hξ.eq_inverse hc (hUs hq)).2.symm
  refine stripMap_eq_zero_of_equation (hd.of_le (by simp)) fun q hq => ?_
  have hqU : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 q := hU.mem_nhds ⟨hq, trivial⟩
  have hqV : (q, CR.rep ξ q) ∈ V := hc.subset_source ⟨hUs ⟨hq, trivial⟩, hξ.mem_ball q⟩
  have hev : stripForm v =ᶠ[𝓝 q] fun q => Φ (q, CR.rep ξ q) :=
    mem_of_superset hqU fun q' hq' => hξ.2 q' (hUs hq')
  refine (GLUB.equation_iff_chart_equation (J := K q.2)
    ((hc.contMDiffOn.contMDiffAt (hc.isOpen_source.mem_nhds hqV)).mdifferentiableAt (by simp))
    ((hd.contDiffAt hqU).differentiableAt (by simp)) (hc.isInvertible _ hqV)).1 ?_
  have h' := heq q hq
  simp only [GLUB.flatDeriv] at h' ⊢
  rw [hev.mfderiv_eq, hev.eq_of_nhds] at h'
  exact h'

/-- **A zero is the section of a disk of the class** of any disk that is a section of the same
chart family. -/
theorem exists_disc_of_equation_eq_zero (h : IsPathJoining K J₀ J₁ T) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hab : IsStripCoeff univ ρ R' (familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K))
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hu : u ∈ discs K Tα Tβ x y φ)
    {ξ₀ : StripSections d p} (hξ₀ : IsSectionOf Φ ρ ξ₀ u) {ξ : StripSections d p}
    (hξ : ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r) (h0 : equation Φ K ξ = 0) :
    ∃ v ∈ discs K Tα Tβ x y φ, IsSectionOf Φ ρ ξ v := by
  obtain ⟨hd, heq⟩ := contDiffOn_rep_of_stripMap_eq_zero hp hp' hab
    (c := (0 : EuclideanSpace ℝ (Fin 0))) (ξ := ξ) ⟨mem_univ _, hξ⟩ h0
  have hb := isBallSection_rep hp hp' hξ
  obtain ⟨v, hv, hform⟩ := GLUB.exists_whitneyDisk_of_isBallSection hc hx hy hb
  refine ⟨v, (mem_discs_iff h).2 ⟨hv, ?_, ?_, fun q hq => ?_⟩, hξ, hform⟩
  · obtain ⟨hwu, hφ, -, -⟩ := (mem_discs_iff h).1 hu
    rw [← hφ]
    exact GLUB.mk_eq_mk_of_isDiscChart hc hb (isBallSection_rep hp hp' hξ₀.1)
      (u := ⟨v, hv⟩) (v := ⟨u, hwu⟩) hform hξ₀.2
  all_goals
    have hU : IsOpen (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
    have hUs : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ⊆ strip :=
      prod_mono Ioo_subset_Icc_self Subset.rfl
    have hV : ∀ q ∈ strip, (q, CR.rep ξ q) ∈ V := fun q hq =>
      hc.subset_source ⟨hq, hb.mem_ball q hq⟩
  · exact (hc.contMDiffOn.comp (contMDiffOn_iff_contDiffOn.2 (contDiffOn_id.prodMk hd))
      fun q hq => hV q (hUs hq)).congr fun q hq => hform q (hUs hq)
  have hqU : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 q := hU.mem_nhds ⟨hq, trivial⟩
  have hqV := hV q (hUs ⟨hq, trivial⟩)
  have hev : stripForm v =ᶠ[𝓝 q] fun q => Φ (q, CR.rep ξ q) :=
    mem_of_superset hqU fun q' hq' => hform q' (hUs hq')
  have h' := (GLUB.equation_iff_chart_equation (J := K q.2)
    ((hc.contMDiffOn.contMDiffAt (hc.isOpen_source.mem_nhds hqV)).mdifferentiableAt (by simp))
    ((hd.contDiffAt hqU).differentiableAt (by simp)) (hc.isInvertible _ hqV)).2 (heq q hq)
  simp only [GLUB.flatDeriv] at h' ⊢
  rw [hev.mfderiv_eq, hev.eq_of_nhds]
  exact h'


omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The sections in a smaller ball are open, and the equation is smooth there. -/
theorem isOpen_and_contDiffOn_equation (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : IsStripCoeff univ ρ R' (familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)) :
    IsOpen {ξ : StripSections d p | ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r} ∧
      ContDiffOn ℝ ∞ (equation Φ K) {ξ : StripSections d p | ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r} := by
  have hι : ContDiff ℝ ∞ fun ξ : StripSections d p => ((0 : EuclideanSpace ℝ (Fin 0)), ξ) :=
    contDiff_const.prodMk contDiff_id
  have he : {ξ : StripSections d p | ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r} =
      (fun ξ : StripSections d p => ((0 : EuclideanSpace ℝ (Fin 0)), ξ)) ⁻¹'
        stripDomain (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ :=
    Set.ext fun ξ => ⟨fun hξ => ⟨mem_univ _, hξ⟩, fun hξ => hξ.2⟩
  rw [he]
  exact ⟨(isOpen_stripDomain hp hp' isOpen_univ ρ).preimage hι.continuous,
    (contDiffOn_stripMap hp hp' hab).comp hι.contDiffOn fun ξ hξ => hξ⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A regular zero of the family is a point where the equation has surjective derivative. -/
theorem surjective_fderiv_equation {ξ : StripSections d p}
    (hd : DifferentiableAt ℝ (stripMap (familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)) ((0 : EuclideanSpace ℝ (Fin 0)), ξ))
    (hreg : IsRegularZero (familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, ξ)) :
    Function.Surjective (fderiv ℝ (equation Φ K) ξ) := by
  rw [show fderiv ℝ (equation Φ K) ξ = _ from
    (hd.hasFDerivAt.comp ξ (hasFDerivAt_prodMk_right (0 : EuclideanSpace ℝ (Fin 0)) ξ)).fderiv]
  exact hreg.2

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A disk has at most one section in a chart family. -/
theorem eq_of_isSectionOf (hp : 2 < p) (hp' : p ≠ ⊤)
    (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {ξ η : StripSections d p}
    (hξ : IsSectionOf Φ ρ ξ v) (hη : IsSectionOf Φ ρ η v) : ξ = η := by
  obtain ⟨J, hinj, hJ⟩ := exists_stripJets (d := d) hp hp'
  refine hinj (Lp.ext ?_)
  filter_upwards [hJ ξ, hJ η, CR.rep_ae_eq ξ, CR.rep_ae_eq η,
    ae_restrict_mem CR.measurableSet_strip] with q h₁ h₂ h₁' h₂' hq
  rw [h₁.1, h₂.1, h₁', h₂', ← (hξ.eq_inverse hc hq).2, ← (hη.eq_inverse hc hq).2]

/-- The sections of nearby disks of a set `M` are close, at a zero with Fredholm linearised
equation. -/
theorem eventually_exists_close_section (hp : 2 < p) (hp' : p ≠ ⊤)
    (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hab : IsStripCoeff univ ρ R' (familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K))
    {M : Set C(closedBall (0 : ℂ) 1, X)} (hM : ∀ w ∈ M, IsWhitneyDisk Tα Tβ x y w ∧
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) w ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) w x y)
    (hzero : ∀ w ∈ M, ∀ ζ : StripSections d p, IsSectionOf Φ ρ ζ w → equation Φ K ζ = 0)
    (w : M) {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ w.1)
    (hfred : (fderiv ℝ (equation (p := p) Φ K) ξ).IsFredholm)
    {O : Set (StripSections d p)} (hO : O ∈ 𝓝 ξ) :
    ∀ᶠ w' in 𝓝 w, ∃ η ∈ O, IsSectionOf Φ ρ η w'.1 := by
  classical
  obtain ⟨r, hr, hle⟩ := hξ.1
  set η : M → StripSections d p := fun w' =>
    if hw' : ∃ ζ, IsSectionOf Φ ρ ζ w'.1 then hw'.choose else ξ with hη
  have hev : ∀ᶠ w' in 𝓝 w, IsSectionOf Φ ρ (η w') w'.1 := by
    filter_upwards [(continuous_subtype_val.tendsto w).eventually
      (eventually_exists_section hc hp hp' (hM _ w.2).1 hξ)] with w' hw'
    obtain ⟨hW, hS, hE⟩ := hM _ w'.2
    have hex : ∃ ζ, IsSectionOf Φ ρ ζ w'.1 := (hw' hW hS hE).imp fun ζ hζ => hζ.1
    simp only [hη, dif_pos hex]
    exact hex.choose_spec
  have : FiniteDimensional ℝ (LinearMap.ker (fderiv ℝ (fun η : StripSections d p =>
      stripMap (familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
        (familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
        ((0 : EuclideanSpace ℝ (Fin 0)), η)) ξ : StripSections d p →ₗ[ℝ]
          Lp (Fin d → ℂ) p (volume.restrict strip))) := hfred.finite_ker
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hle 0)
  have hlim : Tendsto η (𝓝 w) (𝓝 ξ) := by
    refine tendsto_section_of_stripMap_eq_zero (c := (0 : EuclideanSpace ℝ (Fin 0))) hp hp' hab
      (fun _ => hab) (mem_univ _) (r := (r + ρ) / 2) (by linarith) (r₀ := (ρ - r) / 2)
      (by linarith) (fun q _ => by linarith [hle q]) (hzero _ w.2 ξ hξ) hfred.isClosed_range
      (fun ε hε => Eventually.of_forall fun _ q _ v _ => by simp [hε.le]) (fun m hm => ?_) ?_
    · filter_upwards [hev, (continuous_subtype_val.tendsto w).eventually
        (eventually_norm_repBounded_sub_le hc hp hp' (hM _ w.2).1 hξ hm)] with w' h₁ h₂ q hq
      refine le_trans ?_ (h₂ _ h₁)
      simpa only [BoundedContinuousFunction.sub_apply, repBounded_apply] using
        (repBounded hp hp' (η w') - repBounded hp hp' ξ).norm_coe_le_norm ⟨q, hq⟩
    · filter_upwards [hev] with w' hw' using hzero _ w'.2 _ hw'
  filter_upwards [hev, hlim.eventually_mem hO] with w' h₁ h₂ using ⟨η w', h₂, h₁⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The disks of a set `M` with nearby sections are close. -/
theorem eventually_mem_of_close_section (hp : 2 < p) (hp' : p ≠ ⊤)
    (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {M : Set C(closedBall (0 : ℂ) 1, X)}
    (hM : ∀ w ∈ M, IsWhitneyDisk Tα Tβ x y w) (w : M) {ξ : StripSections d p}
    (hξ : IsSectionOf Φ ρ ξ w.1) {O : Set M} (hO : O ∈ 𝓝 w) :
    ∀ᶠ η in 𝓝 ξ, ∀ w' : M, IsSectionOf Φ ρ η w'.1 → w' ∈ O := by
  classical
  set g : StripSections d p → M × StripSections d p := fun ζ =>
    if hζ : ∃ w' : M, IsSectionOf Φ ρ ζ w'.1 then (hζ.choose, ζ) else (w, ξ) with hg
  have hgs : ∀ ζ, IsSectionOf Φ ρ (g ζ).2 (g ζ).1.1 := fun ζ => by
    by_cases hζ : ∃ w' : M, IsSectionOf Φ ρ ζ w'.1
    · simp only [hg, dif_pos hζ]; exact hζ.choose_spec
    · simp only [hg, dif_neg hζ]; exact hξ
  have hg2 : Tendsto (fun ζ => (g ζ).2) (𝓝 ξ) (𝓝 ξ) := fun B hB => by
    rw [mem_map]
    filter_upwards [hB] with ζ hζB
    by_cases hζ : ∃ w' : M, IsSectionOf Φ ρ ζ w'.1
    · simpa only [mem_preimage, hg, dif_pos hζ] using hζB
    · simpa only [mem_preimage, hg, dif_neg hζ] using mem_of_mem_nhds hB
  have hlim : Tendsto (fun ζ => (g ζ).1) (𝓝 ξ) (𝓝 w) := tendsto_subtype_rng.2
    (tendsto_of_tendsto_repBounded hc hp hp' (hM _ w.2) hξ
      (Eventually.of_forall fun ζ => ⟨hM _ (g ζ).1.2, hgs ζ⟩)
      (((repBounded hp hp').continuous.tendsto ξ).comp hg2))
  filter_upwards [hlim.eventually_mem hO] with ζ hζ w' hw'
  have hex : ∃ w' : M, IsSectionOf Φ ρ ζ w'.1 := ⟨w', hw'⟩
  simp only [hg, dif_pos hex] at hζ
  rwa [Subtype.ext (hw'.disc_unique (hM _ w'.2) (hM _ hex.choose.2) hex.choose_spec)]

/-- **The chart at a regular disk.** -/
theorem exists_chart_of_surjective (h : IsPathJoining K J₀ J₁ T) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hab : IsStripCoeff univ ρ R' (familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K))
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ)
    (hsmooth : ∀ w ∈ discs K Tα Tβ x y φ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) w ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) w x y)
    (u : discs K Tα Tβ x y φ) {ξ₀ : StripSections d p} (hξ₀ : IsSectionOf Φ ρ ξ₀ u.1)
    (hsurj : Function.Surjective (fderiv ℝ (equation Φ K) ξ₀))
    [hfin : FiniteDimensional ℝ (fderiv ℝ (equation (p := p) Φ K) ξ₀).ker] {n : ℕ}
    (hn : Module.finrank ℝ (fderiv ℝ (equation (p := p) Φ K) ξ₀).ker = n) :
    ∃ e : OpenPartialHomeomorph (discs K Tα Tβ x y φ) (EuclideanSpace ℝ (Fin n)),
      u ∈ e.source := by
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  obtain ⟨hU, hF⟩ := isOpen_and_contDiffOn_equation hp hp' hab
  set U := {ξ : StripSections d p | ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r} with hUdef
  -- near the regular zero the derivative stays Fredholm
  set S := {ξ | ξ ∈ U ∧ (fderiv ℝ (equation (p := p) Φ K) ξ).IsFredholm}
  have hfred : (fderiv ℝ (equation (p := p) Φ K) ξ₀).IsFredholm := by
    have hr : (fderiv ℝ (equation (p := p) Φ K) ξ₀).range = ⊤ := LinearMap.range_eq_top.2 hsurj
    refine isFredholm_of_semiFredholm hfin (by rw [hr, Submodule.top_coe]; exact isClosed_univ) ?_
    rw [hr]
    infer_instance
  have hS : S ∈ 𝓝 ξ₀ := by
    have hcont := (hF.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt
      (hU.mem_nhds hξ₀.1)
    filter_upwards [hU.mem_nhds hξ₀.1, hcont.eventually (eventually_isFredholm_index_eq hfred)]
      with ξ h₁ h₂ using ⟨h₁, h₂.1⟩
  have hwd : ∀ w ∈ discs K Tα Tβ x y φ, IsWhitneyDisk Tα Tβ x y w :=
    fun w hw => ((mem_discs_iff h).1 hw).1
  exact exists_chart_of_sections (r := ∞) (by simp) hU hF
    (fun (w : discs K Tα Tβ x y φ) ξ => IsSectionOf Φ ρ ξ w.1) hξ₀
    (fun w ξ hξ => ⟨hξ.1, equation_eq_zero_of_isSectionOf h hc w.2 hξ⟩)
    (fun w ξ η hξ hη => eq_of_isSectionOf hp hp' hc hξ hη)
    (fun w w' ξ hξ hξ' => Subtype.ext (hξ.disc_unique (hwd _ w.2) (hwd _ w'.2) hξ'))
    (N := interior S) isOpen_interior (mem_interior_iff_mem_nhds.2 hS)
    (fun ξ _ hξ h0 =>
      let ⟨w, hw, hξw⟩ := exists_disc_of_equation_eq_zero h hp hp' hc hab hx hy u.2 hξ₀ hξ h0
      ⟨⟨w, hw⟩, hξw⟩)
    (fun w ξ hξ hξN O hO => eventually_exists_close_section hp hp' hc hab
      (fun w' hw' => ⟨hwd w' hw', hsmooth w' hw'⟩)
      (fun w' hw' ζ hζ => equation_eq_zero_of_isSectionOf h hc hw' hζ) w hξ
      (interior_subset hξN).2 hO)
    (fun w ξ hξ _ O hO => eventually_mem_of_close_section hp hp' hc hwd w hξ hO)
    hsurj hn

/-- A chart in `ℝ⁰` makes the point isolated. -/
theorem isOpen_singleton_of_chart {M : Type*} [TopologicalSpace M] {u : M}
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 0))) (hu : u ∈ e.source) :
    IsOpen ({u} : Set M) := by
  convert e.open_source using 1
  exact Subset.antisymm (singleton_subset_iff.2 hu) fun v hv =>
    e.injOn hv hu (Subsingleton.elim _ _)

/-- **Finiteness in dimension zero.**  A space with charts in `ℝ⁰` in which every sequence has a
convergent subsequence is finite. -/
theorem finite_of_zero_dimensional {M : Type*} [TopologicalSpace M]
    (hchart : ∀ u : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 0)), u ∈ e.source)
    (hseq : ∀ f : ℕ → M, ∃ (a : M) (k : ℕ → ℕ), StrictMono k ∧ Tendsto (f ∘ k) atTop (𝓝 a)) :
    Finite M := by
  refine not_infinite_iff_finite.1 fun hinf => ?_
  obtain ⟨a, k, hk, hlim⟩ := hseq (Infinite.natEmbedding M)
  obtain ⟨e, he⟩ := hchart a
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hlim.eventually_mem ((isOpen_singleton_of_chart e he).mem_nhds rfl))
  have h2 : k N = k (N + 1) :=
    (Infinite.natEmbedding M).injective ((hN N le_rfl).trans (hN _ (N.le_succ)).symm)
  exact (hk (Nat.lt_succ_self N)).ne h2

end FloerAnalysis.Continuation

namespace FloerAnalysis.Continuation

open TR

variable {D : PointedDiagram} {A : AnalyticData D}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {x y : D.Generator}
  {φ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- In a chart family a joining family of paths of the data gives coefficients of the strip
equation. -/
theorem isStripCoeff_of_joining (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (hc : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R) :
    IsStripCoeff univ ρ (max (R + 1) T) (familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) :=
  by
  have hsm : ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
      (fun b : (EuclideanSpace ℝ (Fin 0) × ℝ) × (ℝ × (Fin D.d → ℂ)) =>
        coefficients (K b.1.2) x₀ b.2)
      ((univ ×ˢ univ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)) :=
    fun x₀ => (h.contDiffOn x₀).comp
      (f := fun b : (EuclideanSpace ℝ (Fin 0) × ℝ) × (ℝ × (Fin D.d → ℂ)) => (b.1.2, b.2))
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun b hb => ⟨mem_univ _, hb.2⟩
  refine isStripCoeff_family (T := T) hc isOpen_univ (fun _ : EuclideanSpace ℝ (Fin 0) => K)
    (fun _ _ t => h.isPath t) hsm (fun _ _ t ht => ?_) (fun _ _ t ht => ?_) (fun _ _ t z hz => ?_)
    fun _ _ t z hz => ?_
  · exact (h.eq_top t ht).trans (h.eq_top T le_rfl).symm
  · exact (h.eq_bot t ht).trans (h.eq_bot (-T) le_rfl).symm
  · exact TorusChart.exists_straightening_upper A.toNearlySymmetricData (hK t) hz
  · exact TorusChart.exists_straightening_lower A.toNearlySymmetricData (hK t) hz

/-- **The chart at a regular continuation disk of a diagram.**  The dimension is the dimension of
the kernel of the surjective linearised equation, `hker` in every chart family. -/
theorem exists_chart_of_isRegularMember (h : IsPathJoining K J₀ J₁ T)
    (hK : ∀ t, A.IsPath (K t)) (hp : 2 < p) (hp' : p ≠ ⊤)
    (u : discs K (lowerTorus D) (upperTorus D) x.1 y.1 φ)
    (hreg : IsRegularMember p K (lowerTorus D) (upperTorus D) x.1 y.1 u.1) {n : ℕ}
    (hker : ∀ (Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d)
      (Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ)
      (V : Set ((ℝ × ℝ) × (Fin D.d → ℂ)))
      (W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)) (ρ R : ℝ),
      IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R →
      ∀ ξ : StripSections D.d p, IsSectionOf Φ ρ ξ u.1 →
        Function.Surjective (fderiv ℝ (equation Φ K) ξ) →
        FiniteDimensional ℝ (fderiv ℝ (equation (p := p) Φ K) ξ).ker ∧
          Module.finrank ℝ (fderiv ℝ (equation (p := p) Φ K) ξ).ker = n) :
    ∃ e : OpenPartialHomeomorph (discs K (lowerTorus D) (upperTorus D) x.1 y.1 φ)
      (EuclideanSpace ℝ (Fin n)), u ∈ e.source := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, hzero⟩ := hreg
  have hab := isStripCoeff_of_joining h hK hc
  have hdom : ((0 : EuclideanSpace ℝ (Fin 0)), ξ) ∈
      stripDomain (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ := ⟨mem_univ _, hξ.1⟩
  have hsurj := surjective_fderiv_equation
    (((contDiffOn_stripMap hp hp' hab).contDiffAt
      ((isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds hdom)).differentiableAt (by simp)) hzero
  obtain ⟨hfin, hn⟩ := hker Φ Ψ V W ρ R hc ξ hξ hsurj
  exact exists_chart_of_surjective h hp hp' hc hab x.2 y.2
    (fun w hw => isSmoothUpToBoundary_and_hasExponentialEnds A h hK hw) u hξ hsurj hn

end FloerAnalysis.Continuation
