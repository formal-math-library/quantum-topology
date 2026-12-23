/-
The manifold of regular discs in a class of a pointed diagram.
-/
import Canon.Lemmas.FloerAnalysis.LP.StripComplete
import Canon.Lemmas.FloerAnalysis.TR.DiagramSetting
import Canon.Lemmas.FloerAnalysis.TR.DiagramFacts
import Canon.Lemmas.FloerAnalysis.TR.DiskSpace
import Canon.Lemmas.FloerAnalysis.TR.NearbySections
import Canon.Lemmas.FloerAnalysis.TR.SectionChart
import Canon.Lemmas.FloerAnalysis.TR.SectionConvergence
import Canon.Lemmas.FloerAnalysis.TR.StripCoeffBridge
import Canon.Lemmas.FloerAnalysis.TR.StripMapSmooth
import Canon.Lemmas.FloerAnalysis.TR.ZeroDisc

/-!
# The manifold of regular discs

If every non-constant disc of a class of a pointed diagram is regular, these discs have charts in
`ℝ^μ`, `μ` the Maslov index of the class, and there are none when `μ ≤ 0`: the index of the
surjective linearisation is the dimension of its kernel, and a point of the moduli space is never
isolated because the translations act freely.

## Main results

* `FloerAnalysis.TR.eq_of_isSectionOf`: a disc has one section.
* `FloerAnalysis.TR.exists_chart_of_regular`: the chart at a regular disc.
* `FloerAnalysis.TR.regular_moduli`: no disc for `μ ≤ 0`, and the charts in `ℝ^μ`.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Metric Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.TR

section General

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X}
  {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {u : C(closedBall (0 : ℂ) 1, X)}

/-- A disc has at most one section in a chart family. -/
theorem eq_of_isSectionOf (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hp : 2 < p) (hp' : p ≠ ⊤)
    {ξ η : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u) (hη : IsSectionOf Φ ρ η u) : ξ = η := by
  obtain ⟨J, hinj, hJ⟩ := exists_stripJets (d := d) hp hp'
  refine hinj (Lp.ext ?_)
  filter_upwards [hJ ξ, hJ η, CR.rep_ae_eq ξ, CR.rep_ae_eq η,
    ae_restrict_mem CR.measurableSet_strip] with q hξq hηq hξr hηr hq
  rw [hξq.1, hηq.1, hξr, hηr, ← (hξ.eq_inverse h hq).2, ← (hη.eq_inverse h hq).2]

/-- Discs whose sections are near the section of `u` are near `u`. -/
theorem eventually_forall_disc_mem (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hu : IsWhitneyDisk Tα Tβ x y u) {ξ : StripSections d p}
    (hξ : IsSectionOf Φ ρ ξ u) {O : Set C(closedBall (0 : ℂ) 1, X)} (hO : O ∈ 𝓝 u) :
    ∀ᶠ η in 𝓝 ξ, ∀ w, IsWhitneyDisk Tα Tβ x y w → IsSectionOf Φ ρ η w → w ∈ O := by
  set ι := {q : C(closedBall (0 : ℂ) 1, X) × StripSections d p //
    IsWhitneyDisk Tα Tβ x y q.1 ∧ IsSectionOf Φ ρ q.2 q.1}
  have hl : Tendsto (fun i : ι => i.1.1) (comap (fun i : ι => i.1.2) (𝓝 ξ)) (𝓝 u) :=
    tendsto_of_tendsto_repBounded h hp hp' hu hξ (ξ := fun i : ι => i.1.2)
      (Eventually.of_forall fun i => i.2)
      (((repBounded hp hp').continuous.tendsto ξ).comp tendsto_comap)
  obtain ⟨S, hS, hSO⟩ := mem_comap.1 (hl hO)
  exact mem_of_superset hS fun η hη w hw hwη => hSO (a := ⟨(w, η), hw, hwη⟩) hη

/-- A point with a chart in `ℝ^0` is isolated. -/
theorem isolated_of_chart {Y : Type*} [TopologicalSpace Y] {M : Set Y} {u : M}
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 0))) (hu : u ∈ e.source) :
    ∀ᶠ v : Y in 𝓝[M] (u : Y), v = (u : Y) := by
  obtain ⟨O, hO, hsub⟩ := mem_nhds_subtype M u e.source |>.1 (e.open_source.mem_nhds hu)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO] with v hv hvO
  exact congrArg Subtype.val
    (e.injOn (hsub (show (⟨v, hv⟩ : M).1 ∈ O from hvO)) hu (Subsingleton.elim _ _))

end General

variable {D : PointedDiagram} {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The non-constant discs in a class. -/
def nonconstantDiscs (J : A.PathsOf) (x y : D.Generator)
    (φ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1) :
    Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
  {u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J.1 (lowerTorus D) (upperTorus D) x.1 y.1 φ |
    ∃ z z' : closedBall (0 : ℂ) 1, u z ≠ u z'}

variable {J : A.PathsOf} {x y : D.Generator}
  {φ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1}

/-- Near a non-constant disc of the class the holomorphic Whitney discs are non-constant and in
the class. -/
theorem eventually_mem_nonconstantDiscs
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ nonconstantDiscs J x y φ) :
    ∀ᶠ v in 𝓝 u, IsDisc A J x y v → v ∈ nonconstantDiscs J x y φ := by
  obtain ⟨hd, hcls⟩ := mem_moduliSpace_iff_isDisc.1 hu.1
  filter_upwards [eventually_class_eq hd.1, eventually_exists_ne hu.2] with v hv hne hdisc
  exact ⟨mem_moduliSpace_iff_isDisc.2 ⟨hdisc, (hv hdisc.1).trans hcls⟩, hne⟩

/-- **The chart at a regular disc.**  In a chart family in which the linearisation at the section
of `u` is onto with an `n`-dimensional kernel, the non-constant discs of the class have a chart in
`ℝ^n` about `u`; `hsmooth` is the regularity of discs. -/
theorem exists_chart_of_regular (hp : 2 < p) (hp' : p ≠ ⊤)
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (h : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    (hindex : HasDiscIndex A p)
    (hsmooth : ∀ (J : A.PathsOf) (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      IsDisc A J x y v → IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) v ∧
        HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) v x.1 y.1)
    (u : nonconstantDiscs J x y φ) {ξ₀ : StripSections D.d p} (hξ₀ : IsSectionOf Φ ρ ξ₀ u.1)
    (hsurj : Function.Surjective (linearisation Φ J.1 ξ₀))
    [FiniteDimensional ℝ (linearisation Φ J.1 ξ₀).ker] {n : ℕ}
    (hn : Module.finrank ℝ (linearisation Φ J.1 ξ₀).ker = n) :
    ∃ e : OpenPartialHomeomorph (nonconstantDiscs J x y φ) (EuclideanSpace ℝ (Fin n)),
      u ∈ e.source := by
  let P := EuclideanSpace ℝ (Fin 0)
  have hab := isStripCoeff_const h P J
  set G := stripMap (p := p) (chartLead Φ fun _ : P => J.1) (chartZero Φ fun _ : P => J.1) with hG
  set F : StripSections D.d p → Lp (Fin D.d → ℂ) p (volume.restrict strip) :=
    fun η => G (0, η) with hF
  set U : Set (StripSections D.d p) :=
    {η | ((0 : P), η) ∈ stripDomain (d := D.d) (p := p) (univ : Set P) ρ}
  have hU : IsOpen U := (isOpen_stripDomain hp hp' isOpen_univ ρ).preimage (by fun_prop)
  have hsm := contDiffOn_stripMap (p := p) hp hp' hab
  have hFsm : ContDiffOn ℝ ∞ F U :=
    hsm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun η hη => hη
  have hdisc : ∀ v : nonconstantDiscs J x y φ, IsDisc A J x y v.1 := fun v =>
    ⟨v.2.1.2.1, v.2.1.2.2.2⟩
  have hu0 : ξ₀ ∈ U := ⟨mem_univ _, hξ₀.1⟩
  have hder : fderiv ℝ F ξ₀ = linearisation Φ J.1 ξ₀ :=
    (((hsm.contDiffAt ((isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds
      (show ((0 : P), ξ₀) ∈ _ from hu0))).differentiableAt (by simp)).hasFDerivAt.comp ξ₀
        (hasFDerivAt_prodMk_right (0 : P) ξ₀)).fderiv
  have := completeSpace_stripBoundarySpace (V := Fin D.d → ℂ) hp hp'
    (fun _ => CR.realSubspace D.d) (fun _ => CR.realSubspace D.d)
  have : FiniteDimensional ℝ (fderiv ℝ F ξ₀).ker := by rw [hder]; infer_instance
  set good : Set (StripSections D.d p) := {η | ∀ w, IsWhitneyDisk (lowerTorus D) (upperTorus D)
    x.1 y.1 w → IsSectionOf Φ ρ η w → IsDisc A J x y w → w ∈ nonconstantDiscs J x y φ}
  have hgood : ξ₀ ∈ interior good := mem_interior_iff_mem_nhds.2
    ((eventually_forall_disc_mem h hp hp' (hdisc u).1 hξ₀
      (eventually_mem_nonconstantDiscs u.2)).mono fun η hη w hw hwη hwd => hη w hw hwη hwd)
  refine exists_chart_of_sections (r := ∞) (by simp) hU hFsm
    (fun (v : nonconstantDiscs J x y φ) ξ => IsSectionOf Φ ρ ξ v.1) hξ₀
    (fun v ξ hξ => ⟨⟨mem_univ _, hξ.1⟩, IsDisc.stripMap_eq_zero
      (F := fun _ : P => J) h (hdisc v) hξ⟩)
    (fun v ξ η hξ hη => eq_of_isSectionOf h hp hp' hξ hη)
    (fun v w ξ hv hw => Subtype.ext (hv.disc_unique (hdisc v).1 (hdisc w).1 hw))
    isOpen_interior hgood ?_ ?_ ?_ (by rw [hder]; exact hsurj) (by rw [hder]; exact hn)
  · intro ξ hξN hξU hzero
    obtain ⟨v, hv, hvh, hvξ⟩ := exists_disc_of_stripMap_eq_zero (J := fun _ : P => J.1) hp
      hp' h (c := 0) J.2.1 x.2 y.2 hξU.2 hzero
    exact ⟨⟨v, interior_subset hξN v hv hvξ ⟨hv, hvh⟩⟩, hvξ⟩
  · intro v ξ hξ _ O hO
    filter_upwards [((continuous_const.prodMk continuous_subtype_val).tendsto v).eventually
      (eventually_exists_section_mem h hp hp' hindex (hdisc v) hξ hsmooth hO)] with w hw
    obtain ⟨⟨η, hη⟩, hall⟩ := hw (hdisc w)
    exact ⟨η, hall η hη, hη⟩
  · intro v ξ hξ _ O hO
    obtain ⟨O', hO', hsub⟩ := (mem_nhds_subtype _ v O).1 hO
    filter_upwards [eventually_forall_disc_mem h hp hp' (hdisc v).1 hξ hO'] with η hη w hwη
    exact hsub (hη w.1 (hdisc w).1 hwη)

/-- At a regular disc the kernel of the linearisation has the dimension of the Maslov index. -/
theorem finiteDimensional_ker_and_finrank_eq (hindex : HasDiscIndex A p)
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (h : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    (u : nonconstantDiscs J x y φ) {ξ₀ : StripSections D.d p} (hξ₀ : IsSectionOf Φ ρ ξ₀ u.1)
    (hsurj : Function.Surjective (linearisation Φ J.1 ξ₀)) {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) :
    FiniteDimensional ℝ (linearisation Φ J.1 ξ₀).ker ∧
      (Module.finrank ℝ (linearisation Φ J.1 ξ₀).ker : ℤ) = μ := by
  obtain ⟨⟨-, hW, hcls, hhol⟩, -⟩ := u.2
  obtain ⟨hfred, hind⟩ := hindex J x y u.1 ⟨hW, hhol⟩ Φ Ψ V W ρ R h ξ₀ hξ₀
  have hμ' := hind μ (by rw [hcls]; exact hμ)
  rw [LinearMap.index, LinearMap.range_eq_top.2 hsurj] at hμ'
  have hq : Module.finrank ℝ
      (Lp (Fin D.d → ℂ) p (volume.restrict strip) ⧸
        (⊤ : Submodule ℝ (Lp (Fin D.d → ℂ) p (volume.restrict strip)))) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [hq, Nat.cast_zero, sub_zero] at hμ'
  exact ⟨hfred.finite_ker, hμ'⟩

/-- The translations preserve the non-constant discs of a class. -/
theorem translate_mem_nonconstantDiscs
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ nonconstantDiscs J x y φ) (τ : ℝ) : translate τ u ∈ nonconstantDiscs J x y φ :=
  ⟨translate_mem_moduliSpace hu.1 τ, exists_translate_ne hu.2 τ⟩

/-- **Regular discs form a manifold.**  Let every non-constant disc of the class `φ` of index `μ`
be regular.  Then there are none unless `0 < μ`, and each has a chart in `ℝ^μ`. -/
theorem regular_moduli (hp : 2 < p) (hp' : p ≠ ⊤)
    (hindex : HasDiscIndex A p)
    (hsmooth : ∀ (J : A.PathsOf) (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      IsDisc A J x y v → IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) v ∧
        HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) v x.1 y.1)
    (hreg : ∀ u ∈ nonconstantDiscs J x y φ,
      IsRegularDisc p J.1 (lowerTorus D) (upperTorus D) x.1 y.1 u)
    {μ : ℤ} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) :
    (μ ≤ 0 → nonconstantDiscs J x y φ = ∅) ∧ ∀ n : ℕ, μ = n →
      ∀ u : nonconstantDiscs J x y φ, ∃ e : OpenPartialHomeomorph (nonconstantDiscs J x y φ)
        (EuclideanSpace ℝ (Fin n)), u ∈ e.source := by
  have key : ∀ (n : ℕ) (u : nonconstantDiscs J x y φ), μ = n →
      ∃ e : OpenPartialHomeomorph (nonconstantDiscs J x y φ) (EuclideanSpace ℝ (Fin n)),
        u ∈ e.source := by
    intro n u hn
    obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ₀, hξ₀, -, hsurj⟩ := hreg u.1 u.2
    obtain ⟨hfin, hrank⟩ := finiteDimensional_ker_and_finrank_eq hindex h u hξ₀ hsurj hμ
    exact exists_chart_of_regular hp hp' h hindex hsmooth u hξ₀ hsurj (by omega)
  refine ⟨fun hμ0 => eq_empty_iff_forall_notMem.2 fun u hu => ?_, fun n hn u => key n u hn⟩
  obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ₀, hξ₀, -, hsurj⟩ := hreg u hu
  obtain ⟨-, hrank⟩ := finiteDimensional_ker_and_finrank_eq hindex h ⟨u, hu⟩ hξ₀ hsurj hμ
  obtain ⟨e, he⟩ := key 0 ⟨u, hu⟩ (by omega)
  exact not_isolated_of_comp_diskShift_mem
    (fun τ v hv => translate_mem_nonconstantDiscs hv τ) hu hu.2 (isolated_of_chart e he)

end FloerAnalysis.TR
