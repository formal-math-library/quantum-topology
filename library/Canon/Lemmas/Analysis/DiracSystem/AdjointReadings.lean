/-
First order systems between the smooth sections of two metric bundles, and their adjoints.
-/
import Canon.Lemmas.Analysis.DiracSystem.FormalAdjoint
import Canon.Lemmas.Analysis.DiracSystem.SectionReadings

/-!
# Systems between two bundles of sections and their adjoints

A linear map between the smooth sections of two metric bundles over a closed manifold that is in
every chart a first order system has a formal adjoint: the sum over the charts of the partition of
unity of the sections made from the weighted formal adjoint in the chart.  It is in every chart
the formal adjoint of the system and is adjoint for the inner products of sections.

## Main results

* `DiracSystem.SectionCharts.IsSystem`: a linear map read in every chart as a system.
* `DiracSystem.SectionCharts.formalAdjoint`: the adjoint.
* `DiracSystem.SectionCharts.isSystem_formalAdjoint`: its readings.
* `DiracSystem.SectionCharts.sectionInner_formalAdjoint`: adjointness.
-/

open MeasureTheory Filter Topology Set Module Function
open scoped RealInnerProductSpace ContDiff Manifold
open ContinuousLinearMap (adjoint)

noncomputable section

namespace DiracSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F₁ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂]
  {ι : Type*} [Fintype ι]

/-- The value of the system with symbol `a` and term `b` of order zero on a function. -/
def systemApply (v : ι → E) (a : ι → E → F₁ →L[ℝ] F₂) (b : E → F₁ →L[ℝ] F₂) (f : E → F₁)
    (y : E) : F₂ :=
  (∑ i, a i y (fderiv ℝ f y (v i))) + b y (f y)

/-- A smooth system maps smooth functions on an open set to smooth functions there. -/
theorem contDiffOn_systemApply {U : Set E} (hU : IsOpen U) {v : ι → E}
    {a : ι → E → F₁ →L[ℝ] F₂} {b : E → F₁ →L[ℝ] F₂} (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    (hb : ContDiffOn ℝ ∞ b U) {f : E → F₁} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (systemApply v a b f) U :=
  (ContDiffOn.sum fun i _ => (ha i).clm_apply
    ((hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)).add (hb.clm_apply hf)

/-- A system does not enlarge supports. -/
theorem systemApply_of_notMem (v : ι → E) (a : ι → E → F₁ →L[ℝ] F₂) (b : E → F₁ →L[ℝ] F₂)
    {f : E → F₁} {y : E} (hy : y ∉ tsupport f) : systemApply v a b f y = 0 := by
  simp [systemApply, fderiv_of_notMem_tsupport ℝ hy, image_eq_zero_of_notMem_tsupport hy]

/-- A system maps a smooth function with compact support in an open set to one. -/
theorem contDiff_systemApply {U : Set E} (hU : IsOpen U) {v : ι → E}
    {a : ι → E → F₁ →L[ℝ] F₂} {b : E → F₁ →L[ℝ] F₂} (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    (hb : ContDiffOn ℝ ∞ b U) {f : E → F₁} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hfU : tsupport f ⊆ U) :
    ContDiff ℝ ∞ (systemApply v a b f) ∧ HasCompactSupport (systemApply v a b f) ∧
      tsupport (systemApply v a b f) ⊆ U := by
  have hsub : support (systemApply v a b f) ⊆ tsupport f := fun y hy =>
    by_contra fun hn => hy (systemApply_of_notMem v a b hn)
  refine ⟨contDiff_iff_contDiffAt.2 fun y => ?_, hs.mono' hsub,
    (closure_minimal hsub (isClosed_tsupport f)).trans hfU⟩
  by_cases hy : y ∈ U
  · exact (contDiffOn_systemApply hU ha hb hf.contDiffOn).contDiffAt (hU.mem_nhds hy)
  · refine (contDiffAt_const (c := (0 : F₂))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds fun h => hy (hfU h)] with z hz
    exact systemApply_of_notMem v a b hz

namespace SectionCharts

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {W₁ : M → Type*} [∀ x, AddCommGroup (W₁ x)] [∀ x, Module ℝ (W₁ x)]
  {W₂ : M → Type*} [∀ x, AddCommGroup (W₂ x)] [∀ x, Module ℝ (W₂ x)]
  (X₁ : SectionCharts I M W₁ F₁) (X₂ : SectionCharts I M W₂ F₂)

/-- A linear map of sections that is in every chart a first order system. -/
structure IsSystem (v : ι → E) (L : X₁.sections →ₗ[ℝ] X₂.sections)
    (a : M → ι → E → F₁ →L[ℝ] F₂) (b : M → E → F₁ →L[ℝ] F₂) : Prop where
  /-- The symbol is smooth. -/
  contDiffOn_symbol : ∀ c i, ContDiffOn ℝ ∞ (a c i) (extChartAt I c).target
  /-- The term of order zero is smooth. -/
  contDiffOn_zeroOrder : ∀ c, ContDiffOn ℝ ∞ (b c) (extChartAt I c).target
  /-- The map in a chart. -/
  read_apply : ∀ c p, ∀ y ∈ (extChartAt I c).target,
    X₂.reading c (L p).1 y = systemApply v (a c) (b c) (X₁.reading c p.1) y

variable [T2Space M] [FiniteDimensional ℝ E] [I.Boundaryless]
  {v : ι → E} {L : X₁.sections →ₗ[ℝ] X₂.sections}
  {a : M → ι → E → F₁ →L[ℝ] F₂} {b : M → E → F₁ →L[ℝ] F₂}

omit [FiniteDimensional ℝ E] in
variable {X₁ X₂} in
/-- The image of a section supported in a chart is made from the system in that chart. -/
theorem IsSystem.apply_ofReading (h : X₁.IsSystem X₂ v L a b) (c : M) {f : E → F₁}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (hU : tsupport f ⊆ (extChartAt I c).target) :
    (L ⟨_, X₁.ofReading_mem c hf hs hU⟩).1 = X₂.ofReading c (systemApply v (a c) (b c) f) := by
  set φ := extChartAt I c
  set q₀ : X₁.sections := ⟨_, X₁.ofReading_mem c hf hs hU⟩ with hq₀
  funext x
  by_cases hx : x ∈ φ.source
  · have hy := φ.map_source hx
    have hev : X₁.reading c q₀.1 =ᶠ[𝓝 (φ x)] f :=
      ((isOpen_extChartAt_target c).eventually_mem hy).mono fun z hz =>
        X₁.reading_ofReading c f hz
    have h1 := h.read_apply c q₀ (φ x) hy
    rw [systemApply, hev.fderiv_eq, hev.self_of_nhds, reading, φ.left_inv hx] at h1
    rw [ofReading, if_pos hx, systemApply, ← h1]
    exact (X₂.vector_coord c x hx _ ((L q₀).2.1 x)).symm
  · have hK : IsClosed (φ.symm '' tsupport f) := (hs.image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I) c).mono hU)).isClosed
    have hxK : x ∉ φ.symm '' tsupport f := by
      rintro ⟨z, hz, rfl⟩
      exact hx (φ.map_target (hU hz))
    set ψ := extChartAt I x
    have hz : X₁.reading x q₀.1 =ᶠ[𝓝 (ψ x)] fun _ => 0 := by
      have hn := (continuousAt_extChartAt_symm (I := I) x).preimage_mem_nhds
        (t := (φ.symm '' tsupport f)ᶜ) (by
          rw [ψ.left_inv (mem_extChartAt_source x)]; exact hK.isOpen_compl.mem_nhds hxK)
      filter_upwards [hn] with z hz
      simp only [reading, hq₀, ofReading]
      split_ifs with hzs
      · rw [image_eq_zero_of_notMem_tsupport fun h' => hz ⟨_, h', φ.left_inv hzs⟩, map_zero,
          map_zero]
      · rw [map_zero]
    have h1 := h.read_apply x q₀ (ψ x) (mem_extChartAt_target x)
    rw [systemApply, hz.fderiv_eq, hz.self_of_nhds] at h1
    simp only [fderiv_const_apply, zero_apply, map_zero, Finset.sum_const_zero,
      add_zero, reading] at h1
    rw [ψ.left_inv (mem_extChartAt_source x)] at h1
    rw [ofReading, if_neg hx, ← X₂.vector_coord x x (mem_extChartAt_source x) _ ((L q₀).2.1 x),
      h1, map_zero]

variable [CompleteSpace F₁] [CompleteSpace F₂]

/-- The symbol of the formal adjoint in a chart. -/
def adjointSymbol (a : M → ι → E → F₁ →L[ℝ] F₂) (c : M) (i : ι) (y : E) : F₂ →L[ℝ] F₁ :=
  -adjoint (a c i y)

/-- The term of order zero of the formal adjoint in a chart. -/
def adjointZero (v : ι → E) (a : M → ι → E → F₁ →L[ℝ] F₂) (b : M → E → F₁ →L[ℝ] F₂) (c : M) :
    E → F₂ →L[ℝ] F₁ :=
  formalAdjointZero v (X₁.chartDensity c) (a c) (b c)

omit [T2Space M] [FiniteDimensional ℝ E] in
variable {X₁ X₂} in
/-- The coefficients of the formal adjoint in a chart are smooth. -/
theorem IsSystem.contDiffOn_adjoint (h : X₁.IsSystem X₂ v L a b) (c : M) :
    (∀ i, ContDiffOn ℝ ∞ (adjointSymbol a c i) (extChartAt I c).target) ∧
      ContDiffOn ℝ ∞ (X₁.adjointZero v a b c) (extChartAt I c).target :=
  ⟨fun i => (contDiff_adjoint.comp_contDiffOn (h.contDiffOn_symbol c i)).neg,
    contDiffOn_formalAdjointZero (isOpen_extChartAt_target c) v (X₁.contDiffOn_density c)
      (fun _ hy => (X₁.density_pos c _ ((extChartAt I c).map_target hy)).ne')
      (h.contDiffOn_symbol c) (h.contDiffOn_zeroOrder c)⟩

variable [CompactSpace M]

/-- The part of the formal adjoint of a system in a chart of the partition of unity. -/
def adjointPart (v : ι → E) (a : M → ι → E → F₁ →L[ℝ] F₂) (b : M → E → F₁ →L[ℝ] F₂)
    (c : M) (q : ∀ x, W₂ x) : ∀ x, W₁ x :=
  X₁.ofReading c fun y => (Manifold.chartPartition I M).1 c ((extChartAt I c).symm y) •
    systemApply v (adjointSymbol a c) (X₁.adjointZero v a b c) (X₂.reading c q) y

variable {X₁ X₂} in
/-- The part of the formal adjoint in a chart is a section. -/
theorem IsSystem.adjointPart_mem (h : X₁.IsSystem X₂ v L a b) (c : M) (q : X₂.sections) :
    X₁.adjointPart X₂ v a b c q.1 ∈ X₁.sections := by
  obtain ⟨χ, hχ, hs, hsU, hρ⟩ := X₁.exists_weight c (isOpen_extChartAt_target c)
    (image_subset_iff.mpr fun x hx =>
      (extChartAt I c).map_source (tsupport_chartPartition c hx)) subset_rfl
  rw [adjointPart, ← hρ]
  refine X₁.ofReading_mem c (contDiff_smul_of_contDiffOn (isOpen_extChartAt_target c) hχ hsU
    (contDiffOn_systemApply (isOpen_extChartAt_target c) (h.contDiffOn_adjoint c).1
      (h.contDiffOn_adjoint c).2 (q.2.2 c)))
    (hs.mono fun y hy => by contrapose! hy; simp [notMem_support.1 hy]) ((closure_mono fun y hy =>
      by contrapose! hy; simp [notMem_support.1 hy]).trans hsU)

/-- The part of the formal adjoint in a chart, linearly. -/
def adjointPartLinear (h : X₁.IsSystem X₂ v L a b) (c : M) :
    X₂.sections →ₗ[ℝ] X₁.sections where
  toFun q := ⟨_, h.adjointPart_mem c q⟩
  map_add' p q := by
    refine Subtype.ext (funext fun x => ?_)
    simp only [adjointPart, ofReading, Submodule.coe_add, Pi.add_apply]
    split_ifs with hx
    · have hy := (extChartAt I c).map_source hx
      have hO := isOpen_extChartAt_target (I := I) c
      rw [← map_add, ← smul_add]
      congr 2
      have e : X₂.reading c (p.1 + q.1) = X₂.reading c p.1 + X₂.reading c q.1 :=
        funext fun _ => map_add _ _ _
      simp only [systemApply, e, Pi.add_apply, map_add,
        fderiv_add (((p.2.2 c).contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp))
          (((q.2.2 c).contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)),
        add_apply, Finset.sum_add_distrib]
      abel
    · rw [add_zero]
  map_smul' r p := by
    refine Subtype.ext (funext fun x => ?_)
    simp only [adjointPart, ofReading, Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]
    split_ifs with hx
    · have e : X₂.reading c (r • p.1) = r • X₂.reading c p.1 := funext fun _ => map_smul _ _ _
      have hd := ((p.2.2 c).contDiffAt ((isOpen_extChartAt_target (I := I) c).mem_nhds
        ((extChartAt I c).map_source hx))).differentiableAt (by simp)
      rw [← map_smul, smul_comm]
      congr 2
      simp only [systemApply, e, Pi.smul_apply, map_smul, fderiv_const_smul hd, smul_apply,
        smul_add, Finset.smul_sum]
    · rw [smul_zero]

/-- The formal adjoint of a system. -/
def formalAdjoint (h : X₁.IsSystem X₂ v L a b) : X₂.sections →ₗ[ℝ] X₁.sections :=
  ∑ c ∈ chartIndex I M, X₁.adjointPartLinear X₂ h c

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The formal adjoint is adjoint for the inner products of sections with the same density. -/
theorem sectionInner_formalAdjoint (hden : X₂.density = X₁.density)
    (h : X₁.IsSystem X₂ v L a b) (p : X₁.sections) (q : X₂.sections) :
    X₂.sectionInner μ (L p).1 q.1 = X₁.sectionInner μ p.1 (X₁.formalAdjoint X₂ h q).1 := by
  let _ := X₁.normedAddCommGroup μ
  let _ := X₁.innerProductSpace μ
  let _ := X₂.normedAddCommGroup μ
  let _ := X₂.innerProductSpace μ
  choose χ hχ hs hsU hρ using fun c : chartIndex I M =>
    X₁.exists_weight (c : M) (isOpen_extChartAt_target (c : M))
      (image_subset_iff.mpr fun x hx =>
        (extChartAt I (c : M)).map_source (tsupport_chartPartition _ hx)) subset_rfl
  set f := fun (c : chartIndex I M) y => χ c y • X₁.reading c p.1 y with hf
  have hfs : ∀ c, ContDiff ℝ ∞ (f c) := fun c =>
    contDiff_smul_of_contDiffOn (isOpen_extChartAt_target _) (hχ c) (hsU c) (p.2.2 _)
  have hfc : ∀ c, HasCompactSupport (f c) := fun c =>
    (hs c).mono fun y hy => by contrapose! hy; simp [f, notMem_support.1 hy]
  have hfU : ∀ c : chartIndex I M, tsupport (f c) ⊆ (extChartAt I (c : M)).target := fun c =>
    (closure_mono fun y hy => by contrapose! hy; simp [f, notMem_support.1 hy]).trans (hsU c)
  set P : chartIndex I M → X₁.SmoothSection := fun c =>
    ⟨_, X₁.ofReading_mem c (hfs c) (hfc c) (hfU c)⟩ with hP
  set Q : chartIndex I M → X₁.SmoothSection := fun c => X₁.adjointPartLinear X₂ h c q with hQ
  have hp : (p : X₁.SmoothSection) = ∑ c, P c := by
    refine Subtype.ext ?_
    rw [Submodule.coe_sum, ← X₁.sum_ofReading p, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun c _ => (hρ c _).symm
  have hq : (X₁.formalAdjoint X₂ h q : X₁.SmoothSection) = ∑ c, Q c := by
    rw [formalAdjoint, LinearMap.sum_apply, ← Finset.sum_coe_sort]
  show ⟪(L p : X₂.SmoothSection), (q : X₂.SmoothSection)⟫ =
    ⟪(p : X₁.SmoothSection), (X₁.formalAdjoint X₂ h q : X₁.SmoothSection)⟫
  rw [hq, inner_sum]
  conv_lhs => rw [hp, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun c _ => ?_
  set φ := extChartAt I (c : M)
  obtain ⟨hLs, hLc, hLU⟩ := contDiff_systemApply (v := v) (isOpen_extChartAt_target (c : M))
    (h.contDiffOn_symbol c) (h.contDiffOn_zeroOrder c) (hfs c) (hfc c) (hfU c)
  set A := systemApply v (adjointSymbol a c) (X₁.adjointZero v a b c) (X₂.reading c q.1)
  have hgs : ContDiff ℝ ∞ fun y => χ c y • A y :=
    contDiff_smul_of_contDiffOn (isOpen_extChartAt_target _) (hχ c) (hsU c)
      (contDiffOn_systemApply (isOpen_extChartAt_target _) (h.contDiffOn_adjoint c).1
        (h.contDiffOn_adjoint c).2 (q.2.2 c))
  have hgc : HasCompactSupport fun y => χ c y • A y :=
    (hs c).mono fun y hy => by contrapose! hy; simp [notMem_support.1 hy]
  have hgU : tsupport (fun y => χ c y • A y) ⊆ φ.target :=
    (closure_mono fun y hy => by contrapose! hy; simp [notMem_support.1 hy]).trans (hsU c)
  have hQc : (Q c).1 = X₁.ofReading c fun y => χ c y • A y := (hρ c A).symm
  show X₂.sectionInner μ (L (P c)).1 q.1 = X₁.sectionInner μ p.1 (Q c).1
  rw [hQc, X₁.sectionInner_ofReading μ p c hgs hgc hgU, hP, h.apply_ofReading c (hfs c) (hfc c)
    (hfU c)]
  refine ((real_inner_comm (⟨_, X₂.ofReading_mem c hLs hLc hLU⟩ : X₂.SmoothSection)
    (q : X₂.SmoothSection)).symm.trans
      (X₂.sectionInner_ofReading μ q c hLs hLc hLU)).trans ?_
  refine Eq.trans ?_ ((integral_inner_formalAdjoint (μ := μ) (isOpen_extChartAt_target (c : M))
    (hfc c) (hfU c) v ((X₁.contDiffOn_density c).of_le (by simp))
    (fun _ hy => (X₁.density_pos (c : M) _ (φ.map_target hy)).ne')
    (fun i => (h.contDiffOn_symbol c i).of_le (by simp)) (h.contDiffOn_zeroOrder c).continuousOn
    ((hfs c).contDiffOn.of_le (by simp)) ((q.2.2 c).of_le (by simp))
    (.inl fun x hx => image_eq_zero_of_notMem_tsupport hx)).trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hden, systemApply, real_inner_comm (X₂.reading (c : M) q.1 y)]
  · refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hf, real_inner_smul_left, real_inner_smul_right]
    rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- In every chart the formal adjoint of a system is the formal adjoint of its reading. -/
theorem isSystem_formalAdjoint (hden : X₂.density = X₁.density) (h : X₁.IsSystem X₂ v L a b) :
    X₂.IsSystem X₁ v (X₁.formalAdjoint X₂ h) (adjointSymbol a) (X₁.adjointZero v a b) := by
  refine ⟨fun c => (h.contDiffOn_adjoint c).1, fun c => (h.contDiffOn_adjoint c).2,
    fun c q y₀ hy₀ => ?_⟩
  borelize E
  set μ : Measure E := Measure.addHaar
  set φ := extChartAt I c
  set L' := X₁.formalAdjoint X₂ h q
  set A := systemApply v (adjointSymbol a c) (X₁.adjointZero v a b c) (X₂.reading c q.1) with hA
  set d := fun y => X₁.reading c L'.1 y - A y with hd
  have hds : ContDiffOn ℝ ∞ d φ.target :=
    (L'.2.2 c).sub (contDiffOn_systemApply (isOpen_extChartAt_target c) (h.contDiffOn_adjoint c).1
      (h.contDiffOn_adjoint c).2 (q.2.2 c))
  obtain ⟨χ, hχ, hχs, hχU, hχr, O, hO, hyO, hO1⟩ :=
    exists_cutoff (isCompact_singleton (x := y₀)) (isOpen_extChartAt_target c)
      (singleton_subset_iff.2 hy₀)
  set f := fun y => χ y • d y with hf
  have hfs : ContDiff ℝ ∞ f :=
    contDiff_smul_of_contDiffOn (isOpen_extChartAt_target c) hχ hχU hds
  have hfc : HasCompactSupport f :=
    hχs.mono fun y hy => by contrapose! hy; simp [hf, notMem_support.1 hy]
  have hfU : tsupport f ⊆ φ.target :=
    (closure_mono fun y hy => by contrapose! hy; simp [hf, notMem_support.1 hy]).trans hχU
  obtain ⟨hLs, hLc, hLU⟩ := contDiff_systemApply (v := v) (isOpen_extChartAt_target c)
    (h.contDiffOn_symbol c) (h.contDiffOn_zeroOrder c) hfs hfc hfU
  let _ := X₁.normedAddCommGroup μ
  let _ := X₁.innerProductSpace μ
  let _ := X₂.normedAddCommGroup μ
  let _ := X₂.innerProductSpace μ
  -- the difference is orthogonal to the test function made from it
  have key : ∫ y, X₁.chartDensity c y * ⟪X₁.reading c L'.1 y, f y⟫ ∂μ =
      ∫ y, X₁.chartDensity c y * ⟪A y, f y⟫ ∂μ := by
    refine ((X₁.sectionInner_ofReading μ L' c hfs hfc hfU).symm.trans
      ((real_inner_comm (⟨_, X₁.ofReading_mem c hfs hfc hfU⟩ : X₁.SmoothSection)
        (L' : X₁.SmoothSection)).trans
        ((X₁.sectionInner_formalAdjoint X₂ μ hden h _ q).symm.trans ?_)))
    rw [h.apply_ofReading c hfs hfc hfU]
    refine ((real_inner_comm (⟨_, X₂.ofReading_mem c hLs hLc hLU⟩ : X₂.SmoothSection)
      (q : X₂.SmoothSection)).symm.trans
        (X₂.sectionInner_ofReading μ q c hLs hLc hLU)).trans ?_
    refine Eq.trans ?_ ((integral_inner_formalAdjoint (μ := μ) (isOpen_extChartAt_target c)
      hfc hfU v ((X₁.contDiffOn_density c).of_le (by simp))
      (fun _ hy => (X₁.density_pos c _ (φ.map_target hy)).ne')
      (fun i => (h.contDiffOn_symbol c i).of_le (by simp)) (h.contDiffOn_zeroOrder c).continuousOn
      (hfs.contDiffOn.of_le (by simp)) ((q.2.2 c).of_le (by simp))
      (.inl fun x hx => image_eq_zero_of_notMem_tsupport hx)).trans ?_)
    · refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [hden, systemApply, real_inner_comm (X₂.reading c q.1 y)]
    · refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [real_inner_comm (f y)]
      rfl
  set e := fun y => χ y • (X₁.chartDensity c y * ‖d y‖ ^ 2) with he
  have hec : Continuous e := continuous_iff_continuousAt.2 fun y => by
    by_cases hy : y ∈ φ.target
    · exact (hχ.continuous.continuousOn.smul ((X₁.contDiffOn_density c).continuousOn.mul
        (hds.continuousOn.norm.pow 2))).continuousAt ((isOpen_extChartAt_target c).mem_nhds hy)
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => hy (hχU h)] with z hz
      simp [he, image_eq_zero_of_notMem_tsupport hz]
  have hes : HasCompactSupport e :=
    hχs.mono fun y hy => by contrapose! hy; simp [he, notMem_support.1 hy]
  have henn : ∀ y, 0 ≤ e y := fun y => by
    by_cases hy : y ∈ φ.target
    · exact mul_nonneg (hχr y).1
        (mul_nonneg (X₁.density_pos c _ (φ.map_target hy)).le (sq_nonneg _))
    · simp [he, image_eq_zero_of_notMem_tsupport fun h => hy (hχU h)]
  have hint : ∀ w : E → F₁, ContinuousOn w φ.target →
      Integrable (fun y => X₁.chartDensity c y * ⟪w y, f y⟫) μ := fun w hw => by
    refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.2 fun y => ?_)
      (hfc.mono fun y hy => by contrapose! hy; simp [notMem_support.1 hy])
    by_cases hy : y ∈ φ.target
    · exact ((X₁.contDiffOn_density c).continuousOn.mul (hw.inner
        hfs.continuous.continuousOn)).continuousAt ((isOpen_extChartAt_target c).mem_nhds hy)
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds fun h => hy (hfU h)] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
  have hzero : ∫ y, e y ∂μ = 0 := by
    rw [← sub_eq_zero.2 key, ← integral_sub (hint _ (L'.2.2 c).continuousOn)
      (hint _ (contDiffOn_systemApply (isOpen_extChartAt_target c) (h.contDiffOn_adjoint c).1
        (h.contDiffOn_adjoint c).2 (q.2.2 c)).continuousOn)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    show χ y • (X₁.chartDensity c y * ‖d y‖ ^ 2) =
      X₁.chartDensity c y * _ - X₁.chartDensity c y * _
    rw [← mul_sub, ← inner_sub_left]
    show _ = X₁.chartDensity c y * ⟪d y, χ y • d y⟫
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, smul_eq_mul]
    ring
  have h0 : e y₀ = 0 := by
    by_contra hne
    exact (hec.integral_pos_of_hasCompactSupport_nonneg_nonzero hes (fun y => henn y) hne).ne'
      hzero
  rw [he] at h0
  simp only [hO1 y₀ (hyO rfl), one_smul] at h0
  have hρ0 : X₁.chartDensity c y₀ ≠ 0 := (X₁.density_pos c _ (φ.map_target hy₀)).ne'
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    ((mul_eq_zero.1 h0).resolve_left hρ0)))

end SectionCharts

end DiracSystem
