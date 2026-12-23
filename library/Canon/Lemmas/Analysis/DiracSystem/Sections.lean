/-
Readings of the smooth sections of a metric bundle over a closed manifold.
-/
import Canon.Lemmas.Analysis.DiracSystem.Readings
import Canon.Lemmas.Manifold.Integral.Partition
import Canon.Manifold.ChartFrame

/-!
# Smooth sections over a closed manifold

Over the domain of every preferred chart of a closed manifold the fibres of a bundle with metric
are identified orthogonally with a fixed inner product space `F`, the changes of identification
are smooth, and a positive density is given. With the inner product integrated by a partition of
unity the smooth sections form an inner product space with readings in finitely many charts: a
smooth function with compact support in a chart is a section, pairings against it are computed
there, and the sum of such sections glues local limits.

## Main definitions

* `DiracSystem.SectionCharts`: the data.
* `DiracSystem.SectionCharts.SmoothSection`: the inner product space of sections.
* `DiracSystem.SectionCharts.readings`: its readings.
-/

open MeasureTheory Filter Topology Set Module Function
open scoped RealInnerProductSpace ContDiff Manifold

noncomputable section

namespace DiracSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  (W : M → Type*) [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Orthogonal identifications of fibres with `F` over the preferred charts, and a density. -/
structure SectionCharts [IsManifold I ∞ M] where
  /-- The fibres. -/
  fibre : ∀ x, Submodule ℝ (W x)
  /-- The coordinates of a vector in the chart at `c`. -/
  coord : ∀ _ x : M, W x →ₗ[ℝ] F
  /-- The vector with given coordinates in the chart at `c`. -/
  vector : ∀ _ x : M, F →ₗ[ℝ] W x
  /-- Vectors with given coordinates lie in the fibres. -/
  vector_mem : ∀ c x, x ∈ (extChartAt I c).source → ∀ p, vector c x p ∈ fibre x
  /-- Coordinates and vectors are inverse to each other. -/
  coord_vector : ∀ c x, x ∈ (extChartAt I c).source → ∀ p, coord c x (vector c x p) = p
  /-- Vectors of a fibre are determined by their coordinates. -/
  vector_coord : ∀ c x, x ∈ (extChartAt I c).source → ∀ w ∈ fibre x,
    vector c x (coord c x w) = w
  /-- The inner product of a fibre does not depend on the chart. -/
  inner_coord : ∀ c d x, x ∈ (extChartAt I c).source → x ∈ (extChartAt I d).source →
    ∀ w ∈ fibre x, ∀ w' ∈ fibre x, ⟪coord c x w, coord c x w'⟫ = ⟪coord d x w, coord d x w'⟫
  /-- The changes of coordinates are smooth. -/
  contDiffOn_transition : ∀ c d, ∀ f : E → F, ∀ O ⊆ (extChartAt I c).target,
    (∀ y ∈ O, (extChartAt I c).symm y ∈ (extChartAt I d).source) → ContDiffOn ℝ ∞ f O →
      ContDiffOn ℝ ∞ (fun y => coord c ((extChartAt I c).symm y)
        (vector d ((extChartAt I c).symm y) (f y))) O
  /-- The density. -/
  density : M → ℝ
  /-- The coefficient of the density in a chart is smooth. -/
  contDiffOn_density : ∀ c, ContDiffOn ℝ ∞ (fun y => Manifold.chartJac I c
    ((extChartAt I c).symm y) * density ((extChartAt I c).symm y)) (extChartAt I c).target
  /-- The coefficient of the density in a chart is positive. -/
  density_pos : ∀ c, ∀ x ∈ (extChartAt I c).source, 0 < Manifold.chartJac I c x * density x

namespace SectionCharts

variable {I M W F} [IsManifold I ∞ M] (X : SectionCharts I M W F)

/-- The reading of a family of vectors in the chart at `c`. -/
def reading (c : M) (p : ∀ x, W x) : E → F := fun y =>
  X.coord c ((extChartAt I c).symm y) (p ((extChartAt I c).symm y))

/-- The smooth sections. -/
def sections : Submodule ℝ (∀ x, W x) where
  carrier := {p | (∀ x, p x ∈ X.fibre x) ∧
    ∀ c, ContDiffOn ℝ ∞ (X.reading c p) (extChartAt I c).target}
  add_mem' := fun hp hq => ⟨fun x => add_mem (hp.1 x) (hq.1 x),
    fun c => ((hp.2 c).add (hq.2 c)).congr fun _ _ => map_add _ _ _⟩
  zero_mem' := ⟨fun _ => zero_mem _, fun _ => contDiffOn_const.congr fun _ _ => map_zero _⟩
  smul_mem' := fun r _ hp => ⟨fun x => Submodule.smul_mem _ r (hp.1 x),
    fun c => ((hp.2 c).const_smul r).congr fun _ _ => map_smul _ _ _⟩

/-- The inner product space of smooth sections. -/
abbrev SmoothSection : Type _ := X.sections

/-- The reading of a smooth section, linearly. -/
def readingLinear (c : M) : X.sections →ₗ[ℝ] (E → F) where
  toFun p := X.reading c p.1
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

/-- The integrand of the inner product of two sections, as a density on the manifold: the density
times the inner product in the chart at the point. -/
def innerDensity (p q : ∀ x, W x) (x : M) : ℝ :=
  X.density x * ⟪X.coord x x (p x), X.coord x x (q x)⟫

/-- In every chart the integrand is given by the reading. -/
theorem innerDensity_eq {p q : ∀ x, W x} (hp : ∀ x, p x ∈ X.fibre x) (hq : ∀ x, q x ∈ X.fibre x)
    {c x : M} (hx : x ∈ (extChartAt I c).source) :
    X.innerDensity p q x = X.density x * ⟪X.coord c x (p x), X.coord c x (q x)⟫ := by
  rw [innerDensity, X.inner_coord x c x (mem_extChartAt_source x) hx _ (hp x) _ (hq x)]

/-- The integrand is a continuous density. -/
theorem isContinuousDensity_innerDensity (p q : X.sections) :
    Manifold.IsContinuousDensity I (X.innerDensity p.1 q.1) := by
  intro c
  have h : ContinuousOn (fun y => (Manifold.chartJac I c ((extChartAt I c).symm y) *
      X.density ((extChartAt I c).symm y)) * ⟪X.reading c p.1 y, X.reading c q.1 y⟫)
      (extChartAt I c).target :=
    (X.contDiffOn_density c).continuousOn.mul
      ((p.2.2 c).continuousOn.inner (q.2.2 c).continuousOn)
  refine (h.comp (continuousOn_extChartAt (I := I) c) (extChartAt I c).mapsTo).congr fun x hx => ?_
  simp only [Function.comp_apply, reading, smul_eq_mul, X.innerDensity_eq p.2.1 q.2.1 hx]
  rw [(extChartAt I c).left_inv hx]
  ring

variable [T2Space M] [FiniteDimensional ℝ E] [I.Boundaryless]

/-- The family of vectors with given reading in the chart at `c`, zero off its domain. -/
def ofReading (c : M) (f : E → F) : ∀ x, W x := fun x =>
  open Classical in
  if x ∈ (extChartAt I c).source then X.vector c x (f (extChartAt I c x)) else 0

omit [FiniteDimensional ℝ E] in
/-- A smooth function with compact support in a chart gives a smooth section. -/
theorem ofReading_mem (c : M) {f : E → F} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hU : tsupport f ⊆ (extChartAt I c).target) : X.ofReading c f ∈ X.sections := by
  classical
  refine ⟨fun x => ?_, fun d y hy => ?_⟩
  · rw [ofReading]
    split_ifs with hx
    · exact X.vector_mem c x hx _
    · exact zero_mem _
  set φ := extChartAt I c
  set ψ := extChartAt I d
  have hψc : ContinuousWithinAt ψ.symm ψ.target y := continuousOn_extChartAt_symm (I := I) d y hy
  have hKM : IsClosed (φ.symm '' tsupport f) :=
    (hs.image_of_continuousOn ((continuousOn_extChartAt_symm (I := I) c).mono hU)).isClosed
  have hopen : IsOpen ψ.target := isOpen_extChartAt_target d
  by_cases hyK : ψ.symm y ∈ φ.symm '' tsupport f
  · obtain ⟨z, hz, hzy⟩ := hyK
    have hsrc : ψ.symm y ∈ φ.source := hzy ▸ φ.map_target (hU hz)
    set O := ψ.target ∩ ψ.symm ⁻¹' φ.source with hO
    have hOo : IsOpen O := (continuousOn_extChartAt_symm (I := I) d).isOpen_inter_preimage hopen
      (isOpen_extChartAt_source (I := I) c)
    have hcomp : ContDiffOn ℝ ∞ (fun y => f (φ (ψ.symm y))) O := by
      refine hf.comp_contDiffOn ?_
      refine (contDiffOn_ext_coord_change (I := I) (n := ∞) c d).mono fun y hy => ?_
      exact ⟨hy.1, hy.2⟩
    have h := X.contDiffOn_transition d c _ O inter_subset_left (fun y hy => hy.2) hcomp
    refine ((h.contDiffAt (hOo.mem_nhds ⟨hy, hsrc⟩)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hOo.mem_nhds ⟨hy, hsrc⟩] with w hw
    have hw2 : ψ.symm w ∈ φ.source := hw.2
    simp [reading, ofReading, ψ, φ] at hw2 ⊢
    simp [hw2]
  · refine ((contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_).contDiffWithinAt
    have hn : ∀ᶠ w in 𝓝 y, ψ.symm w ∉ φ.symm '' tsupport f :=
      ((hψc.continuousAt (hopen.mem_nhds hy)).preimage_mem_nhds (hKM.isOpen_compl.mem_nhds hyK))
    filter_upwards [hn] with w hw
    simp only [reading, ofReading]
    split_ifs with hx
    · have hz : φ (ψ.symm w) ∉ tsupport f := fun h' => hw ⟨_, h', φ.left_inv hx⟩
      rw [image_eq_zero_of_notMem_tsupport hz, map_zero, map_zero]
    · rw [map_zero]

variable [CompactSpace M] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

variable (I M) in
/-- The points of the charts that the partition of unity uses. -/
def chartIndex : Finset M :=
  (Manifold.chartPartition I M).1.locallyFinite.finite_nonempty_of_compact.toFinset

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] in
/-- The partition of unity vanishes outside the chosen charts. -/
theorem chartPartition_eq_zero {c : M} (hc : c ∉ chartIndex I M) (x : M) :
    (Manifold.chartPartition I M).1 c x = 0 := by
  by_contra h
  exact hc ((Set.Finite.mem_toFinset _).mpr ⟨x, h⟩)

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] in
/-- The partition of unity on the chosen charts adds up to one. -/
theorem sum_chartPartition (x : M) :
    ∑ c ∈ chartIndex I M, (Manifold.chartPartition I M).1 c x = 1 := by
  rw [← (Manifold.chartPartition I M).1.sum_eq_one (Set.mem_univ x)]
  refine (finsum_eq_sum_of_support_subset _ fun c hc => ?_).symm
  by_contra h
  exact hc (chartPartition_eq_zero h x)

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] in
/-- The partition of unity is supported in the chart domains. -/
theorem tsupport_chartPartition (c : M) :
    tsupport ((Manifold.chartPartition I M).1 c) ⊆ (extChartAt I c).source := by
  rw [extChartAt_source]
  exact (Manifold.chartPartition I M).2 c

/-- The inner product of two sections. -/
def sectionInner (p q : ∀ x, W x) : ℝ :=
  ∑ c ∈ chartIndex I M,
    Manifold.chartIntegral I μ (X.innerDensity p q) c ((Manifold.chartPartition I M).1 c)

/-- The inner product of a section with one supported in a chart is an integral in that chart. -/
theorem sectionInner_ofReading (p : X.sections) (c : M) {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (hU : tsupport f ⊆ (extChartAt I c).target) :
    X.sectionInner μ p.1 (X.ofReading c f) = ∫ y, (Manifold.chartJac I c
      ((extChartAt I c).symm y) * X.density ((extChartAt I c).symm y)) *
        ⟪X.reading c p.1 y, f y⟫ ∂μ := by
  classical
  set φ := extChartAt I c
  set ρ := (Manifold.chartPartition I M).1 with hρ
  set D := X.innerDensity p.1 (X.ofReading c f) with hD
  have hmem := X.ofReading_mem c hf hs hU
  have hKM : IsCompact (φ.symm '' tsupport f) :=
    hs.image_of_continuousOn ((continuousOn_extChartAt_symm (I := I) c).mono hU)
  have hKsrc : φ.symm '' tsupport f ⊆ φ.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact φ.map_target (hU hz)
  have hD0 : ∀ x, x ∉ φ.symm '' tsupport f → D x = 0 := fun x hx => by
    simp only [hD, innerDensity, ofReading]
    split_ifs with h
    · rw [image_eq_zero_of_notMem_tsupport fun h' => hx ⟨_, h', φ.left_inv h⟩]
      simp
    · simp
  obtain ⟨L, hL, hKL, hLs⟩ := exists_compact_between hKM (isOpen_extChartAt_source (I := I) c) hKsrc
  obtain ⟨h, hh0, hh1, -⟩ := exists_continuous_zero_one_of_isClosed (s := (interior L)ᶜ)
    (t := φ.symm '' tsupport f) isOpen_interior.isClosed_compl hKM.isClosed
    (disjoint_compl_right_iff_subset.mpr hKL).symm
  have hsupp : tsupport (fun x => h x) ⊆ φ.source :=
    (closure_minimal (fun x (hx : h x ≠ 0) => interior_subset (by_contra fun hn => hx (hh0 hn)))
      hL.isClosed).trans hLs
  have hDc := X.isContinuousDensity_innerDensity p ⟨_, hmem⟩
  have hDs : HasCompactSupport D := HasCompactSupport.intro hKM hD0
  have h1 : ∀ d ∈ chartIndex I M, Manifold.chartIntegral I μ D d (ρ d) =
      Manifold.chartIntegral I μ D c (fun x => h x * ρ d x) := by
    intro d _
    rw [← Manifold.chartIntegral_congr_chart I μ D d c (fun x => h x * ρ d x) fun x hx => ?_]
    · refine setIntegral_congr_fun (Manifold.measurableSet_extChartAt_target I d) fun y _ => ?_
      by_cases hx : (extChartAt I d).symm y ∈ φ.symm '' tsupport f
      · simp only [hh1 hx, Pi.one_apply, one_mul]
      · simp only [hD0 _ hx, smul_zero]
    · have hx' : h x * ρ d x ≠ 0 := hx
      exact ⟨tsupport_chartPartition d (subset_tsupport _ (right_ne_zero_of_mul hx')),
        hsupp (subset_tsupport _ (left_ne_zero_of_mul hx'))⟩
  rw [sectionInner, Finset.sum_congr rfl h1]
  refine (Manifold.chartIntegral_eq_sum_mul I μ hDs hDc ρ.toPartitionOfUnity (chartIndex I M)
    (fun i ⟨x, hx, _⟩ => ?_) c h.continuous hsupp).symm.trans ?_
  · by_contra hi
    exact hx (chartPartition_eq_zero hi x)
  · rw [Manifold.chartIntegral]
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := φ.target)
      fun y hy => ?_)
    rotate_left
    · rw [image_eq_zero_of_notMem_tsupport fun h' => hy (hU h'), inner_zero_right, mul_zero]
    refine setIntegral_congr_fun (Manifold.measurableSet_extChartAt_target I c) fun y hy => ?_
    have hx : φ.symm y ∈ φ.source := φ.map_target hy
    rw [show extChartAt I c = φ from rfl]
    simp only [hD, X.innerDensity_eq p.2.1 hmem.1 hx, smul_eq_mul, ofReading, reading]
    rw [show extChartAt I c = φ from rfl, if_pos hx, X.coord_vector c _ hx, φ.right_inv hy]
    by_cases hyf : y ∈ tsupport f
    · rw [hh1 ⟨y, hyf, rfl⟩, Pi.one_apply]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hyf, inner_zero_right, mul_zero, mul_zero, mul_zero]

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] in
/-- A section is the sum of its parts in the chosen charts. -/
theorem sum_ofReading (p : X.sections) :
    ∑ d ∈ chartIndex I M, X.ofReading d (fun y =>
      (Manifold.chartPartition I M).1 d ((extChartAt I d).symm y) • X.reading d p.1 y) = p.1 := by
  funext x
  rw [Finset.sum_apply]
  have h : ∀ d, X.ofReading d (fun y =>
      (Manifold.chartPartition I M).1 d ((extChartAt I d).symm y) • X.reading d p.1 y) x =
        (Manifold.chartPartition I M).1 d x • p.1 x := fun d => by
    simp only [ofReading, reading]
    split_ifs with hx
    · rw [(extChartAt I d).left_inv hx, map_smul, X.vector_coord d x hx _ (p.2.1 x)]
    · have h0 : (Manifold.chartPartition I M).1 d x = 0 := by
        by_contra h0
        exact hx (tsupport_chartPartition d (subset_tsupport _ h0))
      rw [h0, zero_smul]
  rw [Finset.sum_congr rfl fun d _ => h d, ← Finset.sum_smul, sum_chartPartition, one_smul]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The weight of a chart integrand is integrable. -/
theorem integrableOn_innerDensity (p q : X.sections) (c : M) {g : M → ℝ} (hg : Continuous g)
    (hgc : tsupport g ⊆ (extChartAt I c).source) :
    IntegrableOn (fun y => (g ((extChartAt I c).symm y) *
      Manifold.chartJac I c ((extChartAt I c).symm y)) •
        X.innerDensity p.1 q.1 ((extChartAt I c).symm y)) (extChartAt I c).target μ :=
  Manifold.integrableOn_chart I μ (HasCompactSupport.of_compactSpace _)
    (X.isContinuousDensity_innerDensity p q) c hg hgc

omit [I.Boundaryless] [μ.IsAddHaarMeasure] in
/-- The chart parts of the inner product of a section with itself are not negative. -/
theorem chartIntegral_innerDensity_self_nonneg (p : X.sections) (c : M) :
    0 ≤ Manifold.chartIntegral I μ (X.innerDensity p.1 p.1) c
      ((Manifold.chartPartition I M).1 c) := by
  refine setIntegral_nonneg (Manifold.measurableSet_extChartAt_target I c) fun y hy => ?_
  have hx := (extChartAt I c).map_target hy
  rw [X.innerDensity_eq p.2.1 p.2.1 hx, smul_eq_mul, mul_assoc, ← mul_assoc (Manifold.chartJac I c _)]
  exact mul_nonneg ((Manifold.chartPartition I M).1.nonneg c _)
    (mul_nonneg (X.density_pos c _ hx).le real_inner_self_nonneg)

/-- A section whose inner product with itself vanishes is zero. -/
theorem eq_zero_of_sectionInner_self (p : X.sections) (h : X.sectionInner μ p.1 p.1 = 0) :
    p = 0 := by
  set ρ := (Manifold.chartPartition I M).1 with hρ
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨c, -, hcx⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (s := chartIndex I M) (f := fun c => ρ c x) (by rw [sum_chartPartition]; exact one_ne_zero)
  have hc : c ∈ chartIndex I M := by_contra fun hn => hcx (chartPartition_eq_zero hn x)
  have hsx : x ∈ (extChartAt I c).source := tsupport_chartPartition c (subset_tsupport _ hcx)
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun d _ =>
    X.chartIntegral_innerDensity_self_nonneg μ p d).mp h c hc
  set f := fun y => (ρ c ((extChartAt I c).symm y) *
    (Manifold.chartJac I c ((extChartAt I c).symm y) * X.density ((extChartAt I c).symm y))) *
      ⟪X.reading c p.1 y, X.reading c p.1 y⟫ with hf
  have hopen : IsOpen (extChartAt I c).target := isOpen_extChartAt_target c
  have hfc : ContinuousOn f (extChartAt I c).target :=
    (((ρ c).contMDiff.continuous.comp_continuousOn (continuousOn_extChartAt_symm (I := I) c)).mul
      (X.contDiffOn_density c).continuousOn).mul ((p.2.2 c).continuousOn.inner (p.2.2 c).continuousOn)
  have hfnn : ∀ y ∈ (extChartAt I c).target, 0 ≤ f y := fun y hy =>
    mul_nonneg (mul_nonneg (ρ.nonneg c _)
      (X.density_pos c _ ((extChartAt I c).map_target hy)).le) real_inner_self_nonneg
  have heq : ∀ y ∈ (extChartAt I c).target, (ρ c ((extChartAt I c).symm y) *
      Manifold.chartJac I c ((extChartAt I c).symm y)) •
        X.innerDensity p.1 p.1 ((extChartAt I c).symm y) = f y := fun y hy => by
    rw [X.innerDensity_eq p.2.1 p.2.1 ((extChartAt I c).map_target hy), smul_eq_mul]
    simp only [hf, reading]
    ring
  have hint : ∫ y in (extChartAt I c).target, f y ∂μ = 0 := by
    rw [← setIntegral_congr_fun (Manifold.measurableSet_extChartAt_target I c) heq]
    exact h0
  have hI : IntegrableOn f (extChartAt I c).target μ :=
    (X.integrableOn_innerDensity μ p p c (ρ c).contMDiff.continuous (tsupport_chartPartition c)).congr_fun
      heq (Manifold.measurableSet_extChartAt_target I c)
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_iff' (Manifold.measurableSet_extChartAt_target I c)).mpr
      (ae_of_all _ hfnn)) hI).mp hint
  have hall := Measure.eqOn_open_of_ae_eq hae hopen hfc continuousOn_const
  have hy := hall ((extChartAt I c).map_source hsx)
  have hd := X.density_pos c x hsx
  simp only [hf, reading] at hy
  rw [(extChartAt I c).left_inv hsx] at hy
  simp only [Pi.zero_apply, mul_eq_zero, inner_self_eq_zero] at hy
  rcases hy with (h1 | h1) | h1
  · exact absurd h1 hcx
  · rw [← mul_eq_zero] at h1
    exact absurd h1 hd.ne'
  · have h2 := X.vector_coord c x hsx _ (p.2.1 x)
    rw [h1, map_zero] at h2
    exact h2.symm

/-- The inner product as a core. -/
@[implicit_reducible]
def innerCore : InnerProductSpace.Core ℝ X.SmoothSection where
  inner p q := X.sectionInner μ p.1 q.1
  conj_inner_symm p q := by
    have h : X.innerDensity q.1 p.1 = X.innerDensity p.1 q.1 := funext fun x => by
      rw [innerDensity, innerDensity, real_inner_comm]
    simp only [sectionInner, h, starRingEnd_apply, star_trivial]
  re_inner_nonneg p := Finset.sum_nonneg fun c _ => X.chartIntegral_innerDensity_self_nonneg μ p c
  definite p h := X.eq_zero_of_sectionInner_self μ p h
  add_left p q r := by
    simp only [sectionInner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Manifold.chartIntegral, Manifold.chartIntegral, Manifold.chartIntegral, ← integral_add
      (X.integrableOn_innerDensity μ p r c ((Manifold.chartPartition I M).1 c).contMDiff.continuous
        (tsupport_chartPartition c))
      (X.integrableOn_innerDensity μ q r c ((Manifold.chartPartition I M).1 c).contMDiff.continuous
        (tsupport_chartPartition c))]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [innerDensity, Submodule.coe_add, Pi.add_apply, LinearMap.map_add, inner_add_left,
      smul_eq_mul]
    ring
  smul_left p q r := by
    simp only [sectionInner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Manifold.chartIntegral, Manifold.chartIntegral, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [innerDensity, Submodule.coe_smul, Pi.smul_apply, LinearMap.map_smul,
      real_inner_smul_left, starRingEnd_apply, star_trivial, smul_eq_mul]
    ring

/-- The smooth sections with the norm of the inner product. -/
abbrev normedAddCommGroup : NormedAddCommGroup X.SmoothSection :=
  (X.innerCore μ).toNormedAddCommGroup

/-- The smooth sections as an inner product space. -/
abbrev innerProductSpace :
    @InnerProductSpace ℝ X.SmoothSection _ (X.normedAddCommGroup μ).toSeminormedAddCommGroup :=
  InnerProductSpace.ofCore _

end SectionCharts

end DiracSystem
