/-
Tests for Heegaard diagrams of gradient-like flows.
-/
import Canon.Export.Invariant.FlowDiagram
import Canon.Lemmas.Export.LevelCollar
import Canon.Lemmas.Export.SlabFlow
import Canon.Models.Export.CliffordMorseDiagram
import Canon.Models.FloerAnalysis.CliffordSpinClass
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-!
# Tests for Heegaard diagrams of gradient-like flows

The two solid tori of the 3-sphere with a lower and an upper circle of their torus are the
diagram of a flow, of genus one; on `ℝ³` and on four slabs the normal forms have explicit examples.
The pieces of such a diagram are closed, cover the manifold and
have points off each other; the critical values are `0`, `1`, `2`, `3`; the field is compatible
with the diagram in the sense of `Spin^c` structures; the circles lie on the middle surface and
those of different saddles are disjoint.  In an oriented manifold the middle surface is a closed
surface, oriented as the boundary of the lower piece, with the circles on it; only the circles as
sets of points count.  The whole space twice, an open manifold and a lower circle that occurs twice
give no such diagram, and on the sphere neither does an open solid torus.
-/

namespace Export

universe u

open scoped Manifold ContDiff Topology
open Set Filter

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
  {f : M → ℝ} {w : ∀ q : M, TangentSpace (𝓡 3) q} {p : M} {k : ℕ}

open FloerAnalysis.CliffordGradient in
/-- Example. In the 3-sphere the tori `x₀² + x₁² ≤ x₂² + x₃²` and its reverse, the circle of their
common torus with `(x₂, x₃) = (-1, 0) / √2` and that with `(x₀, x₁) = (-1, 0) / √2` are the
diagram of a gradient-like flow of genus one. -/
theorem exists_isDiagramOfFlow_clifford :
    ∃ α β : Fin 1 → Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ u : Circle, (α 0 u : EuclideanSpace ℝ (Fin 4)) =
        !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -(1 / √2), 0]) ∧
      (∀ u : Circle, (β 0 u : EuclideanSpace ℝ (Fin 4)) =
        !₂[-(1 / √2), 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) ∧
      IsDiagramOfFlow {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (q : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (q : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
            (q : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (q : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
        {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (q : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (q : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (q : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (q : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} α β := by
  have hu : ∀ u : Circle, (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := fun u => by
    have := Circle.normSq_coe u
    rw [Complex.normSq_apply] at this
    linarith
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hα : ∀ u : Circle, !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -(1 / √2), 0] ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun u => by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Fin.sum_univ_four, div_pow, h2]
    linarith [hu u]
  have hβ : ∀ u : Circle, !₂[-(1 / √2), 0, (u : ℂ).re / √2, (u : ℂ).im / √2] ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun u => by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Fin.sum_univ_four, div_pow, h2]
    linarith [hu u]
  have h2' : ((1 : ℝ) / √2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, h2]
  refine ⟨fun _ u => ⟨_, hα u⟩, fun _ u => ⟨_, hβ u⟩, fun _ => rfl, fun _ => rfl,
    CliffordMorse.isDiagramOfFlow ?_ ?_⟩
  · refine subset_antisymm (range_subset_iff.2 fun u => ?_) fun q hq => ?_
    · rw [lowerPoints_coord_iff]; simp
    · obtain ⟨e2, e3⟩ := (lowerPoints_coord_iff q).1 hq
      have h := Manifold.sum_sq_of_mem_sphere_fin_four q
      rw [e2, e3, neg_sq, h2'] at h
      obtain ⟨u, hu, hu'⟩ := exists_circle (a := (q : EuclideanSpace ℝ (Fin 4)) 0)
        (b := (q : EuclideanSpace ℝ (Fin 4)) 1) (by linarith)
      exact ⟨u, Subtype.ext (by ext i; fin_cases i <;> simp [hu, hu', e2, e3])⟩
  · refine subset_antisymm (range_subset_iff.2 fun u => ?_) fun q hq => ?_
    · rw [upperPoints_coord_iff]; simp
    · obtain ⟨e0, e1⟩ := (upperPoints_coord_iff q).1 hq
      have h := Manifold.sum_sq_of_mem_sphere_fin_four q
      rw [e0, e1, neg_sq, h2'] at h
      obtain ⟨u, hu, hu'⟩ := exists_circle (a := (q : EuclideanSpace ℝ (Fin 4)) 2)
        (b := (q : EuclideanSpace ℝ (Fin 4)) 3) (by linarith)
      exact ⟨u, Subtype.ext (by ext i; fin_cases i <;> simp [hu, hu', e0, e1])⟩

/-- Example. On `ℝ³` the squared length and the field `x ↦ x` are in normal form of index `0` at
the origin. -/
theorem hasMorseZero_euclidean :
    IsDiagramOfFlow.HasMorseZero (fun x : EuclideanSpace ℝ (Fin 3) => ∑ i, x i ^ 2)
      (fun x => x) 0 0 := by
  refine ⟨OpenPartialHomeomorph.refl _, ?_, mem_univ _, rfl, fun x _ => ⟨by simp, ?_⟩⟩
  · rw [← chartAt_self_eq (x := (0 : EuclideanSpace ℝ (Fin 3)))]
    exact IsManifold.chart_mem_maximalAtlas _
  · show mfderiv (𝓡 3) (𝓡 3) id x x = _
    rw [mfderiv_id]
    refine (PiLp.ext fun i => ?_ : (x : EuclideanSpace ℝ (Fin 3)) = _)
    simp

open HeegaardFloer.FourSlabs in
/-- Example. On four slabs of `ℝ³` the linear fields of the indices `0`, `1`, `2`, `3` about the
centres and the quadratic forms with those values are a self-indexing pair, of genus one. -/
theorem isSelfIndexingPair_slabs :
    IsDiagramOfFlow.IsSelfIndexingPair
      (fun q => SlabFlow.height (fun i => (i : ℕ)) q + ![1, 2, 1, 2] (slabIndex q.1))
      (SlabFlow.field fun i => (i : ℕ)) (centrePoint 0) (centrePoint 3)
      (fun _ : Fin 1 => centrePoint 1) fun _ => centrePoint 2 := by
  set idx : Fin 4 → ℕ := fun i => (i : ℕ)
  have hloc : IsLocallyConstant fun q : slabs => (![1, 2, 1, 2] : Fin 4 → ℝ) (slabIndex q.1) :=
    isLocallyConstant_slabIndex.comp _
  have hs : ∀ i, IsDiagramOfFlow.HasMorseZero
      (fun q => SlabFlow.height idx q + ![1, 2, 1, 2] (slabIndex q.1)) (SlabFlow.field idx)
      (centrePoint i) (idx i) := fun i => by
    obtain ⟨e, he, hp, h0, hfun, hw⟩ := SlabFlow.exists_chart idx i
    refine ⟨e, he, hp, h0, fun q hq => ⟨?_, (hw q hq).trans ?_⟩⟩
    · obtain ⟨hq', hi⟩ := hfun q hq
      simp only [SlabFlow.height, SlabFlow.fieldFun, hi, ← hq', PiLp.inner_apply]
      simp only [Fin.sum_univ_three, diag_apply]
      fin_cases i <;> simp [idx] <;> ring
    · ext j
      rw [diag_apply]
  refine ⟨fun q => ?_, SlabFlow.contMDiff_field idx, fun x y _ => Subsingleton.elim x y,
    fun x y _ => Subsingleton.elim x y, hs 0, fun _ => hs 1, fun _ => hs 2, hs 3, fun q hq => ?_⟩
  · exact ((SlabFlow.contMDiff_height idx).add contMDiff_const q).congr_of_eventuallyEq
      ((hloc.eventually_eq q).mono fun x hx => congrArg (SlabFlow.height idx x + ·) hx)
  · rw [(((SlabFlow.contMDiff_height idx q).mdifferentiableAt (by simp)).hasMFDerivAt.add
      (hasMFDerivAt_const _ _) |>.congr_of_eventuallyEq
      ((hloc.eventually_eq q).mono fun x hx => congrArg (SlabFlow.height idx x + ·) hx)).mfderiv]
    refine lt_of_lt_of_eq ?_ (add_zero _).symm
    refine SlabFlow.height_increases idx q fun h => hq ?_
    rw [SlabFlow.field_eq_zero_iff] at h
    simp only [range_const, mem_union, mem_insert_iff, mem_singleton_iff]
    generalize slabIndex q.1 = i at h
    fin_cases i <;> simp_all

omit [IsManifold (𝓡 3) ∞ M] in
/-- Property. In a normal form the value at the point is the index. -/
theorem IsDiagramOfFlow.HasMorseZero.value_eq (h : IsDiagramOfFlow.HasMorseZero f w p k) :
    f p = k := by
  obtain ⟨e, -, hp, h0, hq⟩ := h
  simpa [h0] using (hq p hp).1

omit [IsManifold (𝓡 3) ∞ M] in
/-- Property. In a normal form the field has a standard zero. -/
theorem IsDiagramOfFlow.HasMorseZero.hasStandardZero
    (h : IsDiagramOfFlow.HasMorseZero f w p k) :
    HeegaardFloer.IsGeneratorSpinClass.HasStandardZero w p k := by
  obtain ⟨e, he, hp, h0, hq⟩ := h
  exact ⟨e, he, hp, h0, fun q hqe => (hq q hqe).2⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- Property. In a normal form the field vanishes at the point. -/
theorem IsDiagramOfFlow.HasMorseZero.field_eq_zero (h : IsDiagramOfFlow.HasMorseZero f w p k) :
    w p = 0 := by
  obtain ⟨e, he, hp, h0, hq⟩ := h
  have hd := OpenPartialHomeomorph.MDifferentiable.mfderiv_injective
    (e := e) (I := 𝓡 3) (I' := 𝓡 3)
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩ hp
  refine hd ((hq p hp).2.trans ?_)
  rw [map_zero, h0]
  ext i
  simp only [PiLp.zero_apply, mul_zero]
  rfl

/-- Property. The function and field of a diagram give a field compatible with it as for `Spin^c`
structures: the zeros are the critical points, those of index at most one inside the lower piece
and the others inside the upper piece. -/
theorem IsDiagramOfFlow.exists_isCompatibleField (h : IsDiagramOfFlow H₁ H₂ α β) :
    ∃ w, HeegaardFloer.IsGeneratorSpinClass.IsCompatibleField H₁ H₂ α β w := by
  obtain ⟨-, -, f, w, a₀, b₀, a, b, ⟨hf, hw, ha, hb, ha₀, hai, hbj, hb₀, hpos⟩, rfl, rfl, hα, hβ⟩ :=
    h
  have e1 := fun i => (hai i).value_eq
  have e2 := fun j => (hbj j).value_eq
  have e0 := ha₀.value_eq
  have e3 := hb₀.value_eq
  push_cast at e0 e1 e2 e3
  have hzero : ∀ q, w q = 0 ↔ q ∈ insert a₀ (range a) ∪ insert b₀ (range b) := fun q => by
    refine ⟨fun h0 => ?_, ?_⟩
    · by_contra hq
      have := hpos q hq
      rw [h0, map_zero] at this
      exact lt_irrefl (0 : ℝ) this
    · rintro ((rfl | ⟨i, rfl⟩) | rfl | ⟨j, rfl⟩)
      exacts [ha₀.field_eq_zero, (hai i).field_eq_zero, hb₀.field_eq_zero, (hbj j).field_eq_zero]
  refine ⟨w, hw, a₀, b₀, a, b, f, 3 / 2, ?_, ?_, ha, hb, ?_, ?_, hzero,
    ⟨ha₀.hasStandardZero, fun i => (hai i).hasStandardZero, fun j => (hbj j).hasStandardZero,
      hb₀.hasStandardZero⟩, hf, fun q hq => hpos q fun hm => hq ((hzero q).2 hm),
    ⟨fun q hq => le_antisymm hq.1 hq.2, fun q hq => lt_of_not_ge hq.2,
      fun q hq => lt_of_not_ge hq.2⟩, fun i => (hα i).trans ?_, fun j => (hβ j).trans ?_⟩
  · rintro q (rfl | ⟨i, rfl⟩) <;> constructor <;> simp [e0, e1] <;> norm_num
  · rintro q (rfl | ⟨j, rfl⟩) <;> constructor <;> simp [e2, e3] <;> norm_num
  · rintro ⟨i, hi⟩
    linarith [e1 i, (congrArg f hi).trans e0]
  · rintro ⟨j, hj⟩
    linarith [e2 j, (congrArg f hj).trans e3]
  · ext q; simp only [mem_ofPred_eq, mem_inter_iff, le_antisymm_iff]
  · ext q; simp only [mem_ofPred_eq, mem_inter_iff, le_antisymm_iff]

/-- Property. Each side has points off the other: the minimum and the maximum. -/
theorem IsDiagramOfFlow.nonempty (h : IsDiagramOfFlow H₁ H₂ α β) :
    (H₁ \ H₂).Nonempty ∧ (H₂ \ H₁).Nonempty := by
  obtain ⟨w, -, a₀, b₀, a, b, f, c, ha, hb, -⟩ := h.exists_isCompatibleField
  exact ⟨⟨a₀, ha (mem_insert _ _)⟩, ⟨b₀, hb (mem_insert _ _)⟩⟩

/-- Property. The pieces are closed and cover the manifold. -/
theorem IsDiagramOfFlow.isClosed_union_eq_univ (h : IsDiagramOfFlow H₁ H₂ α β) :
    IsClosed H₁ ∧ IsClosed H₂ ∧ H₁ ∪ H₂ = univ := by
  obtain ⟨-, -, f, w, a₀, b₀, a, b, ⟨hf, -⟩, rfl, rfl, -⟩ := h
  exact ⟨isClosed_le hf.continuous continuous_const, isClosed_le continuous_const hf.continuous,
    eq_univ_of_forall fun q => le_total (f q) (3 / 2)⟩

/-- Property. A smooth function of which the pieces are the sublevel and superlevel sets of
`3 / 2` has no critical values other than `0`, `1`, `2` and `3`. -/
theorem IsDiagramOfFlow.exists_selfIndexing (h : IsDiagramOfFlow H₁ H₂ α β) :
    ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ H₁ = {q | f q ≤ 3 / 2} ∧ H₂ = {q | 3 / 2 ≤ f q} ∧
      ∀ q, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q = 0 → ∃ k : ℕ, k ≤ 3 ∧ f q = k := by
  obtain ⟨-, -, f, w, a₀, b₀, a, b, ⟨hf, -, -, -, ha₀, hai, hbj, hb₀, hpos⟩, rfl, rfl, -⟩ := h
  refine ⟨f, hf, rfl, rfl, fun q hq => ?_⟩
  by_cases hm : q ∈ insert a₀ (range a) ∪ insert b₀ (range b)
  · rcases hm with (rfl | ⟨i, rfl⟩) | rfl | ⟨j, rfl⟩
    exacts [⟨0, by norm_num, ha₀.value_eq⟩, ⟨1, by norm_num, (hai i).value_eq⟩,
      ⟨3, le_rfl, hb₀.value_eq⟩, ⟨2, by norm_num, (hbj j).value_eq⟩]
  · have := hpos q hm
    rw [hq] at this
    exact absurd this (lt_irrefl (0 : ℝ))

/-- Property. The circles lie on the middle surface. -/
theorem IsDiagramOfFlow.range_subset (h : IsDiagramOfFlow H₁ H₂ α β) :
    (∀ i, range (α i) ⊆ H₁ ∩ H₂) ∧ ∀ j, range (β j) ⊆ H₁ ∩ H₂ := by
  obtain ⟨-, -, f, w, a₀, b₀, a, b, -, rfl, rfl, hα, hβ⟩ := h
  exact ⟨fun i => (hα i).trans_subset fun q hq => ⟨hq.1.le, hq.1.ge⟩,
    fun j => (hβ j).trans_subset fun q hq => ⟨hq.1.le, hq.1.ge⟩⟩

/-- Property. The circles of different saddles of one index are disjoint, a trajectory having one
limit in each direction. -/
theorem IsDiagramOfFlow.pairwise_disjoint (h : IsDiagramOfFlow H₁ H₂ α β) :
    (Pairwise fun i j => Disjoint (range (α i)) (range (α j))) ∧
      Pairwise fun i j => Disjoint (range (β i)) (range (β j)) := by
  obtain ⟨-, hT, f, w, a₀, b₀, a, b, ⟨-, hw, hai, hbi, -⟩, -, -, hα, hβ⟩ := h
  have huniq : ∀ {γ γ' : ℝ → M}, IsMIntegralCurve γ w → IsMIntegralCurve γ' w → γ 0 = γ' 0 →
      γ = γ' := fun hγ hγ' h0 =>
    isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (hw.of_le (by simp)) hγ hγ' h0
  refine ⟨fun i j hij => Set.disjoint_left.2 fun q hi hj => ?_,
    fun i j hij => Set.disjoint_left.2 fun q hi hj => ?_⟩
  · rw [hα] at hi hj
    obtain ⟨-, γ, hγ, h0, hl⟩ := hi
    obtain ⟨-, γ', hγ', h0', hl'⟩ := hj
    obtain rfl := huniq hγ hγ' (h0.trans h0'.symm)
    exact hij (hai (tendsto_nhds_unique hl hl'))
  · rw [hβ] at hi hj
    obtain ⟨-, γ, hγ, h0, hl⟩ := hi
    obtain ⟨-, γ', hγ', h0', hl'⟩ := hj
    obtain rfl := huniq hγ hγ' (h0.trans h0'.symm)
    exact hij (hbi (tendsto_nhds_unique hl hl'))

/-- Property. In an oriented manifold the diagram is one on a closed oriented surface: the circles
are those of a surface placed on the common boundary of the two pieces, with the orientation as the
boundary of the lower one. -/
theorem IsDiagramOfFlow.exists_isSplittingSurfaceCollar {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} (h : IsDiagramOfFlow H₁ H₂ α β) (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (S : Type u) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S) (_ : IsManifold (𝓡 2) ∞ S)
      (oS : Manifold.Orientation (𝓡 2) S) (C : S × ℝ → M) (a b : Fin g → Circle → S),
      IsSplittingSurfaceCollar oS o H₁ H₂ C ∧
        (∀ i z, α i z = C (a i z, 0)) ∧ ∀ j z, β j z = C (b j z, 0) := by
  have hsub := h.range_subset
  obtain ⟨hc, hT, f, w, a₀, b₀, a, b, ⟨hf, -, -, -, ha₀, hai, hbj, hb₀, hpos⟩, rfl, rfl, -⟩ := h
  obtain ⟨S, i₁, i₂, i₃, i₄, i₅, oS, C, hC⟩ := exists_isSplittingSurfaceCollar_level o hf
    (c := 3 / 2) fun q hq => by
      refine ⟨w q, (hpos q ?_).ne'⟩
      rintro ((rfl | ⟨i, rfl⟩) | rfl | ⟨j, rfl⟩)
      · have := ha₀.value_eq; norm_num [hq] at this
      · have := (hai i).value_eq; norm_num [hq] at this
      · have := hb₀.value_eq; norm_num [hq] at this
      · have := (hbj j).value_eq; norm_num [hq] at this
  have hr := hC.range_zero
  choose x hx using fun i z => hr.ge (hsub.1 i (mem_range_self z))
  choose y hy using fun j z => hr.ge (hsub.2 j (mem_range_self z))
  exact ⟨S, i₁, i₂, i₃, i₄, i₅, oS, C, x, y, hC, fun i z => (hx i z).symm, fun j z => (hy j z).symm⟩

/-- Property. Only the circles as sets of points count, not their parametrisations. -/
theorem isDiagramOfFlow_iff_of_range_eq {α' β' : Fin g → Circle → M}
    (hα : ∀ i, range (α i) = range (α' i)) (hβ : ∀ j, range (β j) = range (β' j)) :
    IsDiagramOfFlow H₁ H₂ α β ↔ IsDiagramOfFlow H₁ H₂ α' β' := by
  simp only [IsDiagramOfFlow, hα, hβ]

/-- Non-example. The whole space as both pieces is the splitting of no flow. -/
theorem not_isDiagramOfFlow_univ : ¬ IsDiagramOfFlow (univ : Set M) univ α β := fun h => by
  simpa using h.nonempty.1

/-- Non-example. A manifold that is not compact has no such diagram. -/
theorem not_isDiagramOfFlow_noncompact [NoncompactSpace M] : ¬ IsDiagramOfFlow H₁ H₂ α β :=
  fun h => noncompact_univ M h.1.isCompact_univ

/-- Non-example. A lower circle that occurs for two saddles is no diagram of a flow. -/
theorem not_isDiagramOfFlow_repeated (α β : Fin 2 → Circle → M) (h : α 0 = α 1) :
    ¬ IsDiagramOfFlow H₁ H₂ α β := fun hf => by
  have hd := hf.pairwise_disjoint.1 (show (0 : Fin 2) ≠ 1 by decide)
  simp only [h, disjoint_self] at hd
  exact (range_nonempty (α 1)).ne_empty hd

open FloerAnalysis.CliffordGradient in
/-- Non-example. A piece without its surface, as the torus `x₀² + x₁² < x₂² + x₃²`, is no piece of
such a diagram. -/
theorem not_isDiagramOfFlow_openTorus
    (α β : Fin 1 → Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsDiagramOfFlow {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (q : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (q : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 <
            (q : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (q : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (q : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (q : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (q : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (q : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} α β := by
  intro h
  obtain ⟨-, -, f, w, a₀, b₀, a, b, -, h1, h2, hα, -⟩ := h
  obtain ⟨hl, hu⟩ := (hα 0).subset (mem_range_self 1)
  have m1 : α 0 1 ∈ {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (q : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (q : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 <
            (q : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (q : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} :=
    h1 ▸ hl.le
  have m2 : α 0 1 ∈ {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (q : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (q : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (q : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (q : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} :=
    h2 ▸ hl.ge
  exact absurd m1.out (not_lt.2 m2.out)

end Export
