import Canon.Hyperbolic.Completion
import Canon.Hyperbolic.ManifoldCompletion
import Canon.Lemmas.Hyperbolic.HalfSpaceGeodesic
import Canon.Lemmas.Hyperbolic.HyperbolicLine
import Canon.Lemmas.Hyperbolic.PathDistanceTopology
import Canon.Lemmas.Hyperbolic.QuotientLoops
import Canon.Lemmas.Hyperbolic.SpaceStructure
import Canon.Lemmas.Topology.HalfLineNotLine

/-!
# Tests for `Hyperbolic.ManifoldStructure.MetricCompletion`

The metric completion of a hyperbolic manifold `M` is complete, and `M`, with its own topology,
is a dense subspace of it. When `M` is connected it is a metric space, in which the distance of
two points of `M` is at most the length of every path that joins them in a chart, and is the
greatest function with this property that satisfies the triangle inequality; every point is the
limit of a Cauchy sequence of points of `M`; and it is the only complete metric space in which
`M` sits isometrically as a dense subset; with its distance and the canonical map it is a
metric completion in the sense of `Hyperbolic.IsMetricCompletion`. For a manifold that develops
into hyperbolic space, distances are at least the hyperbolic distances of the developed points.

Hyperbolic space is complete: its completion adjoins nothing and has the hyperbolic distance,
so that two points of the vertical axis at the heights `a ≤ b` are at distance `log (b / a)`.
The region above a horosphere is not complete: a sequence that descends to the horosphere has
its limit in the completion only. For the hyperbolic line the completion of this region is
computed: the open ray above the height 1 completes to the closed ray, a half-line with its
end point, and at this point the completion is not locally a line, so the completion of a
manifold need not be a manifold. In the region below a horosphere two points are farther apart
than in hyperbolic space: the distance is measured along the paths of the manifold.
-/

namespace Hyperbolic.ManifoldStructure.MetricCompletion

open Set Filter Topology
open scoped ENNReal

section General

variable {d : ℕ} {M : Type*} [TopologicalSpace M]

/-- The metric completion is complete. -/
theorem completeSpace (S : ManifoldStructure d M) : CompleteSpace S.MetricCompletion :=
  inferInstance

/-- The manifold is dense in its metric completion. -/
theorem denseRange_of (S : ManifoldStructure d M) : DenseRange (of S) :=
  UniformSpace.Completion.denseRange_coe (α := S.Metrized)

/-- The manifold, with its own topology, is a subspace of its metric completion: the canonical
map is a topological embedding. So distinct points of the manifold stay distinct in the
completion, and the distance of the manifold gives its topology. -/
theorem isEmbedding_of (S : ManifoldStructure d M) : IsEmbedding (of S) := by
  have := S.t2Space
  have htop : ‹TopologicalSpace M› =
      (S.instPseudoEMetricSpace).toUniformSpace.toTopologicalSpace :=
    TopologicalSpace.ext_nhds fun x => (S.nhds_metrized_eq x).symm
  have hind : IsInducing (of S) :=
    ⟨htop.trans (UniformSpace.Completion.isUniformInducing_coe S.Metrized).isInducing.eq_induced⟩
  exact ⟨hind, hind.injective⟩

/-- A connected hyperbolic manifold sits isometrically in its metric completion: the distance
of the images of two points is their distance in the manifold. -/
theorem edist_of [ConnectedSpace M] (S : ManifoldStructure d M) (x y : M) :
    edist (of S x) (of S y) = S.pathEDist x y :=
  UniformSpace.Completion.edist_eq (α := S.Metrized) x y

/-- The distance of two points is at most the length of every path that joins them in the
domain of a chart, the length being the hyperbolic length of the image under the chart. -/
theorem edist_of_le_eVariationOn [ConnectedSpace M] (S : ManifoldStructure d M)
    {φ : OpenPartialHomeomorph M (Space d)} (hφ : φ ∈ S.atlas) {x y : M} (γ : Path x y)
    (hγ : range γ ⊆ φ.source) :
    edist (of S x) (of S y) ≤ eVariationOn (fun t => φ (γ t)) univ :=
  (edist_of S x y).trans_le (S.pathEDist_le_eVariationOn hφ γ hγ)

/-- The distance is the infimum of the lengths of the paths: every function `e` of two points
that satisfies the triangle inequality and is at most the length of every path in the domain of
a chart is at most the distance. With the bound above and the triangle inequality of the
distance, this determines the distance. -/
theorem le_edist_of [ConnectedSpace M] (S : ManifoldStructure d M) {e : M → M → ℝ≥0∞}
    (htri : ∀ x y z, e x z ≤ e x y + e y z)
    (hle : ∀ φ ∈ S.atlas, ∀ (x y : M) (γ : Path x y), range γ ⊆ φ.source →
      e x y ≤ eVariationOn (fun t => φ (γ t)) univ) (x y : M) :
    e x y ≤ edist (of S x) (of S y) :=
  (ENNReal.le_iInf_sum_zipWith_of_triangle htri (fun x y => le_iInf fun φ => le_iInf fun hφ =>
    le_iInf fun γ => le_iInf fun hγ => hle φ hφ x y γ hγ) x y).trans_eq (edist_of S x y).symm

/-- The completion adjoins limits of Cauchy sequences: every point of the metric completion is
the limit of a Cauchy sequence of points of the manifold. -/
theorem exists_seq_tendsto_of [ConnectedSpace M] (S : ManifoldStructure d M)
    (z : S.MetricCompletion) :
    ∃ u : ℕ → M, CauchySeq (fun k => of S (u k)) ∧ Tendsto (fun k => of S (u k)) atTop (𝓝 z) := by
  obtain ⟨v, hv, hvz⟩ := mem_closure_iff_seq_limit.1 (denseRange_of S z)
  choose u hu using hv
  have h : (fun k => of S (u k)) = v := funext hu
  exact ⟨u, h ▸ hvz.cauchySeq, h ▸ hvz⟩

/-- The metric completion is the only one: every complete metric space `Z` in which the
manifold sits isometrically as a dense subset is identified with it by exactly one isometry
that preserves the points of the manifold. -/
theorem existsUnique_isometryEquiv [ConnectedSpace M] (S : ManifoldStructure d M) {Z : Type*}
    [MetricSpace Z] [CompleteSpace Z] {f : M → Z}
    (hf : ∀ x y, edist (f x) (f y) = edist (of S x) (of S y)) (hd : DenseRange f) :
    ∃! Φ : S.MetricCompletion ≃ᵢ Z, ∀ x, Φ (of S x) = f x := by
  let f' : S.Metrized → Z := f
  have hiso : Isometry f' := fun x y => (hf x y).trans (edist_of S x y)
  have hext : Isometry (UniformSpace.Completion.extension f') := hiso.completion_extension
  have hcoe : ∀ x : M, UniformSpace.Completion.extension f' (of S x) = f x := fun x =>
    UniformSpace.Completion.extension_coe hiso.uniformContinuous x
  have hsurj : Function.Surjective (UniformSpace.Completion.extension f') := by
    have hdense : DenseRange (UniformSpace.Completion.extension f') :=
      hd.mono (by
        rintro _ ⟨x, rfl⟩
        exact ⟨of S x, hcoe x⟩)
    rw [← range_eq_univ, ← hext.isClosedEmbedding.isClosed_range.closure_eq]
    exact hdense.closure_range
  refine ⟨⟨Equiv.ofBijective _ ⟨hext.injective, hsurj⟩, hext⟩, hcoe, fun Ψ hΨ => ?_⟩
  refine IsometryEquiv.ext fun z => ?_
  exact congrFun (UniformSpace.Completion.ext (f := Ψ)
    (g := UniformSpace.Completion.extension f') Ψ.continuous hext.continuous
    fun a => (hΨ a).trans (hcoe a).symm) z

/-- The metric completion of a connected hyperbolic manifold, with its distance and the
canonical map, is a metric completion in the sense of `Hyperbolic.IsMetricCompletion`, for the
distance of the hyperbolic manifold: the space is complete, the manifold is dense in it and the
canonical map preserves distances. -/
theorem isMetricCompletion_of [ConnectedSpace M] (S : ManifoldStructure d M) :
    IsMetricCompletion S.pathEDist (fun z w : S.MetricCompletion => edist z w) (of S) :=
  ⟨inferInstance, fun _ _ => rfl, completeSpace S, denseRange_of S, fun x y => edist_of S x y⟩

/-- When the hyperbolic structure of `M`, a Hausdorff space with a countable basis, is pulled
back by a local homeomorphism `f` to hyperbolic space, a developing map, two points of `M` are
at least as far apart as their images in hyperbolic space. -/
theorem edist_le_edist_of_ofLocalHomeomorph [ConnectedSpace M] [T2Space M]
    [SecondCountableTopology M] {f : M → Space d} (hf : IsLocalHomeomorph f) (x y : M) :
    edist (f x) (f y) ≤
      edist (of (.ofStructure (GX.Structure.ofLocalHomeomorph (Space d ≃ᵢ Space d) hf)) x)
        (of (.ofStructure (GX.Structure.ofLocalHomeomorph (Space d ≃ᵢ Space d) hf)) y) :=
  (edist_le_pathEDist_ofLocalHomeomorph hf x y).trans_eq (edist_of _ x y).symm

end General

section Space

open HalfSpaceModel

variable {n : ℕ}

/-- **Example: hyperbolic space.** Hyperbolic space sits isometrically in its completion: two
points of hyperbolic space are exactly as far apart in the completion as in hyperbolic space.
They are joined by a path whose length is their hyperbolic distance, and no path between them
is shorter. -/
theorem edist_of_selfStructure (x y : HalfSpaceModel n) :
    edist (of (Space.selfStructure (n + 1)) x) (of (Space.selfStructure (n + 1)) y) =
      edist x y := by
  refine le_antisymm ?_ (edist_le_edist_of_ofLocalHomeomorph (d := n + 1)
    (Homeomorph.refl (Space (n + 1))).isLocalHomeomorph x y)
  obtain ⟨γ, hγ⟩ := exists_path_eVariationOn_eq x y
  refine (edist_of (Space.selfStructure (n + 1)) x y).trans_le ?_
  exact (pathEDist_ofLocalHomeomorph_le_eVariationOn (d := n + 1)
    (Homeomorph.refl (Space (n + 1))).isOpenEmbedding γ).trans_eq hγ

/-- The value of the distance on the vertical axis: in the completion of hyperbolic space the
points of the axis at the heights `a ≤ b` are at distance `log (b / a)`. -/
theorem edist_of_selfStructure_axisPoint {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    edist (of (Space.selfStructure (n + 1)) (axisPoint n a ha))
        (of (Space.selfStructure (n + 1)) (axisPoint n b (ha.trans_le hab))) =
      ENNReal.ofReal (Real.log (b / a)) := by
  rw [edist_of_selfStructure, edist_dist, dist_axisPoint,
    abs_of_nonneg (Real.log_nonneg ((one_le_div ha).2 hab))]

/-- Distinct points of hyperbolic space stay distinct in its completion. -/
theorem injective_of_selfStructure :
    Function.Injective (of (Space.selfStructure (n + 1))) := fun x y h => by
  have h0 : edist (of (Space.selfStructure (n + 1)) x) (of (Space.selfStructure (n + 1)) y) =
      0 := by
    rw [h, edist_self]
  exact edist_eq_zero.1 ((edist_of_selfStructure x y).symm.trans h0)

/-- Hyperbolic space is complete: every point of its completion is a point of hyperbolic
space, so the completion adjoins nothing. -/
theorem surjective_of_selfStructure :
    Function.Surjective (of (Space.selfStructure (n + 1))) := by
  have hcomplete : @CompleteSpace (Space.selfStructure (n + 1)).Metrized
      (instPseudoEMetricSpace (Space.selfStructure (n + 1))).toUniformSpace := by
    refine @EMetric.complete_of_cauchySeq_tendsto _
      (instPseudoEMetricSpace (Space.selfStructure (n + 1))) fun u hu => ?_
    let v : ℕ → HalfSpaceModel n := u
    have hv : CauchySeq v := by
      rw [EMetric.cauchySeq_iff] at hu ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hu ε hε
      exact ⟨N, fun j hj k hk => lt_of_le_of_lt
        (edist_le_pathEDist_ofLocalHomeomorph (d := n + 1)
          (Homeomorph.refl (Space (n + 1))).isLocalHomeomorph (v j) (v k)) (hN j hj k hk)⟩
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hv
    have hcont : Continuous fun q : HalfSpaceModel n =>
        ENNReal.ofReal (‖q.1 - p.1‖ / min q.height p.height) :=
      ENNReal.continuous_ofReal.comp
        (((continuous_subtype_val.sub continuous_const).norm).div
          (continuous_height.min continuous_const) fun q => (lt_min q.2 p.2).ne')
    have h0 : Tendsto (fun k => ENNReal.ofReal (‖(v k).1 - p.1‖ / min (v k).height p.height))
        atTop (𝓝 0) := by
      have h : Tendsto (fun k => ENNReal.ofReal (‖(v k).1 - p.1‖ / min (v k).height p.height))
          atTop (𝓝 (ENNReal.ofReal (‖p.1 - p.1‖ / min p.height p.height))) :=
        (hcont.tendsto p).comp hp
      rwa [sub_self, norm_zero, zero_div, ENNReal.ofReal_zero] at h
    refine ⟨p, (@tendsto_iff_edist_tendsto_0 _ _
      (instPseudoEMetricSpace (Space.selfStructure (n + 1))) _ _ _).2 ?_⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
      fun k => (pathEDist_ofLocalHomeomorph_le_eVariationOn (d := n + 1)
        (Homeomorph.refl (Space (n + 1))).isOpenEmbedding (segment (v k) p)).trans
        (eVariationOn_segment_le (v k) p)
  exact @UniformSpace.Completion.surjective_coe_of_completeSpace
    (Space.selfStructure (n + 1)).Metrized
    (instPseudoEMetricSpace (Space.selfStructure (n + 1))).toUniformSpace hcomplete

end Space

section Horoball

open HalfSpaceModel

variable {n : ℕ}

/-- **Example: the region above a horosphere.** The open region of hyperbolic space above the
horosphere of height 1 is a hyperbolic manifold that is not complete: its metric completion
has a point that is not a point of the region. The points of the vertical axis at the heights
`1 + 1 / (k + 1)` form a Cauchy sequence of the region, and its limit would have height 1. -/
theorem not_surjective_of_openStructure :
    ¬ Function.Surjective (of (Space.openStructure (d := n + 1)
      (U := {p : HalfSpaceModel n | 1 < p.height})
      (isOpen_lt continuous_const continuous_height))) := by
  intro hs
  have hU : IsOpen {p : HalfSpaceModel n | 1 < p.height} :=
    isOpen_lt continuous_const continuous_height
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 + 1 / (k + 1) := fun k => by positivity
  have hmem : ∀ k : ℕ, axisPoint n (1 + 1 / (k + 1)) (hpos k) ∈
      {p : HalfSpaceModel n | 1 < p.height} := fun k => by
    change 1 < (axisPoint n (1 + 1 / (k + 1)) (hpos k)).height
    rw [height_axisPoint]
    have : (0 : ℝ) < 1 / (k + 1) := by positivity
    linarith
  let u : ℕ → {p : HalfSpaceModel n | 1 < p.height} := fun k => ⟨_, hmem k⟩
  have hlim : Tendsto (fun k : ℕ => (1 : ℝ) + 1 / (k + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  -- the sequence is a Cauchy sequence of the region
  have hle : ∀ j k : ℕ,
      ManifoldStructure.pathEDist (Space.openStructure (d := n + 1) hU) (u j) (u k) ≤
        edist ((1 : ℝ) + 1 / (j + 1)) (1 + 1 / (k + 1)) := by
    intro j k
    have hseg : ∀ t, segment (u j).1 (u k).1 t ∈ {p : HalfSpaceModel n | 1 < p.height} :=
      fun t => lt_of_lt_of_le (lt_min (u j).2 (u k).2) (min_height_le_segment (u j).1 (u k).1 t)
    refine (pathEDist_openStructure_le hU hseg).trans
      ((eVariationOn_segment_le (u j).1 (u k).1).trans ?_)
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_axisPoint_sub]
    exact div_le_self (abs_nonneg _) (le_min (u j).2.le (u k).2.le)
  let w : ℕ → (Space.openStructure (d := n + 1) hU).Metrized := u
  have hcauchy : CauchySeq w := by
    have hc := hlim.cauchySeq
    rw [EMetric.cauchySeq_iff] at hc ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    exact ⟨N, fun j hj k hk => lt_of_le_of_lt (hle j k) (hN j hj k hk)⟩
  -- it converges in the completion, to a point of the region
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete
    ((UniformSpace.Completion.uniformContinuous_coe _).comp_cauchySeq hcauchy)
  obtain ⟨p, rfl⟩ := hs z
  let q : (Space.openStructure (d := n + 1) hU).Metrized := p
  have hup : Tendsto w atTop (𝓝 q) :=
    (UniformSpace.Completion.isUniformInducing_coe _).isInducing.tendsto_nhds_iff.2 hz
  -- so it converges to this point in hyperbolic space, and the point has height 1
  have hH : Tendsto (fun k => ((u k : {p : HalfSpaceModel n | 1 < p.height}) : HalfSpaceModel n))
      atTop (𝓝 p.1) := by
    refine tendsto_iff_edist_tendsto_0.2 ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_iff_edist_tendsto_0.1 hup) (fun _ => zero_le)
      fun k => edist_le_pathEDist_ofLocalHomeomorph (d := n + 1)
        hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph (u k) p
  have hheight : Tendsto (fun k : ℕ => (1 : ℝ) + 1 / (k + 1)) atTop (𝓝 p.1.height) :=
    ((continuous_height.tendsto p.1).comp hH).congr fun k => height_axisPoint (hpos k)
  have hp : (1 : ℝ) < p.1.height := p.2
  exact hp.ne' (tendsto_nhds_unique hheight hlim)

/-- **Example: an open ray of the hyperbolic line.** The hyperbolic line is the upper
half-space `U¹`: the positive numbers `t`, the heights, with the distance `|log t - log s|`.
Its open ray `t > 1` is a connected hyperbolic manifold of dimension 1, and its metric
completion is the closed ray: the completion is isometric to the half-line `[0, ∞)` by an
isometry that takes the point of the manifold at the height `t` to `log t`. The points of the
manifold are the points of the completion that this isometry takes to positive numbers, so the
completion adjoins one point, the point taken to `0`. -/
theorem exists_isometryEquiv_openStructure_ray :
    ∃ (_ : ConnectedSpace ({p : HalfSpaceModel 0 | 1 < p.height} : Set (Space 1)))
      (Φ : (Space.openStructure (d := 1) (U := {p : HalfSpaceModel 0 | 1 < p.height})
        (isOpen_lt continuous_const continuous_height)).MetricCompletion ≃ᵢ Set.Ici (0 : ℝ)),
      (∀ p, (Φ (of _ p) : ℝ) = Real.log p.1.height) ∧
        ∀ z, z ∈ range (of _) ↔ (0 : ℝ) < Φ z := by
  have hU : IsOpen ({p : HalfSpaceModel 0 | 1 < p.height} : Set (Space 1)) :=
    isOpen_lt continuous_const continuous_height
  have hc : ConnectedSpace ({p : HalfSpaceModel 0 | 1 < p.height} : Set (Space 1)) :=
    connectedSpace_setOf_lt_height (n := 0) 1
  refine ⟨hc, ?_⟩
  -- the distance of two points of the ray
  have hdist : ∀ x y : ({p : HalfSpaceModel 0 | 1 < p.height} : Set (Space 1)),
      ManifoldStructure.pathEDist (Space.openStructure (d := 1) hU) x y =
        edist (Real.log x.1.height) (Real.log y.1.height) := by
    intro x y
    let x' : HalfSpaceModel 0 := x.1
    let y' : HalfSpaceModel 0 := y.1
    refine le_antisymm ?_ ?_
    · have hseg : ∀ t, HalfSpaceModel.segment x' y' t ∈ {p : HalfSpaceModel 0 | 1 < p.height} :=
        fun t => lt_of_lt_of_le (lt_min x.2 y.2) (min_height_le_segment x' y' t)
      exact (pathEDist_openStructure_le hU hseg).trans (eVariationOn_segment_le_edist_log x' y')
    · exact (edist_eq_edist_log x' y').symm.trans_le
        (edist_le_pathEDist_ofLocalHomeomorph (d := 1)
          hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph x y)
  let f : ({p : HalfSpaceModel 0 | 1 < p.height} : Set (Space 1)) → Set.Ici (0 : ℝ) := fun p =>
    ⟨Real.log p.1.height, Real.log_nonneg (le_of_lt p.2)⟩
  have hf : ∀ x y, edist (f x) (f y) =
      edist (of (Space.openStructure (d := 1) hU) x) (of (Space.openStructure (d := 1) hU) y) :=
    fun x y => (hdist x y).symm.trans (edist_of _ x y).symm
  -- every positive number is the logarithm of the height of a point of the ray
  have hsurj : ∀ r : ℝ, 0 < r → ∃ p, (f p : ℝ) = r := by
    intro r hr
    have hpos : (0 : ℝ) < Real.exp r := Real.exp_pos _
    refine ⟨⟨axisPoint 0 (Real.exp r) hpos, ?_⟩, ?_⟩
    · change 1 < (axisPoint 0 (Real.exp r) hpos).height
      rw [height_axisPoint]
      exact Real.one_lt_exp_iff.2 hr
    · change Real.log (axisPoint 0 (Real.exp r) hpos).height = r
      rw [height_axisPoint, Real.log_exp]
  have hd : DenseRange f := by
    rw [Metric.denseRange_iff]
    intro z r hr
    have hz : (0 : ℝ) ≤ z.1 := z.2
    obtain ⟨p, hp⟩ := hsurj (z.1 + r / 2) (by linarith)
    refine ⟨p, ?_⟩
    rw [Subtype.dist_eq, hp, Real.dist_eq]
    have : z.1 - (z.1 + r / 2) = -(r / 2) := by ring
    rw [this, abs_neg, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have : CompleteSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.completeSpace_coe
  obtain ⟨Φ, hΦ, -⟩ := existsUnique_isometryEquiv (Space.openStructure (d := 1) hU) hf hd
  refine ⟨Φ, fun p => congrArg Subtype.val (hΦ p), fun z => ⟨?_, fun hz => ?_⟩⟩
  · rintro ⟨p, rfl⟩
    rw [hΦ p]
    exact Real.log_pos p.2
  · obtain ⟨p, hp⟩ := hsurj (Φ z) hz
    exact ⟨p, Φ.injective ((hΦ p).trans (Subtype.ext hp))⟩

/-- **The completion need not be a manifold.** The open ray `t > 1` of the hyperbolic line is a
hyperbolic manifold of dimension 1, and its metric completion is not a manifold of dimension 1:
it has a point, not a point of the manifold, at which it is not locally a line. No subset of
the completion that contains this point, open or not, is homeomorphic to the real line. -/
theorem exists_forall_isEmpty_homeomorph_real_openStructure_ray :
    ∃ z : (Space.openStructure (d := 1) (U := {p : HalfSpaceModel 0 | 1 < p.height})
        (isOpen_lt continuous_const continuous_height)).MetricCompletion,
      z ∉ range (of _) ∧
        ∀ V : Set (Space.openStructure (d := 1) (U := {p : HalfSpaceModel 0 | 1 < p.height})
          (isOpen_lt continuous_const continuous_height)).MetricCompletion,
          z ∈ V → IsEmpty (V ≃ₜ ℝ) := by
  obtain ⟨_, Φ, -, hΦ⟩ := exists_isometryEquiv_openStructure_ray
  have h0 : ((Φ (Φ.symm ⟨0, self_mem_Ici⟩) : Set.Ici (0 : ℝ)) : ℝ) = 0 := by
    rw [Φ.apply_symm_apply]
  refine ⟨Φ.symm ⟨0, self_mem_Ici⟩, fun hz => ?_, fun V hV => ?_⟩
  · exact absurd ((hΦ _).1 hz) (by rw [h0]; exact lt_irrefl 0)
  · have hc : IsInducing fun z => ((Φ z : Set.Ici (0 : ℝ)) : ℝ) :=
      IsInducing.subtypeVal.comp Φ.toHomeomorph.isInducing
    have hinj : Function.Injective fun z => ((Φ z : Set.Ici (0 : ℝ)) : ℝ) :=
      Subtype.val_injective.comp Φ.injective
    exact hc.isEmpty_homeomorph_real_of_forall_le hinj
      (fun z => h0.le.trans (Φ z).2) hV

end Horoball

section Below

open HalfSpaceModel

/-- **Example: the region below a horosphere.** The distance of the completion is measured
along the paths of the manifold, not in hyperbolic space. The open region of the hyperbolic
plane below the horosphere of height `1 / 2` is a connected hyperbolic manifold, and its points
`(-8, 1 / 4)` and `(8, 1 / 4)` are farther apart in its metric completion than in the
hyperbolic plane, where the shortest path between them rises above the horosphere. -/
theorem exists_edist_lt_edist_of_openStructure :
    ∃ (U : Set (Space 2)) (hU : IsOpen U) (_ : ConnectedSpace U) (x y : U),
      edist (x : Space 2) y <
        edist (of (Space.openStructure hU) x) (of (Space.openStructure hU) y) := by
  have hU : IsOpen {p : HalfSpaceModel 1 | p.height < 1 / 2} :=
    isOpen_lt continuous_height continuous_const
  have hc := connectedSpace_setOf_height_lt (n := 1) (c := 1 / 2) (by norm_num)
  have hx : planePoint (-8) (1 / 4) (by norm_num) ∈ {p : HalfSpaceModel 1 | p.height < 1 / 2} := by
    change (planePoint (-8) (1 / 4) (by norm_num)).height < 1 / 2
    rw [height_planePoint]
    norm_num
  have hy : planePoint 8 (1 / 4) (by norm_num) ∈ {p : HalfSpaceModel 1 | p.height < 1 / 2} := by
    change (planePoint 8 (1 / 4) (by norm_num)).height < 1 / 2
    rw [height_planePoint]
    norm_num
  refine ⟨{p : HalfSpaceModel 1 | p.height < 1 / 2}, hU, hc, ⟨_, hx⟩, ⟨_, hy⟩, ?_⟩
  have h1 := edist_coord_le_pathEDist_ofLocalHomeomorph (n := 1)
    hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph (fun p => le_of_lt p.2) ⟨_, hx⟩ ⟨_, hy⟩ 0
  have h2 : edist (planePoint (-8) (1 / 4) (by norm_num)) (planePoint 8 (1 / 4) (by norm_num)) <
      edist (-8 : ℝ) 8 := by
    rw [edist_dist, edist_dist, Real.dist_eq]
    refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (dist_planePoint_lt.trans_eq ?_)
    norm_num
  rw [planePoint_coe_zero, planePoint_coe_zero] at h1
  exact h2.trans_le (h1.trans_eq (edist_of _ _ _).symm)

end Below

end Hyperbolic.ManifoldStructure.MetricCompletion

/-! ### The distance of a hyperbolic manifold -/

namespace Hyperbolic.PathEDistTests

open Set Filter Topology
open scoped ENNReal

variable {d : ℕ} {M : Type*} [TopologicalSpace M]

/-- The distance is at most the length of every path in the domain of a chart. -/
theorem pathEDist_le_eVariationOn (S : ManifoldStructure d M)
    {φ : OpenPartialHomeomorph M (Space d)} (hφ : φ ∈ S.atlas) {x y : M} (γ : Path x y)
    (hγ : range γ ⊆ φ.source) : S.pathEDist x y ≤ eVariationOn (fun t => φ (γ t)) univ :=
  S.pathEDist_le_eVariationOn hφ γ hγ

/-- The distance is the greatest function with the triangle inequality and this bound. -/
theorem le_pathEDist (S : ManifoldStructure d M) {e : M → M → ℝ≥0∞}
    (htri : ∀ x y z, e x z ≤ e x y + e y z)
    (hle : ∀ φ ∈ S.atlas, ∀ (x y : M) (γ : Path x y), range γ ⊆ φ.source →
      e x y ≤ eVariationOn (fun t => φ (γ t)) univ) (x y : M) : e x y ≤ S.pathEDist x y :=
  ENNReal.le_iInf_sum_zipWith_of_triangle htri (fun x y => le_iInf fun φ => le_iInf fun hφ =>
    le_iInf fun γ => le_iInf fun hγ => hle φ hφ x y γ hγ) x y

/-- Points that no path joins are at distance `∞`. -/
theorem pathEDist_eq_top_of_not_joined (S : ManifoldStructure d M) {x y : M}
    (h : ¬ Joined x y) : S.pathEDist x y = ⊤ := by
  classical
  let e : M → M → ℝ≥0∞ := fun a b => if Joined a b then 0 else ⊤
  have hle := le_pathEDist S (e := e) (fun a b c => ?_) (fun φ _ a b γ _ => ?_) x y
  · simpa [e, h] using hle
  · by_cases hab : Joined a b
    · by_cases hbc : Joined b c
      · simp [e, hab, hbc, hab.trans hbc]
      · simp [e, hbc]
    · simp [e, hab]
  · simp [e, show Joined a b from ⟨γ⟩]

/-- The distance of a connected manifold is finite. -/
theorem pathEDist_ne_top [ConnectedSpace M] (S : ManifoldStructure d M) (x y : M) :
    S.pathEDist x y ≠ ⊤ :=
  S.pathEDist_ne_top x y

/-- Near each point the distance is the hyperbolic distance in a chart. -/
theorem exists_mem_nhds_pathEDist_eq (S : ManifoldStructure d M)
    {φ : OpenPartialHomeomorph M (Space d)} (hφ : φ ∈ S.atlas) {x : M} (hx : x ∈ φ.source) :
    ∃ W ∈ 𝓝 x, ∀ y ∈ W, ∀ z ∈ W, S.pathEDist y z = edist (φ y) (φ z) :=
  let ⟨W, hW, _, h⟩ := S.exists_mem_nhds_pathEDist_eq hφ hx
  ⟨W, hW, h⟩

/-- **Value: hyperbolic space.** The distance of its own structure is the hyperbolic distance. -/
theorem pathEDist_selfStructure (n : ℕ) (x y : HalfSpaceModel n) :
    (Space.selfStructure (n + 1)).pathEDist x y = edist x y := by
  refine le_antisymm ?_ (edist_le_pathEDist_ofLocalHomeomorph (d := n + 1)
    (Homeomorph.refl (Space (n + 1))).isLocalHomeomorph x y)
  obtain ⟨γ, hγ⟩ := HalfSpaceModel.exists_path_eVariationOn_eq x y
  exact (pathEDist_ofLocalHomeomorph_le_eVariationOn (d := n + 1)
    (Homeomorph.refl (Space (n + 1))).isOpenEmbedding γ).trans_eq hγ

/-- The line without its point of height 1 is in two pieces, at distance `∞`. -/
theorem exists_pathEDist_eq_top :
    ∃ (U : Set (Space 1)) (hU : IsOpen U) (x y : U),
      (Space.openStructure hU).pathEDist x y = ⊤ := by
  let U : Set (Space 1) := {p : HalfSpaceModel 0 | p.height ≠ 1}
  have hU : IsOpen U :=
    (isClosed_singleton (x := (1 : ℝ))).isOpen_compl.preimage HalfSpaceModel.continuous_height
  have hmem : ∀ (t : ℝ) (ht : 0 < t), t ≠ 1 →
      (HalfSpaceModel.axisPoint 0 t ht : Space 1) ∈ U := fun t ht hne => by
    change (HalfSpaceModel.axisPoint 0 t ht).height ≠ 1
    rwa [HalfSpaceModel.height_axisPoint]
  let x : U := ⟨_, hmem (1 / 2) (by norm_num) (by norm_num)⟩
  let y : U := ⟨_, hmem 2 two_pos (by norm_num)⟩
  refine ⟨U, hU, x, y, pathEDist_eq_top_of_not_joined _ ?_⟩
  rintro ⟨γ⟩
  let f : unitInterval → ℝ := fun t =>
    HalfSpaceModel.height (n := 0) ((γ t).1 : HalfSpaceModel 0)
  let c : unitInterval → Space 1 := fun t => (γ t).1
  have hc : Continuous c := continuous_induced_dom.comp γ.continuous
  have hf : Continuous f := HalfSpaceModel.continuous_height.comp hc
  have h0 : f 0 = 1 / 2 := by
    simp only [f, γ.source]
    exact HalfSpaceModel.height_axisPoint (by norm_num : (0 : ℝ) < 1 / 2)
  have h1 : f 1 = 2 := by
    simp only [f, γ.target]
    exact HalfSpaceModel.height_axisPoint (two_pos : (0 : ℝ) < 2)
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hf
    (show (1 : ℝ) ∈ Icc (f 0) (f 1) by rw [h0, h1]; norm_num)
  exact (γ t).2 ht

end Hyperbolic.PathEDistTests
