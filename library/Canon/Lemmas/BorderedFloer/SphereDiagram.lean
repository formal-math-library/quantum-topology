/-
The diagram of the ball: the sphere with a puncture and no curves.
-/
import Canon.BorderedFloer.BorderedAlgebra
import Canon.Lemmas.BorderedFloer.BoxTensor.PathSum
import Canon.Lemmas.BorderedFloer.EmbeddedCurve
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Link
import Canon.Lemmas.BorderedFloer.SphereModel
import Canon.Lemmas.SingularHomology.EulerAdditivity

/-!
# The diagram of genus zero

The sphere punctured at infinity is a bordered diagram for the pointed matched circle without
points.  It has one generator, and its only curve is the empty one, without chords and of index
zero, so that no curve is counted.  The algebra of this circle is the
field with two elements, read off at the strand diagram without strands; it carries the ground
field as a module and one generator with `δ = 0` as a type D structure.

## Main definitions and results

* `BorderedFloer.DiagramModels.sphereDiagram`, `BorderedFloer.DiagramModels.sphereGenerator`.
* `BorderedFloer.DiagramModels.sphere_curveCount`: the counts of curves.
* `BorderedFloer.DiagramModels.noPoints_mul`, `BorderedFloer.DiagramModels.noPoints_d`: the algebra.
* `BorderedFloer.DiagramModels.groundModule`, `BorderedFloer.DiagramModels.groundStructure`.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FurtherNotions Canon.Models.RiemannSphereOnePoint

namespace BorderedFloer.DiagramModels

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The sphere has no points on β-circles. -/
theorem sphere_betaSet : sphereDiagram.betaSet = ∅ :=
  iUnion_eq_empty.2 fun j => (Fin.elim0 (show Fin 0 from j) :)

/-- A generator of the sphere is the empty set. -/
theorem sphere_generator_eq (x : sphereDiagram.Generator) : x.1 = ∅ :=
  subset_empty_iff.1 fun _ ha => sphere_betaSet ▸ (x.2.1 ha).2

/-- The sphere has one generator. -/
theorem sphere_generator_unique (x : sphereDiagram.Generator) : x = sphereGenerator :=
  Subtype.ext (sphere_generator_eq x)

instance : Subsingleton sphereDiagram.Generator :=
  ⟨fun x y => (sphere_generator_unique x).trans (sphere_generator_unique y).symm⟩

/-- There are no sets of chords but the empty one. -/
theorem noPoints_chords (ρ : Finset (Fin (4 * 0) × Fin (4 * 0))) : ρ = ∅ :=
  Subsingleton.elim _ _

/-- Without chords a sequence has `ι = 0`. -/
theorem noPoints_twiceIotaSequence (ρs : List (Finset (Fin (4 * 0) × Fin (4 * 0)))) :
    twiceIotaSequence ρs = 0 := by
  induction ρs with
  | nil => rfl
  | cons ρ rest ih =>
    rw [twiceIotaSequence, ih, noPoints_chords ρ]
    have h : ∀ σ, twiceLink (∅ : Finset (Fin (4 * 0) × Fin (4 * 0))) σ = 0 := fun σ => by
      simp [twiceLink]
    simp [twiceIota, show twiceLink (∅ : Finset (Fin (4 * 0) × Fin (4 * 0))) = fun _ => 0 from
      funext h]

/-- A curve of the sphere is empty. -/
theorem sphere_curve_isEmpty {J : sphereDiagram.StructureFamily} {x y : sphereDiagram.Generator}
    {ρs : List (Finset (Fin (4 * 0) × Fin (4 * 0)))} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {Pm Pp E : Set X} {u : X → sphereDiagram.Surface}
    {v : X → ℂ} (h : sphereDiagram.IsEmbeddedCurve J x y ρs Pm Pp E u v) : IsEmpty X := by
  have hPm : Pm = ∅ := image_eq_empty.1 (h.asymptotic.1.2.trans (sphere_generator_eq x))
  refine ⟨fun q => ?_⟩
  obtain ⟨r, -, hr⟩ := h.branchedCover.1 q
  rw [hPm] at hr
  exact hr

/-- The empty curve. -/
theorem sphere_isCurve_empty [ChartedSpace (EuclideanHalfSpace 2) Empty]
    [BorderedRiemannSurface Empty] (J : sphereDiagram.StructureFamily)
    (x y : sphereDiagram.Generator) :
    sphereDiagram.IsEmbeddedCurve J x y [] (∅ : Set Empty) ∅ ∅ (fun q => q.elim)
      (fun q => q.elim) := by
  refine
    { source := ⟨inferInstance, inferInstance⟩
      punctures := ⟨Set.toFinite _, fun q => q.elim, disjoint_empty _, disjoint_empty _⟩
      continuous := ⟨continuous_of_discreteTopology, continuousOn_of_forall_continuousAt
        fun q => q.elim⟩
      holomorphic := fun e _ => ?_
      strip := fun q => q.elim
      boundary := fun q => q.elim
      eq_puncture_iff := fun q => q.elim
      tendsto := ⟨fun q => q.elim, fun q => q.elim⟩
      asymptotic := ⟨⟨fun q => q.elim, by rw [image_empty, sphere_generator_eq x]⟩,
        fun q => q.elim, by rw [image_empty, sphere_generator_eq y]⟩
      branchedCover := ⟨fun q => q.elim, ∅, finite_empty, fun w _ _ => ?_⟩
      monotone := fun t => ⟨fun j => (Fin.elim0 (show Fin 0 from j) :),
        fun i => (Fin.elim0 (show Fin 0 from i) :), fun i => (Fin.elim0 (show Fin 0 from i) :)⟩
      avoids := fun q => q.elim
      embedded := fun q => q.elim
      nonempty_chords := fun ρ h => absurd h List.not_mem_nil
      chords := ⟨fun l => l.elim0, fun q => q.1.elim, fun l => l.elim0, ⟨fun q _ => q.1.elim,
        fun q _ => q.1.elim, fun l _ => l.1.elim0⟩, fun q => q.1.elim⟩ }
  · intro s U W
    have hs : ∀ z, z ∉ s := fun z hz => (e.symm (EuclideanHalfSpace.ofComplex z)).elim
    exact ⟨fun z hz => (hs z hz).elim, fun z hz => (hs z hz).elim, fun z hz => (hs z hz).elim⟩
  · rw [show ({q : Empty | q ∉ (∅ : Set Empty) ∪ ∅ ∧ Empty.elim q = w} : Set Empty) = ∅ from
      Subsingleton.elim _ _, ncard_empty]
    simp [AnalyticBorderedDiagram.genus]

/-- The domain of an empty curve vanishes on the regions. -/
theorem sphere_domain_eq_zero {X : Type} [TopologicalSpace X] [IsEmpty X]
    {u : X → sphereDiagram.Surface} {n : sphereDiagram.Surface → ℤ}
    (h : sphereDiagram.IsDomain u n) (a : sphereDiagram.Surface)
    (ha : a ∉ sphereDiagram.alphaSet ∪ sphereDiagram.betaSet) : n a = 0 := by
  obtain ⟨hc, B, hB, hn⟩ := h
  have hclosed : IsClosed (sphereDiagram.alphaSet ∪ sphereDiagram.betaSet) := by
    rw [sphere_betaSet, union_empty, show sphereDiagram.alphaSet = {OnePoint.infty} by
      simp [AnalyticBorderedDiagram.alphaSet]]
    exact isClosed_singleton
  have : LocallyConnectedSpace sphereDiagram.Surface :=
    ChartedSpace.locallyConnectedSpace ℂ sphereDiagram.Surface
  let R := connectedComponentIn (sphereDiagram.alphaSet ∪ sphereDiagram.betaSet)ᶜ a
  have hR : IsOpen (R ∩ (chartAt ℂ a).source) :=
    hclosed.isOpen_compl.connectedComponentIn.inter (chartAt ℂ a).open_source
  obtain ⟨b, hb, hbB⟩ : ∃ b ∈ R ∩ (chartAt ℂ a).source, b ∉ B := by
    refine not_subset.1 fun hs => ?_
    have him := (chartAt ℂ a).isOpen_image_of_subset_source hR inter_subset_right
    obtain ⟨z, hz, hz'⟩ := (((hB.mono hs).image (chartAt ℂ a)).dense_compl ℝ).inter_open_nonempty
      _ him ⟨_, a, ⟨mem_connectedComponentIn ha, mem_chart_source ℂ a⟩, rfl⟩
    exact hz' hz
  rw [← hc a ha b hb.1, hn b fun h => h.elim (connectedComponentIn_subset _ _ hb.1) hbB,
    eq_empty_of_isEmpty (u ⁻¹' {b}), ncard_empty, Nat.cast_zero]

/-- The point in the sector is off the puncture. -/
theorem sphere_sectorPoint_ne (j : Fin (4 * 0 + 1)) :
    sphereDiagram.sectorPoint j ∉ sphereDiagram.alphaSet ∪ sphereDiagram.betaSet := by
  rw [sphere_betaSet, union_empty, show sphereDiagram.alphaSet = {OnePoint.infty} by
    simp [AnalyticBorderedDiagram.alphaSet], mem_singleton_iff]
  intro h
  have h' := congrArg sphereDiagram.endChart h
  rw [AnalyticBorderedDiagram.sectorPoint, sphereDiagram.endChart.right_inv (by
      rw [sphereDiagram.endChart_spec.2.2.1, mem_ball_zero_iff, norm_mul,
        Complex.norm_exp_ofReal_mul_I]; norm_num)] at h'
  exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
    (h'.trans sphereDiagram.endChart_spec.2.1)

/-- The empty class has index equal to the number of sets of chords. -/
theorem sphere_embeddedIndex (x y : sphereDiagram.Generator) (n : sphereDiagram.Surface → ℤ)
    (hn : ∀ a ∉ sphereDiagram.alphaSet ∪ sphereDiagram.betaSet, n a = 0)
    (ρs : List (Finset (Fin (4 * 0) × Fin (4 * 0)))) :
    sphereDiagram.embeddedIndex x y n ρs = ρs.length := by
  have he : sphereDiagram.eulerMeasure n = 0 := by
    have h0 : FloerAnalysis.eulerMeasure (fun _ : Fin 1 => sphereDiagram.alphaSet)
        (fun _ : Fin 1 => sphereDiagram.betaSet) n = 0 := by
      unfold FloerAnalysis.eulerMeasure
      apply finsum_eq_zero_of_forall_eq_zero
      intro R
      classical
      rw [finsum_eq_if]
      split_ifs with hR
      swap
      · rfl
      obtain ⟨a, ha, rfl⟩ := hR
      have hne : (connectedComponentIn (FloerAnalysis.offCurves
          (fun _ : Fin 1 => sphereDiagram.alphaSet) fun _ : Fin 1 => sphereDiagram.betaSet)
          a).Nonempty := ⟨a, mem_connectedComponentIn ha⟩
      rw [FloerAnalysis.regionValue, dif_pos hne, hn _ ?_]
      · simp
      · simpa [FloerAnalysis.offCurves, FloerAnalysis.curveUnion, not_or] using
          connectedComponentIn_subset _ _ hne.some_mem
    simp [AnalyticBorderedDiagram.eulerMeasure, h0]
  simp [AnalyticBorderedDiagram.embeddedIndex, he, sphere_generator_eq x, sphere_generator_eq y,
    noPoints_twiceIotaSequence]

/-- **The counts on the sphere.**  A set of chords on the circle without points is empty, so no
curve is counted. -/
theorem sphere_curveCount (J : sphereDiagram.StructureFamily) (x y : sphereDiagram.Generator)
    (ρs : List (Finset (Fin (4 * 0) × Fin (4 * 0)))) :
    sphereDiagram.curveCount J x y ρs = 0 := by
  by_contra hne
  refine (AnalyticBorderedDiagram.imageCount_ne_zero_of_curveCount_ne_zero hne).2 ?_
  have h : ∀ O, ¬ ∃ n, sphereDiagram.embeddedIndex x y n ρs = 1 ∧
      O ∈ sphereDiagram.imageModuliSpace J x y n ρs := by
    rintro O ⟨n, hi, C, ⟨X, _, _, Pm, Pp, E, u, v, hu, hn, -⟩, -⟩
    have := sphere_curve_isEmpty hu
    rw [sphere_embeddedIndex x y n (sphere_domain_eq_zero hn) ρs] at hi
    have hl : ρs.length = 1 := by exact_mod_cast hi
    obtain ⟨ρ, rfl⟩ := List.length_eq_one_iff.1 hl
    exact Finset.not_nonempty_iff_eq_empty.2 (noPoints_chords ρ)
      (hu.nonempty_chords ρ (List.mem_singleton_self ρ))
  rw [AnalyticBorderedDiagram.imageCount,
    eq_empty_of_forall_notMem (s := {O | ∃ n, sphereDiagram.embeddedIndex x y n ρs = 1 ∧
      O ∈ sphereDiagram.imageModuliSpace J x y n ρs}) h, ncard_empty, Nat.cast_zero]

/-- The diagram of the sphere is provincially admissible: its one region touches the puncture. -/
theorem sphere_isProvinciallyAdmissible : sphereDiagram.IsProvinciallyAdmissible := by
  intro n hn h0 _ y hy
  have ha : sphereDiagram.alphaSet = {OnePoint.infty} := by
    simp [AnalyticBorderedDiagram.alphaSet]
  obtain ⟨q, hq⟩ : ∃ q, q ∈ sphereDiagram.endChart.source \ sphereDiagram.alphaSet := by
    have hz : (1 / 2 : ℂ) ∈ sphereDiagram.endChart.target := by
      rw [sphereDiagram.endChart_spec.2.2.1, Metric.mem_ball, dist_zero_right]
      norm_num
    refine ⟨sphereDiagram.endChart.symm (1 / 2), sphereDiagram.endChart.map_target hz, ?_⟩
    rw [ha, mem_singleton_iff]
    intro e
    have h := sphereDiagram.endChart.right_inv hz
    rw [e, sphereDiagram.endChart_spec.2.1] at h
    norm_num at h
  have hcompl : IsPreconnected ((sphereDiagram.alphaSet ∪ sphereDiagram.betaSet)ᶜ) := by
    rw [ha, sphere_betaSet, union_empty]
    exact isConnected_compl_infty.isPreconnected
  have hy' : y ∈ (univ : Set sphereDiagram.Surface) \
      (sphereDiagram.alphaSet ∪ sphereDiagram.betaSet) := ⟨mem_univ _, hy⟩
  have hq' : q ∈ (univ : Set sphereDiagram.Surface) \
      (sphereDiagram.alphaSet ∪ sphereDiagram.betaSet) :=
    ⟨mem_univ _, by rw [sphere_betaSet, union_empty]; exact hq.2⟩
  have hmem : y ∈ connectedComponentIn (univ \ (sphereDiagram.alphaSet ∪ sphereDiagram.betaSet))
      q := by
    rw [← compl_eq_univ_sdiff] at hq' hy' ⊢
    exact hcompl.subset_connectedComponentIn hq' subset_rfl hy'
  rw [hn.1 q hq' y hmem, h0 q hq]

/-! ### The algebra -/

/-- The strand diagram without strands. -/
def noStrand : Strand (4 * 0) :=
  ⟨fun _ => none, fun i => i.elim0, fun i => i.elim0⟩

instance : Unique (Strand (4 * 0)) :=
  ⟨⟨noStrand⟩, fun _ => Strand.ext fun i => i.elim0⟩

/-- Multiplication without points. -/
theorem noPoints_mul (a b : MatchedAlgebra noPoints) :
    (a * b).toStrands noStrand = a.toStrands noStrand * b.toStrands noStrand := by
  change (a.toStrands * b.toStrands) noStrand = _
  have h : Strand.Composable noStrand noStrand ∧ noStrand.comp noStrand = noStrand :=
    ⟨by decide, Subsingleton.elim _ _⟩
  have hu : (Finset.univ : Finset (Strand (4 * 0))) = {noStrand} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun f _ => Subsingleton.elim _ _⟩
  rw [StrandsAlgebra.mul_apply, hu]
  simp [h]

/-- The differential without points vanishes. -/
theorem noPoints_d (a : MatchedAlgebra noPoints) : (borderedDGA noPoints).d a = 0 := by
  refine MatchedAlgebra.toStrands_injective (funext fun h => ?_)
  change StrandsAlgebra.differential a.toStrands h = 0
  rw [StrandsAlgebra.differential_apply]
  exact Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun σ _ => (Fin.elim0 σ.1 :)

/-- The idempotent without points is one. -/
theorem noPoints_ι (s : Finset (Fin (2 * 0))) : (borderedDGA noPoints).ι s = 1 := by
  rw [← (borderedDGA noPoints).sum_ι, Fintype.sum_subsingleton _ s]

/-- The coefficient of the idempotent without chords. -/
theorem noPoints_coeffAt (a : MatchedAlgebra noPoints) :
    a.coeffAt ∅ ∅ = a.toStrands noStrand := by
  have h := a.coeffAt_eq (f := noStrand) ⟨fun i => i.elim0, fun i => i.elim0⟩
  rwa [Subsingleton.elim (noStrand.source.image noPoints.matching) ∅,
    Subsingleton.elim noStrand.moving ∅] at h

/-- The coefficient of one. -/
theorem noPoints_one : (1 : MatchedAlgebra noPoints).toStrands noStrand = 1 := by
  rw [MatchedAlgebra.one_apply, if_pos]
  exact ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, Subsingleton.elim _ _⟩

/-- The type A module of the sphere: the ground field. -/
noncomputable def groundModule : AInfinityModule (borderedDGA noPoints) where
  Gen := Unit
  idem _ := ∅
  op as := matrixRows fun _ _ =>
    if h : as.length = 1 then (as[0]'(by omega)).toStrands noStrand else 0
  balanced :=
    { add := fun pre a b post => by
        ext _
        match pre, post with
        | [], [] => rfl
        | [], _ :: _ => simp
        | _ :: _, _ => simp
      middle := fun pre a i b post => by
        ext _
        rw [noPoints_ι, mul_one, one_mul]
      head := fun i a post x y => by
        rw [noPoints_ι, one_mul, if_pos (Subsingleton.elim _ _)]
      tail := fun pre a i x y => by
        rw [noPoints_ι, mul_one, if_pos (Subsingleton.elim _ _)]
      nil := fun _ _ h => absurd rfl h }
  op_one x := by
    ext
    simp [noPoints_one]
  op_one_mem as h _ := by
    ext _
    exact dif_neg (show ¬ as.length = 1 by omega)
  relation as := by
    ext _
    match as with
    | [] => simp [splitSum_apply, algebraTerms]
    | [a] =>
      simp [splitSum_apply, algebraTerms, Finset.sum_range_succ,
        noPoints_d]
      rfl
    | [a, b] =>
      simp [splitSum_apply, algebraTerms, Finset.sum_range_succ,
        noPoints_mul]
      exact CharTwo.add_self_eq_zero _
    | a :: b :: c :: rest =>
      simp only [Pi.add_apply, Finsupp.add_apply, Pi.zero_apply, Finsupp.zero_apply, splitSum_apply,
        algebraTerms, Finset.sum_apply, Finsupp.finsetSum_apply, matrixRows_apply]
      rw [Finset.sum_eq_zero (fun j hj => Finset.sum_eq_zero fun _ _ => ?_),
        Finset.sum_eq_zero (fun l _ => ?_), Finset.sum_eq_zero (fun l _ => ?_)]
      · simp
      · refine dif_neg ?_
        have := l.2
        simp at this ⊢
        omega
      · exact dif_neg (by simp)
      · simp
        intros
        omega

/-- The type D structure with one generator and `δ = 0`. -/
noncomputable def groundStructure : TypeDStructure (borderedDGA noPoints.reverse) where
  Gen := Unit
  idem _ := ∅
  δ := 0
  idem_mul_δ_mul_idem _ _ := by simp
  relation := by ext; simp

end BorderedFloer.DiagramModels
