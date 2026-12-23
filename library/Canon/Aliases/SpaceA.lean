import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Geometry.Diffeology.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

namespace Aliases.SpaceA

universe u

open Set CategoryTheory Topology
open scoped ContDiff Manifold

/-- A charted space modelled on `H` is a space locally homeomorphic to open subsets of `H`:
there is a charted-space structure iff every point has an open neighbourhood homeomorphic to an
open subset of `H`.
Catalogue: qt-def-manifold. -/
theorem nonempty_chartedSpace_iff_locallyModelled (H : Type*) [TopologicalSpace H] (M : Type*)
    [TopologicalSpace M] :
    Nonempty (ChartedSpace H M) ↔ ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ V : Set H, IsOpen V ∧ Nonempty (U ≃ₜ V) := by
  constructor
  · rintro ⟨_⟩ x
    exact ⟨(chartAt H x).source, (chartAt H x).open_source, mem_chart_source H x,
      (chartAt H x).target, (chartAt H x).open_target, ⟨(chartAt H x).toHomeomorphSourceTarget⟩⟩
  · intro h
    choose U hU hxU V hV f using h
    have hUn : ∀ x, Nonempty (U x) := fun x => ⟨⟨x, hxU x⟩⟩
    have hVn : ∀ x, Nonempty (V x) := fun x => ⟨(f x).some ⟨x, hxU x⟩⟩
    let c : M → OpenPartialHomeomorph M H := fun x => by
      haveI := hUn x
      haveI := hVn x
      exact ((IsOpenEmbedding.toOpenPartialHomeomorph _
        (hU x).isOpenEmbedding_subtypeVal).symm.transHomeomorph (f x).some).trans
          (IsOpenEmbedding.toOpenPartialHomeomorph _ (hV x).isOpenEmbedding_subtypeVal)
    refine ⟨{ atlas := range c
              chartAt := c
              mem_chart_source := fun x => ?_
              chart_mem_atlas := fun x => mem_range_self x }⟩
    simp [c, hxU x]

/-- A set `P` of local homeomorphisms of `H` satisfies Thurston's pseudogroup axioms (with the
identity, and membership depending only on the map on its domain) iff it is the member set of a
restriction-closed `StructureGroupoid`; then `HasGroupoid` on a `ChartedSpace` says every gluing
map of the atlas lies in `P`.
A `G`-manifold is defined via an atlas whose transition maps lie in a pseudogroup `G`.
Catalogue: qt-def-g-manifold. -/
theorem structureGroupoid_iff_pseudogroup {H : Type u} [TopologicalSpace H]
    (P : Set (OpenPartialHomeomorph H H)) :
    (∃ G : StructureGroupoid H, ClosedUnderRestriction G ∧ (∀ e, e ∈ G ↔ e ∈ P) ∧
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M],
          HasGroupoid M G ↔ ∀ e ∈ atlas H M, ∀ e' ∈ atlas H M, e.symm ≫ₕ e' ∈ P) ↔
      (∀ e ∈ P, ∀ s : Set H, IsOpen s → e.restr s ∈ P) ∧
      (∀ e ∈ P, ∀ e' ∈ P, e ≫ₕ e' ∈ P) ∧
      (∀ e ∈ P, e.symm ∈ P) ∧
      (∀ (e : OpenPartialHomeomorph H H) (ι : Type u) (U : ι → Set H), (∀ i, IsOpen (U i)) →
        e.source ⊆ ⋃ i, U i → (∀ i, e.restr (U i) ∈ P) → e ∈ P) ∧
      OpenPartialHomeomorph.refl H ∈ P ∧
      (∀ e ∈ P, ∀ e' : OpenPartialHomeomorph H H, e' ≈ e → e' ∈ P) := by
  constructor
  · rintro ⟨G, hG, hmem, -⟩
    refine ⟨fun e he s hs => (hmem _).1 (closedUnderRestriction' ((hmem _).2 he) hs),
      fun e he e' he' => (hmem _).1 (G.trans ((hmem _).2 he) ((hmem _).2 he')),
      fun e he => (hmem _).1 (G.symm ((hmem _).2 he)),
      fun e ι U hU hcov hr => (hmem _).1 (G.locality fun x hx => ?_),
      (hmem _).1 G.id_mem,
      fun e he e' h => (hmem _).1 (G.mem_of_eqOnSource ((hmem _).2 he) h)⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
    exact ⟨U i, hU i, hi, (hmem _).2 (hr i)⟩
  · rintro ⟨hres, htr, hsy, hcov, hid, heq⟩
    let G : StructureGroupoid H :=
      { members := P
        trans' := fun e e' he he' => htr e he e' he'
        symm' := fun e he => hsy e he
        id_mem' := hid
        locality' := fun e h => by
          choose s hs hxs hr using h
          exact hcov e e.source (fun x : e.source => s x x.2) (fun x : e.source => hs x x.2)
            (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxs x hx⟩) (fun x : e.source => hr x x.2)
        mem_of_eqOnSource' := fun e e' he h => heq e he e' h }
    refine ⟨G, ⟨fun he s hs => hres _ he s hs⟩, fun _ => Iff.rfl, fun M _ _ => ?_⟩
    exact ⟨fun h e he e' he' => h.compatible he he', fun h => ⟨fun he he' => h _ he _ he'⟩⟩

/-- Value: on `ℝ` the atlas `{id, x ↦ x³}` is a `continuousGroupoid`-manifold but not a
`contDiffGroupoid ∞`-manifold, since the gluing map `x ↦ x^{1/3}` is not smooth at `0`.
This illustrates how a structure groupoid (pseudogroup) determines which atlases are
compatible.
Catalogue: qt-def-g-manifold. -/
theorem structureGroupoid_iff_pseudogroup_value :
    ∃ e : ℝ ≃ₜ ℝ, (∀ x, e x = x ^ 3) ∧
      @HasGroupoid ℝ _ ℝ _
        { atlas := {OpenPartialHomeomorph.refl ℝ, e.toOpenPartialHomeomorph}
          chartAt := fun _ => OpenPartialHomeomorph.refl ℝ
          mem_chart_source := fun _ => mem_univ _
          chart_mem_atlas := fun _ => mem_insert _ _ } (continuousGroupoid ℝ) ∧
      ¬ @HasGroupoid ℝ _ ℝ _
        { atlas := {OpenPartialHomeomorph.refl ℝ, e.toOpenPartialHomeomorph}
          chartAt := fun _ => OpenPartialHomeomorph.refl ℝ
          mem_chart_source := fun _ => mem_univ _
          chart_mem_atlas := fun _ => mem_insert _ _ } (contDiffGroupoid ∞ 𝓘(ℝ)) := by
  have hmono : StrictMono (fun x : ℝ => x ^ 3) := Odd.strictMono_pow (by decide)
  have hbot : Filter.Tendsto (fun x : ℝ => x ^ 3) Filter.atBot Filter.atBot := by
    have : (fun x : ℝ => x ^ 3) = fun x => -((-x) ^ 3) := by funext x; ring
    rw [this]
    exact Filter.tendsto_neg_atTop_atBot.comp
      ((Filter.tendsto_pow_atTop (by norm_num)).comp Filter.tendsto_neg_atBot_atTop)
  have hsurj : Function.Surjective (fun x : ℝ => x ^ 3) :=
    (continuous_pow 3).surjective (Filter.tendsto_pow_atTop (by norm_num)) hbot
  let e : ℝ ≃ₜ ℝ := (hmono.orderIsoOfSurjective _ hsurj).toHomeomorph
  have he : ∀ x, e x = x ^ 3 := fun x => rfl
  let c : ChartedSpace ℝ ℝ :=
    { atlas := {OpenPartialHomeomorph.refl ℝ, e.toOpenPartialHomeomorph}
      chartAt := fun _ => OpenPartialHomeomorph.refl ℝ
      mem_chart_source := fun _ => mem_univ _
      chart_mem_atlas := fun _ => mem_insert _ _ }
  refine ⟨e, he, @HasGroupoid.mk ℝ _ ℝ _ c _ fun _ _ => ?_, fun h => ?_⟩
  · rw [continuousGroupoid, mem_groupoid_of_pregroupoid]; simp
  have hmem := @HasGroupoid.compatible ℝ _ ℝ _ c _ h _ _ (mem_insert _ _)
    (mem_insert_of_mem _ rfl)
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hmem
  have hs := hmem.2
  simp [contDiffPregroupoid] at hs
  have hd : DifferentiableAt ℝ e.symm 0 :=
    (hs.contDiffAt Filter.univ_mem).differentiableAt (by simp)
  have h0 : e.symm 0 = 0 := by rw [Homeomorph.symm_apply_eq, he]; norm_num
  have hcomp := hd.hasDerivAt.pow 3
  have hid : (⇑e.symm ^ 3 : ℝ → ℝ) = id := funext fun y => by
    simp only [Pi.pow_apply, id]; rw [← he]; exact e.apply_symm_apply y
  rw [hid, h0] at hcomp
  have := hcomp.unique (hasDerivAt_id 0)
  norm_num at this

/-- Mathlib's `Circle` is, via its injective coercion, exactly the set of complex numbers of
modulus one, with complex multiplication.
Catalogue: nt-not-circle-group. -/
theorem circle_range_coe :
    Function.Injective ((↑) : Circle → ℂ) ∧
      Set.range ((↑) : Circle → ℂ) = {z : ℂ | ‖z‖ = 1} ∧
      ∀ z w : Circle, ((z * w : Circle) : ℂ) = (z : ℂ) * w := by
  refine ⟨Circle.coe_injective, ?_, fun z w => Circle.coe_mul z w⟩
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact Circle.norm_coe w
  · intro h
    exact ⟨⟨z, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩

/-- Value: `i` lies on the circle group and `2` does not.
Catalogue: nt-not-circle-group. -/
theorem circle_range_coe_value :
    Complex.I ∈ Set.range ((↑) : Circle → ℂ) ∧ (2 : ℂ) ∉ Set.range ((↑) : Circle → ℂ) := by
  rw [circle_range_coe.2.1]
  constructor
  · simp
  · norm_num

/-- Mathlib's `Continuous` is the open-set definition: a map is continuous iff the preimage of
every open set is open.
Catalogue: ht-def-continuous-function. -/
theorem continuous_iff_preimage_open {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : X → Y) : Continuous p ↔ ∀ U : Set Y, IsOpen U → IsOpen (p ⁻¹' U) :=
  continuous_def

/-- For metric spaces Mathlib's `Continuous` is the source's ball condition: for every `x` and
`ε > 0` there is `δ > 0` with `p '' ball x δ ⊆ ball (p x) ε`.
Catalogue: ht-def-continuous-function. -/
theorem continuous_iff_image_ball {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (p : X → Y) :
    Continuous p ↔ ∀ x, ∀ ε > 0, ∃ δ > 0, p '' Metric.ball x δ ⊆ Metric.ball (p x) ε := by
  rw [Metric.continuous_iff]
  simp only [Set.image_subset_iff]
  simp only [Set.subset_def, Set.mem_preimage, Metric.mem_ball]

/-- Value: the step function `ℝ → Bool`, `x ↦ (0 < x)`, is not continuous.
Catalogue: ht-def-continuous-function. -/
theorem continuous_iff_preimage_open_value : ¬ Continuous (fun x : ℝ ↦ decide (0 < x)) := by
  intro h
  have := PreconnectedSpace.constant inferInstance h (x := 0) (y := 1)
  simp at this

/-- For `M` locally compact, a map `X → C(M, N)` is continuous for `ContinuousMap.compactOpen`
iff the adjoint map `M × X → N` is continuous: `C(M, N)` classifies families of maps.
Catalogue: ht-def-mapping-space-2. -/
theorem continuous_compactOpen_iff_continuous_uncurry {X M N : Type*} [TopologicalSpace X]
    [TopologicalSpace M] [TopologicalSpace N] [LocallyCompactSpace M] (g : X → C(M, N)) :
    @Continuous X C(M, N) _ ContinuousMap.compactOpen g ↔
      Continuous (fun q : M × X => g q.2 q.1) :=
  ⟨fun h => (ContinuousMap.continuous_uncurry_of_continuous ⟨g, h⟩).comp continuous_swap,
    fun h => ContinuousMap.continuous_of_continuous_uncurry g (h.comp continuous_swap)⟩

/-- Mathlib's `Convex ℝ` is the source's condition: with two points, the segment between them,
i.e. `(1 - t) • x + t • y ∈ T` for all `x, y ∈ T` and `t ∈ [0, 1]`.
Catalogue: nt-def-convex-set. -/
theorem convex_iff_segment {E : Type*} [AddCommGroup E] [Module ℝ E] (T : Set E) :
    Convex ℝ T ↔
      ∀ x ∈ T, ∀ y ∈ T, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ T := by
  simp only [convex_iff_segment_subset, segment_eq_image, Set.image_subset_iff]
  simp only [Set.subset_def, Set.mem_preimage]

/-- Value: the two-point set `{0, 1} ⊆ ℝ` is not convex (it misses `1/2`).
The proof applies the segment characterisation of convexity to the points `0`, `1` and the
weight `1/2`.
Catalogue: nt-def-convex-set. -/
theorem convex_iff_segment_value : ¬ Convex ℝ ({0, 1} : Set ℝ) := by
  intro h
  have := (convex_iff_segment _).1 h 0 (by simp) 1 (by simp) (1 / 2) ⟨by norm_num, by norm_num⟩
  norm_num at this

/-- A source plot on an open `U` is determined by its compositions with smooth maps
`ℝᵐ → U`, given the source's precomposition and open-cover axioms. -/
lemma sourcePlot_of_comp {X : Type*}
    (Q : ∀ n (U : Set (EuclideanSpace ℝ (Fin n))), (U → X) → Prop)
    (h2 : ∀ n m (U : Set (EuclideanSpace ℝ (Fin n))) (V : Set (EuclideanSpace ℝ (Fin m))),
      IsOpen U → IsOpen V → ∀ (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
      (hf : MapsTo f V U), ContDiffOn ℝ ∞ f V → ∀ p, Q n U p → Q m V (p ∘ hf.restrict))
    (h3 : ∀ n (U : Set (EuclideanSpace ℝ (Fin n))), IsOpen U → ∀ (ι : Type)
      (W : ι → Set (EuclideanSpace ℝ (Fin n))) (hW : ∀ i, W i ⊆ U), (∀ i, IsOpen (W i)) →
      U ⊆ ⋃ i, W i → ∀ p : U → X, Q n U p ↔ ∀ i, Q n (W i) (p ∘ inclusion (hW i)))
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (p : U → X)
    (hp : ∀ m (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) (hf : ∀ y, f y ∈ U),
      ContDiff ℝ ∞ f → Q m univ (p ∘ codRestrict f U hf ∘ Subtype.val)) :
    Q n U p := by
  have hball : ∀ x : U, ∃ ε > 0, Metric.ball (x : EuclideanSpace ℝ (Fin n)) ε ⊆ U :=
    fun x => Metric.isOpen_iff.1 hU x x.2
  choose ε hε hεU using hball
  refine (h3 n U hU U (fun x => Metric.ball x (ε x)) hεU (fun _ => Metric.isOpen_ball)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hε _)⟩) p).2 fun x => ?_
  set F := OpenPartialHomeomorph.univBall (x : EuclideanSpace ℝ (Fin n)) (ε x) with hF
  have hT : F.target = Metric.ball (x : EuclideanSpace ℝ (Fin n)) (ε x) :=
    OpenPartialHomeomorph.univBall_target _ (hε x)
  have hFU : ∀ y, F y ∈ U := fun y => hεU x (hT ▸ F.map_source (by
    simp [hF, OpenPartialHomeomorph.univBall_source]))
  have h1 := hp n F hFU OpenPartialHomeomorph.contDiff_univBall
  have h2' := h2 n n univ (Metric.ball x (ε x)) isOpen_univ Metric.isOpen_ball F.symm
    (mapsTo_univ _ _) OpenPartialHomeomorph.contDiffOn_univBall_symm _ h1
  convert h2' using 1
  funext y
  simp only [Function.comp, MapsTo.restrict, codRestrict, Subtype.map]
  congr 1
  apply Subtype.ext
  exact (F.right_inv (by rw [hT]; exact y.2)).symm

/-- Source-form diffeologies (a predicate `Q` on maps `p : U → X`, `U ⊆ ℝⁿ` open) satisfying the
source's three axioms correspond exactly to Mathlib's `DiffeologicalSpace X`: the axioms hold iff
there is a unique `d` whose source plots on `U` are the `p` with every `p ∘ f`
(`f : ℝᵐ → U` smooth) a `Diffeology.IsPlot`; conversely every `d` arises from such a `Q`.
Catalogue: qt-def-diffeology. -/
theorem diffeologicalSpace_existsUnique_iff_source {X : Type*}
    (Q : ∀ n (U : Set (EuclideanSpace ℝ (Fin n))), (U → X) → Prop) :
    (∃! d : DiffeologicalSpace X, ∀ n (U : Set (EuclideanSpace ℝ (Fin n))), IsOpen U →
      ∀ p : U → X, Q n U p ↔ ∀ m (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
        (hf : ∀ y, f y ∈ U), ContDiff ℝ ∞ f → @Diffeology.IsPlot X d m (p ∘ codRestrict f U hf))
      ↔ (∀ n (U : Set (EuclideanSpace ℝ (Fin n))), IsOpen U → ∀ x : X, Q n U fun _ => x) ∧
        (∀ n m (U : Set (EuclideanSpace ℝ (Fin n))) (V : Set (EuclideanSpace ℝ (Fin m))),
          IsOpen U → IsOpen V → ∀ (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
          (hf : MapsTo f V U), ContDiffOn ℝ ∞ f V → ∀ p, Q n U p → Q m V (p ∘ hf.restrict)) ∧
        ∀ n (U : Set (EuclideanSpace ℝ (Fin n))), IsOpen U → ∀ (ι : Type)
          (W : ι → Set (EuclideanSpace ℝ (Fin n))) (hW : ∀ i, W i ⊆ U), (∀ i, IsOpen (W i)) →
          U ⊆ ⋃ i, W i → ∀ p : U → X, Q n U p ↔ ∀ i, Q n (W i) (p ∘ inclusion (hW i)) := by
  constructor
  · rintro ⟨d, hd, -⟩
    refine ⟨fun n U hU x => (hd n U hU _).2 fun m f hf _ => @Diffeology.isPlot_const X d m x,
      fun n m U V hU hV f hf hfc p hp => (hd m V hV _).2 fun k g hg hgc =>
        (hd n U hU p).1 hp k (f ∘ g) (fun y => hf (hg y)) (hfc.comp_contDiff hgc hg),
      fun n U hU ι W hW hWo hcov p => ⟨fun hp i => (hd n (W i) (hWo i) _).2 fun m g hg hgc =>
        (hd n U hU p).1 hp m g (fun y => hW i (hg y)) hgc, fun h => (hd n U hU p).2 ?_⟩⟩
    intro m g hg hgc
    refine @DiffeologicalSpace.locality X d m _ fun y => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (hg y))
    exact ⟨g ⁻¹' W i, (hWo i).preimage hgc.continuous, hi, fun {k f} hf hfc =>
      (hd n (W i) (hWo i) _).1 (h i) k (g ∘ f) hf (hgc.comp hfc)⟩
  · rintro ⟨h1, h2, h3⟩
    let d : DiffeologicalSpace X :=
      { plots := fun n => {p | Q n univ (p ∘ Subtype.val)}
        constant_plots := fun x => h1 _ _ isOpen_univ x
        plot_reparam := fun {n m p f} hp hf =>
          h2 m n univ univ isOpen_univ isOpen_univ f (mapsTo_univ _ _) hf.contDiffOn _ hp
        locality := fun {n p} hp => by
          choose u hu hxu hf using hp
          exact (h3 n univ isOpen_univ _ u (fun _ => subset_univ _) hu
            (fun x _ => mem_iUnion.2 ⟨x, hxu x⟩) _).2 fun x =>
              sourcePlot_of_comp Q h2 h3 (hu x) _ fun m f hf' hfc => hf x hf' hfc }
    refine ⟨d, fun n U hU p => ⟨fun hp m f hf hfc => h2 n m U univ hU isOpen_univ f
      (fun y _ => hf y) hfc.contDiffOn p hp, fun h => sourcePlot_of_comp Q h2 h3 hU p h⟩,
      fun d' hd' => ?_⟩
    apply DiffeologicalSpace.ext
    funext n p
    apply propext
    change _ ↔ Q n univ (p ∘ Subtype.val)
    rw [hd' n univ isOpen_univ]
    exact ⟨fun h m f hf hfc => @Diffeology.isPlot_reparam X d' m n p f h hfc,
      fun h => h n id (fun _ => trivial) contDiff_id⟩

/-- Mathlib's plot topology `Diffeology.dTopology` is the source's `τ_D`: `u` is open iff its
preimage under every source plot `p : U → X` (`U ⊆ ℝⁿ` open) is open in `U`.
Catalogue: qt-def-diffeology. -/
theorem isOpen_dTopology_iff_sourcePlots {X : Type*} [DiffeologicalSpace X] (u : Set X) :
    IsOpen[Diffeology.dTopology] u ↔ ∀ n (U : Set (EuclideanSpace ℝ (Fin n))), IsOpen U →
      ∀ p : U → X, (∀ m (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
        (hf : ∀ y, f y ∈ U), ContDiff ℝ ∞ f → Diffeology.IsPlot (p ∘ codRestrict f U hf)) →
      IsOpen (p ⁻¹' u) := by
  constructor
  · intro hu n U hU p hp
    rw [hU.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen, isOpen_iff_forall_mem_open]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU y y.2
    set F := OpenPartialHomeomorph.univBall (y : EuclideanSpace ℝ (Fin n)) ε with hF
    have hT : F.target = Metric.ball (y : EuclideanSpace ℝ (Fin n)) ε :=
      OpenPartialHomeomorph.univBall_target _ hε
    have hS : F.source = univ := OpenPartialHomeomorph.univBall_source _ _
    have hFU : ∀ z, F z ∈ U := fun z => hεU (hT ▸ F.map_source (by simp [hS]))
    have hq := Diffeology.isOpen_iff_preimages_plots.1 hu n _
      (hp n F hFU OpenPartialHomeomorph.contDiff_univBall)
    refine ⟨F '' ((p ∘ codRestrict F U hFU) ⁻¹' u), ?_,
      F.isOpen_image_of_subset_source hq (by simp [hS]), ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, hz, rfl⟩
    · have hyT : (y : EuclideanSpace ℝ (Fin n)) ∈ F.target := by
        rw [hT]; exact Metric.mem_ball_self hε
      refine ⟨F.symm y, ?_, F.right_inv hyT⟩
      have e1 : codRestrict F U hFU (F.symm y) = y := Subtype.ext (F.right_inv hyT)
      show p (codRestrict F U hFU (F.symm y)) ∈ u
      rw [e1]
      exact hy
  · intro h
    refine Diffeology.isOpen_iff_preimages_plots.2 fun n p hp => ?_
    have := h n univ isOpen_univ (p ∘ Subtype.val) fun m f hf hfc =>
      Diffeology.isPlot_reparam hp hfc
    rw [isOpen_univ.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen, preimage_comp,
      Subtype.image_preimage_coe, univ_inter] at this
    exact this

/-- In Mathlib's `FundamentalGroupoid X` every morphism `x ⟶ y` is the class of a path, two paths
give the same morphism iff they are homotopic rel endpoints, composition is concatenation and the
identity is the constant path.
Catalogue: ht-def-fundamental-groupoid-3. -/
theorem fundamentalGroupoid_hom_iff (X : Type*) [TopologicalSpace X] :
    (∀ {x y : X} (g : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y),
        ∃ p : Path x y, g = FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p)) ∧
    (∀ {x y : X} (p q : Path x y),
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) =
          FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q) ↔ p.Homotopic q) ∧
    (∀ {x y z : X} (p : Path x y) (q : Path y z),
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) ≫
            FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q) =
          FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (p.trans q))) ∧
    ∀ x : X, 𝟙 (FundamentalGroupoid.mk x) =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (Path.refl x)) := by
  refine ⟨fun g => ?_, fun p q => FundamentalGroupoid.fromPath_eq_iff_homotopic p q,
    fun _ _ => rfl, fun _ => rfl⟩
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective g
  exact ⟨p, hp.symm⟩

/-- A set `F` of vertex sets is the face set of a `Geometry.SimplicialComplex ℝ V` iff its members
span simplices, faces of members are members, and two members meet in `∅` or a common face. -/
theorem simplicialComplex_faces_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : Set (Finset V)) :
    (∃ K : Geometry.SimplicialComplex ℝ V, K.faces = F) ↔
      (∀ s ∈ F, s.Nonempty ∧ AffineIndependent ℝ ((↑) : s → V)) ∧
      (∀ s ∈ F, ∀ t : Finset V, t ⊆ s → t.Nonempty → t ∈ F) ∧
      ∀ s ∈ F, ∀ t ∈ F, convexHull ℝ (s : Set V) ∩ convexHull ℝ (t : Set V) = ∅ ∨
        ∃ u ∈ F, u ⊆ s ∧ u ⊆ t ∧
          convexHull ℝ (s : Set V) ∩ convexHull ℝ (t : Set V) = convexHull ℝ (u : Set V) := by
  classical
  constructor
  · rintro ⟨K, rfl⟩
    refine ⟨fun s hs => ⟨K.nonempty_of_mem_faces hs, K.indep hs⟩,
      fun s hs t hts ht => K.down_closed hs hts ht, fun s hs t ht => ?_⟩
    rcases (s ∩ t).eq_empty_or_nonempty with h | h
    · left
      rw [K.convexHull_inter_convexHull hs ht, ← Finset.coe_inter, h, Finset.coe_empty,
        convexHull_empty]
    · right
      exact ⟨s ∩ t, K.down_closed hs Finset.inter_subset_left h, Finset.inter_subset_left,
        Finset.inter_subset_right, by rw [K.convexHull_inter_convexHull hs ht, Finset.coe_inter]⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨{ faces := F
              isRelLowerSet_faces := fun s hs =>
                ⟨(h1 s hs).1, fun t hts ht => h2 s hs t hts ht⟩
              indep := fun hs => (h1 _ hs).2
              inter_subset_convexHull := fun {s t} hs ht => ?_ }, rfl⟩
    rcases h3 s hs t ht with h | ⟨u, -, hus, hut, h⟩
    · rw [h]
      exact Set.empty_subset _
    · rw [h]
      apply convexHull_mono
      exact Set.subset_inter (Finset.coe_subset.2 hus) (Finset.coe_subset.2 hut)

/-- The source's finite simplicial complexes are the `Geometry.SimplicialComplex ℝ V` with
finitely many faces: such a complex is a finite set of simplices closed under faces whose members
meet in the empty set or a common face.
Catalogue: qt-def-simplicial-complex-2. -/
theorem simplicialComplex_finite_faces_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : Set (Finset V)) :
    (∃ K : Geometry.SimplicialComplex ℝ V, K.faces = F ∧ K.faces.Finite) ↔ F.Finite ∧
      (∀ s ∈ F, s.Nonempty ∧ AffineIndependent ℝ ((↑) : s → V)) ∧
      (∀ s ∈ F, ∀ t : Finset V, t ⊆ s → t.Nonempty → t ∈ F) ∧
      ∀ s ∈ F, ∀ t ∈ F, convexHull ℝ (s : Set V) ∩ convexHull ℝ (t : Set V) = ∅ ∨
        ∃ u ∈ F, u ⊆ s ∧ u ⊆ t ∧
          convexHull ℝ (s : Set V) ∩ convexHull ℝ (t : Set V) = convexHull ℝ (u : Set V) := by
  constructor
  · rintro ⟨K, rfl, hf⟩
    exact ⟨hf, (simplicialComplex_faces_iff _).1 ⟨K, rfl⟩⟩
  · rintro ⟨hf, h⟩
    obtain ⟨K, hK⟩ := (simplicialComplex_faces_iff F).2 h
    exact ⟨K, hK, hK ▸ hf⟩

end Aliases.SpaceA
