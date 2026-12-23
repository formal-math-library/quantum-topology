/-
Tests for hyperbolic structures, developing pairs and holonomy.
-/
import Canon.Geometry.Manifold.GeometricStructure.Basic
import Canon.Hyperbolic.DevelopingPair
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Covering.TrivialAction
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Lemmas.Hyperbolic.Borromean.Generators
import Canon.Lemmas.Hyperbolic.ConjugacyTrace
import Canon.Lemmas.Hyperbolic.CuspDeformation
import Canon.Lemmas.Hyperbolic.DevelopingMapExistence
import Canon.Lemmas.Hyperbolic.FoldedHorosphere
import Canon.Lemmas.Hyperbolic.GlideReflection
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Canon.Lemmas.Hyperbolic.IsometryClassification
import Canon.Lemmas.Hyperbolic.PuncturedHalfSpace
import Canon.Lemmas.Hyperbolic.TiltedHoroball
import Canon.Lemmas.Hyperbolic.Whitehead.Group
import Canon.Lemmas.Knot.BorromeanComplement
import Canon.Lemmas.FurtherTheorems.FigureEightComplement.Complement
import Canon.Lemmas.TopManifold.NonManifolds
import Canon.Lemmas.Topology.DoubledPointChart
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Tests for hyperbolic structures, developing pairs and holonomy

* Hyperbolic structures: `H³`, every space with a complete hyperbolic structure and their open
  subsets have one, for instance the orbit space of a congruence subgroup of the Picard group,
  the model of a rank two cusp and the complement of a point in `H³`; transition maps preserve
  distances; a space with a hyperbolic structure has no isolated points, so a one-point space
  has none; a chart followed by a homeomorphism of `H³` is again a chart only if the
  homeomorphism is locally an isometry. A hyperbolic structure is the same as an atlas in the
  sense of Mathlib on a Hausdorff space with a countable basis, a charted space modelled on
  `H³` whose transition maps lie in the groupoid of local isometries of `H³`: an
  `(Isom(H³), H³)`-structure on a manifold
  (`HyperbolicStructure.exists_chartedSpace_hasGroupoid`,
  `HyperbolicStructure.exists_atlas_eq_of_hasGroupoid`).
* The space of a hyperbolic structure is a topological 3-manifold: Hausdorff, with a countable
  basis, and locally Euclidean of dimension three
  (`HyperbolicStructure.t2Space_secondCountableTopology_nonempty_chartedSpace`). Spaces that are
  no manifolds carry no hyperbolic structure, although they are covered by charts onto `H³`
  that agree on overlaps: `H³` with one point doubled, which is not Hausdorff
  (`HyperbolicStructure.isEmpty_doubledPoint`), and the disjoint union of uncountably many
  copies of `H³`, which has no countable basis (`HyperbolicStructure.isEmpty_sigma_real`).
* Explicit examples: the charts of the Picard congruence manifold include the local inverses of
  the projection from `H³`; the model of a rank two cusp carries a complete and an incomplete
  structure, with holonomies that are not conjugate, that no hyperbolic structure contains
  together (`DevelopingPair.exists_isComplete_not_isComplete_cuspModel`).
* The developing map of a developing pair, over any universal covering of the space, is a local
  homeomorphism, determines the holonomy and the charts, and is unique up to an isometry of
  `H³`; the holonomy is then unique up to conjugation.
* The universal cover: it is Hausdorff (`DevelopingPair.t2Space_cover`), a space with a
  developing pair is connected, and the group of the pair is its fundamental group
  (`DevelopingPair.nonempty_fundamentalGroup_mulEquiv`). Every hyperbolic
  structure, complete or not, has a developing pair for every universal covering of the space
  (`DevelopingPair.exists_toHyperbolicStructure_eq`), and the choice of the universal covering
  is harmless (`DevelopingPair.exists_homeomorph_dev_eq`).
* Structures without a complete model: the complement of a point in `H³`, which is its own
  universal cover, with the inclusion as developing map
  (`DevelopingPair.exists_dev_eq_val_compl_singleton`). The holonomy does not determine the
  structure: the model of a rank one cusp carries a complete and an incomplete structure with
  the same holonomy (`DevelopingPair.exists_hol_eq_isComplete_not_isComplete`).
* The complete structure: its developing map is bijective, its holonomy group is `Γ`, its
  charts include the local inverses of the projection, and it is complete.
* Completeness: a structure is complete exactly when its developing map is bijective; an
  injective developing map is not enough (`DevelopingPair.exists_injective_dev_not_isComplete`).
  Completeness depends only on the charts (`DevelopingPair.isComplete_iff_of_atlas_eq`), and
  the holonomy of a complete structure is faithful and fixes a developed point only with the
  covering transformation (`DevelopingPair.IsComplete.injective_hol`,
  `DevelopingPair.IsComplete.hol_apply_dev_eq_iff`).
  A complete structure is the orbit space of `H³` by its holonomy group, which acts freely and
  properly discontinuously (`DevelopingPair.IsComplete.completeStructure`,
  `DevelopingPair.IsComplete.proj_completeStructure_dev`), and completeness by the developing
  map is completeness by the orbit space
  (`DevelopingPair.isComplete_iff_exists_completeStructure`).
* The general notions: these are exactly the general `(G, X)`-structures, developing maps and
  holonomies for `(G, X) = (Isom(H³), H³)` (`HyperbolicStructure.exists_gxStructure`,
  `HyperbolicStructure.exists_atlas_image_eq`, `DevelopingPair.exists_isHolonomy`); the Borromean
  rings, the Whitehead link and the figure-eight knot give examples
  (`DevelopingPair.exists_whitehead`, `DevelopingPair.exists_figureEight`).
* Conjugacy of holonomies in `PSL(2, ℂ)` is an equivalence relation, holds when the developing
  maps differ by a Möbius transformation, preserves displacements and derivatives at fixed
  points, and does not hold between a loxodromic isometry and its mirror image. One Möbius
  transformation has to conjugate all elements: on the group generated by the translations by
  `1` and `i` each element is conjugate to its mirror image, the two homomorphisms are not
  (`forall_exists_conj_and_not_isHolonomyConj_closure_translation`).
* Conjugacy and the trace: conjugate homomorphisms send each element to Möbius transformations
  whose matrices have the same trace up to sign (`IsHolonomyConj.trace_eq_or`); on a cyclic group
  the trace decides conjugacy (`isHolonomyConj_iff_trace_eq_or`); a value is conjugate to the
  translation `z ↦ z + 1`, to a rotation or to a map `z ↦ ζ² z` with `|ζ| > 1` according to the
  trace (`exists_isHolonomyConj_translation_iff`, `exists_isHolonomyConj_rotation_iff`,
  `exists_isHolonomyConj_dilation_iff`); the values with a fixed point in `H³` are those whose
  trace is real of absolute value less than `2` (`exists_apply_eq_self_iff_trace`).
* Changing the developing map of one hyperbolic structure: the holonomy changes by conjugation
  in `PSL(2, ℂ)`, or the mirror image of the old holonomy is conjugate in `PSL(2, ℂ)` to the new
  one (`DevelopingPair.isHolonomyConj_or_of_atlas_eq`); the first holds when the two developing
  maps differ by a Möbius transformation near one point
  (`DevelopingPair.isHolonomyConj_of_atlas_eq_of_eventually_eq`).
* Analytic dependence of the holonomy: constant families, orientation, continuity, analyticity of
  the squared trace of the holonomy of each element
  (`HolonomyAnalyticAt.exists_analyticAt_trace_sq`) and unique continuation.
* Cusp ends: the complete structure has a cusp end at a group of horizontal translations, and at
  a cusp end the holonomy preserves a horoball; a developing map that folds a horoball onto
  itself gives no cusp end (`DevelopingPair.exists_image_horoball_not_isCuspEnd`).
* The model deformation of a cusp, `Hyperbolic.DevelopingPair.cuspPair`: an incomplete structure
  on the quotient of `H³` by a group of horizontal translations, with holonomy depending
  analytically on a complex parameter, whose holonomy is not conjugate to that of the complete
  structure and which has no cusp end.
-/

namespace Hyperbolic

open Set Filter Topology

variable {X : Type*} [TopologicalSpace X]

/-! ### Hyperbolic structures -/

namespace HyperbolicStructure

/-- Hyperbolic 3-space has a hyperbolic structure whose charts include all its isometries. -/
theorem exists_forall_isometry_mem_atlas :
    ∃ H : HyperbolicStructure UpperHalfSpace, ∀ g : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      g.toHomeomorph.toOpenPartialHomeomorph ∈ H.atlas :=
  ⟨{ t2Space := inferInstance
     secondCountableTopology := inferInstance
     atlas := Set.range fun g : UpperHalfSpace ≃ᵢ UpperHalfSpace =>
        g.toHomeomorph.toOpenPartialHomeomorph
     exists_mem_atlas := fun _ => ⟨_, ⟨1, rfl⟩, trivial⟩
     compatible := by
       rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩ x -
       exact ⟨g₂ * g₁⁻¹, Eventually.of_forall fun y => congrArg g₂ (g₁.symm_apply_apply y).symm⟩ },
    fun g => ⟨g, rfl⟩⟩

/-- Every space with a complete hyperbolic structure has a hyperbolic structure. -/
theorem nonempty_of_completeStructure (S : CompleteStructure X) :
    Nonempty (HyperbolicStructure X) :=
  ⟨S.developingPair.toHyperbolicStructure⟩

/-- A nonempty open subset of a space with a hyperbolic structure has a hyperbolic structure,
whose charts include the restrictions of the charts of the space. Such structures are in general
not complete: an example is the complement of a point in `H³`. -/
theorem exists_forall_subtypeRestr_mem_atlas (H : HyperbolicStructure X)
    (U : TopologicalSpace.Opens X) [hU : Nonempty U] :
    ∃ H' : HyperbolicStructure U, ∀ φ ∈ H.atlas, φ.subtypeRestr hU ∈ H'.atlas :=
  ⟨{ t2Space := haveI := H.t2Space; inferInstance
     secondCountableTopology := haveI := H.secondCountableTopology; inferInstance
     atlas := (fun φ : OpenPartialHomeomorph X UpperHalfSpace => φ.subtypeRestr hU) '' H.atlas
     exists_mem_atlas := fun x => by
       obtain ⟨φ, hφ, hx⟩ := H.exists_mem_atlas x
       refine ⟨_, ⟨φ, hφ, rfl⟩, ?_⟩
       rw [OpenPartialHomeomorph.subtypeRestr_source]
       exact hx
     compatible := by
       rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩ x hx
       rw [OpenPartialHomeomorph.subtypeRestr_source,
         OpenPartialHomeomorph.subtypeRestr_source] at hx
       obtain ⟨g, hg⟩ := H.compatible φ hφ ψ hψ x hx
       exact ⟨g, continuous_subtype_val.continuousAt.eventually hg⟩ },
    fun φ hφ => ⟨φ, hφ, rfl⟩⟩

/-- The transition map between two charts of a hyperbolic structure preserves distances near
each point of the overlap: the hyperbolic distance of two nearby points of `X`, measured in a
chart, does not depend on the chart. -/
theorem exists_mem_nhds_forall_dist_eq (H : HyperbolicStructure X)
    {φ ψ : OpenPartialHomeomorph X UpperHalfSpace} (hφ : φ ∈ H.atlas) (hψ : ψ ∈ H.atlas) {x : X}
    (hx : x ∈ φ.source ∩ ψ.source) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ y' ∈ U, dist (ψ y) (ψ y') = dist (φ y) (φ y') := by
  obtain ⟨g, hg⟩ := H.compatible φ hφ ψ hψ x hx
  exact ⟨_, hg, fun y hy y' hy' => by
    rw [show ψ y = g (φ y) from hy, show ψ y' = g (φ y') from hy', g.dist_eq]⟩

/-- A space with a hyperbolic structure has no isolated points. -/
theorem not_isOpen_singleton (H : HyperbolicStructure X) (x : X) : ¬ IsOpen ({x} : Set X) := by
  intro hx
  obtain ⟨φ, -, hφ⟩ := H.exists_mem_atlas x
  have h1 : IsOpen (φ '' {x}) := φ.isOpen_image_of_subset_source hx (singleton_subset_iff.2 hφ)
  rw [image_singleton] at h1
  exact Hyperbolic.not_isOpen_singleton _ h1

/-- A one-point space has no hyperbolic structure. -/
theorem isEmpty_punit : IsEmpty (HyperbolicStructure PUnit) :=
  ⟨fun H => H.not_isOpen_singleton PUnit.unit (isOpen_discrete _)⟩

/-- The charts of a hyperbolic structure are not determined up to arbitrary homeomorphisms of
`H³`: following a chart by a homeomorphism `h` of `H³` gives a chart compatible with it only if
`h` is, near the image of each point, an isometry. -/
theorem exists_isometry_eventually_eq_of_trans_mem (H : HyperbolicStructure X)
    {φ : OpenPartialHomeomorph X UpperHalfSpace} (hφ : φ ∈ H.atlas)
    (h : UpperHalfSpace ≃ₜ UpperHalfSpace)
    (hh : φ.trans h.toOpenPartialHomeomorph ∈ H.atlas) {x : X} (hx : x ∈ φ.source) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ q in 𝓝 (φ x), h q = g q := by
  obtain ⟨g, hg⟩ := H.compatible φ hφ _ hh x ⟨hx, by simpa using hx⟩
  refine ⟨g, ?_⟩
  have h1 : ∀ᶠ y in 𝓝 x, y ∈ φ.source := φ.open_source.mem_nhds hx
  have h2 : {y | y ∈ φ.source ∧ h (φ y) = g (φ y)} ∈ 𝓝 x := by
    filter_upwards [hg, h1] with y hy hy1
    exact ⟨hy1, hy⟩
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1 h2
  have h3 : φ '' V ∈ 𝓝 (φ x) :=
    (φ.isOpen_image_of_subset_source hVo fun y hy => (hV hy).1).mem_nhds (mem_image_of_mem _ hxV)
  refine mem_of_superset h3 ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (hV hy).2

/-- The orbit space of `H³` by the congruence subgroup of level `2 + i` of the Picard group, a
noncompact hyperbolic 3-manifold of finite volume, has a hyperbolic structure. -/
theorem nonempty_picardModel :
    Nonempty (HyperbolicStructure (MulAction.orbitRel.Quotient Picard.isomGamma UpperHalfSpace)) :=
  nonempty_of_completeStructure picardModel

/-- The model of a rank two cusp, the orbit space of `H³` by the group generated by two
translations in independent directions, has a hyperbolic structure. -/
theorem nonempty_cuspModel (w₁ w₂ : ℂ) (h : LinearIndependent ℝ ![w₁, w₂]) :
    Nonempty (HyperbolicStructure (MulAction.orbitRel.Quotient
      (Subgroup.closure {translation w₁, translation w₂}) UpperHalfSpace)) :=
  nonempty_of_completeStructure (cuspModel w₁ w₂ h)

/-- The complement of a point in `H³` has a hyperbolic structure, whose charts include the
inclusion into `H³`. -/
theorem exists_subtype_val_mem_atlas_compl_singleton (p : UpperHalfSpace) :
    ∃ H : HyperbolicStructure ({p}ᶜ : Set UpperHalfSpace),
      ∃ φ ∈ H.atlas, φ.source = univ ∧ ∀ q : ({p}ᶜ : Set UpperHalfSpace), φ q = q := by
  obtain ⟨H₀, h₀⟩ := exists_forall_isometry_mem_atlas
  have hne : Nonempty (⟨{p}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens UpperHalfSpace) :=
    ⟨⟨UpperHalfSpace.mk p.z (p.t + 1) (by linarith [p.t_pos]), fun h : _ = p => by
      have h1 := congrArg UpperHalfSpace.t h
      rw [UpperHalfSpace.mk_t] at h1
      linarith⟩⟩
  obtain ⟨H', h'⟩ := H₀.exists_forall_subtypeRestr_mem_atlas
    (⟨{p}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens UpperHalfSpace)
  refine ⟨H', _, h' _ (h₀ 1), ?_, fun q => rfl⟩
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  rfl

/-- The pseudogroup of local isometries of `H³`: the maps that agree, near each point of an open
set, with an isometry of `H³`. -/
def isometryPregroupoid : Pregroupoid UpperHalfSpace where
  property f u := ∀ x ∈ u, ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ y in 𝓝 x, f y = g y
  comp := by
    intro f g u v hf hg _ _ _ x hx
    obtain ⟨g₁, h₁⟩ := hf x hx.1
    obtain ⟨g₂, h₂⟩ := hg (f x) hx.2
    refine ⟨g₂ * g₁, ?_⟩
    have hfx : f x = g₁ x := h₁.self_of_nhds
    have h3 : ∀ᶠ y in 𝓝 x, g (g₁ y) = g₂ (g₁ y) := by
      rw [hfx] at h₂
      exact g₁.continuous.continuousAt.eventually h₂
    filter_upwards [h₁, h3] with y hy hy3
    change g (f y) = g₂ (g₁ y)
    rw [hy, hy3]
  id_mem := fun x _ => ⟨1, Eventually.of_forall fun _ => rfl⟩
  locality := by
    intro f u _ h x hx
    obtain ⟨v, hv, hxv, hfv⟩ := h x hx
    exact hfv x ⟨hx, hxv⟩
  congr := by
    intro f g u hu hfg hf x hx
    obtain ⟨g₁, h₁⟩ := hf x hx
    refine ⟨g₁, ?_⟩
    filter_upwards [h₁, hu.mem_nhds hx] with y hy hyu
    rw [hfg y hyu, hy]

/-- The transition map between two charts of a hyperbolic structure agrees, near each point of
its domain, with an isometry of `H³`. -/
theorem property_symm_trans (H : HyperbolicStructure X)
    {e e' : OpenPartialHomeomorph X UpperHalfSpace} (he : e ∈ H.atlas) (he' : e' ∈ H.atlas) :
    isometryPregroupoid.property (e.symm.trans e') (e.symm.trans e').source := by
  intro p hp
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hp
  have hx : e.symm p ∈ e.source ∩ e'.source := ⟨e.map_target hp.1, hp.2⟩
  obtain ⟨g, hg⟩ := H.compatible e he e' he' (e.symm p) hx
  refine ⟨g, ?_⟩
  filter_upwards [(e.symm.continuousAt hp.1).eventually hg, e.open_target.mem_nhds hp.1]
    with q hq hqt
  change e' (e.symm q) = g q
  rw [hq, e.right_inv hqt]

/-- A hyperbolic structure is a `(G, X)`-structure in the sense of Mathlib, with `X = H³` and `G`
the pseudogroup of local isometries of `H³`: its charts form an atlas that makes the space a
charted space modelled on `H³`, and the transition maps lie in the groupoid of local
isometries. -/
theorem exists_chartedSpace_hasGroupoid (H : HyperbolicStructure X) :
    ∃ c : ChartedSpace UpperHalfSpace X, c.atlas = H.atlas ∧
      @HasGroupoid UpperHalfSpace _ X _ c isometryPregroupoid.groupoid := by
  let c : ChartedSpace UpperHalfSpace X :=
    { atlas := H.atlas
      chartAt := fun x => (H.exists_mem_atlas x).choose
      mem_chart_source := fun x => (H.exists_mem_atlas x).choose_spec.2
      chart_mem_atlas := fun x => (H.exists_mem_atlas x).choose_spec.1 }
  refine ⟨c, rfl, @HasGroupoid.mk _ _ _ _ c _ ?_⟩
  intro e e' he he'
  refine mem_groupoid_of_pregroupoid.2 ⟨H.property_symm_trans he he', ?_⟩
  have h := H.property_symm_trans he' he
  rwa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm,
    ← OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.symm_symm]

/-- Conversely, on a Hausdorff space whose topology has a countable basis, an atlas of charts
into `H³` in the sense of Mathlib whose transition maps lie in the groupoid of local isometries
of `H³` is a hyperbolic structure. So the hyperbolic structures on a manifold are exactly its
`(Isom(H³), H³)`-structures. -/
theorem exists_atlas_eq_of_hasGroupoid [T2Space X] [SecondCountableTopology X]
    [ChartedSpace UpperHalfSpace X] [HasGroupoid X isometryPregroupoid.groupoid] :
    ∃ H : HyperbolicStructure X, H.atlas = _root_.atlas UpperHalfSpace X := by
  refine ⟨{ t2Space := inferInstance
            secondCountableTopology := inferInstance
            atlas := _root_.atlas UpperHalfSpace X
            exists_mem_atlas := fun x =>
              ⟨chartAt UpperHalfSpace x, chart_mem_atlas _ x, mem_chart_source _ x⟩
            compatible := ?_ }, rfl⟩
  intro φ hφ ψ hψ x hx
  have h := HasGroupoid.compatible (G := isometryPregroupoid.groupoid) hφ hψ
  have hmem : φ x ∈ (φ.symm.trans ψ).source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact ⟨φ.map_source hx.1, by simpa [φ.left_inv hx.1] using hx.2⟩
  obtain ⟨g, hg⟩ := (mem_groupoid_of_pregroupoid.1 h).1 (φ x) hmem
  refine ⟨g, ?_⟩
  filter_upwards [(φ.continuousAt hx.1).eventually hg, φ.open_source.mem_nhds hx.1] with y hy hys
  have hy' : ψ (φ.symm (φ y)) = g (φ y) := hy
  rwa [φ.left_inv hys] at hy'

/-- A space with a hyperbolic structure is locally Euclidean of dimension three: the charts of
the structure, followed by the coordinates `(re z, im z, t)` of `H³`, form an atlas of charts
into `ℝ³`. -/
theorem nonempty_chartedSpace_euclideanSpace (H : HyperbolicStructure X) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 3)) X) := by
  let e : ℂ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun q => !₂[q.1.re, q.1.im, q.2]
      invFun := fun v => ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I, v 2)
      left_inv := fun q => by simp
      right_inv := fun v => by
        ext i
        fin_cases i <;> simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have he : IsOpenEmbedding (e ∘ UpperHalfSpace.coords) :=
    e.isOpenEmbedding.comp UpperHalfSpace.isOpenEmbedding_coords
  have : Nonempty UpperHalfSpace := ⟨UpperHalfSpace.mk 0 1 one_pos⟩
  set ψ := he.toOpenPartialHomeomorph (e ∘ UpperHalfSpace.coords) with hψ
  choose c hc hx using H.exists_mem_atlas
  exact ⟨{ atlas := (fun φ : OpenPartialHomeomorph X UpperHalfSpace => φ.trans ψ) '' H.atlas
           chartAt := fun x => (c x).trans ψ
           mem_chart_source := fun x => by
             rw [OpenPartialHomeomorph.trans_source]
             exact ⟨hx x, by simp [hψ]⟩
           chart_mem_atlas := fun x => ⟨c x, hc x, rfl⟩ }⟩

/-- A space with a hyperbolic structure is a topological 3-manifold, as the spaces of the
sources are: it is Hausdorff, its topology has a countable basis, and it has an atlas of charts
into `ℝ³`. -/
theorem t2Space_secondCountableTopology_nonempty_chartedSpace (H : HyperbolicStructure X) :
    T2Space X ∧ SecondCountableTopology X ∧
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 3)) X) :=
  ⟨H.t2Space, H.secondCountableTopology, H.nonempty_chartedSpace_euclideanSpace⟩

/-- **A space that is not Hausdorff has no hyperbolic structure.** Hyperbolic 3-space with one
point `o` doubled has a topology with a countable basis and is covered by the two charts
`DoubledPoint.chart o k` onto `H³`, the inverses of the inclusions of the two copies of `H³`;
near every point where both are defined they are equal, so that the change of charts is the
identity. But its two copies of `o` have no disjoint neighbourhoods: it is no manifold, and it
carries no hyperbolic structure. -/
theorem isEmpty_doubledPoint (o : UpperHalfSpace) :
    SecondCountableTopology (DoubledPoint UpperHalfSpace o) ∧
      (∀ p : DoubledPoint UpperHalfSpace o, ∃ k, p ∈ (DoubledPoint.chart o k).source) ∧
      (∀ (k l : Bool) (p : DoubledPoint UpperHalfSpace o), p ∈ (DoubledPoint.chart o k).source →
        p ∈ (DoubledPoint.chart o l).source →
        ∀ᶠ q in 𝓝 p, DoubledPoint.chart o l q = DoubledPoint.chart o k q) ∧
      IsEmpty (HyperbolicStructure (DoubledPoint UpperHalfSpace o)) :=
  ⟨DoubledPoint.secondCountableTopology, DoubledPoint.exists_mem_chart_source,
    fun _ _ _ hk hl => DoubledPoint.eventually_chart_eq hk hl,
    ⟨fun H => DoubledPoint.not_t2Space (_root_.not_isOpen_singleton o) H.t2Space⟩⟩

/-- **A space without a countable basis has no hyperbolic structure.** The disjoint union of
copies of `H³`, one for each real number, is Hausdorff, and the inverses of the inclusions of
the copies are charts onto `H³` that cover it, any two of them with a common point in their
domains being equal. But its topology has no countable basis: it is no manifold, and it carries
no hyperbolic structure. -/
theorem isEmpty_sigma_real :
    T2Space (Σ _ : ℝ, UpperHalfSpace) ∧
      IsEmpty (HyperbolicStructure (Σ _ : ℝ, UpperHalfSpace)) := by
  have : Nonempty UpperHalfSpace := ⟨UpperHalfSpace.mk 0 1 one_pos⟩
  exact ⟨inferInstance, ⟨fun H => not_secondCountableTopology_sigma H.secondCountableTopology⟩⟩

end HyperbolicStructure

namespace DevelopingPair

variable {E : Type*} [TopologicalSpace E] {Γ : Type*} [Group Γ] [MulAction Γ E]
  {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E}

/-! ### The developing map and the holonomy -/

/-- The projection from the universal cover to `X` is a covering map. -/
theorem isCoveringMap_proj (P : DevelopingPair e) :
    IsCoveringMap fun p : E => e.symm (Quotient.mk _ p) :=
  P.isQuotientCoveringMap_proj.isCoveringMap

/-- The universal cover of a space with a developing pair is Hausdorff, as a covering space of a
Hausdorff space; the developing map makes it locally homeomorphic to `H³`
(`DevelopingPair.isLocalHomeomorph_dev`), so it is a 3-manifold like the space itself. -/
theorem t2Space_cover (P : DevelopingPair e) : T2Space E := by
  have := P.t2Space
  refine ⟨fun p q hpq => ?_⟩
  by_cases h : e.symm (Quotient.mk _ p) = e.symm (Quotient.mk _ q)
  · exact P.isCoveringMap_proj.isSeparatedMap p q h hpq
  · obtain ⟨u, v, hu, hv, hpu, hqv, huv⟩ := t2_separation h
    exact ⟨_, _, hu.preimage P.isCoveringMap_proj.continuous,
      hv.preimage P.isCoveringMap_proj.continuous, hpu, hqv, huv.preimage _⟩

/-- Two points of the universal cover lie over the same point of `X` exactly when a covering
transformation in `Γ` maps one to the other. -/
theorem proj_eq_iff (P : DevelopingPair e) {p q : E} :
    e.symm (Quotient.mk _ p) = e.symm (Quotient.mk _ q) ↔ ∃ γ : Γ, γ • q = p :=
  P.isQuotientCoveringMap_proj.apply_eq_iff_mem_orbit

/-- The group `Γ` acts freely on the universal cover: an element that fixes a point is `1`. -/
theorem eq_one_of_smul_eq (P : DevelopingPair e) {γ : Γ} {p : E} (h : γ • p = p) : γ = 1 := by
  have := P.isQuotientCoveringMap.isCancelSMul
  exact IsCancelSMul.right_cancel γ 1 p (h.trans (one_smul Γ p).symm)

/-- The universal cover of a developing pair is connected. -/
theorem connectedSpace (P : DevelopingPair e) : ConnectedSpace E :=
  have := P.simplyConnectedSpace
  inferInstance

/-- The developing map of a developing pair is a local homeomorphism. -/
theorem isLocalHomeomorph_dev (P : DevelopingPair e) : IsLocalHomeomorph P.dev := by
  refine IsLocalHomeomorph.mk _ fun p => ?_
  obtain ⟨φ, hφ, hp⟩ := P.exists_mem_atlas (e.symm (Quotient.mk _ p))
  obtain ⟨g, hg⟩ := P.dev_eventuallyEq φ hφ p hp
  obtain ⟨e₁, hp₁, he₁⟩ := P.isCoveringMap_proj.isLocalHomeomorph p
  obtain ⟨U, hU, hUo, hpU⟩ := mem_nhds_iff.1 hg
  refine ⟨((e₁.trans φ).trans g.toHomeomorph.toOpenPartialHomeomorph).restr U, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ hUo]
    refine ⟨?_, hpU⟩
    simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ]
    exact ⟨hp₁, by rw [mem_preimage, ← he₁]; exact hp⟩
  · intro q hq
    rw [OpenPartialHomeomorph.restr_source' _ _ hUo] at hq
    have h1 : P.dev q = g (φ (e.symm (Quotient.mk _ q))) := hU hq.2
    rw [h1]
    exact congrArg (fun x => g (φ x)) (congrFun he₁ q)

/-- The developing map of a developing pair is an open map. -/
theorem isOpenMap_dev (P : DevelopingPair e) : IsOpenMap P.dev :=
  P.isLocalHomeomorph_dev.isOpenMap

/-- Every point of the universal cover has an open neighbourhood on which the developing map is
injective. -/
theorem exists_isOpen_injOn_dev (P : DevelopingPair e) (p : E) :
    ∃ U : Set E, IsOpen U ∧ p ∈ U ∧ Set.InjOn P.dev U :=
  P.isLocalHomeomorph_dev.isLocallyInjective p

/-- The developing map of a developing pair is not constant. -/
theorem dev_ne_const (P : DevelopingPair e) (q : UpperHalfSpace) : P.dev ≠ fun _ => q := by
  intro h
  have := P.connectedSpace
  have h1 := P.isOpenMap_dev.isOpen_range
  rw [h, range_const] at h1
  exact Hyperbolic.not_isOpen_singleton q h1

/-- Every chart of the structure is, near each point, the developing map followed by an
isometry, after composition with the projection: the charts are charts induced by the developing
map. -/
theorem atlas_subset_devCharts (P : DevelopingPair e) :
    P.atlas ⊆ devCharts (fun p : E => e.symm (Quotient.mk _ p)) P.dev := by
  intro φ hφ p hp
  obtain ⟨g, hg⟩ := P.dev_eventuallyEq φ hφ p hp
  refine ⟨g⁻¹, hg.mono fun q hq => ?_⟩
  rw [hq]
  exact (g.symm_apply_apply _).symm

/-- The hyperbolic structure pulled back by the developing map is invariant under the covering
transformations: the distance of the developed images of two points does not change when both
points are moved by an element of `Γ`. -/
theorem dist_dev_smul_smul (P : DevelopingPair e) (γ : Γ) (p q : E) :
    dist (P.dev (γ • p)) (P.dev (γ • q)) = dist (P.dev p) (P.dev q) := by
  rw [P.dev_apply, P.dev_apply, IsometryEquiv.dist_eq]

/-- The developing map determines the holonomy: the holonomy of `γ` is the unique isometry `h`
with `dev (γ • p) = h (dev p)` for all `p`. -/
theorem hol_unique (P : DevelopingPair e) (γ : Γ) {h : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hh : ∀ p, P.dev (γ • p) = h (P.dev p)) : P.hol γ = h := by
  have := P.connectedSpace
  refine eq_of_forall_mem_apply_eq (U := range P.dev) P.isOpenMap_dev.isOpen_range
    (range_nonempty _) ?_
  rintro _ ⟨p, rfl⟩
  rw [← P.dev_apply, hh]

/-- Two developing pairs with the same developing map have the same holonomy. -/
theorem hol_eq_of_dev_eq {P Q : DevelopingPair e} (h : P.dev = Q.dev) : P.hol = Q.hol :=
  MonoidHom.ext fun γ => P.hol_unique γ fun p => by rw [h, Q.dev_apply]

/-- Two developing pairs with the same developing map have compatible charts: they describe the
same hyperbolic structure on `X`. -/
theorem compatible_of_dev_eq {P Q : DevelopingPair e} (h : P.dev = Q.dev)
    {φ ψ : OpenPartialHomeomorph X UpperHalfSpace} (hφ : φ ∈ P.atlas) (hψ : ψ ∈ Q.atlas) {x : X}
    (hx : x ∈ φ.source ∩ ψ.source) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ y in 𝓝 x, ψ y = g (φ y) :=
  compatible_devCharts P.isQuotientCoveringMap_proj P.dev φ (P.atlas_subset_devCharts hφ) ψ
    (h ▸ Q.atlas_subset_devCharts hψ) x hx

/-- The structure developed by a map has this map as its developing map and the given
homomorphism as its holonomy. -/
theorem ofDev_dev [T2Space X] [SecondCountableTopology X]
    (e : X ≃ₜ MulAction.orbitRel.Quotient Γ E)
    (hΓ : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel Γ E)) Γ)
    (hE : SimplyConnectedSpace E) (dev : E → UpperHalfSpace)
    (hol : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (hdev : IsLocalHomeomorph dev)
    (hequiv : ∀ (γ : Γ) (p : E), dev (γ • p) = hol γ (dev p)) :
    (ofDev e hΓ hE dev hol hdev hequiv).dev = dev ∧ (ofDev e hΓ hE dev hol hdev hequiv).hol = hol :=
  ⟨rfl, rfl⟩

/-- Two structures developed by maps are equal exactly when the maps are equal. -/
theorem ofDev_eq_ofDev_iff [T2Space X] [SecondCountableTopology X]
    (e : X ≃ₜ MulAction.orbitRel.Quotient Γ E)
    (hΓ : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel Γ E)) Γ)
    (hE : SimplyConnectedSpace E) {dev dev' : E → UpperHalfSpace}
    {hol hol' : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (hdev : IsLocalHomeomorph dev)
    (hdev' : IsLocalHomeomorph dev')
    (hequiv : ∀ (γ : Γ) (p : E), dev (γ • p) = hol γ (dev p))
    (hequiv' : ∀ (γ : Γ) (p : E), dev' (γ • p) = hol' γ (dev' p)) :
    ofDev e hΓ hE dev hol hdev hequiv = ofDev e hΓ hE dev' hol' hdev' hequiv' ↔ dev = dev' := by
  constructor
  · intro h
    exact congrArg DevelopingPair.dev h
  · intro h
    have h2 : hol = hol' :=
      hol_eq_of_dev_eq (P := ofDev e hΓ hE dev hol hdev hequiv)
        (Q := ofDev e hΓ hE dev' hol' hdev' hequiv') h
    subst h
    subst h2
    rfl

/-- Every developing pair has the atlas of the structure developed by its developing map as an
atlas extending its own: the structure is that developed by the developing map. -/
theorem atlas_subset_atlas_ofDev [T2Space X] [SecondCountableTopology X]
    (P : DevelopingPair e) :
    P.atlas ⊆ (ofDev e P.isQuotientCoveringMap P.simplyConnectedSpace P.dev P.hol
      P.isLocalHomeomorph_dev P.dev_apply).atlas :=
  P.atlas_subset_devCharts

/-- The structure developed by a map is maximal: a homeomorphism between open subsets of `X` and
of `H³` that differs from every chart of this structure by an isometry near each point of the
overlap of the domains is itself a chart of it. -/
theorem mem_atlas_ofDev_of_forall [T2Space X] [SecondCountableTopology X]
    {hΓ : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel Γ E)) Γ}
    {hE : SimplyConnectedSpace E} {dev : E → UpperHalfSpace}
    {hol : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (hdev : IsLocalHomeomorph dev)
    (hequiv : ∀ (γ : Γ) (p : E), dev (γ • p) = hol γ (dev p))
    {φ : OpenPartialHomeomorph X UpperHalfSpace}
    (h : ∀ ψ ∈ (ofDev e hΓ hE dev hol hdev hequiv).atlas, ∀ x ∈ φ.source ∩ ψ.source,
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ y in 𝓝 x, φ y = g (ψ y)) :
    φ ∈ (ofDev e hΓ hE dev hol hdev hequiv).atlas :=
  mem_devCharts_of_forall (hΓ.homeomorph_comp e.symm).continuous
    (ofDev e hΓ hE dev hol hdev hequiv).exists_mem_atlas h

/-- Two structures developed by maps whose charts all belong to one hyperbolic structure have
the same charts: a hyperbolic structure contains at most one structure developed by a map. -/
theorem atlas_ofDev_eq_of_subset [T2Space X] [SecondCountableTopology X]
    (H : HyperbolicStructure X)
    {hΓ : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel Γ E)) Γ}
    {hE : SimplyConnectedSpace E} {dev dev' : E → UpperHalfSpace}
    {hol hol' : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (hdev : IsLocalHomeomorph dev)
    (hdev' : IsLocalHomeomorph dev')
    (hequiv : ∀ (γ : Γ) (p : E), dev (γ • p) = hol γ (dev p))
    (hequiv' : ∀ (γ : Γ) (p : E), dev' (γ • p) = hol' γ (dev' p))
    (h : (ofDev e hΓ hE dev hol hdev hequiv).atlas ⊆ H.atlas)
    (h' : (ofDev e hΓ hE dev' hol' hdev' hequiv').atlas ⊆ H.atlas) :
    (ofDev e hΓ hE dev hol hdev hequiv).atlas = (ofDev e hΓ hE dev' hol' hdev' hequiv').atlas :=
  Subset.antisymm
    (fun φ hφ => mem_atlas_ofDev_of_forall hdev' hequiv' fun ψ hψ x hx =>
      H.compatible ψ (h' hψ) φ (h hφ) x ⟨hx.2, hx.1⟩)
    (fun φ hφ => mem_atlas_ofDev_of_forall hdev hequiv fun ψ hψ x hx =>
      H.compatible ψ (h hψ) φ (h' hφ) x ⟨hx.2, hx.1⟩)

/-- The developing map of a hyperbolic structure is unique up to an isometry of `H³`: two
developing pairs with the same charts have developing maps that differ by an isometry. -/
theorem exists_isometry_dev_eq_of_atlas_eq {P Q : DevelopingPair e} (h : P.atlas = Q.atlas) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ p, Q.dev p = g (P.dev p) := by
  have key : ∀ p, ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ q in 𝓝 p, Q.dev q = g (P.dev q) := by
    intro p
    obtain ⟨φ, hφ, hp⟩ := P.exists_mem_atlas (e.symm (Quotient.mk _ p))
    obtain ⟨g₁, h₁⟩ := P.dev_eventuallyEq φ hφ p hp
    obtain ⟨g₂, h₂⟩ := Q.dev_eventuallyEq φ (h ▸ hφ) p hp
    refine ⟨g₂ * g₁⁻¹, ?_⟩
    filter_upwards [h₁, h₂] with q hq₁ hq₂
    rw [hq₁, hq₂]
    exact congrArg g₂ (g₁.symm_apply_apply _).symm
  choose G hG using key
  have hloc : IsLocallyConstant G := by
    refine (IsLocallyConstant.iff_eventually_eq G).2 fun p => ?_
    obtain ⟨U, hU, hUo, hpU⟩ := mem_nhds_iff.1 (hG p)
    filter_upwards [hUo.mem_nhds hpU] with p' hp'
    obtain ⟨U', hU', hUo', hpU'⟩ := mem_nhds_iff.1 (hG p')
    refine eq_of_forall_mem_apply_eq (U := P.dev '' (U ∩ U'))
      (P.isOpenMap_dev _ (hUo.inter hUo')) ⟨_, mem_image_of_mem _ ⟨hp', hpU'⟩⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    rw [← show Q.dev q = G p' (P.dev q) from hU' hq.2, ← show Q.dev q = G p (P.dev q) from hU hq.1]
  have := P.connectedSpace
  obtain ⟨p₀⟩ := (inferInstance : Nonempty E)
  refine ⟨G p₀, fun p => ?_⟩
  rw [hloc.apply_eq_of_preconnectedSpace p₀ p]
  exact (hG p).self_of_nhds

/-- When the developing map changes by an isometry `g` of `H³`, the holonomy changes by
conjugation by `g`. -/
theorem hol_eq_conj_of_dev_eq_comp {P Q : DevelopingPair e}
    (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (h : ∀ p, Q.dev p = g (P.dev p)) (γ : Γ) :
    Q.hol γ = g * P.hol γ * g⁻¹ :=
  Q.hol_unique γ fun p => by
    rw [h, h, P.dev_apply, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply,
      IsometryEquiv.inv_apply_self]

/-- The holonomy of a hyperbolic structure is unique up to conjugation by an isometry of `H³`:
two developing pairs with the same charts have holonomies conjugate by one isometry. -/
theorem exists_isometry_hol_eq_of_atlas_eq {P Q : DevelopingPair e} (h : P.atlas = Q.atlas) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ γ : Γ, Q.hol γ = g * P.hol γ * g⁻¹ := by
  obtain ⟨g, hg⟩ := exists_isometry_dev_eq_of_atlas_eq h
  exact ⟨g, hol_eq_conj_of_dev_eq_comp g hg⟩

/-! ### Completeness -/

/-- A developing pair whose developing map is bijective, hence a homeomorphism onto `H³`, is
complete. -/
theorem isComplete_of_bijective_dev {P : DevelopingPair e} (h : Function.Bijective P.dev) :
    P.IsComplete :=
  (P.isLocalHomeomorph_dev.toHomeomorphOfBijective h).isCoveringMap

/-- A complete structure develops onto all of `H³`, injectively: since `H³` is simply connected,
a developing map that is a covering map is a homeomorphism. -/
theorem IsComplete.bijective_dev {P : DevelopingPair e} (h : P.IsComplete) :
    Function.Bijective P.dev := by
  have : LocallyPathConnectedSpace UpperHalfSpace :=
    UpperHalfSpace.isOpenEmbedding_coords.locallyPathConnectedSpace
  have := P.connectedSpace
  obtain ⟨p₀⟩ := (inferInstance : Nonempty E)
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ :=
    IsCoveringMap.existsUnique_continuousMap_lifts h (ContinuousMap.id UpperHalfSpace)
      (P.dev p₀) p₀ rfl
  have h3 : ∀ p, F (P.dev p) = p := by
    have h4 : (fun p => F (P.dev p)) = id :=
      IsCoveringMap.eq_of_comp_eq h (F.continuous.comp P.continuous_dev) continuous_id
        (funext fun p => congrFun hF (P.dev p)) p₀ hF0
    exact fun p => congrFun h4 p
  exact ⟨Function.LeftInverse.injective h3, fun q => ⟨F q, congrFun hF q⟩⟩

/-- A hyperbolic structure is complete exactly when its developing map is bijective. -/
theorem isComplete_iff_bijective_dev {P : DevelopingPair e} :
    P.IsComplete ↔ Function.Bijective P.dev :=
  ⟨IsComplete.bijective_dev, isComplete_of_bijective_dev⟩

/-- Completeness is a property of the hyperbolic structure, not of the developing map chosen for
it: two developing pairs with the same charts are complete together. -/
theorem isComplete_iff_of_atlas_eq {P Q : DevelopingPair e} (h : P.atlas = Q.atlas) :
    P.IsComplete ↔ Q.IsComplete := by
  obtain ⟨g, hg⟩ := exists_isometry_dev_eq_of_atlas_eq h
  have hQ : Q.dev = g ∘ P.dev := funext hg
  rw [isComplete_iff_bijective_dev, isComplete_iff_bijective_dev, hQ]
  exact (Function.Bijective.of_comp_iff' g.bijective P.dev).symm

/-- The holonomy of a complete structure is faithful: covering transformations with the same
holonomy are equal. -/
theorem IsComplete.injective_hol {P : DevelopingPair e} (h : P.IsComplete) :
    Function.Injective P.hol := by
  intro γ δ hγδ
  have := P.connectedSpace
  obtain ⟨p₀⟩ := (inferInstance : Nonempty E)
  have h1 : γ • p₀ = δ • p₀ := h.bijective_dev.1 (by rw [P.dev_apply, P.dev_apply, hγδ])
  have h2 : (δ⁻¹ * γ) • p₀ = p₀ := by rw [mul_smul, h1, inv_smul_smul]
  exact (inv_mul_eq_one.1 (P.eq_one_of_smul_eq h2)).symm

/-- For a complete structure the holonomy of a covering transformation fixes the developed image
of a point exactly when the covering transformation fixes the point; since `Γ` acts freely, the
holonomy group acts freely on `H³`. -/
theorem IsComplete.hol_apply_dev_eq_iff {P : DevelopingPair e} (h : P.IsComplete) (γ : Γ)
    (p : E) : P.hol γ (P.dev p) = P.dev p ↔ γ • p = p := by
  rw [← P.dev_apply]
  exact h.bijective_dev.1.eq_iff

/-- The holonomy group of a complete structure acts properly discontinuously on `H³`: only
finitely many holonomies of covering transformations map a closed ball to a set that meets
it. -/
theorem IsComplete.finite_hol_closedBall_inter {P : DevelopingPair e} (h : P.IsComplete)
    (c : UpperHalfSpace) (r : ℝ) :
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace | g ∈ P.hol.range ∧
      (g '' Metric.closedBall c r ∩ Metric.closedBall c r).Nonempty}.Finite := by
  obtain ⟨q, rfl⟩ := h.bijective_dev.2 c
  obtain ⟨U, hU, hdisj⟩ := P.isQuotientCoveringMap.disjoint q
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhds_iff.1 (P.isLocalHomeomorph_dev.isOpenMap.image_mem_nhds hU)
  -- holonomies that move the centre by less than `ε` are trivial
  have hsep : ∀ γ δ : Γ, dist (P.hol γ (P.dev q)) (P.hol δ (P.dev q)) < ε → γ = δ := by
    intro γ δ hd
    have h1 : P.dev ((δ⁻¹ * γ) • q) ∈ Metric.ball (P.dev q) ε := by
      have h3 : P.hol δ⁻¹ (P.hol δ (P.dev q)) = P.dev q := by
        rw [← P.dev_apply, ← P.dev_apply, inv_smul_smul]
      rw [Metric.mem_ball, mul_smul, P.dev_apply, P.dev_apply]
      rw [← (P.hol δ⁻¹).dist_eq, h3] at hd
      exact hd
    obtain ⟨u, hu, hu'⟩ := hball h1
    have h2 : (δ⁻¹ * γ) • q ∈ U := h.bijective_dev.1 hu' ▸ hu
    exact (inv_mul_eq_one.1 (hdisj _ ⟨_, ⟨q, mem_of_mem_nhds hU, rfl⟩, h2⟩)).symm
  obtain ⟨t, -, ht, hcover⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (P.dev q) (r + r)) (half_pos hε)
  have hmem : ∀ g ∈ {g : UpperHalfSpace ≃ᵢ UpperHalfSpace | g ∈ P.hol.range ∧
      (g '' Metric.closedBall (P.dev q) r ∩ Metric.closedBall (P.dev q) r).Nonempty},
      ∃ x ∈ t, g (P.dev q) ∈ Metric.ball x (ε / 2) := by
    rintro g ⟨-, _, ⟨x, hx, rfl⟩, hgx⟩
    have h1 : g (P.dev q) ∈ Metric.closedBall (P.dev q) (r + r) := by
      rw [Metric.mem_closedBall] at hx hgx ⊢
      calc dist (g (P.dev q)) (P.dev q) ≤ dist (g (P.dev q)) (g x) + dist (g x) (P.dev q) :=
            dist_triangle _ _ _
        _ ≤ r + r := add_le_add (by rw [g.dist_eq, dist_comm]; exact hx) hgx
    simpa using hcover h1
  choose! f hf using hmem
  refine Set.Finite.of_injOn (f := f) (fun g hg => (hf g hg).1) ?_ ht
  rintro _ ⟨⟨γ, rfl⟩, hγ⟩ _ ⟨⟨δ, rfl⟩, hδ⟩ hfeq
  have h1 := (hf _ ⟨⟨γ, rfl⟩, hγ⟩).2
  have h2 := (hf _ ⟨⟨δ, rfl⟩, hδ⟩).2
  rw [hfeq] at h1
  rw [hsep γ δ ?_]
  calc dist (P.hol γ (P.dev q)) (P.hol δ (P.dev q))
      ≤ dist (P.hol γ (P.dev q)) (f (P.hol δ)) + dist (f (P.hol δ)) (P.hol δ (P.dev q)) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 :=
        add_lt_add (Metric.mem_ball.1 h1) (by rw [dist_comm]; exact Metric.mem_ball.1 h2)
    _ = ε := add_halves ε

/-- The developing map of a complete structure as a homeomorphism from the universal cover onto
`H³`. -/
noncomputable def IsComplete.devHomeomorph {P : DevelopingPair e} (h : P.IsComplete) :
    E ≃ₜ UpperHalfSpace :=
  P.isLocalHomeomorph_dev.toHomeomorphOfBijective h.bijective_dev

/-- For a complete structure, two points of the universal cover lie in one orbit of the covering
transformations exactly when their developed images lie in one orbit of the holonomy group. -/
theorem IsComplete.orbitRel_dev_iff {P : DevelopingPair e} (h : P.IsComplete) (p q : E) :
    MulAction.orbitRel Γ E p q ↔
      MulAction.orbitRel P.hol.range UpperHalfSpace (h.devHomeomorph p) (h.devHomeomorph q) := by
  rw [MulAction.orbitRel_apply, MulAction.orbitRel_apply]
  constructor
  · rintro ⟨γ, rfl⟩
    exact ⟨⟨P.hol γ, γ, rfl⟩, (P.dev_apply γ q).symm⟩
  · rintro ⟨⟨_, γ, rfl⟩, hγ⟩
    exact ⟨γ, h.bijective_dev.1 ((P.dev_apply γ q).trans hγ)⟩

/-- The complete hyperbolic structure on `X` rebuilt from the holonomy of a complete developing
pair: the image of the holonomy acts freely and properly discontinuously on `H³`, and the
developing map, a homeomorphism from the universal cover onto `H³` that intertwines the covering
transformations with their holonomies, identifies `X` with the orbit space of this group. -/
noncomputable def IsComplete.completeStructure {P : DevelopingPair e} (h : P.IsComplete) :
    CompleteStructure X where
  Γ := P.hol.range
  free := by
    rintro _ ⟨γ, rfl⟩ p hp
    obtain ⟨q, rfl⟩ := h.bijective_dev.2 p
    rw [P.eq_one_of_smul_eq ((h.hol_apply_dev_eq_iff γ q).1 hp), map_one]
  properlyDiscontinuous := h.finite_hol_closedBall_inter
  homeomorph := e.trans (Homeomorph.Quotient.congr h.devHomeomorph h.orbitRel_dev_iff)

/-- The group of the complete structure rebuilt from a complete developing pair is the image of
its holonomy. -/
theorem IsComplete.Γ_completeStructure {P : DevelopingPair e} (h : P.IsComplete) :
    h.completeStructure.Γ = P.hol.range :=
  rfl

/-- The projection `H³ → X` of the complete structure rebuilt from a complete developing pair,
composed with the developing map, is the projection of the universal covering. -/
theorem IsComplete.proj_completeStructure_dev {P : DevelopingPair e} (h : P.IsComplete) (p : E) :
    h.completeStructure.proj (P.dev p) = e.symm (Quotient.mk _ p) := by
  refine (Homeomorph.symm_apply_eq _).2 ?_
  change _ = Homeomorph.Quotient.congr h.devHomeomorph h.orbitRel_dev_iff
    (e (e.symm (Quotient.mk _ p)))
  rw [e.apply_symm_apply]
  rfl

/-- **Completeness by the developing map and by the orbit space agree.** A hyperbolic structure
on `X` with developing pair `P` is complete, that is, its developing map is a covering map,
exactly when `X` is the orbit space of `H³` by a group of isometries acting freely and properly
discontinuously in such a way that the projection of `H³`, composed with the developing map, is
the projection of the universal covering. -/
theorem isComplete_iff_exists_completeStructure {P : DevelopingPair e} :
    P.IsComplete ↔
      ∃ S : CompleteStructure X, ∀ p : E, S.proj (P.dev p) = e.symm (Quotient.mk _ p) := by
  refine ⟨fun h => ⟨h.completeStructure, h.proj_completeStructure_dev⟩, ?_⟩
  rintro ⟨S, hS⟩
  have : LocallyPathConnectedSpace UpperHalfSpace :=
    UpperHalfSpace.isOpenEmbedding_coords.locallyPathConnectedSpace
  have := P.connectedSpace
  obtain ⟨p₀⟩ := (inferInstance : Nonempty E)
  have hS' : IsCoveringMap S.proj := S.proj_isQuotientCoveringMap.isCoveringMap
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ :=
    IsCoveringMap.existsUnique_continuousMap_lifts P.isCoveringMap_proj
      ⟨S.proj, hS'.continuous⟩ (P.dev p₀) p₀ (hS p₀).symm
  have h1 : (fun p => F (P.dev p)) = id :=
    IsCoveringMap.eq_of_comp_eq P.isCoveringMap_proj (F.continuous.comp P.continuous_dev)
      continuous_id (funext fun p => (congrFun hF (P.dev p)).trans (hS p)) p₀ hF0
  have h2 : (fun q => P.dev (F q)) = id :=
    IsCoveringMap.eq_of_comp_eq hS' (P.continuous_dev.comp F.continuous) continuous_id
      (funext fun q => (hS (F q)).trans (congrFun hF q)) (P.dev p₀) (by rw [hF0]; rfl)
  exact isComplete_of_bijective_dev
    ⟨Function.LeftInverse.injective (congrFun h1), Function.RightInverse.surjective (congrFun h2)⟩

/-! ### The universal cover -/

/-- A space with a developing pair is connected: it is the image of its universal cover. -/
theorem connectedSpace_base (P : DevelopingPair e) : ConnectedSpace X :=
  have := P.connectedSpace
  P.isQuotientCoveringMap_proj.surjective.connectedSpace P.isQuotientCoveringMap_proj.continuous

/-- The group `Γ` of a developing pair is the fundamental group of `X`, so the holonomy is a
homomorphism from the fundamental group: the fundamental group of `X` at the image of a point
`p` of the universal cover is isomorphic to the opposite group of `Γ`, by lifting loops to paths
that start at `p`. (The opposite group appears because a product of loop classes is read in the
other order than a composite of covering transformations.) -/
theorem nonempty_fundamentalGroup_mulEquiv (P : DevelopingPair e) (p : E) :
    Nonempty (FundamentalGroup X (e.symm (Quotient.mk _ p)) ≃* Γᵐᵒᵖ) :=
  have := P.simplyConnectedSpace
  ⟨P.isQuotientCoveringMap_proj.fundamentalGroupEquiv ⟨p, rfl⟩⟩

/-- **Existence of the developing map and the holonomy.** Every hyperbolic structure on `X`,
complete or not, has a developing pair, for every universal covering of `X`: a chart continues
analytically to a map defined on the universal cover, and the covering transformations act on it
through isometries. -/
theorem exists_toHyperbolicStructure_eq (H : HyperbolicStructure X)
    (e : X ≃ₜ MulAction.orbitRel.Quotient Γ E)
    (hΓ : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel Γ E)) Γ)
    (hE : SimplyConnectedSpace E) : ∃ P : DevelopingPair e, P.toHyperbolicStructure = H := by
  have hπ := hΓ.homeomorph_comp e.symm
  obtain ⟨dev, hdev⟩ := exists_dev_of_isLocalHomeomorph hπ.isCoveringMap.isLocalHomeomorph
    H.atlas H.exists_mem_atlas H.compatible
  obtain ⟨hol, hhol⟩ := exists_hol_of_dev hπ H.exists_mem_atlas hdev
  exact ⟨{ toHyperbolicStructure := H
           isQuotientCoveringMap := hΓ
           simplyConnectedSpace := hE
           dev := dev
           hol := hol
           dev_eventuallyEq := hdev
           dev_apply := hhol }, rfl⟩

/-- **The choice of the universal covering is harmless.** Two universal coverings of `X`, by
`E` with group `Γ` and by `E'` with group `Γ'`, are related by a homeomorphism `f : E ≃ₜ E'`
over `X`; and if `P` and `P'` are developing pairs for them with the same charts, the developing
map of `P'` is, through `f`, that of `P` followed by an isometry of `H³`. -/
theorem exists_homeomorph_dev_eq {E' : Type*} [TopologicalSpace E'] {Γ' : Type*} [Group Γ']
    [MulAction Γ' E'] {e' : X ≃ₜ MulAction.orbitRel.Quotient Γ' E'} (P : DevelopingPair e)
    (P' : DevelopingPair e') (h : P.atlas = P'.atlas) :
    ∃ (f : E ≃ₜ E') (g : UpperHalfSpace ≃ᵢ UpperHalfSpace),
      (∀ p, e'.symm (Quotient.mk _ (f p)) = e.symm (Quotient.mk _ p)) ∧
      ∀ p, P'.dev (f p) = g (P.dev p) := by
  have := P.simplyConnectedSpace
  have := P'.simplyConnectedSpace
  have := locallyPathConnectedSpace_of_isLocalHomeomorph P.isCoveringMap_proj.isLocalHomeomorph
    P.exists_mem_atlas
  have := locallyPathConnectedSpace_of_isLocalHomeomorph P'.isCoveringMap_proj.isLocalHomeomorph
    P'.exists_mem_atlas
  obtain ⟨p₀⟩ := (inferInstance : Nonempty E)
  obtain ⟨p₀', hp₀'⟩ := P'.isQuotientCoveringMap_proj.surjective (e.symm (Quotient.mk _ p₀))
  obtain ⟨f, hf, -⟩ := P.isCoveringMap_proj.exists_homeomorph_of_simplyConnected
    P'.isCoveringMap_proj p₀ p₀' hp₀'.symm
  have hf' : ∀ p, e'.symm (Quotient.mk _ (f p)) = e.symm (Quotient.mk _ p) := fun p =>
    congrFun hf p
  obtain ⟨g, hg⟩ := exists_isometry_forall_dev_eq (dev' := fun p => P'.dev (f p))
    P.isCoveringMap_proj.isLocalHomeomorph P.exists_mem_atlas P.dev_eventuallyEq
    (fun φ hφ p hp => by
      obtain ⟨g, hg⟩ := P'.dev_eventuallyEq φ (h ▸ hφ) (f p) (by rw [hf' p]; exact hp)
      refine ⟨g, (f.continuous.continuousAt.eventually hg).mono fun q hq => ?_⟩
      rw [hq, hf' q])
  exact ⟨f, g, hf', hg⟩

end DevelopingPair

namespace DevelopingPair

variable {S : CompleteStructure X}

/-! ### The complete structure -/

/-- The developing map of the developing pair of the complete structure is bijective: the
complete structure develops onto all of `H³`. -/
theorem bijective_dev_developingPair (S : CompleteStructure X) :
    Function.Bijective S.developingPair.dev :=
  Function.bijective_id

/-- The hyperbolic structure of a complete hyperbolic structure is complete: the developing map
is a covering map. -/
theorem isComplete_developingPair (S : CompleteStructure X) : S.developingPair.IsComplete :=
  isComplete_of_bijective_dev Function.bijective_id

/-- The holonomy of the complete structure sends each covering transformation to itself. -/
theorem hol_developingPair_apply (γ : S.Γ) : S.developingPair.hol γ = γ :=
  rfl

/-- The holonomy group of the complete structure is the group `Γ` of covering
transformations. -/
theorem range_hol_developingPair (S : CompleteStructure X) :
    S.developingPair.hol.range = S.Γ :=
  S.Γ.range_subtype

/-- The holonomy of the complete structure is injective. -/
theorem injective_hol_developingPair (S : CompleteStructure X) :
    Function.Injective S.developingPair.hol :=
  Subtype.val_injective

/-- The charts of the complete structure are the homeomorphisms `φ` between open subsets of `X`
and of `H³` for which `φ ∘ S.proj` is, near each point, an isometry of `H³`. -/
theorem mem_atlas_developingPair_iff (S : CompleteStructure X)
    (φ : OpenPartialHomeomorph X UpperHalfSpace) :
    φ ∈ S.developingPair.atlas ↔ ∀ p : UpperHalfSpace, S.proj p ∈ φ.source →
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ q in 𝓝 p, φ (S.proj q) = g q :=
  Iff.rfl

/-- The local inverses of the projection `H³ → X` are charts of the complete structure. -/
theorem mem_atlas_developingPair_of_proj_apply (S : CompleteStructure X)
    (φ : OpenPartialHomeomorph X UpperHalfSpace) (hφ : ∀ x ∈ φ.source, S.proj (φ x) = x) :
    φ ∈ S.developingPair.atlas := by
  intro p hp
  obtain ⟨γ, hγ, hγp⟩ := S.proj_eq_iff_exists_mem.1 (hφ _ hp).symm
  refine ⟨γ, ?_⟩
  obtain ⟨e, he, hproj⟩ := S.proj_isCoveringMap.isLocalHomeomorph (γ p)
  have h1 : ∀ᶠ q in 𝓝 p, γ q ∈ e.source :=
    γ.continuous.continuousAt.eventually (e.open_source.mem_nhds he)
  have h2 : ∀ᶠ q in 𝓝 p, S.proj q ∈ φ.source :=
    S.proj_continuous.continuousAt.eventually (φ.open_source.mem_nhds hp)
  have h3 : ∀ᶠ q in 𝓝 p, φ (S.proj q) ∈ e.source := by
    have hc : ContinuousAt (fun q => φ (S.proj q)) p :=
      ContinuousAt.comp (f := S.proj) (φ.continuousAt hp) S.proj_continuous.continuousAt
    exact hc.eventually (e.open_source.mem_nhds (show φ (S.proj p) ∈ e.source from hγp ▸ he))
  filter_upwards [h1, h2, h3] with q hq1 hq2 hq3
  refine e.injOn hq3 hq1 ?_
  rw [← hproj, hφ _ hq2, S.proj_apply_of_mem hγ]
  rfl

/-- The charts of the complete structure are closed under the isometries of `H³`: a chart
followed by an isometry is again a chart. So the charts are not only the local inverses of the
projection. -/
theorem transHomeomorph_mem_atlas_developingPair (S : CompleteStructure X)
    {φ : OpenPartialHomeomorph X UpperHalfSpace} (hφ : φ ∈ S.developingPair.atlas)
    (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    φ.transHomeomorph g.toHomeomorph ∈ S.developingPair.atlas := by
  intro p hp
  obtain ⟨g₀, hg₀⟩ := hφ p hp
  exact ⟨g * g₀, hg₀.mono fun q hq => congrArg g hq⟩

/-- A developing pair whose developing map is an isometry `g` of `H³` has holonomy
`γ ↦ g * γ * g⁻¹`: it is another developing pair of the complete structure. -/
theorem hol_eq_conj_of_dev_eq {P : DevelopingPair S.homeomorph}
    (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (h : P.dev = g) (γ : S.Γ) : P.hol γ = g * γ * g⁻¹ :=
  hol_eq_conj_of_dev_eq_comp (P := S.developingPair) g (fun p => by rw [h]; rfl) γ

/-- **Non-example.** An injective developing map does not make a structure complete. On the
model of a rank one cusp, the orbit space of the translations by the integers, the map
`(z, t) ↦ (z, t + 1)` commutes with the translations and develops a hyperbolic structure, that
of the part of the cusp above height `1` carried to the whole cusp. Its developing map is
injective and misses the points of height at most `1`: the structure is not complete. -/
theorem exists_injective_dev_not_isComplete :
    ∃ P : DevelopingPair rankOneModel.homeomorph,
      (∀ p : UpperHalfSpace,
        P.dev p = UpperHalfSpace.mk p.z (p.t + 1) (add_pos p.t_pos one_pos)) ∧
      Function.Injective P.dev ∧ ¬ P.IsComplete := by
  let f : UpperHalfSpace → UpperHalfSpace := fun p =>
    UpperHalfSpace.mk p.z (p.t + 1) (add_pos p.t_pos one_pos)
  have hcomp : UpperHalfSpace.coords ∘ f =
      Homeomorph.addRight ((0 : ℂ), (1 : ℝ)) ∘ UpperHalfSpace.coords :=
    funext fun p => Prod.ext (add_zero p.z).symm rfl
  have hf : IsOpenEmbedding f :=
    IsOpenEmbedding.of_comp f UpperHalfSpace.isOpenEmbedding_coords
      (hcomp ▸ (Homeomorph.addRight ((0 : ℂ), (1 : ℝ))).isOpenEmbedding.comp
        UpperHalfSpace.isOpenEmbedding_coords)
  have hequiv : ∀ (γ : rankOneModel.Γ) (p : UpperHalfSpace),
      f ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = rankOneModel.Γ.subtype γ (f p) := by
    intro γ p
    obtain ⟨n, hn⟩ := mem_zpowers_translation_iff.1 γ.2
    change f ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) =
      (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (f p)
    rw [hn, hn]
    rfl
  have := rankOneModel.t2Space_and_secondCountableTopology.1
  have := rankOneModel.t2Space_and_secondCountableTopology.2
  refine ⟨ofDev rankOneModel.homeomorph rankOneModel.isQuotientCoveringMap_quotientMk
    inferInstance f rankOneModel.Γ.subtype hf.isLocalHomeomorph hequiv,
    fun _ => rfl, hf.injective, fun h => ?_⟩
  obtain ⟨p, hp⟩ := h.bijective_dev.2 (UpperHalfSpace.mk 0 1 one_pos)
  have h2 : p.t + 1 = 1 := congrArg UpperHalfSpace.t hp
  linarith [p.t_pos]

/-- **The holonomy does not determine the structure.** On the model of a rank one cusp, the
orbit space of the translations by the integers, the complete structure and the structure
developed by the map `(z, t) ↦ (z, t + 1)` have the same holonomy, the inclusion of the group.
The first is complete and the second is not, and no hyperbolic structure contains the charts of
both: they are two different hyperbolic structures with one holonomy. -/
theorem exists_hol_eq_isComplete_not_isComplete :
    ∃ P Q : DevelopingPair rankOneModel.homeomorph, P.hol = Q.hol ∧ P.IsComplete ∧
      ¬ Q.IsComplete ∧ ∀ H : HyperbolicStructure _, ¬ P.atlas ∪ Q.atlas ⊆ H.atlas := by
  let f : UpperHalfSpace → UpperHalfSpace := fun p =>
    UpperHalfSpace.mk p.z (p.t + 1) (add_pos p.t_pos one_pos)
  have hcomp : UpperHalfSpace.coords ∘ f =
      Homeomorph.addRight ((0 : ℂ), (1 : ℝ)) ∘ UpperHalfSpace.coords :=
    funext fun p => Prod.ext (add_zero p.z).symm rfl
  have hf : IsOpenEmbedding f :=
    IsOpenEmbedding.of_comp f UpperHalfSpace.isOpenEmbedding_coords
      (hcomp ▸ (Homeomorph.addRight ((0 : ℂ), (1 : ℝ))).isOpenEmbedding.comp
        UpperHalfSpace.isOpenEmbedding_coords)
  have hequiv : ∀ (γ : rankOneModel.Γ) (p : UpperHalfSpace),
      f ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = rankOneModel.Γ.subtype γ (f p) := by
    intro γ p
    obtain ⟨n, hn⟩ := mem_zpowers_translation_iff.1 γ.2
    change f ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) =
      (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (f p)
    rw [hn, hn]
    rfl
  have := rankOneModel.t2Space_and_secondCountableTopology.1
  have := rankOneModel.t2Space_and_secondCountableTopology.2
  have hQ : ¬ (ofDev rankOneModel.homeomorph rankOneModel.isQuotientCoveringMap_quotientMk
      inferInstance f rankOneModel.Γ.subtype hf.isLocalHomeomorph hequiv).IsComplete := by
    intro h
    obtain ⟨p, hp⟩ := h.bijective_dev.2 (UpperHalfSpace.mk 0 1 one_pos)
    have h2 : p.t + 1 = 1 := congrArg UpperHalfSpace.t hp
    linarith [p.t_pos]
  refine ⟨rankOneModel.developingPair, ofDev rankOneModel.homeomorph
    rankOneModel.isQuotientCoveringMap_quotientMk inferInstance f rankOneModel.Γ.subtype
    hf.isLocalHomeomorph hequiv, rfl, isComplete_developingPair _, hQ, fun H hH => hQ ?_⟩
  have h1 := atlas_ofDev_eq_of_subset H (Homeomorph.refl UpperHalfSpace).isLocalHomeomorph
    hf.isLocalHomeomorph (fun _ _ => rfl) hequiv (fun φ hφ => hH (Or.inl hφ))
    (fun φ hφ => hH (Or.inr hφ))
  exact (isComplete_iff_of_atlas_eq h1).1 (isComplete_developingPair rankOneModel)

/-- **Example: the complement of a point.** The complement of a point `p` in `H³` is simply
connected, so it is its own universal cover, with the one-element group acting trivially. It is
not the orbit space of `H³` by a group, but its hyperbolic structure, that of an open subset of
`H³`, has a developing pair: the developing map is the inclusion into `H³`, which is a chart,
and the holonomy is trivial. The structure is not complete: the developing map misses `p`. -/
theorem exists_dev_eq_val_compl_singleton (p : UpperHalfSpace) :
    ∃ P : DevelopingPair (Homeomorph.quotientPUnit ({p}ᶜ : Set UpperHalfSpace)),
      (∀ q : ({p}ᶜ : Set UpperHalfSpace), P.dev q = q) ∧ (∀ γ, P.hol γ = 1) ∧ ¬ P.IsComplete ∧
      ∃ φ ∈ P.atlas, φ.source = univ ∧ ∀ q : ({p}ᶜ : Set UpperHalfSpace), φ q = q := by
  have hval : IsOpenEmbedding (Subtype.val : ({p}ᶜ : Set UpperHalfSpace) → UpperHalfSpace) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  have hne : Nonempty ({p}ᶜ : Set UpperHalfSpace) :=
    ⟨⟨UpperHalfSpace.mk p.z (p.t + 1) (by linarith [p.t_pos]), fun h : _ = p => by
      have h1 := congrArg UpperHalfSpace.t h
      rw [UpperHalfSpace.mk_t] at h1
      linarith⟩⟩
  refine ⟨ofDev _ (isQuotientCoveringMap_quotientMk_punit _)
    (UpperHalfSpace.simplyConnectedSpace_compl_singleton p) Subtype.val 1
    hval.isLocalHomeomorph fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun h => ?_,
    hval.toOpenPartialHomeomorph _, fun q _ => ⟨1, Eventually.of_forall fun _ => rfl⟩, rfl,
    fun _ => rfl⟩
  obtain ⟨q, hq⟩ := h.bijective_dev.2 p
  exact q.2 hq

end DevelopingPair

/-! ### Conjugacy of holonomies -/

section Conj

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- Every homomorphism is conjugate to itself. -/
theorem IsHolonomyConj.refl (ρ : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) : IsHolonomyConj ρ ρ :=
  ⟨1, fun γ => by rw [map_one, one_mul, inv_one, mul_one]⟩

/-- Conjugacy of holonomies is symmetric. -/
theorem IsHolonomyConj.symm {ρ₁ ρ₂ : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (h : IsHolonomyConj ρ₁ ρ₂) : IsHolonomyConj ρ₂ ρ₁ := by
  obtain ⟨A, hA⟩ := h
  exact ⟨A⁻¹, fun γ => by rw [hA γ, map_inv]; group⟩

/-- Conjugacy of holonomies is transitive. -/
theorem IsHolonomyConj.trans {ρ₁ ρ₂ ρ₃ : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (h : IsHolonomyConj ρ₁ ρ₂) (h' : IsHolonomyConj ρ₂ ρ₃) : IsHolonomyConj ρ₁ ρ₃ := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨A', hA'⟩ := h'
  exact ⟨A' * A, fun γ => by rw [hA' γ, hA γ, map_mul]; group⟩

/-- Conjugate homomorphisms move points by the same distances: every displacement of `ρ₁ γ` is
a displacement of `ρ₂ γ`. -/
theorem IsHolonomyConj.exists_dist_eq {ρ₁ ρ₂ : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (h : IsHolonomyConj ρ₁ ρ₂) (γ : Γ) (p : UpperHalfSpace) :
    ∃ q, dist q (ρ₂ γ q) = dist p (ρ₁ γ p) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨moebius A p, ?_⟩
  rw [hA γ, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self,
    IsometryEquiv.dist_eq]

/-- Conjugate homomorphisms have the same kernel. -/
theorem IsHolonomyConj.eq_one_iff {ρ₁ ρ₂ : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (h : IsHolonomyConj ρ₁ ρ₂) (γ : Γ) : ρ₂ γ = 1 ↔ ρ₁ γ = 1 := by
  obtain ⟨A, hA⟩ := h
  rw [hA γ]
  constructor
  · intro h1
    have h2 : ρ₁ γ = (moebius A)⁻¹ * (moebius A * ρ₁ γ * (moebius A)⁻¹) * moebius A := by group
    rw [h2, h1, mul_one, inv_mul_cancel]
  · intro h1
    rw [h1, mul_one, mul_inv_cancel]

/-- Conjugation in `PSL(2, ℂ)` preserves the derivative at a fixed point up to inversion: if
`ρ₁ γ` and `ρ₂ γ` are the affine maps `z ↦ exp u * z + c` and `z ↦ exp u' * z + c'` and `ρ₁`,
`ρ₂` are conjugate, then `exp u' = exp u` or `exp u' = exp (-u)`. -/
theorem IsHolonomyConj.exp_eq_or {ρ₁ ρ₂ : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (h : IsHolonomyConj ρ₁ ρ₂) (γ : Γ) {u c u' c' : ℂ}
    (h₁ : ρ₁ γ = moebius (affineMatrix u c)) (h₂ : ρ₂ γ = moebius (affineMatrix u' c')) :
    Complex.exp u' = Complex.exp u ∨ Complex.exp u' = Complex.exp (-u) := by
  obtain ⟨A, hA⟩ := h
  have h3 : moebius (affineMatrix u' c' * A) = moebius (A * affineMatrix u c) := by
    rw [map_mul, map_mul, ← h₁, ← h₂, hA γ]
    group
  have h4 := exp_eq_of_affineMatrix_conj_aux A u' c' u c fun p =>
    congrArg (fun f : UpperHalfSpace ≃ᵢ UpperHalfSpace => f p) h3
  by_cases h10 : A 1 0 = 0
  · exact Or.inl (h4.1 h10).symm
  · right
    have h5 := h4.2 h10
    rw [Complex.exp_neg] at h5 ⊢
    rw [h5, inv_inv]

/-- A homomorphism and its mirror image need not be conjugate in `PSL(2, ℂ)`: on the group
generated by the loxodromic isometry `z ↦ exp (1 + π i / 2) z`, the inclusion and its conjugate
by the reflection `(z, t) ↦ (conj z, t)`, which sends the generator to `z ↦ exp (1 - π i / 2) z`,
are conjugate by an isometry, but by no Möbius transformation. -/
theorem not_isHolonomyConj_subtype_conj_reflection :
    ¬ IsHolonomyConj
      (Subgroup.zpowers (moebius (affineMatrix (1 + (Real.pi / 2 : ℝ) * Complex.I) 0))).subtype
      ((MulAut.conj reflection).toMonoidHom.comp
        (Subgroup.zpowers
          (moebius (affineMatrix (1 + (Real.pi / 2 : ℝ) * Complex.I) 0))).subtype) := by
  have hrefl : reflection * moebius (affineMatrix (1 + (Real.pi / 2 : ℝ) * Complex.I) 0) *
      reflection⁻¹ = moebius (affineMatrix (1 - (Real.pi / 2 : ℝ) * Complex.I) 0) := by
    have hinv : reflection⁻¹ = reflection :=
      inv_eq_of_mul_eq_one_left (IsometryEquiv.ext fun p => UpperHalfSpace.ext
        (by
          rw [IsometryEquiv.mul_apply, reflection_apply_z, reflection_apply_z, Complex.conj_conj]
          rfl)
        (by
          rw [IsometryEquiv.mul_apply, reflection_apply_t, reflection_apply_t]
          rfl))
    rw [hinv]
    refine IsometryEquiv.ext fun p => UpperHalfSpace.ext ?_ ?_
    · rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, reflection_apply_z]
      change (starRingEnd ℂ) (affineMatrix _ 0 • reflection p).z = (affineMatrix _ 0 • p).z
      rw [affineMatrix_smul_z, affineMatrix_smul_z, reflection_apply_z, add_zero, add_zero,
        map_mul, Complex.conj_conj, ← Complex.exp_conj, map_add, map_one, map_mul,
        Complex.conj_ofReal, Complex.conj_I, mul_neg, ← sub_eq_add_neg]
    · rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, reflection_apply_t]
      change (affineMatrix _ 0 • reflection p).t = (affineMatrix _ 0 • p).t
      rw [affineMatrix_smul_t, affineMatrix_smul_t, reflection_apply_t]
      simp
  intro h
  have h1 := h.exp_eq_or
    ⟨moebius (affineMatrix (1 + (Real.pi / 2 : ℝ) * Complex.I) 0), Subgroup.mem_zpowers _⟩
    (u := 1 + (Real.pi / 2 : ℝ) * Complex.I) (c := 0)
    (u' := 1 - (Real.pi / 2 : ℝ) * Complex.I) (c' := 0) rfl hrefl
  rcases h1 with h1 | h1
  · obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    have him := congrArg Complex.im hn
    simp at him
    have hpi := Real.pi_pos
    have h2 : (2 * n : ℝ) = -1 := by
      have h3 : Real.pi * (2 * n + 1) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 hpi.ne'
      · linarith
    have h5 : (2 * n : ℤ) = -1 := by exact_mod_cast h2
    omega
  · have h2 := congrArg norm h1
    rw [Complex.norm_exp, Complex.norm_exp] at h2
    simp at h2
    linarith [Real.exp_pos 1, Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num),
      Real.exp_neg 1, Real.exp_lt_exp.2 (show (-1 : ℝ) < 1 by norm_num)]

/-- Conjugacy of homomorphisms asks for one Möbius transformation for all elements, not for one
for each element. On the group generated by the translations by `1` and `i`, the reflection
`(z, t) ↦ (conj z, t)` conjugates the translation by `w` to the translation by `conj w`, and so
does a rotation about a vertical axis, a Möbius transformation that depends on `w`; but the
inclusion and its mirror image are not conjugate in `PSL(2, ℂ)`. -/
theorem forall_exists_conj_and_not_isHolonomyConj_closure_translation :
    (∀ γ : Subgroup.closure {translation 1, translation Complex.I},
        ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℂ,
          reflection * (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) * reflection⁻¹ =
            moebius A * γ * (moebius A)⁻¹) ∧
      ¬ IsHolonomyConj (Subgroup.closure {translation 1, translation Complex.I}).subtype
        ((MulAut.conj reflection).toMonoidHom.comp
          (Subgroup.closure {translation 1, translation Complex.I}).subtype) := by
  have hinv : reflection⁻¹ = reflection :=
    inv_eq_of_mul_eq_one_left (IsometryEquiv.ext fun p => UpperHalfSpace.ext
      (by
        rw [IsometryEquiv.mul_apply, reflection_apply_z, reflection_apply_z, Complex.conj_conj]
        rfl)
      (by
        rw [IsometryEquiv.mul_apply, reflection_apply_t, reflection_apply_t]
        rfl))
  have hrefl : ∀ b : ℂ, reflection * translation b * reflection⁻¹ =
      translation ((starRingEnd ℂ) b) := by
    intro b
    rw [hinv]
    refine IsometryEquiv.ext fun p => UpperHalfSpace.ext ?_ ?_
    · rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, reflection_apply_z,
        translation_apply_z, translation_apply_z, reflection_apply_z, map_add,
        Complex.conj_conj]
    · rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, reflection_apply_t,
        translation_apply_t, translation_apply_t, reflection_apply_t]
  have htr : ∀ b : ℂ, translation b = moebius (affineMatrix 0 b) := by
    intro b
    refine IsometryEquiv.ext fun p => UpperHalfSpace.ext ?_ ?_
    · change _ = (affineMatrix 0 b • p).z
      rw [affineMatrix_smul_z, translation_apply_z, Complex.exp_zero, one_mul]
    · change _ = (affineMatrix 0 b • p).t
      rw [affineMatrix_smul_t, translation_apply_t, Complex.zero_re, Real.exp_zero, one_mul]
  have hrot : ∀ u b : ℂ, moebius (affineMatrix u 0) * translation b *
      (moebius (affineMatrix u 0))⁻¹ = translation (Complex.exp u * b) := by
    intro u b
    rw [mul_inv_eq_iff_eq_mul, htr, htr, ← map_mul, ← map_mul, affineMatrix_mul,
      affineMatrix_mul, Complex.exp_zero, add_zero, zero_add, add_zero, one_mul, zero_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨γ, hγ⟩
    obtain ⟨m, n, rfl⟩ := mem_closure_pair_translation.1 hγ
    by_cases hw : (m * 1 + n * Complex.I : ℂ) = 0
    · refine ⟨1, ?_⟩
      change reflection * translation (m * 1 + n * Complex.I) * reflection⁻¹ =
        moebius 1 * translation (m * 1 + n * Complex.I) * (moebius 1)⁻¹
      rw [hw, translation_zero, map_one, mul_one, mul_one, mul_inv_cancel, mul_inv_cancel]
    · have hw' : (starRingEnd ℂ) (m * 1 + n * Complex.I : ℂ) ≠ 0 := (map_ne_zero _).2 hw
      refine ⟨affineMatrix (Complex.log ((starRingEnd ℂ) (m * 1 + n * Complex.I : ℂ) /
        (m * 1 + n * Complex.I))) 0, ?_⟩
      change reflection * translation _ * reflection⁻¹ = _ * translation _ * _
      rw [hrefl, hrot, Complex.exp_log (div_ne_zero hw' hw), div_mul_cancel₀ _ hw]
  · rintro ⟨A, hA⟩
    have h1 := hA ⟨translation 1, Subgroup.subset_closure (by simp)⟩
    have h2 := hA ⟨translation Complex.I, Subgroup.subset_closure (by simp)⟩
    change reflection * translation 1 * reflection⁻¹ = _ * translation 1 * _ at h1
    change reflection * translation Complex.I * reflection⁻¹ =
      _ * translation Complex.I * _ at h2
    rw [hrefl, map_one, eq_mul_inv_iff_mul_eq, htr, ← map_mul, ← map_mul] at h1
    rw [hrefl, Complex.conj_I, eq_mul_inv_iff_mul_eq, htr, htr, ← map_mul, ← map_mul] at h2
    have k1 := eq_or_eq_neg_of_forall_smul_eq _ _ fun p =>
      congrArg (fun f : UpperHalfSpace ≃ᵢ UpperHalfSpace => f p) h1
    have k2 := eq_or_eq_neg_of_forall_smul_eq _ _ fun p =>
      congrArg (fun f : UpperHalfSpace ≃ᵢ UpperHalfSpace => f p) h2
    rw [affineMatrix_mul_coe, mul_affineMatrix_coe] at k1 k2
    have hdet := HalfSpaceAux.det_entries A
    have e1 : A 1 0 = 0 ∧ A 0 0 = A 1 1 := by
      rcases k1 with k | k
      · have a := congrFun (congrFun k 0) 0
        have b := congrFun (congrFun k 0) 1
        simp at a b
        exact ⟨a, by linear_combination -b⟩
      · have a := congrFun (congrFun k 1) 0
        have b := congrFun (congrFun k 1) 1
        have c := congrFun (congrFun k 0) 0
        simp at a b c
        have ha : A 1 0 = 0 := by linear_combination (1 / 2 : ℂ) * a
        have hb : A 1 1 = 0 := by linear_combination (1 / 2 : ℂ) * b - (1 / 2 : ℂ) * ha
        exact absurd (show (0 : ℂ) = 1 by linear_combination hdet - A 0 0 * hb + A 0 1 * ha)
          zero_ne_one
    have e2 : A 1 1 = 0 := by
      rcases k2 with k | k
      · have b := congrFun (congrFun k 0) 1
        simp at b
        linear_combination (1 / 2 : ℂ) * Complex.I * b +
          (1 / 2 : ℂ) * (A 0 0 + A 1 1) * Complex.I_mul_I - (1 / 2 : ℂ) * e1.2
      · have b := congrFun (congrFun k 1) 1
        simp at b
        linear_combination (1 / 2 : ℂ) * b - (1 / 2 : ℂ) * Complex.I * e1.1
    exact absurd (show (0 : ℂ) = 1 by linear_combination hdet - A 0 0 * e2 + A 0 1 * e1.1)
      zero_ne_one

/-! ### Conjugacy and the trace

The properties of conjugacy in `PSL(2, ℂ)` stated in Purcell's Lemma 5.2 and in the remark before
it, for the values of conjugate homomorphisms: the trace and the normal form. The lemma also
names the types parabolic, elliptic and loxodromic, which the source defines by fixed points; of
these only the fixed points in `H³` are tested here (`exists_apply_eq_self_iff_trace`), the fixed
points at infinity are not formalised. -/

/-- **Conjugate elements have the same trace.** If `ρ₁` and `ρ₂` are conjugate in `PSL(2, ℂ)`
and send `γ` to the Möbius transformations of the matrices `B₁` and `B₂`, then the traces of
`B₁` and `B₂` agree up to the sign, which the matrix of a Möbius transformation leaves
undetermined. -/
theorem IsHolonomyConj.trace_eq_or {ρ₁ ρ₂ : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (h : IsHolonomyConj ρ₁ ρ₂) (γ : Γ) {B₁ B₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (h₁ : ρ₁ γ = moebius B₁) (h₂ : ρ₂ γ = moebius B₂) :
    (B₂ : Matrix (Fin 2) (Fin 2) ℂ).trace = (B₁ : Matrix (Fin 2) (Fin 2) ℂ).trace ∨
      (B₂ : Matrix (Fin 2) (Fin 2) ℂ).trace = -(B₁ : Matrix (Fin 2) (Fin 2) ℂ).trace := by
  obtain ⟨A, hA⟩ := h
  exact trace_eq_or_of_moebius_eq_conj (A := A) (by rw [← h₁, ← h₂, hA γ])

/-- Conjugacy of elements in terms of conjugacy of homomorphisms: a Möbius transformation
conjugates the isometry `g` to the value `ρ₁ γ` exactly when some homomorphism conjugate to `ρ₁`
in `PSL(2, ℂ)` sends `γ` to `g`. -/
theorem exists_isHolonomyConj_apply_eq_iff (ρ₁ : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (γ : Γ)
    (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    (∃ ρ₂ : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace), IsHolonomyConj ρ₁ ρ₂ ∧ ρ₂ γ = g) ↔
      ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℂ, ρ₁ γ = moebius A * g * (moebius A)⁻¹ := by
  constructor
  · rintro ⟨ρ₂, ⟨A, hA⟩, rfl⟩
    exact ⟨A⁻¹, by rw [hA γ, map_inv]; group⟩
  · rintro ⟨A, hA⟩
    refine ⟨(MulAut.conj (moebius A⁻¹)).toMonoidHom.comp ρ₁, ⟨A⁻¹, fun δ => rfl⟩, ?_⟩
    change moebius A⁻¹ * ρ₁ γ * (moebius A⁻¹)⁻¹ = g
    rw [hA, map_inv]
    group

/-- On a cyclic group conjugacy of homomorphisms is conjugacy of the images of a generator: if
every element of the group is a power of `γ`, then `ρ₁` and `ρ₂` are conjugate in `PSL(2, ℂ)`
exactly when a Möbius transformation conjugates `ρ₁ γ` to `ρ₂ γ`. -/
theorem isHolonomyConj_iff_of_forall_mem_zpowers {γ : Γ} (hγ : ∀ δ : Γ, δ ∈ Subgroup.zpowers γ)
    {ρ₁ ρ₂ : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)} :
    IsHolonomyConj ρ₁ ρ₂ ↔
      ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℂ, ρ₂ γ = moebius A * ρ₁ γ * (moebius A)⁻¹ := by
  refine ⟨fun ⟨A, hA⟩ => ⟨A, hA γ⟩, fun ⟨A, hA⟩ => ⟨A, fun δ => ?_⟩⟩
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hγ δ)
  rw [map_zpow, map_zpow, hA, conj_zpow]

/-- **The trace decides conjugacy**, a consequence of Lemma 5.2. On a cyclic group with generator
`γ`, two homomorphisms that send `γ` to the Möbius transformations of the matrices `B₁` and `B₂`,
neither of them the identity, are conjugate in `PSL(2, ℂ)` exactly when the traces of `B₁` and
`B₂` agree up to sign. -/
theorem isHolonomyConj_iff_trace_eq_or {γ : Γ} (hγ : ∀ δ : Γ, δ ∈ Subgroup.zpowers γ)
    {ρ₁ ρ₂ : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {B₁ B₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (h₁ : ρ₁ γ = moebius B₁) (h₂ : ρ₂ γ = moebius B₂) (hB₁ : moebius B₁ ≠ 1)
    (hB₂ : moebius B₂ ≠ 1) :
    IsHolonomyConj ρ₁ ρ₂ ↔
      (B₂ : Matrix (Fin 2) (Fin 2) ℂ).trace = (B₁ : Matrix (Fin 2) (Fin 2) ℂ).trace ∨
        (B₂ : Matrix (Fin 2) (Fin 2) ℂ).trace = -(B₁ : Matrix (Fin 2) (Fin 2) ℂ).trace := by
  refine ⟨fun h => h.trace_eq_or γ h₁ h₂, fun h => ?_⟩
  rw [isHolonomyConj_iff_of_forall_mem_zpowers hγ, h₁, h₂]
  exact exists_moebius_eq_conj_of_trace_eq hB₁ hB₂ h

/-- **Lemma 5.2, trace and normal form: parabolic case.** A homomorphism `ρ₁` that sends `γ` to
the Möbius transformation of the matrix `B` is conjugate in `PSL(2, ℂ)` to a homomorphism that
sends `γ` to the translation `z ↦ z + 1` exactly when `ρ₁ γ` is not the identity and the trace of
`B` is `2` or `-2`. -/
theorem exists_isHolonomyConj_translation_iff (ρ₁ : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (γ : Γ) {B : Matrix.SpecialLinearGroup (Fin 2) ℂ} (h₁ : ρ₁ γ = moebius B) :
    (∃ ρ₂ : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace),
        IsHolonomyConj ρ₁ ρ₂ ∧ ρ₂ γ = moebius (affineMatrix 0 1)) ↔
      ρ₁ γ ≠ 1 ∧ ((B : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 ∨
        (B : Matrix (Fin 2) (Fin 2) ℂ).trace = -2) := by
  rw [exists_isHolonomyConj_apply_eq_iff, h₁]
  exact exists_moebius_eq_conj_translation_iff B

/-- **Lemma 5.2, trace and normal form: elliptic case.** A homomorphism `ρ₁` that sends `γ` to
the Möbius transformation of the matrix `B` is conjugate in `PSL(2, ℂ)` to a homomorphism that
sends `γ` to a rotation `z ↦ exp (2 θ i) z` other than the identity exactly when the trace of `B`
is a real number of absolute value less than `2`. -/
theorem exists_isHolonomyConj_rotation_iff (ρ₁ : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (γ : Γ) {B : Matrix.SpecialLinearGroup (Fin 2) ℂ} (h₁ : ρ₁ γ = moebius B) :
    (∃ θ : ℝ, Complex.exp (2 * θ * Complex.I) ≠ 1 ∧
        ∃ ρ₂ : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace),
          IsHolonomyConj ρ₁ ρ₂ ∧ ρ₂ γ = moebius (affineMatrix (2 * θ * Complex.I) 0)) ↔
      (B : Matrix (Fin 2) (Fin 2) ℂ).trace.im = 0 ∧
        |(B : Matrix (Fin 2) (Fin 2) ℂ).trace.re| < 2 := by
  simp only [exists_isHolonomyConj_apply_eq_iff, h₁]
  exact exists_moebius_eq_conj_rotation_iff B

/-- **Elliptic elements, by fixed points.** A value `ρ γ` other than the identity, the Möbius
transformation of the matrix `B`, fixes a point of `H³` exactly when the trace of `B` is a real
number of absolute value less than `2`: by `exists_isHolonomyConj_rotation_iff` these are the
values conjugate to rotations. -/
theorem exists_apply_eq_self_iff_trace (ρ : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (γ : Γ)
    {B : Matrix.SpecialLinearGroup (Fin 2) ℂ} (h : ρ γ = moebius B) (hne : ρ γ ≠ 1) :
    (∃ p : UpperHalfSpace, ρ γ p = p) ↔
      (B : Matrix (Fin 2) (Fin 2) ℂ).trace.im = 0 ∧
        |(B : Matrix (Fin 2) (Fin 2) ℂ).trace.re| < 2 := by
  rw [h] at hne ⊢
  rw [Matrix.trace_fin_two]
  have h1 : B ≠ 1 := fun h1 => hne ((moebius_eq_one_iff B).2 (Or.inl h1))
  have h2 : B ≠ -1 := fun h2 => hne ((moebius_eq_one_iff B).2 (Or.inr h2))
  constructor
  · intro hp
    rcases (UpperHalfSpace.exists_smul_eq_self_iff B).1 hp with h3 | h3 | h3
    · exact absurd h3 h1
    · exact absurd h3 h2
    · exact h3
  · intro h3
    exact (UpperHalfSpace.exists_smul_eq_self_iff B).2 (Or.inr (Or.inr h3))

/-- **Lemma 5.2, trace and normal form: loxodromic case.** A homomorphism `ρ₁` that sends `γ` to
the Möbius transformation of the matrix `B` is conjugate in `PSL(2, ℂ)` to a homomorphism that
sends `γ` to a map `z ↦ exp u * z` with `re u > 0`, that is, to `z ↦ ζ² z` with
`ζ = exp (u / 2)` of absolute value greater than `1`, exactly when the trace of `B` is not a real
number of absolute value at most `2`. -/
theorem exists_isHolonomyConj_dilation_iff (ρ₁ : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (γ : Γ) {B : Matrix.SpecialLinearGroup (Fin 2) ℂ} (h₁ : ρ₁ γ = moebius B) :
    (∃ u : ℂ, 0 < u.re ∧ ∃ ρ₂ : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace),
        IsHolonomyConj ρ₁ ρ₂ ∧ ρ₂ γ = moebius (affineMatrix u 0)) ↔
      ¬((B : Matrix (Fin 2) (Fin 2) ℂ).trace.im = 0 ∧
        |(B : Matrix (Fin 2) (Fin 2) ℂ).trace.re| ≤ 2) := by
  simp only [exists_isHolonomyConj_apply_eq_iff, h₁]
  exact exists_moebius_eq_conj_dilation_iff B

end Conj

namespace DevelopingPair

variable {S : CompleteStructure X}

/-- When the developing map changes by a Möbius transformation, the holonomy changes by
conjugation in `PSL(2, ℂ)`. -/
theorem isHolonomyConj_of_dev_eq_smul {P Q : DevelopingPair S.homeomorph}
    (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) (h : ∀ p, Q.dev p = A • P.dev p) :
    IsHolonomyConj P.hol Q.hol :=
  ⟨A, fun γ => hol_eq_conj_of_dev_eq_comp (moebius A) h γ⟩

/-! ### Changing the developing map -/

/-- **Changing the developing map.** The hyperbolic structures of this file are
`(Isom(H³), H³)`-structures, and the isometries of `H³` are the Möbius transformations and their
composites with the reflection `(z, t) ↦ (conj z, t)`. So when the developing map of a hyperbolic
structure changes, the holonomy changes by conjugation in `PSL(2, ℂ)`, or the mirror image of the
old holonomy is conjugate in `PSL(2, ℂ)` to the new one: for two developing pairs `P`, `Q` with
the same charts, `P.hol` and `Q.hol` are conjugate in `PSL(2, ℂ)`, or the conjugate of `P.hol`
by the reflection and `Q.hol` are. -/
theorem isHolonomyConj_or_of_atlas_eq {P Q : DevelopingPair S.homeomorph} (h : P.atlas = Q.atlas) :
    IsHolonomyConj P.hol Q.hol ∨
      IsHolonomyConj ((MulAut.conj reflection).toMonoidHom.comp P.hol) Q.hol := by
  obtain ⟨g, hg⟩ := exists_isometry_dev_eq_of_atlas_eq h
  have hconj := hol_eq_conj_of_dev_eq_comp g hg
  obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection g
  · exact Or.inl ⟨A, hconj⟩
  · refine Or.inr ⟨A, fun γ => ?_⟩
    rw [hconj γ]
    change _ = moebius A * (reflection * P.hol γ * reflection⁻¹) * (moebius A)⁻¹
    group

/-- Which of the two cases of `isHolonomyConj_or_of_atlas_eq` holds is decided near one point:
if two developing maps of one hyperbolic structure differ by a Möbius transformation near a
point, as two developing maps that induce the same orientation do, then their holonomies are
conjugate in `PSL(2, ℂ)`. -/
theorem isHolonomyConj_of_atlas_eq_of_eventually_eq {P Q : DevelopingPair S.homeomorph}
    (h : P.atlas = Q.atlas) {A : Matrix.SpecialLinearGroup (Fin 2) ℂ} {p : UpperHalfSpace}
    (hp : ∀ᶠ q in 𝓝 p, Q.dev q = A • P.dev q) : IsHolonomyConj P.hol Q.hol := by
  obtain ⟨g, hg⟩ := exists_isometry_dev_eq_of_atlas_eq h
  obtain ⟨U, hU, hUo, hpU⟩ := mem_nhds_iff.1 hp
  have hgA : g = moebius A :=
    eq_of_forall_mem_apply_eq (P.isOpenMap_dev U hUo) ⟨_, mem_image_of_mem _ hpU⟩
      (by
        rintro _ ⟨q, hq, rfl⟩
        rw [← hg]
        exact hU hq)
  exact ⟨A, fun γ => by rw [← hgA]; exact hol_eq_conj_of_dev_eq_comp g hg γ⟩

/-! ### Developing maps of the complete structure -/

/-- The developing pair of the complete hyperbolic structure `S` whose developing map is the
isometry `g` of `H³`; its holonomy is `γ ↦ g * γ * g⁻¹`. -/
noncomputable def completeConj (S : CompleteStructure X) (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    DevelopingPair S.homeomorph :=
  haveI := S.t2Space_and_secondCountableTopology.1
  haveI := S.t2Space_and_secondCountableTopology.2
  ofDev S.homeomorph S.isQuotientCoveringMap_quotientMk inferInstance g
    ((MulAut.conj g).toMonoidHom.comp S.Γ.subtype) g.toHomeomorph.isLocalHomeomorph
    fun γ p => by
      change g ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) =
        (g * (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) * g⁻¹) (g p)
      rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self]

/-- The holonomy of `completeConj S g` is the conjugation by `g`. -/
theorem completeConj_hol (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (γ : S.Γ) :
    (completeConj S g).hol γ = g * γ * g⁻¹ :=
  rfl

/-- The pair `completeConj S g` has the charts of the complete structure: it is another
developing pair of the same hyperbolic structure. -/
theorem atlas_completeConj (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    (completeConj S g).atlas = S.developingPair.atlas := by
  ext φ
  constructor
  · intro h p hp
    obtain ⟨k, hk⟩ := h p hp
    exact ⟨k * g, hk⟩
  · intro h p hp
    obtain ⟨k, hk⟩ := h p hp
    refine ⟨k * g⁻¹, hk.mono fun q hq => ?_⟩
    rw [hq]
    exact congrArg k (g.symm_apply_apply q).symm

/-- The pair `completeConj S g` is complete. -/
theorem isComplete_completeConj (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    (completeConj S g).IsComplete :=
  isComplete_of_bijective_dev g.bijective

/-- The pair `completeConj S g` is the developing pair of `S` exactly when `g` is the
identity. -/
theorem completeConj_eq_developingPair_iff (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    completeConj S g = S.developingPair ↔ g = 1 := by
  constructor
  · intro h
    have h1 : (completeConj S g).dev = S.developingPair.dev := by rw [h]
    exact IsometryEquiv.ext fun p => congrFun h1 p
  · rintro rfl
    have := S.t2Space_and_secondCountableTopology.1
    have := S.t2Space_and_secondCountableTopology.2
    exact (ofDev_eq_ofDev_iff S.homeomorph _ _ _ _ _ _).2 rfl

/-- Every developing pair of the complete structure whose developing map is a Möbius
transformation has the holonomy of the complete structure up to conjugation. -/
theorem isHolonomyConj_developingPair_completeConj (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    IsHolonomyConj S.developingPair.hol (completeConj S (moebius A)).hol :=
  isHolonomyConj_of_dev_eq_smul A fun _ => rfl

/-! ### Cusp ends -/

/-- The complete structure has a cusp end at a group of horizontal translations: the horoball of
height one about the point at infinity is mapped onto itself by the translations and by the
developing map. -/
theorem isCuspEnd_developingPair {m l : S.Γ} {a b : ℂ}
    (hm : ∀ p : UpperHalfSpace, (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) p =
      UpperHalfSpace.mk (p.z + a) p.t p.t_pos)
    (hl : ∀ p : UpperHalfSpace, (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) p =
      UpperHalfSpace.mk (p.z + b) p.t p.t_pos) : S.developingPair.IsCuspEnd m l := by
  have h1 : horoball 1 = {p : UpperHalfSpace | 1 < p.t} := by
    simp [horoball]
  have key : ∀ (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) (c : ℂ),
      (∀ p : UpperHalfSpace, f p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos) →
        f '' {p : UpperHalfSpace | 1 < p.t} = {p : UpperHalfSpace | 1 < p.t} := by
    intro f c hf
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [hf]
      exact hp
    · intro hq
      refine ⟨UpperHalfSpace.mk (q.z - c) q.t q.t_pos, hq, ?_⟩
      rw [hf]
      exact UpperHalfSpace.ext (by simp) rfl
  refine ⟨1, 1, 1, {p : UpperHalfSpace | 1 < p.t}, h1.le, h1.ge, key _ a hm, key _ b hl,
    Function.injective_id.injOn, ?_⟩
  rw [h1]
  exact image_id _

/-- At a cusp end the holonomies of the two generators map a horoball onto itself. -/
theorem IsCuspEnd.exists_image_hol_eq {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    (h : P.IsCuspEnd m l) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      P.hol m '' horoball g = horoball g ∧ P.hol l '' horoball g = horoball g := by
  obtain ⟨-, -, g, N, -, -, hm, hl, -, hN⟩ := h
  have key : ∀ γ : S.Γ, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' N = N →
      P.hol γ '' horoball g = horoball g := by
    intro γ hγ
    rw [← hN, image_image]
    conv_rhs => rw [← hγ, image_image]
    exact image_congr fun p _ => (P.dev_apply γ p).symm
  exact ⟨g, key m hm, key l hl⟩

/-- At a cusp end the holonomy of a generator, when it is a Möbius transformation, is not
loxodromic: it moves some points by arbitrarily small distances. -/
theorem IsCuspEnd.exists_dist_lt {P : DevelopingPair S.homeomorph} {m l : S.Γ} (h : P.IsCuspEnd m l)
    {A : Matrix.SpecialLinearGroup (Fin 2) ℂ} (hA : P.hol m = moebius A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : UpperHalfSpace, dist q (P.hol m q) < δ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨g, hg, -⟩ := h.exists_image_hol_eq
  rw [hA] at hg hcon
  exact image_smul_image_ne_of_forall_le_dist hδ hcon g hg

/-- Non-example: a structure on the model of a rank one cusp whose developing map sends the
horoball of height one about the point at infinity onto itself, folded so that it is invariant
under the translation by one, with trivial holonomy. It has no cusp end: the developing map is
injective on no set invariant under this translation. -/
theorem exists_image_horoball_not_isCuspEnd :
    ∃ (P : DevelopingPair rankOneModel.homeomorph) (m : rankOneModel.Γ),
      (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) = translation 1 ∧ P.hol m = 1 ∧
        P.dev '' horoball 1 = horoball 1 ∧ ¬ P.IsCuspEnd m m := by
  have := rankOneModel.t2Space_and_secondCountableTopology.1
  have := rankOneModel.t2Space_and_secondCountableTopology.2
  refine ⟨ofDev rankOneModel.homeomorph rankOneModel.isQuotientCoveringMap_quotientMk
    inferInstance foldDev 1 isLocalHomeomorph_foldDev fun γ p => ?_,
    ⟨translation 1, Subgroup.mem_zpowers _⟩, rfl, rfl, image_foldDev_horoball_one, ?_⟩
  · obtain ⟨n, hn⟩ := mem_zpowers_translation_iff.1 γ.2
    show foldDev ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = foldDev p
    rw [hn p, mul_one, foldDev_add_intCast]
  · rintro ⟨-, g₂, -, N, hN, -, hm, -, hinj, -⟩
    refine not_injOn_foldDev (Set.Nonempty.mono hN ⟨_, mem_image_of_mem _
      (show UpperHalfSpace.mk 0 2 two_pos ∈ {p : UpperHalfSpace | 1 < p.t} by simp)⟩) (fun p hp => ?_) hinj
    rw [← hm]
    refine ⟨p, hp, UpperHalfSpace.ext ?_ ?_⟩ <;> simp

/-- A developing map of the model of a rank one cusp that commutes with the translation and maps
the whole of `H³` bijectively onto a horoball gives no cusp end: the preimages of its horoballs
reach arbitrarily small heights, so none lies in a horoball. -/
theorem exists_injective_image_univ_horoball_not_isCuspEnd :
    ∃ (P : DevelopingPair rankOneModel.homeomorph) (m : rankOneModel.Γ),
      Function.Injective P.dev ∧ P.dev '' Set.univ = horoball 1 ∧ ¬ P.IsCuspEnd m m := by
  have := rankOneModel.t2Space_and_secondCountableTopology.1
  have := rankOneModel.t2Space_and_secondCountableTopology.2
  refine ⟨ofDev rankOneModel.homeomorph rankOneModel.isQuotientCoveringMap_quotientMk
    inferInstance tiltDev rankOneModel.Γ.subtype isLocalHomeomorph_tiltDev fun γ p => ?_,
    ⟨translation 1, Subgroup.mem_zpowers _⟩, injective_tiltDev, image_tiltDev_univ, ?_⟩
  · obtain ⟨n, hn⟩ := mem_zpowers_translation_iff.1 γ.2
    show tiltDev ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) =
      (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (tiltDev p)
    rw [hn p, hn (tiltDev p)]
    refine UpperHalfSpace.ext ?_ ?_ <;> simp [tiltDev]
  · rintro ⟨g₁, -, g', N, -, hN, hm, -, -, himg⟩
    refine not_subset_horoball_of_image_tiltDev himg (fun p hp => ?_) hN
    rw [← hm]
    exact ⟨p, hp, UpperHalfSpace.ext (by simp [UpperHalfSpace.shift]) (by simp [UpperHalfSpace.shift])⟩

end DevelopingPair

/-! ### Analytic dependence of the holonomy -/

section Analytic

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- The values at `x` of a family of homomorphisms that is analytic at `x` are Möbius
transformations. -/
theorem HolonomyAnalyticAt.mem_range_moebius {ρ : E → Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    {x : E} (h : HolonomyAnalyticAt 𝕜 ρ x) (γ : Γ) : ρ x γ ∈ moebius.range := by
  obtain ⟨A, -, hA⟩ := h γ
  exact ⟨A x, hA.self_of_nhds.symm⟩

/-- A constant family of homomorphisms is analytic exactly when its values are Möbius
transformations. -/
theorem holonomyAnalyticAt_const_iff (ρ₀ : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (x : E) :
    HolonomyAnalyticAt 𝕜 (fun _ : E => ρ₀) x ↔ ∀ γ : Γ, ρ₀ γ ∈ moebius.range := by
  constructor
  · intro h γ
    exact h.mem_range_moebius γ
  · intro h γ
    obtain ⟨A, hA⟩ := h γ
    exact ⟨fun _ => A, fun i j => analyticAt_const, Eventually.of_forall fun _ => hA.symm⟩

/-- The constant family at the inclusion of the group generated by a glide reflection is not
analytic: the glide reflection is not a Möbius transformation. -/
theorem not_holonomyAnalyticAt_const_subtype_zpowers_glide (x : E) :
    ¬ HolonomyAnalyticAt 𝕜 (fun _ : E => (Subgroup.zpowers glide).subtype) x := by
  intro h
  exact glide_notMem_orientationPreserving
    (h.mem_range_moebius ⟨glide, Subgroup.mem_zpowers glide⟩)

/-- Analytic dependence implies continuous dependence: if the family `ρ` is analytic at `x`, the
image of each point under `ρ y γ` is continuous in `y` at `x`. -/
theorem HolonomyAnalyticAt.continuousAt_apply {ρ : E → Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    {x : E} (h : HolonomyAnalyticAt 𝕜 ρ x) (γ : Γ) (p : UpperHalfSpace) :
    ContinuousAt (fun y => ρ y γ p) x := by
  obtain ⟨A, hA, hA'⟩ := h γ
  have h1 : ContinuousAt (fun y => A y • p) x :=
    continuousAt_smul_of_entries (fun i j => (hA i j).continuousAt) p
  refine h1.congr ?_
  filter_upwards [hA'] with y hy
  rw [hy]
  rfl

/-- The trace of the holonomy is an analytic function of the parameter, up to its sign: if the
family `ρ` is analytic at `x`, then for each `γ` some function `f` that is analytic at `x` gives,
for all `y` near `x`, the square of the trace of every matrix whose Möbius transformation is
`ρ y γ`. -/
theorem HolonomyAnalyticAt.exists_analyticAt_trace_sq
    {ρ : E → Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {x : E} (h : HolonomyAnalyticAt 𝕜 ρ x)
    (γ : Γ) :
    ∃ f : E → ℂ, AnalyticAt 𝕜 f x ∧ ∀ᶠ y in 𝓝 x, ∀ B : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      ρ y γ = moebius B → f y = (B : Matrix (Fin 2) (Fin 2) ℂ).trace ^ 2 := by
  obtain ⟨A, hA, hA'⟩ := h γ
  refine ⟨fun y => (A y 0 0 + A y 1 1) ^ 2, ((hA 0 0).add (hA 1 1)).pow 2, ?_⟩
  filter_upwards [hA'] with y hy B hB
  have h2 : moebius B = moebius (A y) := by rw [← hB, hy]
  have h3 : (B : Matrix (Fin 2) (Fin 2) ℂ) = A y ∨ (B : Matrix (Fin 2) (Fin 2) ℂ) = -A y :=
    eq_or_eq_neg_of_forall_smul_eq _ _ fun p =>
      congrArg (fun f : UpperHalfSpace ≃ᵢ UpperHalfSpace => f p) h2
  rcases h3 with h3 | h3
  · rw [h3, Matrix.trace_fin_two]
  · rw [h3, Matrix.trace_fin_two, Matrix.neg_apply, Matrix.neg_apply]
    ring

/-- Unique continuation: if a family over `ℝ` is analytic at `x` and its value on `γ` is constant
on a left neighbourhood of `x`, then it is constant on a neighbourhood of `x`. Continuous
dependence does not have this property. -/
theorem HolonomyAnalyticAt.eventually_eq {ρ : ℝ → Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    {x : ℝ} (h : HolonomyAnalyticAt ℝ ρ x) (γ : Γ)
    (hleft : ∀ᶠ y in 𝓝[<] x, ρ y γ = ρ x γ) :
    ∀ᶠ y in 𝓝 x, ρ y γ = ρ x γ := by
  obtain ⟨A, hA, hA'⟩ := h γ
  have hx : ρ x γ = moebius (A x) := hA'.self_of_nhds
  have h1 : ∀ᶠ y in 𝓝[<] x, (A y : Matrix (Fin 2) (Fin 2) ℂ) = A x ∨
      (A y : Matrix (Fin 2) (Fin 2) ℂ) = -A x := by
    filter_upwards [hleft, hA'.filter_mono nhdsWithin_le_nhds] with y hy hy'
    refine eq_or_eq_neg_of_forall_smul_eq _ _ fun p => ?_
    have h2 : moebius (A y) = moebius (A x) := by rw [← hy', hy, hx]
    exact congrArg (fun f : UpperHalfSpace ≃ᵢ UpperHalfSpace => f p) h2
  obtain ⟨i, j, hij⟩ : ∃ i j, A x i j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hdet := HalfSpaceAux.det_entries (A x)
    rw [hcon 0 0, hcon 0 1, zero_mul, zero_mul, sub_zero] at hdet
    exact zero_ne_one hdet
  have h2 : ∀ᶠ y in 𝓝 x, ‖A y i j - A x i j‖ < ‖A x i j‖ := by
    have hc : ContinuousAt (fun y => A y i j) x := (hA i j).continuousAt
    filter_upwards [hc.tendsto.eventually (Metric.ball_mem_nhds (A x i j) (norm_pos_iff.2 hij))]
      with y hy
    rwa [dist_eq_norm] at hy
  have h3 : ∀ᶠ y in 𝓝[<] x, (A y : Matrix (Fin 2) (Fin 2) ℂ) = A x := by
    filter_upwards [h1, h2.filter_mono nhdsWithin_le_nhds] with y hy hy2
    rcases hy with hy | hy
    · exact hy
    · exfalso
      have e : A y i j = -A x i j := congrFun (congrFun hy i) j
      have e2 : ‖-A x i j - A x i j‖ = 2 * ‖A x i j‖ := by
        rw [show -A x i j - A x i j = -(2 * A x i j) by ring, norm_neg, norm_mul]
        simp
      rw [e, e2] at hy2
      linarith [norm_nonneg (A x i j)]
  have h4 : ∀ i j, ∀ᶠ y in 𝓝 x, A y i j = A x i j := by
    intro i j
    have han : AnalyticAt ℝ (fun y => A y i j - A x i j) x := (hA i j).sub analyticAt_const
    rcases han.eventually_eq_zero_or_eventually_ne_zero with hz | hnz
    · filter_upwards [hz] with y hy using sub_eq_zero.1 hy
    · exfalso
      have h5 : ∀ᶠ y in 𝓝[<] x, A y i j - A x i j = 0 := by
        filter_upwards [h3] with y hy
        rw [sub_eq_zero]
        exact congrFun (congrFun hy i) j
      have h6 : ∀ᶠ y in 𝓝[<] x, A y i j - A x i j ≠ 0 :=
        hnz.filter_mono (nhdsWithin_mono _ fun y hy => ne_of_lt hy)
      obtain ⟨y, hy1, hy2⟩ := (h5.and h6).exists
      exact hy2 hy1
  filter_upwards [hA', h4 0 0, h4 0 1, h4 1 0, h4 1 1] with y hy h00 h01 h10 h11
  rw [hy, hx]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

/-- Complex analytic dependence implies real analytic dependence. -/
theorem HolonomyAnalyticAt.restrictScalars {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] {ρ : F → Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    {x : F} (h : HolonomyAnalyticAt ℂ ρ x) : HolonomyAnalyticAt ℝ ρ x := fun γ => by
  obtain ⟨A, hA, hA'⟩ := h γ
  exact ⟨A, fun i j => (hA i j).restrictScalars, hA'⟩

end Analytic

namespace DevelopingPair

/-! ### The model deformation of a cusp -/

section Cusp

variable (S : CompleteStructure X) (hΓ : ∀ γ ∈ S.Γ, ∃ c : ℂ, ∀ p : UpperHalfSpace,
  γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos)

/-- The model deformation of a cusp: for a complete structure `S` whose group `Γ` consists of
horizontal translations `(z, t) ↦ (z + c, t)` and a complex number `w`, the hyperbolic structure
whose developing map sends `(z, t)` to the point `(Z, T)` with `w Z + 1 = exp (w z) / r` and
`T = |exp (w z)| t / r`, where `r = √(1 + |w|² t²)`, and whose holonomy sends the translation by
`c` to the complex affine map `Z ↦ exp (w c) Z + (exp (w c) - 1) / w`. For `w ≠ 0` the developing
map wraps `H³` around the geodesic from `-1 / w` to `∞`, which it misses: the structure is
incomplete. -/
noncomputable def cuspPair (w : ℂ) : DevelopingPair S.homeomorph :=
  haveI := S.t2Space_and_secondCountableTopology.1
  haveI := S.t2Space_and_secondCountableTopology.2
  ofDev S.homeomorph S.isQuotientCoveringMap_quotientMk inferInstance (cuspDev w) (cuspHol hΓ w)
    (isLocalHomeomorph_cuspDev w) (cuspDev_apply hΓ w)

/-- The complex coordinate `Z` of the image of `(z, t)` under the developing map of the model
deformation satisfies `w Z + 1 = exp (w z) / √(1 + |w|² t²)`. -/
theorem mul_cuspPair_dev_z_add_one (w : ℂ) (p : UpperHalfSpace) :
    w * ((cuspPair S hΓ w).dev p).z + 1 =
      Complex.exp (w * p.z) / (√(1 + ‖w‖ ^ 2 * p.t ^ 2) : ℝ) :=
  mul_cuspDev_z_add_one w p

/-- The height of the image of `(z, t)` under the developing map of the model deformation is
`|exp (w z)| t / √(1 + |w|² t²)`. -/
theorem cuspPair_dev_t (w : ℂ) (p : UpperHalfSpace) :
    ((cuspPair S hΓ w).dev p).t = ‖Complex.exp (w * p.z)‖ * p.t / √(1 + ‖w‖ ^ 2 * p.t ^ 2) :=
  rfl

/-- The holonomy of the translation by `c` in the model deformation acts on the complex
coordinate by the affine map `Z ↦ Z'` with `w Z' + 1 = exp (w c) (w Z + 1)`. -/
theorem mul_cuspPair_hol_z_add_one (w : ℂ) (γ : S.Γ) {c : ℂ}
    (hc : ∀ p : UpperHalfSpace, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p =
      UpperHalfSpace.mk (p.z + c) p.t p.t_pos) (q : UpperHalfSpace) :
    w * ((cuspPair S hΓ w).hol γ q).z + 1 = Complex.exp (w * c) * (w * q.z + 1) := by
  change w * (cuspHol hΓ w γ q).z + 1 = _
  rw [cuspHol_apply hΓ w γ hc]
  change w * (cuspHolMatrix w c • q).z + 1 = _
  rw [cuspHolMatrix, affineMatrix_smul_z]
  linear_combination mul_expSlope (w * c)

/-- The holonomy of the translation by `c` in the model deformation multiplies heights by
`exp (re (w c))`. -/
theorem cuspPair_hol_t (w : ℂ) (γ : S.Γ) {c : ℂ}
    (hc : ∀ p : UpperHalfSpace, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p =
      UpperHalfSpace.mk (p.z + c) p.t p.t_pos) (q : UpperHalfSpace) :
    ((cuspPair S hΓ w).hol γ q).t = Real.exp (w * c).re * q.t := by
  change (cuspHol hΓ w γ q).t = _
  rw [cuspHol_apply hΓ w γ hc]
  exact affineMatrix_smul_t _ _ q

/-- For `w = 0` the model deformation is the complete structure. -/
theorem cuspPair_zero : cuspPair S hΓ 0 = S.developingPair :=
  haveI := S.t2Space_and_secondCountableTopology.1
  haveI := S.t2Space_and_secondCountableTopology.2
  (ofDev_eq_ofDev_iff S.homeomorph _ _ _ _ _ _).2 (funext cuspDev_zero)

/-- For `w ≠ 0` the developing map of the model deformation misses the vertical line over
`-1 / w`, so it is not surjective. -/
theorem not_surjective_dev_cuspPair {w : ℂ} (hw : w ≠ 0) :
    ¬ Function.Surjective (cuspPair S hΓ w).dev := by
  intro h
  obtain ⟨p, hp⟩ := h (UpperHalfSpace.mk (-1 / w) 1 one_pos)
  exact cuspDev_z_ne hw p (congrArg UpperHalfSpace.z hp)

/-- For `w ≠ 0` the model deformation is not complete. -/
theorem not_isComplete_cuspPair {w : ℂ} (hw : w ≠ 0) : ¬ (cuspPair S hΓ w).IsComplete :=
  fun h => not_surjective_dev_cuspPair S hΓ hw h.bijective_dev.2

/-- The holonomy of the model deformation depends complex analytically on the parameter `w`. -/
theorem holonomyAnalyticAt_cuspPair (w₀ : ℂ) :
    HolonomyAnalyticAt ℂ (fun w => (cuspPair S hΓ w).hol) w₀ := fun γ =>
  ⟨fun w => cuspHolMatrix w (shiftOf γ), fun i j => analyticAt_cuspHolMatrix _ _ i j,
    Eventually.of_forall fun _ => rfl⟩

/-- If `Γ` contains the translation by `c` and `re (w c) ≠ 0`, the holonomy of the model
deformation is not conjugate to the holonomy of the complete structure: the holonomy of this
translation moves every point by at least `|re (w c)|`, while the translation moves high points
by arbitrarily small distances. -/
theorem not_isHolonomyConj_developingPair_cuspPair {w : ℂ} (γ : S.Γ) {c : ℂ}
    (hc : ∀ p : UpperHalfSpace, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p =
      UpperHalfSpace.mk (p.z + c) p.t p.t_pos) (hw : (w * c).re ≠ 0) :
    ¬ IsHolonomyConj S.developingPair.hol (cuspPair S hΓ w).hol := by
  intro h
  obtain ⟨T, hT, hlt⟩ := exists_dist_mk_add_lt 0 c (abs_pos.2 hw)
  obtain ⟨q, hq⟩ := h.exists_dist_eq γ (UpperHalfSpace.mk 0 T hT)
  have h1 : S.developingPair.hol γ (UpperHalfSpace.mk 0 T hT) = UpperHalfSpace.mk (0 + c) T hT :=
    hc _
  have h2 : (cuspPair S hΓ w).hol γ q = affineMatrix (w * c) (c * expSlope (w * c)) • q := by
    change cuspHol hΓ w γ q = _
    rw [cuspHol_apply hΓ w γ hc]
    rfl
  rw [h1, h2] at hq
  have h3 := abs_re_le_dist_affineMatrix_smul (w * c) (c * expSlope (w * c)) q
  linarith

/-- If `re (w c) ≠ 0`, where `m` is the translation by `c`, the model deformation does not have
a cusp end: the holonomy of `m` is loxodromic. -/
theorem not_isCuspEnd_cuspPair {w : ℂ} {m : S.Γ} (l : S.Γ) {c : ℂ}
    (hc : ∀ p : UpperHalfSpace, (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) p =
      UpperHalfSpace.mk (p.z + c) p.t p.t_pos) (hw : (w * c).re ≠ 0) :
    ¬ (cuspPair S hΓ w).IsCuspEnd m l := by
  intro h
  have hA : (cuspPair S hΓ w).hol m = moebius (cuspHolMatrix w c) := cuspHol_apply hΓ w m hc
  obtain ⟨q, hq⟩ := h.exists_dist_lt hA (abs_pos.2 hw)
  rw [hA] at hq
  have h3 := abs_re_le_dist_affineMatrix_smul (w * c) (c * expSlope (w * c)) q
  exact absurd hq (not_lt.2 h3)

/-- The holonomy of the family that is the complete structure for `y ≤ 0` and the model
deformation with parameter `y` for `y > 0` is not real analytic at `0`, when `Γ` contains a
translation by `c ≠ 0`. -/
theorem not_holonomyAnalyticAt_cuspPair_max (γ : S.Γ) {c : ℂ}
    (hc : ∀ p : UpperHalfSpace, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p =
      UpperHalfSpace.mk (p.z + c) p.t p.t_pos) (hc0 : c ≠ 0) :
    ¬ HolonomyAnalyticAt ℝ (fun y : ℝ => (cuspPair S hΓ ((max y 0 : ℝ) : ℂ)).hol) 0 := by
  intro h
  obtain ⟨A, hA, hA'⟩ := h γ
  have key : ∀ᶠ y in 𝓝 (0 : ℝ),
      (A y 0 0 - A y 1 1 = 0 ↔ Complex.exp (((max y 0 : ℝ) : ℂ) * c) = 1) := by
    filter_upwards [hA'] with y hy
    have h1 : ∀ p : UpperHalfSpace, A y • p = cuspHolMatrix ((max y 0 : ℝ) : ℂ) c • p := by
      intro p
      have h3 : (cuspPair S hΓ ((max y 0 : ℝ) : ℂ)).hol γ =
          moebius (cuspHolMatrix ((max y 0 : ℝ) : ℂ) c) := cuspHol_apply hΓ _ γ hc
      rw [h3] at hy
      exact (congrArg (fun f : UpperHalfSpace ≃ᵢ UpperHalfSpace => f p) hy).symm
    set u : ℂ := ((max y 0 : ℝ) : ℂ) * c with hu
    have e00 : cuspHolMatrix ((max y 0 : ℝ) : ℂ) c 0 0 = Complex.exp (u / 2) := rfl
    have e11 : cuspHolMatrix ((max y 0 : ℝ) : ℂ) c 1 1 = Complex.exp (-(u / 2)) := rfl
    have hexp : Complex.exp u = Complex.exp (u / 2) / Complex.exp (-(u / 2)) := by
      rw [← Complex.exp_sub]
      congr 1
      ring
    have hne : Complex.exp (-(u / 2)) ≠ 0 := Complex.exp_ne_zero _
    rcases eq_or_eq_neg_of_forall_smul_eq _ _ h1 with k | k
    · have k00 : A y 0 0 = Complex.exp (u / 2) := (congrFun (congrFun k 0) 0).trans e00
      have k11 : A y 1 1 = Complex.exp (-(u / 2)) := (congrFun (congrFun k 1) 1).trans e11
      rw [k00, k11, hexp, sub_eq_zero, div_eq_one_iff_eq hne]
    · have k00 : A y 0 0 = -Complex.exp (u / 2) :=
        (congrFun (congrFun k 0) 0).trans (congrArg Neg.neg e00)
      have k11 : A y 1 1 = -Complex.exp (-(u / 2)) :=
        (congrFun (congrFun k 1) 1).trans (congrArg Neg.neg e11)
      rw [k00, k11, hexp, sub_eq_zero, neg_inj, div_eq_one_iff_eq hne]
  rcases ((hA 0 0).sub (hA 1 1)).eventually_eq_zero_or_eventually_ne_zero with hz | hnz
  · have h1 : ∀ᶠ y in 𝓝 (0 : ℝ), Complex.exp (((max y 0 : ℝ) : ℂ) * c) = 1 := by
      filter_upwards [hz, key] with y hy hk using hk.1 hy
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
    have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
    set y : ℝ := min (ε / 2) (1 / (2 * ‖c‖)) with hy
    have hy0 : 0 < y := lt_min (by positivity) (by positivity)
    have hyε : dist y 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy0]
      exact (min_le_left _ _).trans_lt (by linarith)
    have h2 := hball hyε
    rw [max_eq_left hy0.le] at h2
    have h3 : ‖(y : ℂ) * c‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy0.le]
      calc y * ‖c‖ ≤ 1 / (2 * ‖c‖) * ‖c‖ := by
            gcongr
            exact min_le_right _ _
        _ = 1 / 2 := by field_simp
    have h4 := Complex.norm_exp_sub_one_sub_id_le (x := (y : ℂ) * c) (by linarith)
    rw [h2, sub_self, zero_sub, norm_neg] at h4
    have h5 : 0 < ‖(y : ℂ) * c‖ :=
      norm_pos_iff.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 hy0.ne') hc0)
    nlinarith
  · have h1 : ∀ᶠ y in 𝓝[<] (0 : ℝ), A y 0 0 - A y 1 1 = 0 := by
      filter_upwards [key.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hk hy
      refine hk.2 ?_
      rw [max_eq_right (le_of_lt hy), Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    have h2 : ∀ᶠ y in 𝓝[<] (0 : ℝ), A y 0 0 - A y 1 1 ≠ 0 :=
      hnz.filter_mono (nhdsWithin_mono _ fun y hy => ne_of_lt hy)
    obtain ⟨y, hy1, hy2⟩ := (h1.and h2).exists
    exact hy2 hy1

/-- If `Γ` contains the translation by `c` and `re (w c) ≠ 0`, the model deformation is another
hyperbolic structure on the same space: its charts are not those of the complete structure. -/
theorem atlas_cuspPair_ne {w : ℂ} (γ : S.Γ) {c : ℂ}
    (hc : ∀ p : UpperHalfSpace, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p =
      UpperHalfSpace.mk (p.z + c) p.t p.t_pos) (hw : (w * c).re ≠ 0) :
    (cuspPair S hΓ w).atlas ≠ S.developingPair.atlas := by
  intro h
  obtain ⟨g, hg⟩ := exists_isometry_hol_eq_of_atlas_eq h.symm
  obtain ⟨T, hT, hlt⟩ := exists_dist_mk_add_lt 0 c (abs_pos.2 hw)
  have h1 : (cuspPair S hΓ w).hol γ = moebius (affineMatrix (w * c) (c * expSlope (w * c))) :=
    cuspHol_apply hΓ w γ hc
  have h2 := abs_re_le_dist_affineMatrix_smul (w * c) (c * expSlope (w * c))
    (g (UpperHalfSpace.mk 0 T hT))
  have h3 : affineMatrix (w * c) (c * expSlope (w * c)) • g (UpperHalfSpace.mk 0 T hT) =
      g (UpperHalfSpace.mk (0 + c) T hT) := by
    have h4 := DFunLike.congr_fun (hg γ) (g (UpperHalfSpace.mk 0 T hT))
    rw [h1, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self,
      hol_developingPair_apply, hc] at h4
    exact h4
  rw [h3, g.dist_eq] at h2
  linarith

end Cusp

/-! ### Built examples -/

section Built

variable {S : CompleteStructure X}

/-- Every covering transformation of the model of a rank two cusp is a horizontal translation,
so this model has the model deformations `cuspPair`. -/
theorem exists_translation_of_mem_cuspModel (w₁ w₂ : ℂ) (h : LinearIndependent ℝ ![w₁, w₂]) :
    ∀ γ ∈ (cuspModel w₁ w₂ h).Γ, ∃ c : ℂ, ∀ p : UpperHalfSpace,
      γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos := by
  intro γ hγ
  obtain ⟨m, n, rfl⟩ := mem_closure_pair_translation.1 hγ
  exact ⟨_, fun p => translation_apply _ p⟩

/-- An explicit example of two different hyperbolic structures on one space.
The model of a rank two cusp, the orbit space of `H³` by the translations of a lattice, carries
its complete structure and the structure of a model deformation, which is not complete; their
holonomies are not conjugate in `PSL(2, ℂ)`, and no hyperbolic structure contains the charts of
both. -/
theorem exists_isComplete_not_isComplete_cuspModel (w₁ w₂ : ℂ)
    (h : LinearIndependent ℝ ![w₁, w₂]) :
    ∃ P Q : DevelopingPair (cuspModel w₁ w₂ h).homeomorph, P.IsComplete ∧ ¬ Q.IsComplete ∧
      ¬ IsHolonomyConj P.hol Q.hol ∧
      ∀ H : HyperbolicStructure (MulAction.orbitRel.Quotient
        (Subgroup.closure {translation w₁, translation w₂}) UpperHalfSpace),
        ¬ P.atlas ∪ Q.atlas ⊆ H.atlas := by
  have hΓ := exists_translation_of_mem_cuspModel w₁ w₂ h
  have hw₁ : w₁ ≠ 0 := h.ne_zero 0
  have hconj : starRingEnd ℂ w₁ ≠ 0 := (map_ne_zero _).2 hw₁
  have hre : (starRingEnd ℂ w₁ * w₁).re ≠ 0 := by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    exact (Complex.normSq_pos.2 hw₁).ne'
  have hγ : translation w₁ ∈ (cuspModel w₁ w₂ h).Γ := Subgroup.subset_closure (mem_insert _ _)
  refine ⟨(cuspModel w₁ w₂ h).developingPair, cuspPair (cuspModel w₁ w₂ h) hΓ (starRingEnd ℂ w₁),
    isComplete_developingPair _, not_isComplete_cuspPair _ hΓ hconj,
    not_isHolonomyConj_developingPair_cuspPair (cuspModel w₁ w₂ h) hΓ ⟨translation w₁, hγ⟩
      (fun p => translation_apply w₁ p) hre, fun H hH => ?_⟩
  refine atlas_cuspPair_ne (cuspModel w₁ w₂ h) hΓ ⟨translation w₁, hγ⟩
    (fun p => translation_apply w₁ p) hre ?_
  have := H.t2Space
  have := H.secondCountableTopology
  exact atlas_ofDev_eq_of_subset H _ _ _ _ (fun φ hφ => hH (Or.inr hφ))
    (fun φ hφ => hH (Or.inl hφ))

end Built

end DevelopingPair

/-- A built example: the orbit space of `H³` by the congruence subgroup of level `2 + i` of the
Picard group has a hyperbolic structure whose charts include all local inverses of the
projection `H³ → H³/Γ`. -/
theorem HyperbolicStructure.exists_forall_mem_atlas_picardModel :
    ∃ H : HyperbolicStructure (MulAction.orbitRel.Quotient Picard.isomGamma UpperHalfSpace),
      ∀ φ : OpenPartialHomeomorph (MulAction.orbitRel.Quotient Picard.isomGamma UpperHalfSpace)
        UpperHalfSpace, (∀ x ∈ φ.source, Quotient.mk _ (φ x) = x) → φ ∈ H.atlas :=
  ⟨picardModel.developingPair.toHyperbolicStructure, fun φ hφ =>
    DevelopingPair.mem_atlas_developingPair_of_proj_apply picardModel φ hφ⟩

/-! ### The orientable case and a link complement of finite volume -/

/-- The orientable case of the sources: when the group `Γ` of the complete structure `S` lies in
`PSL(2, ℂ)`, that is, when its elements are Möbius transformations of matrices of `SL(2, ℂ)`,
the holonomy of the developing pair of `S` takes its values in `PSL(2, ℂ)`, and the holonomy
group, its image, is the subgroup `Γ` of `PSL(2, ℂ)`. -/
theorem CompleteStructure.range_hol_developingPair_le_range_moebius (S : CompleteStructure X)
    (hS : S.Γ ≤ moebius.range) :
    S.developingPair.hol.range = S.Γ ∧ S.developingPair.hol.range ≤ moebius.range ∧
      ∀ γ : S.Γ, ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℂ, S.developingPair.hol γ = moebius A := by
  refine ⟨DevelopingPair.range_hol_developingPair S, ?_, fun γ => ?_⟩
  · rw [DevelopingPair.range_hol_developingPair]
    exact hS
  · obtain ⟨A, hA⟩ := hS γ.2
    exact ⟨A, hA.symm⟩

/-- **Example (the Borromean rings, a link complement of finite volume).** The complement of the
Borromean rings in the 3-sphere has a complete hyperbolic structure `S` of finite volume whose
developing pair is complete, with injective holonomy, and whose holonomy group, the image of the
holonomy, is generated by the Möbius transformations of the six parabolic matrices
`[[1, 2], [0, 1]]`, `[[1, 0], [2, 1]]`, `[[1, 4i], [0, 1]]`, `[[1 + 2i, 2], [2, 1 - 2i]]`,
`[[1 + i, -i], [i, 1 - i]]` and `[[2, -i], [-i, 0]]` of `SL(2, ℂ)`. -/
theorem CompleteStructure.exists_developingPair_borromeanRings :
    ∃ A : Fin 6 → Matrix.SpecialLinearGroup (Fin 2) ℂ,
      (A 0 : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 2; 0, 1] ∧
      (A 1 : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; 2, 1] ∧
      (A 2 : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 4 * Complex.I; 0, 1] ∧
      (A 3 : Matrix (Fin 2) (Fin 2) ℂ) = !![1 + 2 * Complex.I, 2; 2, 1 - 2 * Complex.I] ∧
      (A 4 : Matrix (Fin 2) (Fin 2) ℂ) =
        !![1 + Complex.I, -Complex.I; Complex.I, 1 - Complex.I] ∧
      (A 5 : Matrix (Fin 2) (Fin 2) ℂ) = !![2, -Complex.I; -Complex.I, 0] ∧
      ∃ S : CompleteStructure ↥Knot.borromeanRings.complement,
        S.volume < ⊤ ∧ S.developingPair.IsComplete ∧ Function.Injective S.developingPair.hol ∧
        S.developingPair.hol.range = Subgroup.closure (Set.range fun i => moebius (A i)) := by
  have hgen : Subgroup.closure (Set.range fun i =>
      moebius (Picard.toSL (Borromean.genMatrix i))) = Borromean.group := by
    rw [← Borromean.closure_range_gen]
    exact congrArg _ (congrArg _ (funext fun i => (Borromean.gen_eq_moebius i).symm))
  obtain ⟨S, hΓ, hvol⟩ := Knot.exists_completeStructure_complement_borromeanRings
  refine ⟨fun i => Picard.toSL (Borromean.genMatrix i), ?_, ?_, ?_, ?_, ?_, ?_, S, hvol,
    DevelopingPair.isComplete_developingPair S, DevelopingPair.injective_hol_developingPair S,
    ?_⟩
  iterate 6
    · ext i j
      change GaussianInt.toComplex (Borromean.genMatrix _ i j) = _
      fin_cases i <;> fin_cases j <;>
        simp [Borromean.genMatrix, GaussianInt.toComplex_def, sub_eq_add_neg]
  · rw [DevelopingPair.range_hol_developingPair, hgen, hΓ]

/-- **Example (the Borromean rings, continued).** The complement of the Borromean rings in the
3-sphere has a complete hyperbolic structure `S` of finite volume for which every holonomy of the
developing pair is the Möbius transformation of a matrix of `SL(2, ℂ)`, an element of
`PSL(2, ℂ)`, and the complement is the orbit space of `H³` by the holonomy: two points of `H³`
lie over the same point of the complement exactly when a holonomy maps one to the other. -/
theorem CompleteStructure.exists_developingPair_borromeanRings_orbit :
    ∃ S : CompleteStructure ↥Knot.borromeanRings.complement,
      S.volume < ⊤ ∧
      (∀ γ : S.Γ, ∃ B : Matrix.SpecialLinearGroup (Fin 2) ℂ,
        S.developingPair.hol γ = moebius B) ∧
      ∀ p q : UpperHalfSpace, S.proj p = S.proj q ↔ ∃ γ : S.Γ, S.developingPair.hol γ p = q := by
  have hle : Borromean.group ≤ moebius.range := by
    rw [← Borromean.closure_range_gen, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, (Borromean.gen_eq_moebius i).symm⟩
  obtain ⟨S, hΓ, hvol⟩ := Knot.exists_completeStructure_complement_borromeanRings
  refine ⟨S, hvol, (S.range_hol_developingPair_le_range_moebius (hΓ ▸ hle)).2.2, fun p q => ?_⟩
  rw [S.proj_eq_iff_exists_mem]
  exact ⟨fun ⟨γ, hγ, h⟩ => ⟨⟨γ, hγ⟩, h⟩, fun ⟨γ, h⟩ => ⟨γ, γ.2, h⟩⟩

/-! ### The general notions, specialised to `(Isom(H³), H³)` -/

/-- A hyperbolic structure is an atlas of the general `(G, X)`-structures for
`(G, X) = (Isom(H³), H³)`: its charts form a `GXStructure` on the manifold. -/
theorem HyperbolicStructure.exists_gxStructure (H : HyperbolicStructure X) :
    ∃ T : GXStructure (UpperHalfSpace ≃ᵢ UpperHalfSpace) UpperHalfSpace X,
      T.atlas = (fun φ : OpenPartialHomeomorph X UpperHalfSpace => φ.toPartialHomeomorph) ''
        H.atlas := by
  refine ⟨{ atlas := (fun φ : OpenPartialHomeomorph X UpperHalfSpace => φ.toPartialHomeomorph) ''
              H.atlas
            isOpen_source := ?_
            target_subset_closure_interior := ?_
            exists_mem_source := fun x => ?_
            transition := ?_ }, rfl⟩
  · rintro _ ⟨φ, -, rfl⟩
    exact φ.open_source
  · rintro _ ⟨φ, -, rfl⟩
    rw [φ.open_target.interior_eq]
    exact subset_closure
  · obtain ⟨φ, hφ, hx⟩ := H.exists_mem_atlas x
    exact ⟨_, ⟨φ, hφ, rfl⟩, hx⟩
  · rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩ x hx
    exact H.compatible φ hφ ψ hψ x hx

/-- Conversely, the atlas of a general `(Isom(H³), H³)`-structure on a Hausdorff space with
countable basis, its charts having open images, is a hyperbolic structure. -/
theorem HyperbolicStructure.exists_atlas_image_eq [T2Space X] [SecondCountableTopology X]
    (T : GXStructure (UpperHalfSpace ≃ᵢ UpperHalfSpace) UpperHalfSpace X)
    (hT : ∀ φ ∈ T.atlas, IsOpen φ.target) :
    ∃ H : HyperbolicStructure X,
      (fun φ : OpenPartialHomeomorph X UpperHalfSpace => φ.toPartialHomeomorph) '' H.atlas =
        T.atlas := by
  refine ⟨⟨inferInstance, inferInstance, {φ | φ.toPartialHomeomorph ∈ T.atlas}, fun x => ?_,
    fun φ hφ ψ hψ x hx => T.transition _ hφ _ hψ x hx⟩, ?_⟩
  · obtain ⟨φ, hφ, hx⟩ := T.exists_mem_source x
    exact ⟨⟨φ, T.isOpen_source φ hφ, hT φ hφ⟩, hφ, hx⟩
  · ext φ
    exact ⟨fun ⟨ψ, hψ, e⟩ => e ▸ hψ,
      fun hφ => ⟨⟨φ, T.isOpen_source φ hφ, hT φ hφ⟩, hφ, rfl⟩⟩

/-- A developing map and its holonomy are those of the general notion for the pair
`(Isom(H³), H³)`: for every general structure with the charts of `P`, the map is a developing
map and the homomorphism, read on the deck transformations of the universal covering, is its
holonomy. -/
theorem DevelopingPair.exists_isHolonomy {E : Type*} [TopologicalSpace E] {Γ : Type*} [Group Γ]
    [MulAction Γ E] {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E} (P : DevelopingPair e)
    (T : GXStructure (UpperHalfSpace ≃ᵢ UpperHalfSpace) UpperHalfSpace X)
    (hT : T.atlas = (fun φ : OpenPartialHomeomorph X UpperHalfSpace => φ.toPartialHomeomorph) ''
      P.atlas) :
    ∃ ρ : deckTransformations (fun p : E => e.symm (Quotient.mk _ p)) →*
        (UpperHalfSpace ≃ᵢ UpperHalfSpace),
      T.IsHolonomy (fun p : E => e.symm (Quotient.mk _ p)) P.dev ρ ∧
        ∀ (f : deckTransformations (fun p : E => e.symm (Quotient.mk _ p))) (γ : Γ),
          (∀ p, (f : E ≃ₜ E) p = γ • p) → ρ f = P.hol γ := by
  have := P.simplyConnectedSpace
  obtain ⟨p₀⟩ := (inferInstance : Nonempty E)
  have hq := P.isQuotientCoveringMap_proj
  have hc := hq.toContinuousConstSMul
  have key : ∀ f : deckTransformations (fun p : E => e.symm (Quotient.mk _ p)),
      ∃! γ : Γ, ∀ p, (f : E ≃ₜ E) p = γ • p := by
    intro f
    obtain ⟨γ, hγ⟩ := hq.apply_eq_iff_mem_orbit.1 (congrFun f.2 p₀)
    have h : ((f : E ≃ₜ E) : E → E) = fun p => γ • p := by
      refine hq.isCoveringMap.eq_of_comp_eq (f : E ≃ₜ E).continuous (continuous_const_smul γ)
        ?_ p₀ hγ.symm
      funext p
      exact (congrFun f.2 p).trans (hq.map_smul γ).symm
    refine ⟨γ, fun p => congrFun h p, fun δ hδ => inv_mul_eq_one.1 ?_⟩
    refine P.eq_one_of_smul_eq (p := p₀) ?_
    rw [mul_smul, ← congrFun h p₀, hδ p₀, inv_smul_smul]
  choose γ hγ hu using key
  let ρ : deckTransformations (fun p : E => e.symm (Quotient.mk _ p)) →*
      (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
    MonoidHom.mk' (fun f => P.hol (γ f)) fun f f' => by
      rw [← map_mul]
      refine congrArg _ (hu _ _ fun p => ?_).symm
      change (f : E ≃ₜ E) ((f' : E ≃ₜ E) p) = _
      rw [mul_smul, hγ f', hγ f]
  refine ⟨ρ, ⟨?_, fun f p => ?_⟩, fun f δ h => congrArg P.hol (hu f δ h).symm⟩
  · rintro p _ hφ hp
    rw [hT] at hφ
    obtain ⟨φ, hφ, rfl⟩ := hφ
    exact P.dev_eventuallyEq φ hφ p hp
  · rw [hγ f p]
    exact P.dev_apply (γ f) p

/-- **Example.** The orbit space of `H³` by the group of the Whitehead link carries a hyperbolic
structure, complete, with a developing map whose holonomy group is the group of the Whitehead
link. -/
theorem DevelopingPair.exists_whitehead :
    ∃ P : DevelopingPair Whitehead.model.universalCovering.homeomorph,
      P.IsComplete ∧ P.hol.range = Whitehead.group :=
  ⟨Whitehead.model.developingPair, isComplete_developingPair Whitehead.model,
    range_hol_developingPair Whitehead.model⟩

open scoped Manifold in
/-- **Example.** The complement of the figure-eight knot in the 3-sphere carries a hyperbolic
structure, complete, with a developing map from `H³` whose holonomy group is the group of the
figure-eight knot. -/
theorem DevelopingPair.exists_figureEight
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    ∃ (S : CompleteStructure K.complement) (P : DevelopingPair S.universalCovering.homeomorph),
      P.IsComplete ∧ P.hol.range = FurtherTheorems.FigureEight.group := by
  obtain ⟨S, hS, -⟩ := FurtherTheorems.FigureEight.exists_completeStructure hK
  exact ⟨S, S.developingPair, DevelopingPair.isComplete_developingPair S,
    (DevelopingPair.range_hol_developingPair S).trans hS⟩

end Hyperbolic
