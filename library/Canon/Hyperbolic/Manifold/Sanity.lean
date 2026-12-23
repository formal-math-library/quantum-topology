/-
Tests for complete hyperbolic structures and their volume.
-/
import Canon.Hyperbolic.Manifold
import Canon.Hyperbolic.Basic.Sanity
import Canon.Lemmas.CompleteStructure.OrbitSpace
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Canon.Lemmas.Hyperbolic.GlideReflection
import Canon.Lemmas.Hyperbolic.IsometryExtension
import Canon.Lemmas.Hyperbolic.KillingHopf
import Canon.Lemmas.Hyperbolic.OrientationSign
import Canon.Lemmas.Hyperbolic.PicardVolume
import Canon.Lemmas.Topology.ProperlyDiscontinuous
import Canon.Lemmas.Topology.OrbitMetric
import Canon.Lemmas.MeasureTheory.DisjointTranslates
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Tests for complete hyperbolic structures

* The action: the group of a structure acts on `H³` freely and properly discontinuously in the
  sense of Mathlib, and is countable.
* The projection `H³ → X` is a quotient covering map, so the fundamental group of `X` is the
  opposite of the group of the structure; `X` is Hausdorff, path connected and second countable,
  and carries a complete metric that is locally isometric to `H³`.
* Examples: `H³` itself and Euclidean 3-space, where every structure has the trivial group and
  infinite volume; the orbit space of a congruence subgroup of the Picard group, of finite
  volume; the orbit space of a glide reflection, whose group reverses the orientation of `H³`;
  the orbit space of every group of isometries of the Euclidean plane that acts freely and
  properly discontinuously, extended to `H³` by `(z, t) ↦ (f z, t)`.
* Non-examples: compact simply connected spaces, the empty space, disconnected spaces.
* Converse: a group of isometries whose orbit map is a covering of this kind onto a Hausdorff
  space gives a structure; and, by the Killing–Hopf theorem, every complete connected metric
  space that is locally isometric to `H³` has a structure whose projection is a local isometry
  (`exists_of_locally_isometric`): the definition gives back the complete hyperbolic 3-manifolds.
* Volume: it is the measure of every measurable fundamental domain, it is Mathlib's covolume, it
  is positive, and it is bounded by the measure of every measurable set meeting all orbits; it is
  multiplied by the index on passing to a subgroup of finite index; it is at least half the
  area of the cross-section of an embedded cusp and at least the volume `π l sinh² r` of an
  embedded tube; it is finite for compact spaces and infinite for a cusp of rank one.
* The local inverses of the projection are the charts of a hyperbolic structure.
* Groups of Möbius transformations, the setting of the source: a subgroup of `SL(2, ℂ)` gives a
  structure exactly when it is discrete and has no elliptic element; a subgroup of `PSL(2, ℂ)` gives
  one exactly when its action is free and properly discontinuous.
* Orientation: the group of a structure is a subgroup of `PSL(2, ℂ)` exactly when the space is an
  orientable manifold.
-/

namespace Hyperbolic

namespace CompleteStructure

open Metric Set MeasureTheory Topology
open scoped ENNReal Pointwise ComplexConjugate

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-! ### The action of the group -/

/-- The group of a structure acts on `H³` by evaluation. -/
theorem smul_def (g : S.Γ) (p : UpperHalfSpace) :
    g • p = (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) p :=
  rfl

/-- The group of a structure acts on `H³` by isometries. -/
theorem isIsometricSMul : IsIsometricSMul S.Γ UpperHalfSpace :=
  ⟨fun g => g.1.isometry⟩

/-- Only finitely many elements of the group of a structure move a closed ball to a set meeting
it. -/
theorem finite_setOf_smul_closedBall (c : UpperHalfSpace) (r : ℝ) :
    {g : S.Γ | ((fun p => g • p) '' closedBall c r ∩ closedBall c r).Nonempty}.Finite :=
  ((S.properlyDiscontinuous c r).preimage Subtype.val_injective.injOn).subset
    fun g hg => ⟨g.2, hg⟩

/-- The group of a structure acts properly discontinuously on `H³` in the sense of Mathlib: for
compact sets `K` and `L`, only finitely many elements move `K` to a set meeting `L`. -/
theorem properlyDiscontinuousSMul : ProperlyDiscontinuousSMul S.Γ UpperHalfSpace :=
  properlyDiscontinuousSMul_of_finite_closedBall S.finite_setOf_smul_closedBall

/-- The group of a structure acts freely on `H³`: the action is cancellative in the sense of
Mathlib. -/
theorem isCancelSMul : IsCancelSMul S.Γ UpperHalfSpace :=
  isCancelSMul_iff_eq_one_of_smul_eq.2 fun g p h => Subtype.ext (S.free g g.2 p h)

/-- The group of a structure is countable. -/
theorem countable_Γ : Countable S.Γ :=
  have : Nonempty UpperHalfSpace := ⟨UpperHalfSpace.mk 0 1 one_pos⟩
  countable_of_finite_closedBall S.finite_setOf_smul_closedBall

/-- Every point of `H³` has a neighbourhood that is disjoint from its translates by the
nontrivial elements of the group: the group is discrete. -/
theorem exists_ball_disjoint (p : UpperHalfSpace) :
    ∃ r > 0, ∀ g ∈ S.Γ, g ≠ 1 → Disjoint (g '' ball p r) (ball p r) := by
  have := S.isIsometricSMul
  have := S.properlyDiscontinuousSMul
  have := S.isCancelSMul
  obtain ⟨U, hU, hUd⟩ := (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    (G := S.Γ) (E := UpperHalfSpace)).disjoint p
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨r, hr, fun g hg hg1 => Set.disjoint_iff_inter_eq_empty.2 ?_⟩
  by_contra hne
  have h1 := hUd ⟨g, hg⟩ ((nonempty_iff_ne_empty.2 hne).mono
    (inter_subset_inter (image_mono hrU) hrU))
  exact hg1 (congrArg Subtype.val h1)

/-! ### The projection -/

/-- The projection identifies two points of `H³` exactly when they lie in one orbit. -/
theorem proj_eq_proj_iff {p q : UpperHalfSpace} :
    S.proj p = S.proj q ↔ ∃ g ∈ S.Γ, g q = p := by
  unfold proj
  rw [S.homeomorph.symm.injective.eq_iff, Quotient.eq]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, g.2, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, rfl⟩

/-- The projection `H³ → X` is a quotient covering map for the action of the group: a quotient
map whose fibres are the orbits, every point having a neighbourhood disjoint from its translates
by nontrivial elements. -/
theorem isQuotientCoveringMap_proj : IsQuotientCoveringMap S.proj S.Γ := by
  have := S.isIsometricSMul
  have := S.properlyDiscontinuousSMul
  have := S.isCancelSMul
  exact (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    (G := S.Γ) (E := UpperHalfSpace)).homeomorph_comp S.homeomorph.symm

/-- The projection `H³ → X` is a covering map. -/
theorem isCoveringMap_proj : IsCoveringMap S.proj :=
  S.isQuotientCoveringMap_proj.isCoveringMap

/-- The projection is surjective. -/
theorem proj_surjective : Function.Surjective S.proj :=
  S.isQuotientCoveringMap_proj.surjective

/-- The projection is continuous. -/
theorem continuous_proj : Continuous S.proj :=
  S.isQuotientCoveringMap_proj.continuous

/-- The projection is an open map. -/
theorem isOpenMap_proj : IsOpenMap S.proj :=
  S.isCoveringMap_proj.isLocalHomeomorph.isOpenMap

/-! ### The topology of a space with a complete hyperbolic structure -/

/-- A space with a complete hyperbolic structure is Hausdorff. -/
theorem t2Space (S : CompleteStructure X) : T2Space X := by
  have := S.isIsometricSMul
  have := S.properlyDiscontinuousSMul
  exact S.homeomorph.symm.t2Space

/-- A space with a complete hyperbolic structure is path connected. -/
theorem pathConnectedSpace (S : CompleteStructure X) : PathConnectedSpace X :=
  S.proj_surjective.pathConnectedSpace S.continuous_proj

/-- A space with a complete hyperbolic structure is second countable. -/
theorem secondCountableTopology (S : CompleteStructure X) : SecondCountableTopology X := by
  have := S.isIsometricSMul
  have : SecondCountableTopology (MulAction.orbitRel.Quotient S.Γ UpperHalfSpace) :=
    ContinuousConstSMul.secondCountableTopology
  exact S.homeomorph.secondCountableTopology

/-- A space with a complete hyperbolic structure carries a metric that induces its topology and
has compact closed balls, so that it is complete, and for which the projection from `H³`
restricts, near every point `p`, to a distance-preserving map from a ball around `p` onto the
ball of the same radius around the image of `p`: the space is a complete metric space locally
isometric to `H³`. -/
theorem exists_metricSpace_locally_isometric :
    ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X› ∧
      @ProperSpace X m.toPseudoMetricSpace ∧ @CompleteSpace X m.toUniformSpace ∧
      (∀ p q : UpperHalfSpace,
        @dist X m.toDist (S.proj p) (S.proj q) = ⨅ g : S.Γ, dist (g • p) q) ∧
      ∀ p : UpperHalfSpace, ∃ r > 0,
        (∀ q ∈ ball p r, ∀ q' ∈ ball p r, @dist X m.toDist (S.proj q) (S.proj q') = dist q q') ∧
        S.proj '' ball p r = @ball X m.toPseudoMetricSpace (S.proj p) r :=
  have : IsIsometricSMul S.Γ UpperHalfSpace := S.isIsometricSMul
  OrbitMetric.exists_metricSpace_of_homeomorph S.finite_setOf_smul_closedBall
    (fun g p h => Subtype.ext (S.free g g.2 p h)) S.homeomorph

/-- Conversely, by the Killing–Hopf theorem: a complete connected metric space in which every
point is the centre of a ball that is isometric to a ball of `H³` has a complete hyperbolic
structure, whose projection from `H³` restricts, near every point `p`, to a distance-preserving
map from a ball around `p` onto the ball of the same radius around the image of `p`. So the
connected spaces with a complete metric locally isometric to `H³` are the orbit spaces of `H³` by
the groups of isometries that act freely and properly discontinuously. -/
theorem exists_of_locally_isometric (Y : Type*) [MetricSpace Y] [CompleteSpace Y]
    [ConnectedSpace Y]
    (hY : ∀ y : Y, ∃ r > 0, ∃ f : Y → UpperHalfSpace,
      (∀ a ∈ ball y r, ∀ b ∈ ball y r, dist (f a) (f b) = dist a b) ∧
      f '' ball y r = ball (f y) r) :
    ∃ T : CompleteStructure Y, ∀ p : UpperHalfSpace, ∃ r > 0,
      (∀ q ∈ ball p r, ∀ q' ∈ ball p r, dist (T.proj q) (T.proj q') = dist q q') ∧
      T.proj '' ball p r = ball (T.proj p) r :=
  KillingHopf.exists_completeStructure_of_hasSmoothChart Y hY

/-- The fundamental group of a space with a complete hyperbolic structure is isomorphic to the
opposite of the group of the structure. -/
theorem nonempty_fundamentalGroup_mulEquiv (x : X) :
    Nonempty (FundamentalGroup X x ≃* (S.Γ)ᵐᵒᵖ) :=
  ⟨S.isQuotientCoveringMap_proj.fundamentalGroupEquiv
    ⟨(S.proj_surjective x).choose, (S.proj_surjective x).choose_spec⟩⟩

/-- On a simply connected space, the group of a complete hyperbolic structure is trivial. -/
theorem Γ_eq_bot_of_simplyConnectedSpace [SimplyConnectedSpace X] : S.Γ = ⊥ := by
  have x : X := S.proj (UpperHalfSpace.mk 0 1 one_pos)
  obtain ⟨e⟩ := S.nonempty_fundamentalGroup_mulEquiv x
  have h1 : Subsingleton (FundamentalGroup X x) := inferInstance
  have h2 : Subsingleton (S.Γ)ᵐᵒᵖ := e.symm.toEquiv.subsingleton
  have h3 : Subsingleton S.Γ := MulOpposite.opEquiv.subsingleton
  exact Subgroup.eq_bot_of_subsingleton _

/-- If the group of a structure is trivial, then the projection is a homeomorphism from `H³`
onto the space. -/
theorem isHomeomorph_proj_of_Γ_eq_bot (h : S.Γ = ⊥) : IsHomeomorph S.proj := by
  rw [isHomeomorph_iff_isQuotientMap_injective]
  refine ⟨S.isQuotientCoveringMap_proj.toIsQuotientMap, fun p q hpq => ?_⟩
  obtain ⟨g, hg, rfl⟩ := S.proj_eq_proj_iff.1 hpq
  rw [h, Subgroup.mem_bot] at hg
  rw [hg]
  rfl

/-- A simply connected space with a complete hyperbolic structure is homeomorphic to `H³`. -/
theorem nonempty_homeomorph_of_simplyConnectedSpace (S : CompleteStructure X)
    [SimplyConnectedSpace X] : Nonempty (UpperHalfSpace ≃ₜ X) :=
  ⟨IsHomeomorph.homeomorph _ (S.isHomeomorph_proj_of_Γ_eq_bot S.Γ_eq_bot_of_simplyConnectedSpace)⟩

/-- If a compact space has a complete hyperbolic structure, then the group of the structure is
infinite. -/
theorem infinite_Γ_of_compactSpace [CompactSpace X] : Infinite S.Γ := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have := S.isIsometricSMul
  have : CompactSpace (MulAction.orbitRel.Quotient S.Γ UpperHalfSpace) :=
    S.homeomorph.compactSpace
  have hc : CompactSpace UpperHalfSpace :=
    compactSpace_of_finite_of_compactSpace_quotient (G := S.Γ)
  exact not_compactSpace_iff.2 inferInstance hc

/-! ### Spaces without a complete hyperbolic structure -/

/-- A compact simply connected space, such as a point or a sphere of dimension at least two, has
no complete hyperbolic structure. -/
theorem isEmpty_of_compactSpace_of_simplyConnectedSpace (Y : Type*) [TopologicalSpace Y]
    [CompactSpace Y] [SimplyConnectedSpace Y] : IsEmpty (CompleteStructure Y) := by
  refine ⟨fun S => ?_⟩
  have h := S.infinite_Γ_of_compactSpace
  rw [S.Γ_eq_bot_of_simplyConnectedSpace] at h
  exact not_finite (⊥ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))

/-- The one-point space has no complete hyperbolic structure. -/
theorem isEmpty_unit : IsEmpty (CompleteStructure Unit) :=
  isEmpty_of_compactSpace_of_simplyConnectedSpace Unit

/-- The empty space has no complete hyperbolic structure. -/
theorem isEmpty_of_isEmpty [IsEmpty X] : IsEmpty (CompleteStructure X) :=
  ⟨fun S => isEmptyElim (S.proj (UpperHalfSpace.mk 0 1 one_pos))⟩

/-- A two-point discrete space, being disconnected, has no complete hyperbolic structure. -/
theorem isEmpty_bool : IsEmpty (CompleteStructure Bool) := by
  refine ⟨fun S => ?_⟩
  have h := S.pathConnectedSpace
  have h1 : (univ : Set Bool).Subsingleton := isPreconnected_univ.subsingleton
  exact Bool.false_ne_true (h1 (mem_univ _) (mem_univ _))

/-! ### Existence of structures -/

/-- A group of isometries of `H³` that acts freely and properly discontinuously gives a complete
hyperbolic structure on its orbit space, with the orbit map as projection. -/
theorem exists_Γ_eq (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (hfree : ∀ g ∈ Γ, ∀ p : UpperHalfSpace, g p = p → g = 1)
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite) :
    ∃ S : CompleteStructure (MulAction.orbitRel.Quotient Γ UpperHalfSpace),
      S.Γ = Γ ∧ ∀ p, S.proj p = Quotient.mk _ p :=
  ⟨⟨Γ, hfree, hpd, Homeomorph.refl _⟩, rfl, fun _ => rfl⟩

/-- A group of isometries of `H³` such that every point has a neighbourhood disjoint from its
translates by the nontrivial elements, and whose orbit space is Hausdorff, gives a complete
hyperbolic structure on its orbit space: the converse of `isQuotientCoveringMap_proj` and
`t2Space`. -/
theorem exists_Γ_eq_of_t2Space (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    [T2Space (MulAction.orbitRel.Quotient Γ UpperHalfSpace)]
    (hw : ∀ p : UpperHalfSpace, ∃ U ∈ 𝓝 p, ∀ g ∈ Γ, g ≠ 1 → Disjoint (g '' U) U) :
    ∃ S : CompleteStructure (MulAction.orbitRel.Quotient Γ UpperHalfSpace),
      S.Γ = Γ ∧ ∀ p, S.proj p = Quotient.mk _ p := by
  have : IsIsometricSMul Γ UpperHalfSpace := ⟨fun g => g.1.isometry⟩
  have hw' : ∀ p : UpperHalfSpace, ∃ U ∈ 𝓝 p,
      ∀ g : Γ, ((fun q => g • q) '' U ∩ U).Nonempty → g = 1 := by
    intro p
    obtain ⟨U, hU, hd⟩ := hw p
    refine ⟨U, hU, fun g hg => ?_⟩
    by_contra hne
    exact (Set.not_disjoint_iff_nonempty_inter.2 hg)
      (hd g g.2 fun h => hne (Subtype.ext h))
  refine exists_Γ_eq Γ (fun g hg p hp => ?_) (fun c r => ?_)
  · obtain ⟨U, hU, hd⟩ := hw p
    by_contra hne
    exact Set.disjoint_left.1 (hd g hg hne) ⟨p, mem_of_mem_nhds hU, hp⟩ (mem_of_mem_nhds hU)
  · refine ((finite_closedBall_of_forall_exists_nhds_of_t2Space hw' c r).image
      Subtype.val).subset ?_
    rintro g ⟨hg, hne⟩
    exact ⟨⟨g, hg⟩, hne, rfl⟩

/-- A complete hyperbolic structure is carried along a homeomorphism, with the same group and the
same volume. -/
theorem exists_of_homeomorph {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y) :
    ∃ T : CompleteStructure Y, T.Γ = S.Γ ∧ (∀ p, T.proj p = e (S.proj p)) ∧
      T.volume = S.volume :=
  ⟨⟨S.Γ, S.free, S.properlyDiscontinuous, e.symm.trans S.homeomorph⟩, rfl, fun _ => rfl, rfl⟩

/-- The trivial group gives a complete hyperbolic structure on the orbit space of `H³`. -/
theorem exists_Γ_eq_bot :
    ∃ S : CompleteStructure (MulAction.orbitRel.Quotient
      (⊥ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) UpperHalfSpace), S.Γ = ⊥ := by
  obtain ⟨S, hS, -⟩ := exists_Γ_eq ⊥ (fun g hg _ _ => Subgroup.mem_bot.1 hg)
    (fun c r => (Set.finite_singleton 1).subset fun g hg => Subgroup.mem_bot.1 hg.1)
  exact ⟨S, hS⟩

/-- Hyperbolic 3-space has a complete hyperbolic structure. -/
theorem nonempty_upperHalfSpace : Nonempty (CompleteStructure UpperHalfSpace) := by
  obtain ⟨S, hS⟩ := exists_Γ_eq_bot
  obtain ⟨T, -⟩ := S.exists_of_homeomorph
    (IsHomeomorph.homeomorph _ (S.isHomeomorph_proj_of_Γ_eq_bot hS)).symm
  exact ⟨T⟩

/-- **Example: groups of isometries of the Euclidean plane.** Every isometry `f` of the plane
`ℂ` acts on `H³` as the isometry `(z, t) ↦ (f z, t)`, compatibly with composition, and a group of
isometries of the plane that acts freely and for which every closed disc meets only finitely many
of its translates gives in this way the group of a complete hyperbolic structure on the orbit
space of `H³`. -/
theorem exists_Γ_eq_map_of_euclidean :
    ∃ φ : (ℂ ≃ᵢ ℂ) →* (UpperHalfSpace ≃ᵢ UpperHalfSpace),
      Function.Injective φ ∧ (∀ f p, (φ f p).z = f p.z ∧ (φ f p).t = p.t) ∧
      ∀ G : Subgroup (ℂ ≃ᵢ ℂ), (∀ f ∈ G, ∀ z : ℂ, f z = z → f = 1) →
        (∀ (w : ℂ) (ρ : ℝ),
          {f : ℂ ≃ᵢ ℂ | f ∈ G ∧ (f '' closedBall w ρ ∩ closedBall w ρ).Nonempty}.Finite) →
        ∃ S : CompleteStructure (MulAction.orbitRel.Quotient (G.map φ) UpperHalfSpace),
          S.Γ = G.map φ := by
  refine ⟨planar, planar_injective, fun f p => ⟨rfl, rfl⟩, fun G hfree hpd => ?_⟩
  obtain ⟨S, hS, -⟩ := exists_Γ_eq (G.map planar) (eq_one_of_mem_map_planar_of_fixed hfree)
    (finite_map_planar_closedBall_inter hpd)
  exact ⟨S, hS⟩

/-! ### Volume -/

/-- The group of a structure acts on `H³` by measurable maps. -/
theorem measurableConstSMul : MeasurableConstSMul S.Γ UpperHalfSpace :=
  ⟨fun g => g.1.continuous.measurable⟩

/-- The group of a structure preserves the hyperbolic volume. -/
theorem smulInvariantMeasure :
    SMulInvariantMeasure S.Γ UpperHalfSpace (MeasureTheory.volume : Measure UpperHalfSpace) :=
  ⟨fun g _ hs => (UpperHalfSpace.measurePreserving_isometryEquiv g.1).measure_preimage
    hs.nullMeasurableSet⟩

/-- A measurable subset of `H³` that is disjoint from its translates by the nontrivial elements
of the group has volume at most the volume of the structure. -/
theorem le_volume {B : Set UpperHalfSpace} (hBm : MeasurableSet B)
    (hB : ∀ g ∈ S.Γ, g ≠ 1 → Disjoint (g '' B) B) : MeasureTheory.volume B ≤ S.volume :=
  le_iSup₂ (f := fun B _ => MeasureTheory.volume B) B ⟨hBm, hB⟩

/-- The volume of a structure is at most the volume of any measurable subset of `H³` that meets
every orbit of the group. -/
theorem volume_le_of_covers {F : Set UpperHalfSpace} (hF : MeasurableSet F)
    (hcov : ∀ p : UpperHalfSpace, ∃ g ∈ S.Γ, g p ∈ F) : S.volume ≤ MeasureTheory.volume F := by
  have := S.countable_Γ
  have := S.measurableConstSMul
  have := S.smulInvariantMeasure
  refine iSup₂_le fun B hB => ?_
  refine measure_le_of_forall_disjoint_of_covers (G := S.Γ) hB.1
    (fun g hg => hB.2 g g.2 fun h => hg (Subtype.ext h)) hF fun p => ?_
  obtain ⟨g, hg, h⟩ := hcov p
  exact ⟨⟨g, hg⟩, h⟩

/-- The group of a structure has a measurable fundamental domain in `H³`, in the sense of
Mathlib. -/
theorem exists_isFundamentalDomain :
    ∃ F : Set UpperHalfSpace, MeasurableSet F ∧ IsFundamentalDomain S.Γ F := by
  have := S.isIsometricSMul
  obtain ⟨F, hFm, hF⟩ := MulAction.exists_measurableSet_forall_existsUnique_smul_mem
    (G := S.Γ) (E := UpperHalfSpace) S.isQuotientCoveringMap_proj.disjoint
  exact ⟨F, hFm, IsFundamentalDomain.mk' hFm.nullMeasurableSet hF⟩

/-- The volume of a structure is the hyperbolic volume of every measurable fundamental domain of
its group. -/
theorem volume_eq_of_isFundamentalDomain {F : Set UpperHalfSpace} (hFm : MeasurableSet F)
    (hF : IsFundamentalDomain S.Γ F) : S.volume = MeasureTheory.volume F := by
  have := S.countable_Γ
  have := S.measurableConstSMul
  have := S.smulInvariantMeasure
  refine le_antisymm (iSup₂_le fun B hB => ?_) ?_
  · exact hF.measure_le_of_forall_disjoint hB.1.nullMeasurableSet
      fun g hg => hB.2 g g.2 fun h => hg (Subtype.ext h)
  · obtain ⟨B, -, hBm, hB, hBF⟩ := hF.exists_measurableSet_forall_disjoint hFm
    rw [← hBF]
    exact S.le_volume hBm fun g hg hg1 => hB ⟨g, hg⟩ fun h => hg1 (congrArg Subtype.val h)

/-- The volume of a structure is the covolume, in the sense of Mathlib, of its group acting on
`H³`. -/
theorem volume_eq_covolume : S.volume = covolume S.Γ UpperHalfSpace := by
  have := S.countable_Γ
  have := S.measurableConstSMul
  have := S.smulInvariantMeasure
  obtain ⟨F, hFm, hF⟩ := S.exists_isFundamentalDomain
  rw [S.volume_eq_of_isFundamentalDomain hFm hF, hF.covolume_eq_volume]

/-- The volume of a structure is positive. -/
theorem volume_pos : 0 < S.volume := by
  obtain ⟨r, hr, h⟩ := S.exists_ball_disjoint (UpperHalfSpace.mk 0 1 one_pos)
  exact lt_of_lt_of_le (isOpen_ball.measure_pos _ (nonempty_ball.2 hr))
    (S.le_volume measurableSet_ball h)

/-- The volume is multiplicative in finite coverings: if the group of a structure `T` is a
subgroup of finite index `n` of the group of `S`, then the volume of `T` is `n` times the volume
of `S`. -/
theorem volume_eq_relIndex_mul {Y : Type*} [TopologicalSpace Y] (T : CompleteStructure Y)
    (hle : T.Γ ≤ S.Γ) (hfin : T.Γ.relIndex S.Γ ≠ 0) :
    T.volume = T.Γ.relIndex S.Γ * S.volume := by
  have := S.isIsometricSMul
  have := S.measurableConstSMul
  have := S.smulInvariantMeasure
  obtain ⟨F, hFm, hF⟩ := MulAction.exists_measurableSet_forall_existsUnique_smul_mem
    (G := S.Γ) (E := UpperHalfSpace) S.isQuotientCoveringMap_proj.disjoint
  have : (T.Γ.subgroupOf S.Γ).FiniteIndex := ⟨hfin⟩
  obtain ⟨F', hF'm, hF', hvol⟩ :=
    MulAction.exists_measurableSet_forall_existsUnique_smul_mem_subgroup
      (μ := (MeasureTheory.volume : Measure UpperHalfSpace)) (T.Γ.subgroupOf S.Γ) hFm hF
  have hT : ∀ p : UpperHalfSpace, ∃! g : T.Γ, g • p ∈ F' := by
    intro p
    obtain ⟨h, hh, huniq⟩ := hF' p
    refine ⟨⟨h.1.1, h.2⟩, hh, fun g hg => ?_⟩
    have h1 := huniq ⟨⟨g.1, hle g.2⟩, g.2⟩ hg
    rw [← h1]
  rw [S.volume_eq_of_isFundamentalDomain hFm (IsFundamentalDomain.mk' hFm.nullMeasurableSet hF),
    T.volume_eq_of_isFundamentalDomain hF'm (IsFundamentalDomain.mk' hF'm.nullMeasurableSet hT)]
  exact hvol

/-- The volume of a cusp: if the region over a measurable set `A` of the plane at heights at
least one is disjoint from its translates by the nontrivial elements of the group, then the
volume of the structure is at least the volume of that region, which is half the area of `A`. -/
theorem half_area_le_volume {A : Set ℂ} (hA : MeasurableSet A)
    (hd : ∀ g ∈ S.Γ, g ≠ 1 →
      Disjoint (g '' {p : UpperHalfSpace | p.z ∈ A ∧ 1 ≤ p.t}) {p | p.z ∈ A ∧ 1 ≤ p.t}) :
    MeasureTheory.volume A / 2 ≤ S.volume := by
  rw [← BasicSanity.hyperbolicVolume_cusp hA]
  refine S.le_volume ?_ hd
  have h : {p : UpperHalfSpace | p.z ∈ A ∧ 1 ≤ p.t} = UpperHalfSpace.coords ⁻¹' (A ×ˢ Ici 1) := by
    ext p
    simp [UpperHalfSpace.coords]
  rw [h]
  exact UpperHalfSpace.continuous_coords.measurable (hA.prod measurableSet_Ici)

/-- The volume of an embedded tube: if the part between the heights `1` and `e^l` of the cone
`‖z‖ < t sinh r`, a fundamental piece for the dilation by `e^l` of the tube of radius `r` about
the vertical axis, is disjoint from its translates by the nontrivial elements of the group, then
the volume of the structure is at least the volume `π l sinh² r` of that piece. -/
theorem pi_mul_sinh_sq_le_volume {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hd : ∀ g ∈ S.Γ, g ≠ 1 →
      Disjoint (g '' {p : UpperHalfSpace | ‖p.z‖ < p.t * Real.sinh r ∧ 1 ≤ p.t ∧
        p.t < Real.exp l}) {p | ‖p.z‖ < p.t * Real.sinh r ∧ 1 ≤ p.t ∧ p.t < Real.exp l}) :
    ENNReal.ofReal (Real.pi * l * Real.sinh r ^ 2) ≤ S.volume := by
  rw [← UpperHalfSpace.volume_tubeSlab hl hr]
  exact S.le_volume (UpperHalfSpace.measurableSet_tubeSlab l r) hd

/-- A structure with trivial group has infinite volume. -/
theorem volume_eq_top_of_Γ_eq_bot (h : S.Γ = ⊥) : S.volume = ⊤ := by
  refine top_unique ?_
  rw [← UpperHalfSpace.volume_univ]
  refine S.le_volume MeasurableSet.univ fun g hg hg1 => ?_
  rw [h, Subgroup.mem_bot] at hg
  exact absurd hg hg1

/-- Every complete hyperbolic structure on hyperbolic 3-space itself has infinite volume. -/
theorem volume_upperHalfSpace (S : CompleteStructure UpperHalfSpace) : S.volume = ⊤ :=
  S.volume_eq_top_of_Γ_eq_bot S.Γ_eq_bot_of_simplyConnectedSpace

/-- Euclidean 3-space `ℂ × ℝ` has a complete hyperbolic structure: `(z, t) ↦ (z, log t)` is a
homeomorphism from `H³` onto it. Each of its complete hyperbolic structures has trivial group and
infinite volume. -/
theorem nonempty_complex_prod_real :
    Nonempty (CompleteStructure (ℂ × ℝ)) ∧
      ∀ S : CompleteStructure (ℂ × ℝ), S.Γ = ⊥ ∧ S.volume = ⊤ := by
  have hsc : SimplyConnectedSpace (ℂ × ℝ) := inferInstance
  refine ⟨?_, fun S => ⟨S.Γ_eq_bot_of_simplyConnectedSpace,
    S.volume_eq_top_of_Γ_eq_bot S.Γ_eq_bot_of_simplyConnectedSpace⟩⟩
  obtain ⟨T⟩ := nonempty_upperHalfSpace
  let e : UpperHalfSpace ≃ₜ ℂ × ℝ :=
    { toFun := fun p => (p.z, Real.log p.t)
      invFun := fun q => UpperHalfSpace.mk q.1 (Real.exp q.2) (Real.exp_pos q.2)
      left_inv := fun p => UpperHalfSpace.ext rfl (Real.exp_log p.t_pos)
      right_inv := fun q => Prod.ext rfl (Real.log_exp q.2)
      continuous_toFun := by
        have h1 : Continuous fun p : UpperHalfSpace => (UpperHalfSpace.coords p).1 :=
          continuous_fst.comp UpperHalfSpace.continuous_coords
        have h2 : Continuous fun p : UpperHalfSpace => (UpperHalfSpace.coords p).2 :=
          continuous_snd.comp UpperHalfSpace.continuous_coords
        exact h1.prodMk (h2.log fun p => p.t_pos.ne')
      continuous_invFun := by
        rw [UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff]
        exact continuous_fst.prodMk (Real.continuous_exp.comp continuous_snd) }
  obtain ⟨T', -⟩ := T.exists_of_homeomorph e
  exact ⟨T'⟩

/-- A complete hyperbolic structure on a compact space has finite volume: a closed ball of `H³`
meets every orbit, and closed balls have finite volume. -/
theorem volume_lt_top_of_compactSpace [CompactSpace X] : S.volume < ⊤ := by
  set c : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos with hc
  have hopen : ∀ n : ℕ, IsOpen (S.proj '' ball c n) := fun n => S.isOpenMap_proj _ isOpen_ball
  have hcover : (univ : Set X) ⊆ ⋃ n : ℕ, S.proj '' ball c n := by
    intro x _
    obtain ⟨p, rfl⟩ := S.proj_surjective x
    obtain ⟨n, hn⟩ := exists_nat_gt (dist p c)
    exact mem_iUnion.2 ⟨n, p, hn, rfl⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen hcover
  obtain ⟨N, hN⟩ := t.exists_le
  refine lt_of_le_of_lt (S.volume_le_of_covers (F := closedBall c N) measurableSet_closedBall
    fun p => ?_) (isCompact_closedBall c N).measure_lt_top
  obtain ⟨n, hn, q, hq, hqp⟩ := mem_iUnion₂.1 (ht (mem_univ (S.proj p)))
  obtain ⟨g, hg, hgq⟩ := S.proj_eq_proj_iff.1 hqp
  refine ⟨g, hg, ?_⟩
  rw [hgq]
  exact ball_subset_closedBall (ball_subset_ball (Nat.cast_le.2 (hN n hn)) hq)

/-- The volume depends on the group only. -/
theorem volume_eq_of_Γ_eq {Y : Type*} [TopologicalSpace Y] (T : CompleteStructure Y)
    (h : S.Γ = T.Γ) : S.volume = T.volume := by
  unfold volume
  rw [h]

/-- The orbit space of the congruence subgroup of level `2 + i` of the Picard group has a
complete hyperbolic structure of positive finite volume. -/
theorem exists_volume_lt_top :
    ∃ S : CompleteStructure (MulAction.orbitRel.Quotient Picard.isomGamma UpperHalfSpace),
      0 < S.volume ∧ S.volume < ⊤ := by
  obtain ⟨S, hS, -⟩ := exists_Γ_eq Picard.isomGamma Picard.eq_one_of_mem_isomGamma_of_fixed
    Picard.finite_closedBall_inter
  refine ⟨S, S.volume_pos, ?_⟩
  refine lt_of_le_of_lt (S.volume_le_of_covers Picard.measurableSet_coverSet fun p => ?_)
    Picard.volume_coverSet_lt_top
  rw [hS]
  exact Picard.exists_mem_isomGamma_mem_coverSet p

/-- A cusp of rank one has infinite volume: there is an isometry `(z, t) ↦ (z + 1, t)` of `H³`,
and the group that it generates is the group of a complete hyperbolic structure of infinite
volume on its orbit space (the strip `0 < Re z < 1` is disjoint from its translates). -/
theorem exists_volume_eq_top_of_translation :
    (∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ p, (g p).z = p.z + 1 ∧ (g p).t = p.t) ∧
      ∀ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, (∀ p, (g p).z = p.z + 1 ∧ (g p).t = p.t) →
        ∃ S : CompleteStructure (MulAction.orbitRel.Quotient (Subgroup.zpowers g) UpperHalfSpace),
          S.Γ = Subgroup.zpowers g ∧ S.volume = ⊤ := by
  refine ⟨⟨translation 1, fun p => ⟨rfl, rfl⟩⟩, fun g hg => ?_⟩
  have hg1 : g = translation 1 :=
    IsometryEquiv.ext fun p => UpperHalfSpace.ext (hg p).1 (hg p).2
  subst hg1
  obtain ⟨S, hS, -⟩ := exists_Γ_eq (Subgroup.zpowers (translation 1))
    (eq_one_of_mem_zpowers_translation_of_fixed (by simp))
    (finite_zpowers_translation_closedBall_inter (by simp))
  refine ⟨S, hS, top_unique ?_⟩
  rw [← volume_strip]
  refine S.le_volume measurableSet_strip ?_
  rw [hS]
  exact disjoint_image_strip_of_mem_zpowers_translation

/-! ### Groups of Möbius transformations -/

/-- The source's setting: if the group of a structure is the image of a subgroup `G` of
`SL(2, ℂ)` acting by Möbius transformations, then `G` is discrete and has no elliptic element,
that is, no element whose trace is real of absolute value less than `2`. -/
theorem discreteTopology_of_Γ_eq_map_moebius (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hG : S.Γ = G.map moebius) :
    DiscreteTopology G ∧ ∀ g ∈ G, ¬ ((g 0 0 + g 1 1).im = 0 ∧ |(g 0 0 + g 1 1).re| < 2) :=
  ⟨(discreteTopology_iff_finite_closedBall_inter G).2 (hG ▸ S.properlyDiscontinuous),
    (forall_fixed_eq_one_iff_forall_not_elliptic G).1 (hG ▸ S.free)⟩

/-- The source's setting: a discrete subgroup `G` of `SL(2, ℂ)` without elliptic elements gives a
complete hyperbolic structure on the orbit space of `H³` by its Möbius transformations. -/
theorem exists_Γ_eq_map_moebius (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    [DiscreteTopology G]
    (hG : ∀ g ∈ G, ¬ ((g 0 0 + g 1 1).im = 0 ∧ |(g 0 0 + g 1 1).re| < 2)) :
    ∃ S : CompleteStructure (MulAction.orbitRel.Quotient (G.map moebius) UpperHalfSpace),
      S.Γ = G.map moebius ∧ ∀ p, S.proj p = Quotient.mk _ p :=
  exists_Γ_eq (G.map moebius) ((forall_fixed_eq_one_iff_forall_not_elliptic G).2 hG)
    ((discreteTopology_iff_finite_closedBall_inter G).1 inferInstance)

/-- The principal congruence subgroup of level `2 + i` of the Picard group: there is a complete
hyperbolic structure of positive finite volume whose group consists exactly of the Möbius
transformations of the matrices of `SL(2, ℤ[i])` that are congruent to the identity modulo
`2 + i`. -/
theorem exists_volume_lt_top_picard :
    ∃ (X : Type) (_ : TopologicalSpace X) (S : CompleteStructure X),
      (∀ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, g ∈ S.Γ ↔
        ∃ A : Matrix.SpecialLinearGroup (Fin 2) GaussianInt,
          ((⟨2, 1⟩ : GaussianInt) ∣ A 0 0 - 1 ∧ (⟨2, 1⟩ : GaussianInt) ∣ A 0 1 ∧
            (⟨2, 1⟩ : GaussianInt) ∣ A 1 0 ∧ (⟨2, 1⟩ : GaussianInt) ∣ A 1 1 - 1) ∧
          g = moebius (Matrix.SpecialLinearGroup.map GaussianInt.toComplex A)) ∧
      0 < S.volume ∧ S.volume < ⊤ := by
  obtain ⟨S, hS, -⟩ := exists_Γ_eq Picard.isomGamma Picard.eq_one_of_mem_isomGamma_of_fixed
    Picard.finite_closedBall_inter
  refine ⟨_, _, S, fun g => ?_, S.volume_pos, ?_⟩
  · rw [hS]
    exact Picard.mem_isomGamma_iff g
  · refine lt_of_le_of_lt (S.volume_le_of_covers Picard.measurableSet_coverSet fun p => ?_)
      Picard.volume_coverSet_lt_top
    rw [hS]
    exact Picard.exists_mem_isomGamma_mem_coverSet p

/-- The notion is wider than the source's: there is an isometry `(z, t) ↦ (conj z + 1, t)` of
`H³`, a glide reflection, and the group that it generates is the group of a complete hyperbolic
structure on its orbit space, although it is not a group of Möbius transformations (it contains
isometries that reverse the orientation of `H³`). The orbit space is not orientable, see
`Supplements.CompleteHyperbolic.Γ_le_range_moebius_iff_exists_atlas`. -/
theorem exists_not_Γ_eq_map_moebius :
    (∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ p, (g p).z = conj p.z + 1 ∧ (g p).t = p.t) ∧
      ∀ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, (∀ p, (g p).z = conj p.z + 1 ∧ (g p).t = p.t) →
        ∃ S : CompleteStructure (MulAction.orbitRel.Quotient (Subgroup.zpowers g) UpperHalfSpace),
          S.Γ = Subgroup.zpowers g ∧
            ¬ ∃ G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ), S.Γ = G.map moebius := by
  refine ⟨⟨glide, fun p => ⟨rfl, rfl⟩⟩, fun g hg => ?_⟩
  have hg1 : g = glide :=
    IsometryEquiv.ext fun p => UpperHalfSpace.ext (hg p).1 (hg p).2
  subst hg1
  obtain ⟨S, hS, -⟩ := exists_Γ_eq (Subgroup.zpowers glide) eq_one_of_mem_zpowers_glide_of_fixed
    finite_zpowers_glide_closedBall_inter
  refine ⟨S, hS, ?_⟩
  rintro ⟨G, hG⟩
  refine not_zpowers_glide_le_orientationPreserving ?_
  rw [← hS, hG]
  exact Subgroup.map_le_range _ _

end CompleteStructure

end Hyperbolic

/-! ### The source's groups, and orientable manifolds -/

namespace Supplements.CompleteHyperbolic

open _root_.Hyperbolic _root_.Hyperbolic.CompleteStructure Metric Set Topology

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- The source's setting: `PSL(2, ℂ)` acts faithfully on `H³` by Möbius transformations, and the
action of a subgroup `G` is free, only the identity element having a fixed point, and properly
discontinuous, every closed ball meeting only finitely many of its translates, exactly when the
orbit space `H³/G` has a complete hyperbolic structure with group `G` and with the orbit map as
projection. -/
theorem exists_projectiveSpecialLinearGroup_hom :
    ∃ ρ : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace),
      Function.Injective ρ ∧
      (∀ A : Matrix.SpecialLinearGroup (Fin 2) ℂ, ρ (QuotientGroup.mk A) = moebius A) ∧
      ∀ G : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
        ((∀ g ∈ G, ∀ p, ρ g p = p → g = 1) ∧ ∀ (c : UpperHalfSpace) (r : ℝ),
          {g | g ∈ G ∧ (ρ g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite) ↔
        ∃ S : CompleteStructure (MulAction.orbitRel.Quotient (G.map ρ) UpperHalfSpace),
          S.Γ = G.map ρ ∧ ∀ p, S.proj p = Quotient.mk _ p := by
  have hker : ∀ A : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      A ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℂ) ↔ moebius A = 1 := by
    intro A
    rw [moebius_eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff]
    constructor
    · rintro ⟨r, hr, h⟩
      rw [Fintype.card_fin, sq, mul_self_eq_one_iff] at hr
      refine hr.imp ?_ ?_ <;> rintro rfl <;> refine Subtype.ext (h.symm.trans ?_)
      · exact map_one _
      · exact (map_neg _ _).trans (congrArg Neg.neg (map_one _))
    · rintro (rfl | rfl)
      · exact ⟨1, one_pow _, map_one _⟩
      · exact ⟨-1, by simp, (map_neg _ _).trans (congrArg Neg.neg (map_one _))⟩
  let ρ : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
    QuotientGroup.lift _ moebius fun A hA => (hker A).1 hA
  have hρ : Function.Injective ρ := (injective_iff_map_eq_one ρ).2 fun g => by
    induction g using QuotientGroup.induction_on with
    | H A => exact fun h => (QuotientGroup.eq_one_iff A).2 ((hker A).2 h)
  refine ⟨ρ, hρ, fun A => rfl, fun G => ⟨fun ⟨hfree, hpd⟩ => ?_, ?_⟩⟩
  · refine exists_Γ_eq (G.map ρ) ?_ fun c r => ((hpd c r).image ρ).subset ?_
    · rintro _ ⟨g, hg, rfl⟩ p hp
      rw [hfree g hg p hp, map_one]
    · rintro _ ⟨⟨g, hg, rfl⟩, h⟩
      exact ⟨g, ⟨hg, h⟩, rfl⟩
  · rintro ⟨S, hS, -⟩
    have hmem : ∀ g ∈ G, ρ g ∈ S.Γ := fun g hg => hS.symm.le (Subgroup.mem_map_of_mem ρ hg)
    exact ⟨fun g hg p hp => hρ ((S.free _ (hmem g hg) p hp).trans (map_one ρ).symm), fun c r =>
      ((S.properlyDiscontinuous c r).preimage hρ.injOn).subset fun g hg => ⟨hmem g hg.1, hg.2⟩⟩

/-- Two maps into `H³` that have the same projection to the space near a point differ there by an
element of the group. -/
theorem exists_mem_Γ_eventually_eq {Y : Type*} [TopologicalSpace Y] {f f' : Y → UpperHalfSpace}
    {y : Y} (hf : ContinuousAt f y) (hf' : ContinuousAt f' y)
    (h : ∀ᶠ z in 𝓝 y, S.proj (f' z) = S.proj (f z)) :
    ∃ g ∈ S.Γ, ∀ᶠ z in 𝓝 y, f' z = g (f z) := by
  obtain ⟨g, hg, hgy⟩ := S.proj_eq_proj_iff.1 h.self_of_nhds
  obtain ⟨e, he, hSe⟩ := S.isCoveringMap_proj.isLocalHomeomorph (f' y)
  have hgf : ContinuousAt (fun z => g (f z)) y := g.continuous.continuousAt.comp hf
  have hge : g (f y) ∈ e.source := hgy.symm ▸ he
  refine ⟨g, hg, ?_⟩
  filter_upwards [h, hf'.eventually (e.open_source.mem_nhds he),
    hgf.eventually (e.open_source.mem_nhds hge)] with z hz h1 h2
  refine e.injOn h1 h2 ?_
  rw [← hSe, hz]
  exact S.proj_eq_proj_iff.2 ⟨g⁻¹, inv_mem hg, g.symm_apply_apply _⟩

/-- The group of a structure consists of Möbius transformations exactly when the space is an
orientable hyperbolic manifold: it has an atlas of charts into `H³` that are isometric, the
projection followed by a chart being locally an isometry of `H³`, and that differ by isometries
which preserve the orientation of `H³`. -/
theorem Γ_le_range_moebius_iff_exists_atlas :
    S.Γ ≤ moebius.range ↔ ∃ A : Set (OpenPartialHomeomorph X UpperHalfSpace),
      (∀ x, ∃ φ ∈ A, x ∈ φ.source) ∧
      (∀ φ ∈ A, ∀ p, S.proj p ∈ φ.source →
        ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ q in 𝓝 p, φ (S.proj q) = g q) ∧
      ∀ φ ∈ A, ∀ ψ ∈ A, ∀ x ∈ φ.source ∩ ψ.source,
        ∃ B : Matrix.SpecialLinearGroup (Fin 2) ℂ, ∀ᶠ y in 𝓝 x, ψ y = moebius B (φ y) := by
  constructor
  · -- the charts are the local inverses of the projection
    intro hΓ
    refine ⟨{φ | ∀ x ∈ φ.source, S.proj (φ x) = x}, fun x => ?_, fun φ hφ p hp => ?_,
      fun φ hφ ψ hψ x hx => ?_⟩
    · obtain ⟨p, rfl⟩ := S.proj_surjective x
      obtain ⟨e, he, hSe⟩ := S.isCoveringMap_proj.isLocalHomeomorph p
      refine ⟨e.symm, fun x hx => ?_, ?_⟩
      · rw [hSe]
        exact e.right_inv hx
      · rw [hSe]
        exact e.map_source he
    · have hc : ContinuousAt S.proj p := S.continuous_proj.continuousAt
      obtain ⟨g, -, hg⟩ := exists_mem_Γ_eventually_eq S (f := id) (f' := fun q => φ (S.proj q))
        continuousAt_id (ContinuousAt.comp (f := S.proj) (φ.continuousAt hp) hc)
        ((hc.eventually (φ.open_source.mem_nhds hp)).mono fun q hq => hφ _ hq)
      exact ⟨g, hg⟩
    · obtain ⟨g, hg, h⟩ := exists_mem_Γ_eventually_eq S (φ.continuousAt hx.1)
        (ψ.continuousAt hx.2) (by
          filter_upwards [(φ.open_source.inter ψ.open_source).mem_nhds hx] with y hy
          rw [hφ y hy.1, hψ y hy.2])
      obtain ⟨B, rfl⟩ := hΓ hg
      exact ⟨B, h⟩
  · rintro ⟨A, hA, hiso, htrans⟩ γ hγ
    have hloc : ∀ (p : UpperHalfSpace) {g h : UpperHalfSpace ≃ᵢ UpperHalfSpace},
        (∀ᶠ q in 𝓝 p, g q = h q) → g = h := fun p g h hgh => by
      obtain ⟨U, hUgh, hU, hp⟩ := _root_.eventually_nhds_iff.1 hgh
      exact UpperHalfSpace.isometryEquiv_eq_of_eqOn hU ⟨p, hp⟩ hUgh
    -- the points of `H³` near which the projection followed by a chart preserves the orientation
    let P : Set UpperHalfSpace := {p | ∃ φ ∈ A, S.proj p ∈ φ.source ∧
      ∃ g ∈ orientationPreserving, ∀ᶠ q in 𝓝 p, φ (S.proj q) = g q}
    -- this does not depend on the chart
    have hP : ∀ {p φ} {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}, φ ∈ A → S.proj p ∈ φ.source →
        (∀ᶠ q in 𝓝 p, φ (S.proj q) = g q) → (p ∈ P ↔ g ∈ orientationPreserving) := by
      refine fun {p φ g} hφ hp hg => ⟨?_, fun h => ⟨φ, hφ, hp, g, h, hg⟩⟩
      rintro ⟨ψ, hψ, hpψ, h, hh, hψh⟩
      obtain ⟨B, hB⟩ := htrans ψ hψ φ hφ _ ⟨hpψ, hp⟩
      have : g = moebius B * h := hloc p <| by
        filter_upwards [hg, hψh, S.continuous_proj.continuousAt.eventually hB] with q h1 h2 h3
        rw [← h1, h3, h2]
        rfl
      exact this ▸ mul_mem ⟨B, rfl⟩ hh
    have hPp : ∀ p, ∀ᶠ q in 𝓝 p, (q ∈ P ↔ p ∈ P) := fun p => by
      obtain ⟨φ, hφ, hp⟩ := hA (S.proj p)
      obtain ⟨g, hg⟩ := hiso φ hφ p hp
      filter_upwards [hg.eventually_nhds,
        S.continuous_proj.continuousAt.eventually (φ.open_source.mem_nhds hp)] with q h1 h2
      rw [hP hφ h2 h1, hP hφ hp hg]
    -- nor does it depend on the point, as `H³` is connected
    have hclopen : IsClopen P := ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p hp =>
      (hPp p).mono fun q hq h => hp (hq.1 h)),
      isOpen_iff_mem_nhds.2 fun p hp => (hPp p).mono fun q hq => hq.2 hp⟩
    have hconst : ∀ p q, p ∈ P ↔ q ∈ P := fun p q => by
      rcases isClopen_iff.1 hclopen with h | h <;> simp [h]
    let p := UpperHalfSpace.mk 0 1 one_pos
    have hproj : ∀ q, S.proj (γ q) = S.proj q := fun q => S.proj_eq_proj_iff.2 ⟨γ, hγ, rfl⟩
    obtain ⟨φ, hφ, hp⟩ := hA (S.proj p)
    obtain ⟨g, hg⟩ := hiso φ hφ p hp
    obtain ⟨h, hh⟩ := hiso φ hφ (γ p) (by rwa [hproj])
    have hgh : g = h * γ := hloc p <| by
      filter_upwards [hg, γ.continuous.continuousAt.eventually hh] with q h1 h2
      rw [← h1, ← hproj, h2]
      rfl
    have h1 := (hP hφ hp hg).symm.trans ((hconst p (γ p)).trans (hP hφ (by rwa [hproj]) hh))
    rw [hgh, mul_mem_orientationPreserving_iff] at h1
    change γ ∈ orientationPreserving
    tauto

end Supplements.CompleteHyperbolic

namespace ComplementaryLemmas.HyperbolicManifold

open _root_.Hyperbolic _root_.Hyperbolic.CompleteStructure

/-- **The atlas of a complete structure**: the local inverses of the projection are the charts of a
hyperbolic structure on the space. -/
theorem exists_hyperbolicStructure {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) :
    ∃ H : HyperbolicStructure X, H.atlas = {φ | ∀ x ∈ φ.source, S.proj (φ x) = x} :=
  ComparisonTheorems.CompleteStructure.exists_atlas_eq_localInverses S

end ComplementaryLemmas.HyperbolicManifold
