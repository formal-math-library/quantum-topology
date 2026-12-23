/-
Tests for complete hyperbolic manifolds and local isometries.
-/
import Canon.Geometry.Hyperbolic.RegularSimplex
import Canon.Hyperbolic.CompleteManifold
import Canon.Lemmas.Hyperbolic.CompleteQuotientStructure
import Canon.Lemmas.Hyperbolic.CompletenessCriteria
import Canon.Lemmas.Hyperbolic.FiniteVolumeQuotient
import Canon.Lemmas.Hyperbolic.ManifoldStructure
import Canon.Lemmas.Hyperbolic.GeometricNearness.Line
import Canon.Lemmas.Hyperbolic.HoroballIncomplete
import Canon.Lemmas.Hyperbolic.LineInterval
import Canon.Lemmas.Hyperbolic.PathDistanceTopology
import Canon.Lemmas.Hyperbolic.ThricePuncturedSphereCovering
import Canon.Lemmas.Hyperbolic.ThricePuncturedSphereStructures

/-!
# Tests for complete hyperbolic manifolds and local isometries

Compact manifolds, hyperbolic space and the bases of isometric coverings, so the sphere with three
punctures, are complete; the region above a horosphere, an interval of the line and another
structure on the sphere with three punctures are not. A connected manifold is complete exactly when
its closed balls are compact, exactly when hyperbolic space covers it isometrically, and, if it has
a developing map to hyperbolic space, exactly when this map is bijective. A completeness that a
manifold of finite volume needs is the same.

Isometries of hyperbolic space and the projections of isometric coverings are local isometries,
and a continuous local isometry of hyperbolic space to itself agrees near each point with an
isometry, so keeps the distances of nearby points. So the constant maps and the homeomorphism
`x ↦ xₙ x` are no local isometries. To a manifold with a developing map a continuous map is a local
isometry exactly when its composition with the developing map is one.
-/

namespace Hyperbolic.CompleteManifoldTests

open Set Topology Filter

variable {d n : ℕ} {M : Type*} [TopologicalSpace M]

/-! ### Completeness -/

/-- A Cauchy sequence of a complete manifold converges. -/
theorem IsComplete.exists_tendsto {S : ManifoldStructure d M} (hS : S.IsComplete)
    {u : ℕ → S.Metrized} (hu : CauchySeq u) : ∃ x, Tendsto u atTop (𝓝 x) :=
  have : CompleteSpace S.Metrized := hS
  cauchySeq_tendsto_of_complete hu

/-- A manifold is complete of finite volume exactly when it is complete and of finite volume. -/
theorem isCompleteOfFiniteVolume_iff (S : ManifoldStructure (n + 1) M) :
    S.IsCompleteOfFiniteVolume ↔ S.IsComplete ∧ S.HasFiniteVolume :=
  Iff.rfl

/-- A compact manifold is complete. -/
theorem isComplete_of_compactSpace [CompactSpace M] (S : ManifoldStructure d M) : S.IsComplete :=
  S.completeSpace_of_compactSpace

/-- The base of an isometric covering by hyperbolic space is complete. -/
theorem isComplete_ofCovering [T2Space M] [SecondCountableTopology M]
    {q : Space (n + 1) → M} (hq : IsIsometricCovering q) :
    (ManifoldStructure.ofCovering hq).IsComplete :=
  ManifoldStructure.completeSpace_ofCovering hq

/-- Hyperbolic space is complete. -/
theorem isComplete_selfStructure (n : ℕ) : (Space.selfStructure (n + 1)).IsComplete := by
  have hrefl : OpenPartialHomeomorph.refl (Space (n + 1)) ∈ (Space.selfStructure (n + 1)).atlas :=
    GX.Structure.mem_atlas_ofLocalHomeomorph (Homeomorph.refl (Space (n + 1))).isLocalHomeomorph
      fun _ _ => rfl
  let e : Space (n + 1) ≃ᵢ (Space.selfStructure (n + 1)).Metrized :=
    ⟨Equiv.refl _, fun x y => by
      refine le_antisymm ?_ (edist_le_pathEDist_ofLocalHomeomorph
        (Homeomorph.refl (Space (n + 1))).isLocalHomeomorph x y)
      obtain ⟨γ, hγ⟩ := HalfSpaceModel.exists_path_eVariationOn_eq (n := n) x y
      exact (ManifoldStructure.pathEDist_le_eVariationOn _ hrefl γ fun _ _ => mem_univ _).trans_eq
        hγ⟩
  have : CompleteSpace (Space (n + 1)) := inferInstanceAs (CompleteSpace (HalfSpaceModel n))
  exact e.completeSpace_iff.1 inferInstance

/-- The sphere with three punctures, the plane without `0` and `1` with the structure of the
level two covering, is complete. -/
theorem isComplete_thricePuncturedSphere :
    (ManifoldStructure.ofCovering ThricePuncturedSphere.isIsometricCovering_proj).IsComplete :=
  isComplete_ofCovering _

/-- The sphere with three punctures also has a hyperbolic structure that is not complete. -/
theorem exists_not_isComplete_thricePuncturedSphere :
    ∃ S : ManifoldStructure (1 + 1) Surface.PointPush.twicePuncturedPlane, ¬ S.IsComplete :=
  ThricePuncturedSphere.exists_not_completeSpace

section

variable [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]

/-- A connected manifold is complete exactly when the closed balls of its distance are compact. -/
theorem isComplete_iff_isCompact_closedBall (S : ManifoldStructure (n + 1) M) :
    S.IsComplete ↔ ∀ (x : M) (r : ℝ), IsCompact {y | S.pathEDist x y ≤ ENNReal.ofReal r} :=
  S.completeSpace_iff_isCompact_closedBall

/-- A connected manifold is complete exactly when hyperbolic space covers it isometrically. -/
theorem isComplete_iff_exists_eq_ofCovering (S : ManifoldStructure (n + 1) M) :
    S.IsComplete ↔ ∃ (p : Space (n + 1) → M) (hp : IsIsometricCovering p),
      S = ManifoldStructure.ofCovering hp :=
  S.completeSpace_iff_exists_eq_ofCovering

/-- A connected manifold with a developing map `D` to hyperbolic space, as a simply connected one
has, is complete exactly when `D` is bijective. -/
theorem isComplete_iff_bijective_of_developing {D : M → Space (n + 1)}
    (hD : IsLocalHomeomorph D) :
    (ManifoldStructure.ofStructure (GX.Structure.ofLocalHomeomorph
      (Space (n + 1) ≃ᵢ Space (n + 1)) hD)).IsComplete ↔ Function.Bijective D := by
  refine ⟨ManifoldStructure.bijective_of_completeSpace_ofLocalHomeomorph hD, fun h => ?_⟩
  let e : M ≃ₜ Space (n + 1) := hD.toHomeomorphOfBijective h
  refine (isComplete_iff_exists_eq_ofCovering _).2 ⟨e.symm,
    ManifoldStructure.exists_eq_ofCovering_of_forall_eventually _ e.symm.continuous fun a =>
      ⟨e.toOpenPartialHomeomorph, GX.Structure.mem_atlas_ofLocalHomeomorph hD fun _ _ => rfl,
        IsometryEquiv.refl _, Eventually.of_forall fun b => ⟨mem_univ _, e.apply_symm_apply b⟩⟩⟩

end

/-- An interval of the hyperbolic line is not complete. -/
theorem not_isComplete_interval : ¬ LineInterval.hypStructure.IsComplete :=
  LineInterval.not_completeSpace

/-- The region above a horosphere is not complete, in every dimension. -/
theorem not_isComplete_horoball (n : ℕ) :
    ¬ (Space.openStructure (d := n + 1) (U := {p : HalfSpaceModel n | 1 < p.height})
      (isOpen_lt continuous_const HalfSpaceModel.continuous_height)).IsComplete :=
  Space.not_completeSpace_openStructure_horoball n

/-! ### Local isometries -/

/-- The point of hyperbolic space with given coordinates. -/
def pt {n : ℕ} (b : _root_.UpperHalfSpace n) : Space (n + 1) :=
  (⟨b.coe, b.last_pos⟩ : HalfSpaceModel n)

/-- An isometry of hyperbolic space, read in coordinates, is a local isometry. -/
theorem isLocalIsometry_isometry (g : Space (n + 1) ≃ᵢ Space (n + 1)) :
    (Space.selfStructure (n + 1)).IsLocalIsometry fun b : _root_.UpperHalfSpace n => g (pt b) :=
  fun _ => ⟨OpenPartialHomeomorph.refl _,
    GX.Structure.mem_atlas_ofLocalHomeomorph (Homeomorph.refl (Space (n + 1))).isLocalHomeomorph
      fun _ _ => rfl,
    g, Eventually.of_forall fun _ => ⟨mem_univ _, rfl⟩⟩

/-- The projection of an isometric covering is a local isometry onto its base. -/
theorem isLocalIsometry_ofCovering [T2Space M] [SecondCountableTopology M]
    {q : Space (n + 1) → M} (hq : IsIsometricCovering q) :
    (ManifoldStructure.ofCovering hq).IsLocalIsometry fun b : _root_.UpperHalfSpace n =>
      q (pt b) := by
  intro a
  obtain ⟨φ, hφ, hs, hev⟩ := ManifoldStructure.exists_chart_ofCovering hq (pt a)
  have hc : Continuous (pt (n := n)) := continuous_induced_dom.subtype_mk _
  refine ⟨φ, hφ, IsometryEquiv.refl _, ?_⟩
  filter_upwards [hc.continuousAt.eventually hev,
    (hq.isCoveringMap.continuous.comp hc).continuousAt.eventually
      (φ.open_source.mem_nhds hs)] with b h1 h2
  exact ⟨h2, h1⟩

/-- To a manifold with a developing map `D` to hyperbolic space, as the universal cover of any
hyperbolic manifold has, a continuous map is a local isometry exactly when its composition with `D`
is near each point an isometry of hyperbolic space. -/
theorem isLocalIsometry_iff_developing [T2Space M] [SecondCountableTopology M]
    {D : M → Space (n + 1)} (hD : IsLocalHomeomorph D) {p : _root_.UpperHalfSpace n → M}
    (hp : Continuous p) :
    (ManifoldStructure.ofStructure (GX.Structure.ofLocalHomeomorph
      (Space (n + 1) ≃ᵢ Space (n + 1)) hD)).IsLocalIsometry p ↔
      ∀ a, ∃ g : Space (n + 1) ≃ᵢ Space (n + 1), ∀ᶠ b in 𝓝 a, D (p b) = g (pt b) := by
  refine ⟨fun h a => ?_, fun h a => ?_⟩
  · obtain ⟨φ, hφ, g, hg⟩ := h a
    obtain ⟨k, hk⟩ := GX.Structure.eventually_eq_smul_of_mem_atlas_ofLocalHomeomorph hD hφ
      hg.self_of_nhds.1
    refine ⟨k * g, ?_⟩
    filter_upwards [hg, hp.continuousAt.eventually hk] with b h1 h2
    exact h2.trans (congrArg (k • ·) h1.2)
  · obtain ⟨g, hg⟩ := h a
    obtain ⟨φ, hs, hφ⟩ := hD (p a)
    refine ⟨φ, GX.Structure.mem_atlas_ofLocalHomeomorph hD fun x _ => by rw [hφ], g, ?_⟩
    filter_upwards [hg, hp.continuousAt.eventually (φ.open_source.mem_nhds hs)] with b h1 h2
    exact ⟨h2, (congrFun hφ (p b)).symm.trans h1⟩

/-- A continuous local isometry of hyperbolic space to a connected manifold is a covering, and the
manifold is complete. -/
theorem IsLocalIsometry.isComplete [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    {S : ManifoldStructure (n + 1) M} {p : _root_.UpperHalfSpace n → M} (hp : S.IsLocalIsometry p)
    (hc : Continuous p) : IsCoveringMap p ∧ S.IsComplete := by
  let e : Space (n + 1) ≃ₜ _root_.UpperHalfSpace n :=
    { toFun := fun y : HalfSpaceModel n => ⟨y.1, y.2⟩
      invFun := pt
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_induced_rng.2 continuous_subtype_val
      continuous_invFun := continuous_induced_dom.subtype_mk _ }
  obtain ⟨hq, hS⟩ := S.exists_eq_ofCovering_of_forall_eventually (hc.comp e.continuous) fun a => by
    obtain ⟨φ, hφ, g, hg⟩ := hp (e a)
    exact ⟨φ, hφ, g, e.continuous.continuousAt.eventually hg⟩
  exact ⟨hq.isCoveringMap.comp_homeomorph e.symm, (isComplete_iff_exists_eq_ofCovering S).2
    ⟨_, hq, hS⟩⟩

/-- The covering of the sphere with three punctures is a local isometry. -/
theorem isLocalIsometry_thricePuncturedSphere :
    (ManifoldStructure.ofCovering ThricePuncturedSphere.isIsometricCovering_proj).IsLocalIsometry
      fun b : _root_.UpperHalfSpace 1 => ThricePuncturedSphere.proj (pt b) :=
  isLocalIsometry_ofCovering _

/-- A continuous local isometry of hyperbolic space to itself agrees near each point with an
isometry. -/
theorem IsLocalIsometry.exists_isometry {p : _root_.UpperHalfSpace n → Space (n + 1)}
    (hp : (Space.selfStructure (n + 1)).IsLocalIsometry p) (hc : Continuous p)
    (a : _root_.UpperHalfSpace n) :
    ∃ g : Space (n + 1) ≃ᵢ Space (n + 1), ∀ᶠ b in 𝓝 a, p b = g (pt b) := by
  obtain ⟨φ, hφ, g, hg⟩ := hp a
  have hrefl : OpenPartialHomeomorph.refl (Space (n + 1)) ∈ (Space.selfStructure (n + 1)).atlas :=
    GX.Structure.mem_atlas_ofLocalHomeomorph (Homeomorph.refl (Space (n + 1))).isLocalHomeomorph
      fun _ _ => rfl
  obtain ⟨h, hh⟩ := (Space.selfStructure (n + 1)).compatible φ hφ _ hrefl (p a)
    ⟨hg.self_of_nhds.1, mem_univ _⟩
  refine ⟨g.trans h, ?_⟩
  filter_upwards [hg, hc.continuousAt.eventually hh] with b h1 h2
  exact Eq.trans h2 (congrArg h h1.2)

/-- A continuous local isometry of hyperbolic 3-space to itself keeps the hyperbolic distances
of nearby points. -/
theorem IsLocalIsometry.exists_dist_eq {p : _root_.UpperHalfSpace → Space 3}
    (hp : (Space.selfStructure 3).IsLocalIsometry p) (hc : Continuous p)
    (a : _root_.UpperHalfSpace) :
    ∃ U ∈ 𝓝 a, ∀ b ∈ U, ∀ c ∈ U,
      dist (p b) (p c) = _root_.UpperHalfSpace.hyperbolicDist b c := by
  obtain ⟨g, hg⟩ := IsLocalIsometry.exists_isometry hp hc a
  refine ⟨_, hg, fun b hb c hc' => ?_⟩
  rw [show p b = g (pt b) from hb, show p c = g (pt c) from hc', g.dist_eq]
  rfl

/-- The homeomorphism `x ↦ xₙ x` of hyperbolic space, which changes distances near every point,
is no local isometry. -/
theorem not_isLocalIsometry_heightScale :
    ¬ (Space.selfStructure (n + 1)).IsLocalIsometry fun b : _root_.UpperHalfSpace n =>
      (HalfSpaceModel.heightScale (⟨b.coe, b.last_pos⟩ : HalfSpaceModel n) : Space (n + 1)) := by
  intro h
  let x : HalfSpaceModel n := ⟨EuclideanSpace.single (Fin.last n) (1 : ℝ), by simp⟩
  obtain ⟨g, hg⟩ := IsLocalIsometry.exists_isometry h
    (HalfSpaceModel.heightScale.continuous.comp (continuous_induced_dom.subtype_mk _)) ⟨x.1, x.2⟩
  have hinv : Continuous fun y : HalfSpaceModel n => (⟨y.1, y.2⟩ : _root_.UpperHalfSpace n) :=
    continuous_induced_rng.2 continuous_subtype_val
  exact HalfSpaceModel.not_eventually_heightScale_eq g x (hinv.continuousAt.eventually hg)

/-- A constant map is no local isometry. -/
theorem not_isLocalIsometry_const (c : Space (n + 1)) :
    ¬ (Space.selfStructure (n + 1)).IsLocalIsometry fun _ : _root_.UpperHalfSpace n => c := by
  intro h
  obtain ⟨g, hg⟩ := IsLocalIsometry.exists_isometry h continuous_const
    ⟨EuclideanSpace.single (Fin.last n) (1 : ℝ), by simp⟩
  obtain ⟨U, hU, hUo, hmem⟩ := _root_.mem_nhds_iff.1 hg
  obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.1 hUo
  let f : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t =>
    t • EuclideanSpace.single (Fin.last n) (1 : ℝ)
  have hf : Continuous f := continuous_id.smul continuous_const
  have hev : ∀ᶠ t in 𝓝 (1 : ℝ), f t ∈ V ∧ 0 < t :=
    (hf.continuousAt.eventually (hVo.mem_nhds (by simpa [f] using hmem))).and
      (Ioi_mem_nhds one_pos)
  obtain ⟨t, ⟨ht, ht0⟩, ht1⟩ :=
    ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi 1))).and self_mem_nhdsWithin).exists
  let b : _root_.UpperHalfSpace n := ⟨f t, by simpa [f] using ht0⟩
  have h1 : c = g (pt b) := hU (a := b) ht
  have h2 : c = g (pt ⟨EuclideanSpace.single (Fin.last n) (1 : ℝ), by simp⟩) :=
    hg.self_of_nhds
  have h3 := congrArg (fun z : HalfSpaceModel n => z.1 (Fin.last n)) (g.injective (h1.symm.trans h2))
  simp [pt, b, f] at h3
  exact (mem_Ioi.1 ht1).ne' h3

end Hyperbolic.CompleteManifoldTests
