/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Hyperbolic.TeichmullerSpace
import Canon.Lemmas.Hyperbolic.ClosedHyperbolicManifold
import Canon.Lemmas.Hyperbolic.ClosedSurface
import Canon.Lemmas.Hyperbolic.PlaneMarking
import Canon.Lemmas.Hyperbolic.HalfSpaceModelIsometry
import Canon.Lemmas.Hyperbolic.HalfSpaceModelLow
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Equiv

/-!
# Tests for the Teichmüller space of marked hyperbolic surfaces

Throughout, `H²` is the hyperbolic plane `Hyperbolic.Space 2`, the upper half-plane of `ℝ²` with
the hyperbolic distance, and `H² / Γ` is the closed hyperbolic surface of
`Hyperbolic.ClosedSurface`, the quotient of the hyperbolic plane by a group `Γ` of Möbius
transformations that acts freely with a compact quotient: the congruence group of level 3 of the
units of norm 1 of an order of a rational quaternion division algebra.

* Isometries of hyperbolic structures: the identity, the inverse of an isometry and the
  composition of two isometries are isometries; for a metric space with a hyperbolic structure
  one of whose charts is an isometry onto hyperbolic space, the isometries of the structure are
  the isometries of the metric. So the isometries of the hyperbolic plane, and of the upper
  half-plane `ℍ` of Mathlib with the structure of the chart `z ↦ (re z, im z)`, are the
  isometries of their distances, among them the Möbius transformations of `SL(2, ℝ)`, and the
  homeomorphism `x ↦ x₁ x` of the hyperbolic plane is not one.
* Isometries which carry a map to a map up to homotopy: this is an equivalence relation, it is
  kept by composition with a map on the right and it only depends on the homotopy classes of
  the maps. On the hyperbolic plane all the maps `H² → H²` are carried to each other by the
  identity; the hyperbolic plane and the plane with the structure of the region `x₁ > 1` of the
  hyperbolic plane are not isometric; on two planes, one with each of these two structures, the
  identity is not carried to the exchange of the planes, although the surface is the same.
* Markings: the marking of a marked hyperbolic surface is a homotopy equivalence of Mathlib, and
  it induces isomorphisms of the fundamental groups; the surface is path connected, or simply
  connected, exactly when the marking space is.
* Closed surfaces: the space of a marked hyperbolic surface is a closed manifold of dimension 2
  of the library; no space homeomorphic to the hyperbolic plane or to the upper half-plane `ℍ`
  is the space of a marked hyperbolic surface; a simply connected space marks no closed
  hyperbolic surface.
* Examples: `H² / Γ` marked by the identity is a marked hyperbolic surface; it is a closed
  connected surface, not empty and not simply connected; `H² / Γ × ℝ` marks it by the first
  projection; the empty surface is marked by an empty space.
* The equivalence: it is reflexive, symmetric and transitive; two markings of one surface which
  are homotopic give equivalent marked surfaces; the composition with a homotopy equivalence of
  the marking spaces keeps the equivalence.
* The Teichmüller space: it is not empty exactly when `S` is a closed connected surface which
  marks a closed hyperbolic surface; then every point is the class of a marked surface, and two
  marked surfaces have the same class exactly when they are equivalent. It is empty for a simply
  connected space, such as a point or the plane; for the upper half-plane `ℍ`, so that the
  hyperbolic surface `ℍ` marked by the identity defines no point; for an empty space, which is
  not connected; for `H² / Γ × ℝ`, which is no surface, although it marks `H² / Γ`. The
  Teichmüller space of `H² / Γ` has the class of `H² / Γ` marked by the identity as a point. A
  homeomorphism `S' → S` defines a bijection of the Teichmüller space of `S` onto the
  Teichmüller space of `S'`.
-/

noncomputable section

open Filter Topology Set

universe u

namespace Hyperbolic

namespace ManifoldStructure

variable {d : ℕ} {M M' M'' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  [TopologicalSpace M'']

/-! ### Isometries of hyperbolic structures -/

/-- The identity is an isometry of every hyperbolic structure. -/
theorem isIsometry_refl (s : ManifoldStructure d M) : s.IsIsometry s (Homeomorph.refl M) :=
  fun φ hφ ψ hψ x hx hx' => s.compatible φ hφ ψ hψ x ⟨hx, hx'⟩

/-- The inverse of an isometry of hyperbolic structures is an isometry. -/
theorem IsIsometry.symm {s : ManifoldStructure d M} {s' : ManifoldStructure d M'} {h : M ≃ₜ M'}
    (hh : s.IsIsometry s' h) : s'.IsIsometry s h.symm := by
  intro ψ hψ φ hφ x' hx' hx
  obtain ⟨g, hg⟩ := hh φ hφ ψ hψ (h.symm x') hx (by rwa [h.apply_symm_apply])
  refine ⟨g.symm, ?_⟩
  filter_upwards [(h.symm.continuous.tendsto x').eventually hg] with y' hy'
  rw [h.apply_symm_apply] at hy'
  rw [hy', g.symm_apply_apply]

/-- The composition of two isometries of hyperbolic structures is an isometry. -/
theorem IsIsometry.trans {s : ManifoldStructure d M} {s' : ManifoldStructure d M'}
    {s'' : ManifoldStructure d M''} {h : M ≃ₜ M'} {k : M' ≃ₜ M''} (hh : s.IsIsometry s' h)
    (hk : s'.IsIsometry s'' k) : s.IsIsometry s'' (h.trans k) := by
  intro φ hφ χ hχ x hx hx'
  obtain ⟨ψ, hψ, hxψ⟩ := s'.exists_mem_atlas (h x)
  obtain ⟨g₁, hg₁⟩ := hh φ hφ ψ hψ x hx hxψ
  obtain ⟨g₂, hg₂⟩ := hk ψ hψ χ hχ (h x) hxψ hx'
  refine ⟨g₁.trans g₂, ?_⟩
  filter_upwards [hg₁, (h.continuous.tendsto x).eventually hg₂] with y hy₁ hy₂
  change χ (k (h y)) = g₂ (g₁ (φ y))
  rw [hy₂, hy₁]

/-- A homeomorphism `h : M → M'` is an isometry of hyperbolic structures exactly when it pulls
the charts of `M'` back to charts of `M`: for every chart `ψ` of `M'` the map `ψ ∘ h` is a chart
of `M`. -/
theorem isIsometry_iff_forall_trans_mem_atlas {s : ManifoldStructure d M}
    {s' : ManifoldStructure d M'} {h : M ≃ₜ M'} :
    s.IsIsometry s' h ↔ ∀ ψ ∈ s'.atlas, h.toOpenPartialHomeomorph.trans ψ ∈ s.atlas := by
  constructor
  · intro hh ψ hψ
    refine s.maximal _ fun φ hφ x hx => ?_
    exact hh φ hφ ψ hψ x hx.2 hx.1.2
  · intro hh φ hφ ψ hψ x hx hx'
    exact s.compatible φ hφ _ (hh ψ hψ) x ⟨hx, mem_univ _, hx'⟩

/-- **Isometries of the structure are isometries of the metric.**  Let `X` be a metric space
with a hyperbolic structure one of whose charts is an isometry `e` of `X` onto hyperbolic space.
A homeomorphism of `X` is an isometry of this hyperbolic structure exactly when it preserves
the distance of `X`. -/
theorem isIsometry_iff_isometry {X : Type*} [MetricSpace X] (s : ManifoldStructure d X)
    (e : X ≃ᵢ Space d) (he : e.toHomeomorph.toOpenPartialHomeomorph ∈ s.atlas) {h : X ≃ₜ X} :
    s.IsIsometry s h ↔ Isometry h := by
  constructor
  · intro hh
    have hF : ∀ p : Space d, ∃ g : Space d ≃ᵢ Space d,
        ∀ᶠ q in 𝓝 p, e (h (e.symm q)) = g q := by
      intro p
      obtain ⟨g, hg⟩ := hh _ he _ he (e.symm p) (mem_univ _) (mem_univ _)
      refine ⟨g, ?_⟩
      filter_upwards [(e.symm.continuous.tendsto p).eventually hg] with q hq
      have hq' : e (h (e.symm q)) = g (e (e.symm q)) := hq
      rw [hq', e.apply_symm_apply]
    obtain ⟨g, hg⟩ := Space.exists_isometry_of_forall_eventually_eq hF
    have key : ∀ x : X, e (h x) = g (e x) := fun x => by
      have := hg (e x)
      rwa [e.symm_apply_apply] at this
    refine Isometry.of_dist_eq fun x y => ?_
    rw [← e.dist_eq (h x) (h y), key, key, g.dist_eq, e.dist_eq]
  · intro hh φ hφ ψ hψ x hx hx'
    obtain ⟨g₁, hg₁⟩ := s.compatible _ he φ hφ x ⟨mem_univ _, hx⟩
    obtain ⟨g₂, hg₂⟩ := s.compatible _ he ψ hψ (h x) ⟨mem_univ _, hx'⟩
    let k : X ≃ᵢ X := IsometryEquiv.mk h.toEquiv hh
    refine ⟨(g₁.symm.trans ((e.symm.trans k).trans e)).trans g₂, ?_⟩
    filter_upwards [hg₁, (h.continuous.tendsto x).eventually hg₂] with y hy₁ hy₂
    have h1 : φ y = g₁ (e y) := hy₁
    have h2 : ψ (h y) = g₂ (e (h y)) := hy₂
    change ψ (h y) = g₂ (e (h (e.symm (g₁.symm (φ y)))))
    rw [h2, h1, g₁.symm_apply_apply, e.symm_apply_apply]

/-! ### Hyperbolic structures of the plane -/

/-- The hyperbolic structure of the plane whose single chart is the map `x ↦ x + e₁` onto the
region `x₁ > 1` of the hyperbolic plane. -/
def raisedPlane : ManifoldStructure 2 (Space 2) :=
  .ofStructure (GX.Structure.ofLocalHomeomorph _
    (HalfSpaceModel.isOpenEmbedding_raise (n := 1)).isLocalHomeomorph)

/-- The hyperbolic structure of two planes, the first with the structure of the hyperbolic
plane and the second with the structure of the region `x₁ > 1` of the hyperbolic plane. -/
def twoPlanes : ManifoldStructure 2 (Space 2 ⊕ Space 2) :=
  .ofStructure (GX.Structure.ofLocalHomeomorph _
    ((Homeomorph.refl (Space 2)).isLocalHomeomorph.sumElim
      (HalfSpaceModel.isOpenEmbedding_raise (n := 1)).isLocalHomeomorph))

/-- The hyperbolic structure of the upper half-plane `ℍ` of Mathlib whose single chart is the
map `z ↦ (re z, im z)` onto the hyperbolic plane. -/
def upperHalfPlane : ManifoldStructure 2 UpperHalfPlane :=
  .ofStructure (GX.Structure.ofLocalHomeomorph _
    upperHalfPlaneIsometryEquiv.toHomeomorph.isLocalHomeomorph)

/-- The isometries of the hyperbolic plane as a hyperbolic surface are the isometries of the
hyperbolic plane: the homeomorphisms which preserve the hyperbolic distance. -/
theorem isIsometry_plane_iff {h : Space 2 ≃ₜ Space 2} :
    (Space.manifoldStructure 2).IsIsometry (Space.manifoldStructure 2) h ↔ Isometry h :=
  isIsometry_iff_isometry (Space.manifoldStructure 2) (IsometryEquiv.refl (Space 2))
    (Space.isometry_mem_atlas_manifoldStructure _)

/-- The homeomorphism `x ↦ x₁ x` of the hyperbolic plane, which multiplies each point by its
height, is not an isometry of the hyperbolic plane as a hyperbolic surface. -/
theorem not_isIsometry_plane_heightScale :
    ¬ (Space.manifoldStructure 2).IsIsometry (Space.manifoldStructure 2)
      (HalfSpaceModel.heightScale : HalfSpaceModel 1 ≃ₜ HalfSpaceModel 1) := by
  intro hh
  have hi : Isometry (HalfSpaceModel.heightScale : HalfSpaceModel 1 ≃ₜ HalfSpaceModel 1) :=
    isIsometry_plane_iff.1 hh
  obtain ⟨x⟩ : Nonempty (HalfSpaceModel 1) := inferInstance
  exact HalfSpaceModel.not_eventually_heightScale_eq
    (IsometryEquiv.mk HalfSpaceModel.heightScale.toEquiv hi) x (Eventually.of_forall fun _ => rfl)

/-- The map `z ↦ (re z, im z)` is a chart of the hyperbolic structure of the upper half-plane
`ℍ`. -/
theorem mem_atlas_upperHalfPlane :
    upperHalfPlaneIsometryEquiv.toHomeomorph.toOpenPartialHomeomorph ∈ upperHalfPlane.atlas :=
  GX.Structure.mem_atlas_ofLocalHomeomorph (G := Space 2 ≃ᵢ Space 2) (X := Space 2)
    upperHalfPlaneIsometryEquiv.toHomeomorph.isLocalHomeomorph fun _ _ => rfl

/-- The isometries of the hyperbolic structure of the upper half-plane `ℍ` are the isometries of
its metric, the Poincaré metric. -/
theorem isIsometry_upperHalfPlane_iff {h : UpperHalfPlane ≃ₜ UpperHalfPlane} :
    upperHalfPlane.IsIsometry upperHalfPlane h ↔ Isometry h :=
  isIsometry_iff_isometry (X := UpperHalfPlane) upperHalfPlane upperHalfPlaneIsometryEquiv
    mem_atlas_upperHalfPlane

/-- The Möbius transformations `z ↦ g • z`, `g ∈ SL(2, ℝ)`, are isometries of the hyperbolic
structure of the upper half-plane `ℍ`. -/
theorem isIsometry_upperHalfPlane_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    upperHalfPlane.IsIsometry upperHalfPlane (IsometryEquiv.constSMul g).toHomeomorph :=
  isIsometry_upperHalfPlane_iff.2 (IsometryEquiv.constSMul g).isometry

/-! ### Isometries which carry a map to a map -/

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']

/-- The identity carries a map to itself. -/
theorem isMarkedIsometric_refl (s : ManifoldStructure d M) (f : C(S, M)) :
    s.IsMarkedIsometric f s f :=
  ⟨Homeomorph.refl _, s.isIsometry_refl, ContinuousMap.Homotopic.refl _⟩

/-- The relation is symmetric: the inverse isometry carries `f'` to `f`. -/
theorem IsMarkedIsometric.symm {s : ManifoldStructure d M} {s' : ManifoldStructure d M'}
    {f : C(S, M)} {f' : C(S, M')} (hff : s.IsMarkedIsometric f s' f') :
    s'.IsMarkedIsometric f' s f := by
  obtain ⟨h, hi, hf⟩ := hff
  refine ⟨h.symm, hi.symm, ?_⟩
  have h1 : ((h.symm : C(M', M)).comp ((h : C(M, M')).comp f)).Homotopic
      ((h.symm : C(M', M)).comp f') := (ContinuousMap.Homotopic.refl _).comp hf
  have h2 : (h.symm : C(M', M)).comp ((h : C(M, M')).comp f) = f := by
    ext x
    exact h.symm_apply_apply _
  rw [h2] at h1
  exact h1.symm

/-- The relation is transitive: the composition of the isometries carries `f` to `f''`. -/
theorem IsMarkedIsometric.trans {s : ManifoldStructure d M} {s' : ManifoldStructure d M'}
    {s'' : ManifoldStructure d M''} {f : C(S, M)} {f' : C(S, M')} {f'' : C(S, M'')}
    (h₁ : s.IsMarkedIsometric f s' f') (h₂ : s'.IsMarkedIsometric f' s'' f'') :
    s.IsMarkedIsometric f s'' f'' := by
  obtain ⟨h, hi, hf⟩ := h₁
  obtain ⟨k, ki, kf⟩ := h₂
  refine ⟨h.trans k, hi.trans ki, ?_⟩
  have h1 : ((k : C(M', M'')).comp ((h : C(M, M')).comp f)).Homotopic
      ((k : C(M', M'')).comp f') := (ContinuousMap.Homotopic.refl _).comp hf
  exact h1.trans kf

/-- The relation is kept by the composition with a map `k : S' → S` on the right. -/
theorem IsMarkedIsometric.comp_right {s : ManifoldStructure d M} {s' : ManifoldStructure d M'}
    {f : C(S, M)} {f' : C(S, M')} (hff : s.IsMarkedIsometric f s' f') (k : C(S', S)) :
    s.IsMarkedIsometric (f.comp k) s' (f'.comp k) := by
  obtain ⟨h, hi, hf⟩ := hff
  exact ⟨h, hi, hf.comp (ContinuousMap.Homotopic.refl k)⟩

/-- Two homotopic maps to one hyperbolic manifold are carried to each other by the identity. -/
theorem isMarkedIsometric_of_homotopic (s : ManifoldStructure d M) {f f' : C(S, M)}
    (hff : f.Homotopic f') : s.IsMarkedIsometric f s f' :=
  ⟨Homeomorph.refl _, s.isIsometry_refl, hff⟩

/-- An isometry `h` carries every map `f` to `h ∘ f`. -/
theorem IsIsometry.isMarkedIsometric {s : ManifoldStructure d M} {s' : ManifoldStructure d M'}
    {h : M ≃ₜ M'} (hh : s.IsIsometry s' h) (f : C(S, M)) :
    s.IsMarkedIsometric f s' ((h : C(M, M')).comp f) :=
  ⟨h, hh, ContinuousMap.Homotopic.refl _⟩

/-- All the maps of the hyperbolic plane to itself are carried to each other by the identity,
since two maps to the plane are homotopic: for instance the identity and the map `x ↦ x₁ x`,
which is not an isometry. -/
theorem isMarkedIsometric_plane (f f' : C(Space 2, Space 2)) :
    (Space.manifoldStructure 2).IsMarkedIsometric f (Space.manifoldStructure 2) f' :=
  isMarkedIsometric_of_homotopic _ (ContinuousMap.homotopic_of_contractibleSpace (Y := Space 2) _ _)

/-- The hyperbolic plane and the plane with the structure of the region `x₁ > 1` of the
hyperbolic plane are not isometric, whatever the maps: an isometry between them would be an
isometry of the hyperbolic plane onto the region `x₁ > 1`. -/
theorem not_isMarkedIsometric_plane_raisedPlane (f f' : C(Space 2, Space 2)) :
    ¬ (Space.manifoldStructure 2).IsMarkedIsometric f raisedPlane f' := by
  rintro ⟨h, hi, -⟩
  have hψ : HalfSpaceModel.isOpenEmbedding_raise.toOpenPartialHomeomorph HalfSpaceModel.raise ∈
      raisedPlane.atlas :=
    GX.Structure.mem_atlas_ofLocalHomeomorph (G := Space 2 ≃ᵢ Space 2) (X := Space 2)
      HalfSpaceModel.isOpenEmbedding_raise.isLocalHomeomorph fun _ _ => rfl
  have hF : ∀ x : Space 2, ∃ g : Space 2 ≃ᵢ Space 2,
      ∀ᶠ y in 𝓝 x, HalfSpaceModel.raise (h y) = g y := fun x =>
    hi _ Space.refl_mem_atlas_manifoldStructure _ hψ x (mem_univ _) (mem_univ _)
  obtain ⟨g, hg⟩ := Space.exists_isometry_of_forall_eventually_eq hF
  refine HalfSpaceModel.not_surjective_raise (n := 1) fun y => ?_
  obtain ⟨x, hx⟩ := g.surjective y
  exact ⟨h x, (hg x).trans hx⟩

/-- **The map matters.**  On the two planes the identity is not carried to the exchange of the
planes, although the hyperbolic surface is the same: an isometry `h` with `h ∘ id` homotopic to
the exchange would send the hyperbolic plane isometrically onto the region `x₁ > 1`. -/
theorem not_isMarkedIsometric_twoPlanes_sumComm :
    ¬ twoPlanes.IsMarkedIsometric (ContinuousMap.id (Space 2 ⊕ Space 2)) twoPlanes
      (Homeomorph.sumComm (Space 2) (Space 2) : C(Space 2 ⊕ Space 2, Space 2 ⊕ Space 2)) := by
  rintro ⟨h, hi, ⟨H⟩⟩
  have hD : IsLocalHomeomorph (Sum.elim (Homeomorph.refl (Space 2)) HalfSpaceModel.raise) :=
    (Homeomorph.refl (Space 2)).isLocalHomeomorph.sumElim
      HalfSpaceModel.isOpenEmbedding_raise.isLocalHomeomorph
  have hk : ∀ x : Space 2, h (Sum.inl x) ∈ range (Sum.inr : Space 2 → Space 2 ⊕ Space 2) := by
    intro x
    have γ : Path (h (Sum.inl x)) (Sum.inr x : Space 2 ⊕ Space 2) := H.evalAt (Sum.inl x)
    exact (isPreconnected_range γ.continuous).subset_isClopen isClopen_range_inr
      ⟨Sum.inr x, ⟨1, γ.target⟩, mem_range_self x⟩ ⟨0, γ.source⟩
  have hF : ∀ x : Space 2, ∃ g : Space 2 ≃ᵢ Space 2, ∀ᶠ y in 𝓝 x,
      Sum.elim (Homeomorph.refl (Space 2)) HalfSpaceModel.raise (h (Sum.inl y)) = g y := by
    intro x
    obtain ⟨φ, hφ, hxφ⟩ := twoPlanes.exists_mem_atlas (Sum.inl x)
    obtain ⟨ψ, hψ, hxψ⟩ := twoPlanes.exists_mem_atlas (h (Sum.inl x))
    obtain ⟨g₁, hg₁⟩ := (GX.Structure.mem_atlas_ofLocalHomeomorph_iff hD).1 hφ _ hxφ
    obtain ⟨g₂, hg₂⟩ := (GX.Structure.mem_atlas_ofLocalHomeomorph_iff hD).1 hψ _ hxψ
    obtain ⟨g, hg⟩ := hi φ hφ ψ hψ _ hxφ hxψ
    refine ⟨(g₁.trans g).trans g₂.symm, ?_⟩
    filter_upwards [(continuous_inl.tendsto x).eventually hg₁,
      (continuous_inl.tendsto x).eventually ((h.continuous.tendsto (Sum.inl x)).eventually hg₂),
      (continuous_inl.tendsto x).eventually hg] with y h1 h2 h3
    have h1' : φ (Sum.inl y) = g₁ y := h1
    have h2' : ψ (h (Sum.inl y)) =
        g₂ (Sum.elim (Homeomorph.refl (Space 2)) HalfSpaceModel.raise (h (Sum.inl y))) := h2
    change _ = g₂.symm (g (g₁ y))
    rw [← h1', ← h3, h2', g₂.symm_apply_apply]
  obtain ⟨g, hg⟩ := Space.exists_isometry_of_forall_eventually_eq hF
  refine HalfSpaceModel.not_surjective_raise (n := 1) fun y => ?_
  obtain ⟨x, hx⟩ := g.surjective y
  obtain ⟨z, hz⟩ := hk x
  refine ⟨z, ?_⟩
  have hgx := hg x
  rw [← hz] at hgx
  exact hgx.trans hx

end ManifoldStructure

namespace MarkedSurface

variable {S : Type u} [TopologicalSpace S]

/-! ### Markings -/

/-- The marking of a marked hyperbolic surface is a homotopy equivalence of Mathlib. -/
theorem exists_homotopyEquiv (m : MarkedSurface S) :
    ∃ e : ContinuousMap.HomotopyEquiv S m.carrier, e.toFun = m.marking := by
  obtain ⟨g, hl, hr⟩ := m.exists_homotopyInverse
  exact ⟨⟨m.marking, g, hl, hr⟩, rfl⟩

/-- The marking of a marked hyperbolic surface induces isomorphisms of the fundamental groups:
for every point `x` of `S` the homomorphism `π₁(S, x) → π₁(M, f x)` of the marking `f` is
bijective. -/
theorem bijective_map_marking (m : MarkedSurface S) (x : S) :
    Function.Bijective (FundamentalGroup.map m.marking x) := by
  obtain ⟨g, hl, hr⟩ := m.exists_homotopyInverse
  have h : (FundamentalGroupoidFunctor.equivOfHomotopyEquiv
      ⟨m.marking, g, hl, hr⟩).functor.IsEquivalence :=
    CategoryTheory.Equivalence.isEquivalence_functor _
  have hfull : (FundamentalGroupoid.map m.marking).Full := h.full
  have hfaithful : (FundamentalGroupoid.map m.marking).Faithful := h.faithful
  exact ⟨fun a b hab => (FundamentalGroupoid.map m.marking).map_injective hab,
    fun b => (FundamentalGroupoid.map m.marking).map_surjective b⟩

/-- A marked hyperbolic surface is path connected exactly when the space which marks it is. -/
theorem pathConnectedSpace_iff (m : MarkedSurface S) :
    PathConnectedSpace m.carrier ↔ PathConnectedSpace S := by
  obtain ⟨g, hl, hr⟩ := m.exists_homotopyInverse
  exact ⟨fun _ => hl.pathConnectedSpace, fun _ => hr.pathConnectedSpace⟩

/-- A marked hyperbolic surface is simply connected exactly when the space which marks it is. -/
theorem simplyConnectedSpace_iff (m : MarkedSurface S) :
    SimplyConnectedSpace m.carrier ↔ SimplyConnectedSpace S := by
  obtain ⟨e, -⟩ := m.exists_homotopyEquiv
  exact e.simplyConnectedSpace_iff.symm

/-! ### Closed surfaces -/

/-- The space of a marked hyperbolic surface is a closed manifold of dimension 2: a closed
surface. -/
theorem isClosedManifold (m : MarkedSurface S) : TopManifold.IsClosedManifold 2 m.carrier :=
  m.hyperbolic.isClosedManifold

/-- The space of a marked hyperbolic surface is not homeomorphic to a space which is not
compact. -/
theorem isEmpty_homeomorph_of_noncompactSpace (m : MarkedSurface S) {X : Type*}
    [TopologicalSpace X] [NoncompactSpace X] : IsEmpty (m.carrier ≃ₜ X) :=
  ⟨fun k => not_compactSpace_iff.2 ‹NoncompactSpace X› k.compactSpace⟩

/-- The hyperbolic plane is not the space of a marked hyperbolic surface: it is not compact. -/
theorem isEmpty_homeomorph_plane (m : MarkedSurface S) : IsEmpty (m.carrier ≃ₜ Space 2) :=
  ⟨fun k => HalfSpaceModel.not_compactSpace (n := 1) k.compactSpace⟩

/-- The upper half-plane `ℍ` is not the space of a marked hyperbolic surface, whatever
the hyperbolic structure and the marking: it is not compact. -/
theorem isEmpty_homeomorph_upperHalfPlane (m : MarkedSurface S) :
    IsEmpty (m.carrier ≃ₜ UpperHalfPlane) :=
  ⟨fun k => HalfSpaceModel.not_compactSpace (n := 1)
    (k.trans upperHalfPlaneIsometryEquiv.toHomeomorph).compactSpace⟩

/-- A simply connected space marks no closed hyperbolic surface: a compact simply connected
space has no hyperbolic structure of dimension 2. -/
theorem isEmpty_of_simplyConnectedSpace [SimplyConnectedSpace S] : IsEmpty (MarkedSurface S) := by
  refine ⟨fun m => ?_⟩
  have := m.simplyConnectedSpace_iff.2 inferInstance
  exact m.hyperbolic.not_compactSpace_of_simplyConnectedSpace inferInstance

/-! ### Examples -/

/-- The closed hyperbolic surface `H² / Γ`, the quotient of the hyperbolic plane by the group `Γ`
of Möbius transformations `Hyperbolic.ClosedSurface.group`, which acts freely with a compact
quotient, with the hyperbolic structure whose charts are the local inverses of the projection,
marked by the identity. -/
def closedSurface : MarkedSurface (QuotientManifold ClosedSurface.group) where
  carrier := QuotientManifold ClosedSurface.group
  hyperbolic := ClosedSurface.manifoldStructure
  marking := ContinuousMap.id _
  exists_homotopyInverse := ⟨ContinuousMap.id _, ContinuousMap.Homotopic.refl _,
    ContinuousMap.Homotopic.refl _⟩

/-- The space `H² / Γ` is a closed surface: a closed manifold of dimension 2. -/
theorem isClosedManifold_closedSurface :
    TopManifold.IsClosedManifold 2 (QuotientManifold ClosedSurface.group) :=
  closedSurface.isClosedManifold

/-- The closed surface `H² / Γ` is connected. -/
theorem connectedSpace_closedSurface : ConnectedSpace closedSurface.carrier :=
  inferInstanceAs (ConnectedSpace (QuotientManifold ClosedSurface.group))

/-- The closed surface `H² / Γ` is not empty. -/
theorem nonempty_carrier_closedSurface : Nonempty closedSurface.carrier :=
  ⟨QuotientManifold.mk _ (upperHalfPlaneIsometryEquiv UpperHalfPlane.I)⟩

/-- The closed surface `H² / Γ` is not simply connected, as no closed hyperbolic surface is. -/
theorem not_simplyConnectedSpace_closedSurface :
    ¬ SimplyConnectedSpace (QuotientManifold ClosedSurface.group) := fun _ =>
  (isEmpty_of_simplyConnectedSpace (S := QuotientManifold ClosedSurface.group)).false
    closedSurface

/-- The marked hyperbolic surface `(M, f ∘ e)`, for a marked hyperbolic surface `(M, f)` and a
homotopy equivalence `e : S' → S`. -/
def precomp {S' : Type u} [TopologicalSpace S'] (m : MarkedSurface S)
    (e : ContinuousMap.HomotopyEquiv S' S) : MarkedSurface S' where
  carrier := m.carrier
  hyperbolic := m.hyperbolic
  marking := m.marking.comp e.toFun
  exists_homotopyInverse := by
    obtain ⟨g, hl, hr⟩ := m.exists_homotopyInverse
    exact ⟨e.invFun.comp g, (e.trans ⟨m.marking, g, hl, hr⟩).left_inv,
      (e.trans ⟨m.marking, g, hl, hr⟩).right_inv⟩

/-- The first projection `X × ℝ → X` is a homotopy equivalence, with the inverse `x ↦ (x, 0)`
and the homotopy `(x, t) ↦ (x, s t)`. -/
def prodRealHomotopyEquiv (X : Type*) [TopologicalSpace X] :
    ContinuousMap.HomotopyEquiv (X × ℝ) X where
  toFun := ContinuousMap.fst
  invFun := ⟨fun x => (x, 0), by fun_prop⟩
  left_inv := ⟨
    { toFun := fun p => (p.2.1, (p.1 : ℝ) * p.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun p => by simp
      map_one_left := fun p => by simp }⟩
  right_inv := ContinuousMap.Homotopic.refl _

/-- The closed hyperbolic surface `H² / Γ` marked by the space `H² / Γ × ℝ`, through the first
projection. -/
def closedSurfaceProdReal : MarkedSurface (QuotientManifold ClosedSurface.group × ℝ) :=
  closedSurface.precomp (prodRealHomotopyEquiv _)

/-- The empty surface, marked by an empty space. -/
def empty (S : Type u) [TopologicalSpace S] [IsEmpty S] : MarkedSurface S where
  carrier := PEmpty
  hyperbolic :=
    { atlas := univ
      exists_mem_atlas := fun x => x.elim
      compatible := fun _ _ _ _ x => x.elim
      maximal := fun _ _ => mem_univ _
      t2Space := inferInstance
      secondCountableTopology := inferInstance }
  marking := ⟨fun s => isEmptyElim s, continuous_of_discreteTopology⟩
  exists_homotopyInverse := ⟨⟨fun x => x.elim, continuous_of_discreteTopology⟩,
    (ContinuousMap.ext fun s => isEmptyElim s : _ = ContinuousMap.id S) ▸
      ContinuousMap.Homotopic.refl _,
    (ContinuousMap.ext fun x => x.elim : _ = ContinuousMap.id PEmpty) ▸
      ContinuousMap.Homotopic.refl _⟩

/-! ### The equivalence of marked hyperbolic surfaces -/

/-- A marked hyperbolic surface is equivalent to itself. -/
theorem isEquivalent_refl (m : MarkedSurface S) : m.IsEquivalent m :=
  ManifoldStructure.isMarkedIsometric_refl _ _

/-- The equivalence of marked hyperbolic surfaces is symmetric. -/
theorem IsEquivalent.symm {m m' : MarkedSurface S} (hmm : m.IsEquivalent m') :
    m'.IsEquivalent m :=
  ManifoldStructure.IsMarkedIsometric.symm hmm

/-- The equivalence of marked hyperbolic surfaces is transitive. -/
theorem IsEquivalent.trans {m m' m'' : MarkedSurface S} (h₁ : m.IsEquivalent m')
    (h₂ : m'.IsEquivalent m'') : m.IsEquivalent m'' :=
  ManifoldStructure.IsMarkedIsometric.trans h₁ h₂

/-- The composition of the markings with a homotopy equivalence `e : S' → S` keeps the
equivalence of marked hyperbolic surfaces. -/
theorem IsEquivalent.precomp {S' : Type u} [TopologicalSpace S'] {m m' : MarkedSurface S}
    (hmm : m.IsEquivalent m') (e : ContinuousMap.HomotopyEquiv S' S) :
    (m.precomp e).IsEquivalent (m'.precomp e) :=
  ManifoldStructure.IsMarkedIsometric.comp_right hmm e.toFun

/-- The composition of the marking with a homotopy equivalence and then with an inverse of it up
to homotopy gives back an equivalent marked surface. -/
theorem isEquivalent_precomp_precomp {S' : Type u} [TopologicalSpace S'] (m : MarkedSurface S)
    (e : ContinuousMap.HomotopyEquiv S' S) : ((m.precomp e).precomp e.symm).IsEquivalent m :=
  ManifoldStructure.isMarkedIsometric_of_homotopic _
    ((ContinuousMap.Homotopic.refl m.marking).comp e.right_inv)

/-- The marked hyperbolic surface `(M, f')`, for a marked hyperbolic surface `(M, f)` and a map
`f' : S → M` homotopic to the marking `f`. -/
def withMarking (m : MarkedSurface S) (f' : C(S, m.carrier)) (hf : f'.Homotopic m.marking) :
    MarkedSurface S where
  carrier := m.carrier
  hyperbolic := m.hyperbolic
  marking := f'
  exists_homotopyInverse := by
    obtain ⟨g, hl, hr⟩ := m.exists_homotopyInverse
    exact ⟨g, ((ContinuousMap.Homotopic.refl g).comp hf).trans hl,
      (hf.comp (ContinuousMap.Homotopic.refl g)).trans hr⟩

/-- The class of a marked hyperbolic surface only depends on the homotopy class of the marking:
two homotopic markings of one closed hyperbolic surface define equivalent marked surfaces. -/
theorem isEquivalent_withMarking (m : MarkedSurface S) (f' : C(S, m.carrier))
    (hf : f'.Homotopic m.marking) : (m.withMarking f' hf).IsEquivalent m :=
  ManifoldStructure.isMarkedIsometric_of_homotopic _ hf

end MarkedSurface

/-! ### Closed connected surfaces -/

/-- The space `H² / Γ` is a closed connected surface. -/
theorem isClosedConnectedSurface_closedSurface :
    IsClosedConnectedSurface (QuotientManifold ClosedSurface.group) :=
  ⟨MarkedSurface.isClosedManifold_closedSurface, MarkedSurface.connectedSpace_closedSurface⟩

/-- A space homeomorphic to a closed connected surface is a closed connected surface. -/
theorem IsClosedConnectedSurface.of_homeomorph {S S' : Type*} [TopologicalSpace S]
    [TopologicalSpace S'] (h : IsClosedConnectedSurface S) (e : S ≃ₜ S') :
    IsClosedConnectedSurface S' := by
  have := h.2
  exact ⟨h.1.of_homeomorph e, e.surjective.connectedSpace e.continuous⟩

/-- An empty space is not a closed connected surface: it is a closed surface, but not
connected. -/
theorem isClosedManifold_and_not_isClosedConnectedSurface_of_isEmpty (S : Type*)
    [TopologicalSpace S] [IsEmpty S] :
    TopManifold.IsClosedManifold 2 S ∧ ¬ IsClosedConnectedSurface S :=
  ⟨TopManifold.isClosedManifold_of_isEmpty, fun h =>
    (isEmpty_iff.1 ‹IsEmpty S›) (@Classical.arbitrary S h.2.toNonempty)⟩

/-- A space which is not compact, such as the hyperbolic plane, is not a closed connected
surface. -/
theorem not_isClosedConnectedSurface_of_noncompactSpace (S : Type*) [TopologicalSpace S]
    [NoncompactSpace S] : ¬ IsClosedConnectedSurface S := fun h =>
  TopManifold.not_isClosedManifold_of_noncompactSpace h.1

/-- The circle is compact and connected, and not a closed connected surface: its dimension
is 1. -/
theorem not_isClosedConnectedSurface_circle : ¬ IsClosedConnectedSurface Circle := fun h =>
  TopManifold.not_isClosedManifold_two_circle h.1

/-- The disjoint union of two copies of the closed surface `H² / Γ` is a closed surface which is
not connected. -/
theorem isClosedManifold_and_not_isClosedConnectedSurface_sum :
    TopManifold.IsClosedManifold 2
        (QuotientManifold ClosedSurface.group ⊕ QuotientManifold ClosedSurface.group) ∧
      ¬ IsClosedConnectedSurface
        (QuotientManifold ClosedSurface.group ⊕ QuotientManifold ClosedSurface.group) := by
  refine ⟨MarkedSurface.isClosedManifold_closedSurface.sum
    MarkedSurface.isClosedManifold_closedSurface, fun h => ?_⟩
  have := h.2
  obtain ⟨x⟩ := MarkedSurface.nonempty_carrier_closedSurface
  rcases isClopen_iff.1 (isClopen_range_inl (X := QuotientManifold ClosedSurface.group)
    (Y := QuotientManifold ClosedSurface.group)) with h0 | h1
  · exact (range_nonempty _).ne_empty h0
  · obtain ⟨y, hy⟩ := h1.symm ▸ mem_univ (Sum.inr x :
      QuotientManifold ClosedSurface.group ⊕ QuotientManifold ClosedSurface.group)
    exact Sum.inl_ne_inr hy

namespace TeichmullerSpace

variable {S : Type u} [TopologicalSpace S]

/-! ### The Teichmüller space -/

/-- The Teichmüller space of `S` is not empty exactly when `S` is a closed connected surface
which marks a closed hyperbolic surface. -/
theorem nonempty_iff : Nonempty (TeichmullerSpace S) ↔
    IsClosedConnectedSurface S ∧ Nonempty (MarkedSurface S) := by
  constructor
  · rintro ⟨t⟩
    obtain ⟨⟨m, hS⟩, -⟩ := Quot.exists_rep t
    exact ⟨hS, ⟨m⟩⟩
  · rintro ⟨hS, ⟨m⟩⟩
    exact ⟨mk hS m⟩

/-- Every point of the Teichmüller space of a closed connected surface `S` is the class of a
closed hyperbolic surface marked by `S`. -/
theorem exists_mk_eq (hS : IsClosedConnectedSurface S) (t : TeichmullerSpace S) :
    ∃ m : MarkedSurface S, mk hS m = t := by
  obtain ⟨⟨m, hm⟩, rfl⟩ := Quot.exists_rep t
  exact ⟨m, rfl⟩

/-- Two marked hyperbolic surfaces define the same point of the Teichmüller space exactly when
they are equivalent. -/
theorem mk_eq_mk_iff (hS : IsClosedConnectedSurface S) {m m' : MarkedSurface S} :
    mk hS m = mk hS m' ↔ m.IsEquivalent m' := by
  have he : Equivalence fun a b : {_m : MarkedSurface S // IsClosedConnectedSurface S} =>
      a.1.IsEquivalent b.1 :=
    ⟨fun a => MarkedSurface.isEquivalent_refl a.1, fun h => h.symm, fun h h' => h.trans h'⟩
  exact Quot.eq.trans he.eqvGen_iff

/-- The point of a marked hyperbolic surface only depends on the homotopy class of the
marking. -/
theorem mk_withMarking (hS : IsClosedConnectedSurface S) (m : MarkedSurface S)
    (f' : C(S, m.carrier)) (hf : f'.Homotopic m.marking) :
    mk hS (m.withMarking f' hf) = mk hS m :=
  (mk_eq_mk_iff hS).2 (m.isEquivalent_withMarking f' hf)

/-- The Teichmüller space of a simply connected space is empty: no closed hyperbolic surface is
simply connected. -/
theorem isEmpty_of_simplyConnectedSpace [SimplyConnectedSpace S] :
    IsEmpty (TeichmullerSpace S) := by
  refine not_nonempty_iff.1 fun h => ?_
  obtain ⟨m⟩ := (nonempty_iff.1 h).2
  exact MarkedSurface.isEmpty_of_simplyConnectedSpace.false m

/-- The Teichmüller space of the plane is empty. -/
theorem isEmpty_plane : IsEmpty (TeichmullerSpace (Space 2)) :=
  isEmpty_of_simplyConnectedSpace

/-- The Teichmüller space of a point is empty. -/
theorem isEmpty_punit : IsEmpty (TeichmullerSpace PUnit.{u + 1}) :=
  isEmpty_of_simplyConnectedSpace

/-- **The instance `(ℍ, id)`.**  The upper half-plane `ℍ` with its one-chart hyperbolic structure
is a hyperbolic surface, and the identity of `ℍ` is a homotopy equivalence; it is not closed, so
it is no marked hyperbolic surface and defines no point of a Teichmüller space: the upper
half-plane is not the space of a marked hyperbolic surface, and its Teichmüller space is
empty. -/
theorem isEmpty_upperHalfPlane :
    (∀ (S : Type) [TopologicalSpace S] (m : MarkedSurface S),
      IsEmpty (m.carrier ≃ₜ UpperHalfPlane)) ∧ IsEmpty (TeichmullerSpace UpperHalfPlane) := by
  have : SimplyConnectedSpace UpperHalfPlane :=
    upperHalfPlaneIsometryEquiv.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  exact ⟨fun S _ m => m.isEmpty_homeomorph_upperHalfPlane, isEmpty_of_simplyConnectedSpace⟩

/-- The Teichmüller space of an empty space is empty: the empty space is a closed surface and
marks the empty hyperbolic surface, but it is not connected. -/
theorem isEmpty_of_isEmpty [IsEmpty S] : IsEmpty (TeichmullerSpace S) :=
  not_nonempty_iff.1 fun h =>
    (isClosedManifold_and_not_isClosedConnectedSurface_of_isEmpty S).2 (nonempty_iff.1 h).1

/-- **The space `S` is asked to be a surface.**  The space `H² / Γ × ℝ` is homotopy equivalent
to the closed hyperbolic surface `H² / Γ` and marks it, by the first projection; it is not a
closed surface, and its Teichmüller space is empty. -/
theorem nonempty_markedSurface_and_isEmpty_prod_real :
    Nonempty (MarkedSurface (QuotientManifold ClosedSurface.group × ℝ)) ∧
      IsEmpty (TeichmullerSpace (QuotientManifold ClosedSurface.group × ℝ)) := by
  refine ⟨⟨MarkedSurface.closedSurfaceProdReal⟩, not_nonempty_iff.1 fun h => ?_⟩
  have : Nonempty (QuotientManifold ClosedSurface.group) :=
    MarkedSurface.nonempty_carrier_closedSurface
  exact not_isClosedConnectedSurface_of_noncompactSpace _ (nonempty_iff.1 h).1

/-- **A point of a Teichmüller space.**  The space `H² / Γ` is a closed connected surface, and
the class of the closed hyperbolic surface `H² / Γ` marked by the identity is a point of its
Teichmüller space. -/
theorem nonempty_closedSurface :
    Nonempty (TeichmullerSpace (QuotientManifold ClosedSurface.group)) :=
  ⟨mk isClosedConnectedSurface_closedSurface MarkedSurface.closedSurface⟩

/-- **The Teichmüller space depends only on the surface up to homeomorphism.**  A homeomorphism
`e : S' → S` defines a bijection of the Teichmüller space of `S` onto the Teichmüller space of
`S'`, which sends the class of `(M, f)` to the class of `(M, f ∘ e)`. -/
theorem exists_equiv_mk_precomp {S' : Type u} [TopologicalSpace S'] (e : S' ≃ₜ S) :
    ∃ F : TeichmullerSpace S ≃ TeichmullerSpace S',
      ∀ (hS : IsClosedConnectedSurface S) (hS' : IsClosedConnectedSurface S')
        (m : MarkedSurface S), F (mk hS m) = mk hS' (m.precomp e.toHomotopyEquiv) := by
  refine ⟨⟨Quot.map (fun a => ⟨a.1.precomp e.toHomotopyEquiv, a.2.of_homeomorph e.symm⟩)
      fun a b h => h.precomp e.toHomotopyEquiv,
    Quot.map (fun a => ⟨a.1.precomp e.symm.toHomotopyEquiv, a.2.of_homeomorph e⟩)
      fun a b h => h.precomp e.symm.toHomotopyEquiv, ?_, ?_⟩,
    fun hS hS' m => rfl⟩
  · rintro ⟨a⟩
    exact Quot.sound (a.1.isEquivalent_precomp_precomp e.toHomotopyEquiv)
  · rintro ⟨a⟩
    exact Quot.sound (a.1.isEquivalent_precomp_precomp e.symm.toHomotopyEquiv)

end TeichmullerSpace

end Hyperbolic

end
