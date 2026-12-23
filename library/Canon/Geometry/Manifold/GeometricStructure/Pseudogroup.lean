/-
Geometric structures with a real vector space as model (piecewise linear, affine, Euclidean,
elliptic), together with the tori that Smillie glues from a quadrilateral.
-/
import Canon.Geometry.Manifold.GeometricStructure.Basic
import Canon.Topology.Plane.JordanCurve
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.StructureGroupoid
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Examples of gluing maps

This file collects the examples with which Thurston introduces manifolds glued from pieces of a
model.  The gluing maps are, in turn, local piecewise linear homeomorphisms, affine maps,
isometries of Euclidean space and orthogonal maps of the sphere.  The last example is John
Smillie's: affine tori obtained from a quadrilateral.

## Main definitions

* `piecewiseLinearGroupoid V`: the structure groupoid of local piecewise linear homeomorphisms
  of `V`, built from `piecewiseLinearPregroupoid V`.
* `AffineStructure V N`, `EuclideanStructure V N`, `EllipticStructure V N`: atlases on `N` whose
  charts have open image in the model.  The transition maps come from affine automorphisms of `V`,
  from isometries of `V`, and from linear isometries acting on the unit sphere of `V`.
* `GXStructure.IsComplete`, `GXStructure.IsCompleteAt`: there is a developing map that is a
  covering map.
* `IsSimpleQuadrilateral P`, `quadrilateralRegion P`: plane quadrilaterals whose boundary is
  simple, and the closed region inside such a boundary.
* `SmillieTorus P`: the quotient of that region in which opposite edges are matched, end to end,
  by orientation-preserving similarities.

Each structure uses the evident action by evaluation.  These actions are instances only within
this file; another file can enable them through `attribute [local instance]`.
-/

open Filter Set Topology

/-! ### Piecewise linear maps -/

section PiecewiseLinear

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The set where every member of a given finite set of affine functions is non-negative. -/
def affinePolyhedron (F : Finset (V →ᵃ[ℝ] ℝ)) : Set V :=
  {q | ∀ l ∈ F, 0 ≤ l q}

/-- A point is in the polyhedron exactly when all the defining functions are non-negative there. -/
theorem mem_affinePolyhedron {F : Finset (V →ᵃ[ℝ] ℝ)} {q : V} :
    q ∈ affinePolyhedron F ↔ ∀ l ∈ F, 0 ≤ l q := Iff.rfl

variable [TopologicalSpace V]

/-- Piecewise affinity of `h` on `A` near `p`: finitely many polyhedra cover a neighbourhood of
`p`, and each comes with an affine map that agrees with `h` at those points of `A` in the
polyhedron that are close to `p`. -/
def IsPiecewiseAffineAt (h : V → V) (A : Set V) (p : V) : Prop :=
  ∃ K : Finset (Finset (V →ᵃ[ℝ] ℝ) × (V →ᵃ[ℝ] V)),
    (∀ᶠ q in 𝓝 p, ∃ c ∈ K, q ∈ affinePolyhedron c.1) ∧
      ∀ c ∈ K, ∀ᶠ q in 𝓝 p, q ∈ A ∩ affinePolyhedron c.1 → h q = c.2 q

/-- If `h` is affine on `A`, a single piece (the whole space) shows that it is piecewise affine
near any point. -/
theorem isPiecewiseAffineAt_of_eqOn {h : V → V} {A : Set V} (L : V →ᵃ[ℝ] V)
    (hL : EqOn h L A) (p : V) : IsPiecewiseAffineAt h A p := by
  refine ⟨{(∅, L)}, Eventually.of_forall fun q => ⟨(∅, L), by simp, ?_⟩, ?_⟩
  · simp [mem_affinePolyhedron]
  · intro c hc
    obtain rfl := Finset.mem_singleton.1 hc
    exact Eventually.of_forall fun _ hq => hL hq.1

/-- One may shrink the set, and replace the map by another with the same values on the smaller
set, without losing piecewise affinity. -/
theorem IsPiecewiseAffineAt.mono {f k : V → V} {A B : Set V} {x : V}
    (hh : IsPiecewiseAffineAt f A x) (hBA : B ⊆ A) (hkh : EqOn k f B) :
    IsPiecewiseAffineAt k B x := by
  obtain ⟨K, hcov, haff⟩ := hh
  exact ⟨K, hcov, fun c hc => (haff c hc).mono fun q hq hqB =>
    (hkh hqB.1).trans (hq ⟨hBA hqB.1, hqB.2⟩)⟩

/-- Piecewise affine maps compose.  The pieces of the composite are the pieces of the first map,
each subdivided by pulling back the pieces of the second. -/
theorem IsPiecewiseAffineAt.comp {f g : V → V} {A B : Set V} {x : V}
    (hk : IsPiecewiseAffineAt g B (f x)) (hh : IsPiecewiseAffineAt f A x)
    (hcont : ContinuousAt f x) (hA : A ∈ 𝓝 x) :
    IsPiecewiseAffineAt (g ∘ f) (A ∩ f ⁻¹' B) x := by
  classical
  obtain ⟨K, hKcov, hKaff⟩ := hh
  obtain ⟨L, hLcov, hLaff⟩ := hk
  -- Adding pulled-back inequalities to a polyhedron imposes a condition on the image point.
  have mem_pull : ∀ (F F' : Finset (V →ᵃ[ℝ] ℝ)) (a : V →ᵃ[ℝ] V) (q : V),
      q ∈ affinePolyhedron (F ∪ (F'.image fun l => l.comp a)) ↔
        q ∈ affinePolyhedron F ∧ a q ∈ affinePolyhedron F' := by
    intro F F' a q
    refine ⟨fun hq => ⟨fun l hl => hq l (Finset.mem_union_left _ hl), fun l hl =>
      hq (l.comp a) (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, hl, rfl⟩))⟩,
      fun hq => mem_affinePolyhedron.2 fun l hl => ?_⟩
    rcases Finset.mem_union.1 hl with hF | hF'
    · exact hq.1 l hF
    · rcases Finset.mem_image.1 hF' with ⟨m, hm, rfl⟩
      exact hq.2 m hm
  have hKall : ∀ᶠ q in 𝓝 x, ∀ c ∈ K, q ∈ A ∩ affinePolyhedron c.1 → f q = c.2 q :=
    (eventually_all_finset K).2 hKaff
  refine ⟨(K ×ˢ L).image fun s =>
    (s.1.1 ∪ (s.2.1.image fun l => l.comp s.1.2), s.2.2.comp s.1.2), ?_, ?_⟩
  · filter_upwards [hA, hKall, hKcov, hcont.eventually hLcov]
      with q hqA hq ⟨c, hc, hqc⟩ ⟨d, hd, hqd⟩
    have himage : c.2 q ∈ affinePolyhedron d.1 := by
      rw [← hq c hc ⟨hqA, hqc⟩]
      exact hqd
    exact ⟨_, Finset.mem_image.2 ⟨(c, d), Finset.mem_product.2 ⟨hc, hd⟩, rfl⟩,
      (mem_pull c.1 d.1 c.2 q).2 ⟨hqc, himage⟩⟩
  · intro e he
    obtain ⟨⟨c, d⟩, hcd, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨hc, hd⟩ := Finset.mem_product.1 hcd
    filter_upwards [hKaff c hc, hcont.eventually (hLaff d hd)] with q hqc hqd hq
    obtain ⟨hq₁, hq₂⟩ := (mem_pull c.1 d.1 c.2 q).1 hq.2
    have hstep : f q = c.2 q := hqc ⟨hq.1.1, hq₁⟩
    have himage : f q ∈ affinePolyhedron d.1 := by
      rw [hstep]
      exact hq₂
    have hboth : g (f q) = d.2 (c.2 q) :=
      calc g (f q) = d.2 (f q) := hqd ⟨hq.1.2, himage⟩
        _ = d.2 (c.2 q) := by rw [hstep]
    exact hboth

variable (V)

/-- Piecewise linear maps of the real vector space `V`, as a pregroupoid.  The condition on a map
and a set is continuity on the set and piecewise affinity near every point of it. -/
def piecewiseLinearPregroupoid : Pregroupoid V where
  property h A := ContinuousOn h A ∧ ∀ p ∈ A, IsPiecewiseAffineAt h A p
  comp hh hk hA _ _ := by
    refine ⟨hk.1.comp (hh.1.mono inter_subset_left) fun _ hq => hq.2, fun p hp => ?_⟩
    have hnear := hA.mem_nhds hp.1
    exact (hk.2 _ hp.2).comp (hh.2 p hp.1) (hh.1.continuousAt hnear) hnear
  id_mem := by
    refine ⟨continuousOn_id, fun p _ => ?_⟩
    exact isPiecewiseAffineAt_of_eqOn (AffineMap.id ℝ V) (fun _ _ => rfl) p
  locality hA hloc := by
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨O, hO, hpO, hcont, -⟩ := hloc p hp
      exact (hcont.continuousAt ((hA.inter hO).mem_nhds ⟨hp, hpO⟩)).continuousWithinAt
    · obtain ⟨O, hO, hpO, -, haff⟩ := hloc p hp
      obtain ⟨K, hcov, hK⟩ := haff p ⟨hp, hpO⟩
      refine ⟨K, hcov, fun c hc => ?_⟩
      filter_upwards [hO.mem_nhds hpO, hK c hc] with q hqO hq hqA
      exact hq ⟨⟨hqA.1, hqO⟩, hqA.2⟩
  congr _ hkh hh := by
    refine ⟨hh.1.congr hkh, fun p hp => ?_⟩
    exact (hh.2 p hp).mono Subset.rfl hkh

/-- The structure groupoid on `V` whose members are the homeomorphisms between open subsets that
are piecewise linear in both directions. -/
def piecewiseLinearGroupoid : StructureGroupoid V :=
  (piecewiseLinearPregroupoid V).groupoid

/-- Restricting a local piecewise linear homeomorphism to an open set gives another one. -/
instance piecewiseLinearGroupoid.closedUnderRestriction : ClosedUnderRestriction
    (piecewiseLinearGroupoid V) where
  closedUnderRestriction {χ} hχ O _ := by
    obtain ⟨⟨hcont, haff⟩, ⟨hcont', haff'⟩⟩ := mem_groupoid_of_pregroupoid.1 hχ
    have hdom : (χ.restr O).source ⊆ χ.source := by
      rw [χ.restr_source]
      exact inter_subset_left
    have hran : (χ.restr O).target ⊆ χ.target := by
      rw [χ.restr_target]
      exact inter_subset_left
    refine mem_groupoid_of_pregroupoid.2 ⟨⟨?_, fun p hp => ?_⟩, ⟨?_, fun p hp => ?_⟩⟩
    · exact (hcont.mono hdom).congr fun _ _ => rfl
    · exact (haff p (hdom hp)).mono hdom fun _ _ => rfl
    · exact (hcont'.mono hran).congr fun _ _ => rfl
    · exact (haff' p (hran hp)).mono hran fun _ _ => rfl

end PiecewiseLinear

/-! ### Affine, Euclidean and elliptic structures -/

/-- The action of the group of affine automorphisms on the affine space, by evaluation. -/
@[instance_reducible]
def AffineEquiv.applyMulAction {R W Q : Type*} [Ring R] [AddCommGroup W] [Module R W]
    [AddTorsor W Q] : MulAction (Q ≃ᵃ[R] Q) Q where
  smul a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The action of the isometry group of a space on that space, by evaluation. -/
@[instance_reducible]
def IsometryEquiv.applyMulAction {Y : Type*} [PseudoEMetricSpace Y] :
    MulAction (Y ≃ᵢ Y) Y where
  smul a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The action of the linear isometries of a normed space on a sphere centred at the origin, by
evaluation; the sphere is preserved because norms are. -/
@[instance_reducible]
def LinearIsometryEquiv.sphereMulAction {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ℝ) : MulAction (W ≃ₗᵢ[ℝ] W) (Metric.sphere (0 : W) ρ) where
  smul a q := ⟨a q, mem_sphere_zero_iff_norm.2 <|
    (a.norm_map q).trans (mem_sphere_zero_iff_norm.1 q.2)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] AffineEquiv.applyMulAction
attribute [local instance] IsometryEquiv.applyMulAction
attribute [local instance] LinearIsometryEquiv.sphereMulAction

section Models

variable (V N : Type*) [TopologicalSpace N]

/-- An affine structure on `N` with model `V`: an atlas of charts with open image in `V`, in which
every change of coordinates agrees locally with an affine automorphism. -/
structure AffineStructure [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    extends GXStructure (V ≃ᵃ[ℝ] V) V N where
  /-- Every chart has open image. -/
  isOpen_target : ∀ χ ∈ atlas, IsOpen χ.target

/-- A Euclidean (also called flat) structure on `N` with model the inner product space `V`: an
atlas of charts with open image in `V`, in which every change of coordinates agrees locally with
an isometry. -/
structure EuclideanStructure [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    extends GXStructure (V ≃ᵢ V) V N where
  /-- Every chart has open image. -/
  isOpen_target : ∀ χ ∈ atlas, IsOpen χ.target

/-- An elliptic structure on `N`: an atlas of charts with open image in the unit sphere of `V`, in
which every change of coordinates is locally the restriction of a linear isometry of `V`.  When
`V = ℝⁿ⁺¹` this is the action of `O(n + 1)` on `Sⁿ`. -/
structure EllipticStructure [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    extends GXStructure (V ≃ₗᵢ[ℝ] V) (Metric.sphere (0 : V) 1) N where
  /-- Every chart has open image. -/
  isOpen_target : ∀ χ ∈ atlas, IsOpen χ.target

end Models

namespace GXStructure

variable {H Y N Z : Type*} [Group H] [MulAction H Y]
  [TopologicalSpace Y] [TopologicalSpace N] [TopologicalSpace Z]

/-- Completeness of `𝒮` over `q : Z → N`: some developing map defined on `Z` covers the model. -/
def IsComplete (𝒮 : GXStructure H Y N) (q : Z → N) : Prop :=
  ∃ D : Z → Y, IsCoveringMap D ∧ 𝒮.IsDevelopingMap q D

/-- Completeness of `𝒮` at a base point `b`: completeness over the projection of the universal
cover based at `b`. -/
def IsCompleteAt (𝒮 : GXStructure H Y N) (b : N) : Prop :=
  𝒮.IsComplete (UniversalCover.proj (X := N) (x₀ := b))

end GXStructure

/-! ### Smillie's gluing of a quadrilateral -/

/-- The union of the four edges of the quadrilateral whose vertices, in cyclic order, are `P 0`,
`P 1`, `P 2`, `P 3`. -/
def quadrilateralBoundary (P : Fin 4 → ℂ) : Set ℂ :=
  ⋃ j : Fin 4, segment ℝ (P j) (P (j + 1))

/-- The closed region of a quadrilateral, consisting of the boundary and everything inside it. -/
def quadrilateralRegion (P : Fin 4 → ℂ) : Set ℂ :=
  quadrilateralBoundary P ∪ Schoenflies.ins (quadrilateralBoundary P)

/-- The similarity of the plane that preserves orientation and sends `p` to `r` and `q` to `s`. -/
noncomputable def segmentSimilarity (p q r s x : ℂ) : ℂ :=
  r + (s - r) / (q - p) * (x - p)

/-- The identifications made by Smillie.  Orientation-preserving similarities carry the edge from
`P 0` to `P 1` onto the edge from `P 3` to `P 2`, and the edge from `P 0` to `P 3` onto the edge
from `P 1` to `P 2`; every point of the first edge is glued to its image. -/
def smillieGluing (P : Fin 4 → ℂ) (x y : ℂ) : Prop :=
  (x ∈ segment ℝ (P 0) (P 1) ∧ y = segmentSimilarity (P 0) (P 1) (P 3) (P 2) x) ∨
    (x ∈ segment ℝ (P 0) (P 3) ∧ y = segmentSimilarity (P 0) (P 3) (P 1) (P 2) x)

/-- The torus of Smillie: the quotient of the quadrilateral's region by the gluing of opposite
edges. -/
abbrev SmillieTorus (P : Fin 4 → ℂ) : Type :=
  Quot fun x y : quadrilateralRegion P => smillieGluing P x y

/-- Simplicity of a quadrilateral: no two vertices coincide, neighbouring edges share just the
vertex between them, and opposite edges do not meet. -/
def IsSimpleQuadrilateral (P : Fin 4 → ℂ) : Prop :=
  Function.Injective P ∧
    (∀ j : Fin 4,
      segment ℝ (P j) (P (j + 1)) ∩ segment ℝ (P (j + 1)) (P (j + 2)) = {P (j + 1)}) ∧
    ∀ j : Fin 4, Disjoint (segment ℝ (P j) (P (j + 1))) (segment ℝ (P (j + 2)) (P (j + 3)))
