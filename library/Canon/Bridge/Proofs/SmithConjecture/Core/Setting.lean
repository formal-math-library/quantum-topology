/-
Polyhedral 3-manifolds with a linear symmetry of prime order, and invariant surfaces in them.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.Subdivision
import Canon.Other.Proofs.Lemmas.Manifold.PL.LevelEuler

/-!
# Periodic polyhedra and their surfaces

The setting of the topological step of the Smith conjecture: a simply connected closed polyhedral
3-manifold in a vector space, carried into itself by a linear map of prime order `p` which
permutes the faces. The vertices have ranks that the map keeps and that differ on each face, so
that a face is fixed pointwise as soon as it is carried to itself, and the fixed points, the axis,
fill faces. These have at most two vertices.

An invariant surface is a compact open piece of the zero level of invariant values at the
vertices of such a complex on the same space, none of them zero. It need not be connected.

## Main definitions

* `SmithConjecture.axis`: the fixed points in a set.
* `SmithConjecture.IsPeriodicPolyhedron`: the setting.
* `SmithConjecture.IsInvariantSurface`: an invariant surface.
* `SmithConjecture.IsInjectiveOffAxis`: loops of the surface off the axis that are null-homotopic
  off the axis are null-homotopic in the surface.

## Main results

* `SmithConjecture.IsPeriodicPolyhedron.exists_invariant_subdivision`: symmetric subdivisions in
  which given affine functions have constant signs and given unions of simplices are full.
-/

open Set Function Topology Geometry

namespace SmithConjecture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The fixed points of a map in a set. -/
def axis (X : Set E) (g : E → E) : Set E := {x | x ∈ X ∧ g x = x}

open Classical in
/-- A simply connected closed polyhedral 3-manifold with a linear symmetry of prime order. -/
structure IsPeriodicPolyhedron (K : SimplicialComplex ℝ E) (g : E ≃L[ℝ] E) (p : ℕ) : Prop where
  prime : p.Prime
  iterate_eq : ∀ x, g^[p] x = x
  finite : K.faces.Finite
  manifold : Canon.IsPLManifoldSet 3 K.space
  boundary_eq : Canon.plBoundary 3 K.space = ∅
  simplyConnected : SimplyConnectedSpace K.space
  image_mem : ∀ s ∈ K.faces, s.image g ∈ K.faces
  exists_rank : ∃ r : E → ℕ, (∀ v, {v} ∈ K.faces → r (g v) = r v) ∧
    ∀ s ∈ K.faces, InjOn r (s : Set E)
  card_fixed : ∀ s ∈ K.faces, (∀ v ∈ s, g v = v) → s.card ≤ 2

/-- A compact open piece `S` of the level zero of the invariant values `P` at the
vertices of the periodic polyhedron `K`, itself carried onto itself by the symmetry. -/
structure IsInvariantSurface (K : SimplicialComplex ℝ E) (g : E ≃L[ℝ] E) (p : ℕ) (P : E → ℝ)
    (S : Set E) : Prop where
  polyhedron : IsPeriodicPolyhedron K g p
  map_eq : ∀ v, {v} ∈ K.faces → P (g v) = P v
  ne_zero : ∀ s ∈ K.faces, ∀ v ∈ s, P v ≠ 0
  exists_isOpen : ∃ U, IsOpen U ∧ S = U ∩ {y | y ∈ K.space ∧ Canon.vertexMap K P y = 0}
  isCompact : IsCompact S
  image_eq : g '' S = S

/-- A loop of `S` off the axis of `g` in `X` that is null-homotopic in `X` off the axis is
null-homotopic in `S`. Nothing is asked inside `S` off the axis. -/
def IsInjectiveOffAxis (X : Set E) (g : E → E) (S : Set E) : Prop :=
  ∀ (hS : S \ axis X g ⊆ X \ axis X g) (x : ↥(S \ axis X g)),
    (FundamentalGroup.map (⟨Set.inclusion hS, continuous_inclusion hS⟩ :
      C(↥(S \ axis X g), ↥(X \ axis X g))) x).ker ≤
    (FundamentalGroup.map (⟨Set.inclusion sdiff_subset, continuous_inclusion sdiff_subset⟩ :
      C(↥(S \ axis X g), S)) x).ker

namespace IsPeriodicPolyhedron

variable {K : SimplicialComplex ℝ E} {g : E ≃L[ℝ] E} {p : ℕ}

/-- The symmetry keeps the space. -/
theorem mapsTo (h : IsPeriodicPolyhedron K g p) : MapsTo g K.space K.space := by
  classical
  intro z hz
  obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.1 hz
  refine K.convexHull_subset_space (h.image_mem s hs) ?_
  rw [Finset.coe_image]
  exact ((g.toLinearEquiv : E →ₗ[ℝ] E).image_convexHull (s : Set E)).subset
    (mem_image_of_mem _ hzs)

/-- A face carried to itself is fixed pointwise. -/
theorem apply_eq_of_mem (h : IsPeriodicPolyhedron K g p) {s : Finset E} (hs : s ∈ K.faces) {v : E}
    (hv : v ∈ s) (hgv : g v ∈ s) : g v = v := by
  obtain ⟨r, hr, hinj⟩ := h.exists_rank
  exact hinj s hs hgv hv (hr v (K.down_closed hs (Finset.singleton_subset_iff.2 hv) (by simp)))

/-- The powers of the symmetry are periodic. -/
theorem iterate_mul (h : IsPeriodicPolyhedron K g p) (k : ℕ) (x : E) : g^[p * k] x = x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, iterate_add_apply, h.iterate_eq, ih]

open Canon in
/-- **Symmetric subdivisions**: a periodic polyhedron has a periodic subdivision on whose open
faces given affine functions have constant signs and in which the unions of given simplices are
full subcomplexes. -/
theorem exists_invariant_subdivision [FiniteDimensional ℝ E] (h : IsPeriodicPolyhedron K g p)
    (Φ : Finset (E →ᴬ[ℝ] ℝ)) {S : Set (Finset E)} (hS : S.Finite) :
    ∃ K' : SimplicialComplex ℝ E, IsPeriodicPolyhedron K' g p ∧ IsSubdivision K' K ∧
      (∀ s ∈ K'.faces, ∀ φ ∈ Φ, ∀ x ∈ openFace s, ∀ y ∈ openFace s,
        SignType.sign (φ x) = SignType.sign (φ y)) ∧
      ∀ T ⊆ S, ∀ s ∈ K'.faces,
        (↑s ⊆ ⋃ t ∈ T, convexHull ℝ (t : Set E) ∨
          (openFace s ∩ ⋃ t ∈ T, convexHull ℝ (t : Set E)).Nonempty) →
        convexHull ℝ (s : Set E) ⊆ ⋃ t ∈ T, convexHull ℝ (t : Set E) := by
  classical
  obtain ⟨K', hfin, hsd, himg, hrank, hsign, hfull, -⟩ :=
    exists_symmetric_subdivision h.finite h.prime.pos h.iterate_eq h.mapsTo Φ hS one_pos
  refine ⟨K', ⟨h.prime, h.iterate_eq, hfin, by rw [hsd.space_eq]; exact h.manifold,
    by rw [hsd.space_eq]; exact h.boundary_eq, by rw [hsd.space_eq]; exact h.simplyConnected,
    himg, hrank, fun s hs hv ↦ ?_⟩, hsd, hsign, hfull⟩
  have hu : ∃ u ∈ K.faces, (s : Set E) ⊆ convexHull ℝ (u : Set E) ∧ ∀ a ∈ u, g a = a := by
    obtain ⟨y, hy⟩ := openFace_nonempty (K'.nonempty_of_mem_faces hs)
    obtain ⟨u, hu, hsu⟩ := hsd.exists_openFace_subset hs
    refine ⟨u, hu, fun v hv ↦ convexHull_subset_of_openFace_subset hsu
      (subset_convexHull ℝ _ hv), fun a ha ↦ ?_⟩
    -- the open face of `u` holds a fixed point, so it is carried to itself
    have hgy : g y = y := by
      obtain ⟨w, -, -, rfl⟩ := hy
      rw [map_sum]
      exact Finset.sum_congr rfl fun v hv' ↦ by rw [map_smul, hv v hv']
    have hgu : g y ∈ openFace (u.image g) := by
      obtain ⟨w, hw, hw₁, hwy⟩ := hsu hy
      refine ⟨fun b ↦ w (g.symm b), fun b hb ↦ ?_, ?_, ?_⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
        simpa using hw a ha
      · rw [Finset.sum_image g.injective.injOn]
        simpa using hw₁
      · rw [Finset.sum_image g.injective.injOn, ← hwy, map_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by simp
    rw [hgy] at hgu
    have he := face_eq_of_mem_openFace hu (h.image_mem u hu) (hsu hy) hgu
    exact h.apply_eq_of_mem hu ha (he ▸ Finset.mem_image_of_mem g ha)
  obtain ⟨u, hu, hsu, hu'⟩ := hu
  refine le_trans ?_ (h.card_fixed u hu hu')
  by_contra hlt
  have := (K'.indep hs).card_le_card_of_subset_affineSpan
    (hsu.trans (convexHull_subset_affineSpan _))
  omega

end IsPeriodicPolyhedron

end SmithConjecture
