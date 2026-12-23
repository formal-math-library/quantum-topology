/-
Complete hyperbolic 3-manifolds whose volume is finite, and the set of their classes up to
isometry.
-/
import Canon.Hyperbolic.GeometricLimit
import Canon.Lemmas.Hyperbolic.IsometryLift
import Canon.Lemmas.Hyperbolic.Rigidity.ConjVolume

/-!
# Finite-volume hyperbolic 3-manifolds up to isometry

The complete hyperbolic 3-manifolds of finite volume, taken up to isometry, are the points of a
set `H`.

A complete hyperbolic 3-manifold is a topological space with a `Hyperbolic.CompleteStructure`,
which presents it as the orbit space of hyperbolic 3-space by a group of isometries. Its distance
function is `Hyperbolic.CompleteStructure.manifoldDist`, and two manifolds are isometric when a
bijection between them preserves the distance functions.

## Main definitions

* `Hyperbolic.FiniteVolumeManifold`: a complete hyperbolic 3-manifold of finite volume.
* `Hyperbolic.FiniteVolumeManifold.Isometric`: two such manifolds are isometric.
* `Hyperbolic.ManifoldSpace`: the set `H` of their isometry classes.

The geometric topology of `H` is in `Canon.Hyperbolic.GeometricTopology`, and the volume as a
function on `H` in `Canon.Hyperbolic.VolumeFunction`.
-/

open scoped ENNReal

namespace Hyperbolic

/-- A complete hyperbolic 3-manifold of finite volume: a topological space together with a
complete hyperbolic structure on it, which presents the space as the orbit space of hyperbolic
3-space by a group of isometries that acts freely and properly discontinuously, such that the
hyperbolic volume of the structure is finite.

See more: thurston-gt3m-notes p.130
Convention: dimension three, as in the chapter of the source; a complete hyperbolic manifold is a topological space, with its set of points in the lowest universe, together with an identification with the orbit space of hyperbolic 3-space by a group of isometries that acts freely and properly discontinuously and may reverse orientation. -/
structure FiniteVolumeManifold : Type 1 where
  /-- The set of the points of the manifold. -/
  Carrier : Type
  /-- The topology of the manifold. -/
  [topologicalSpace : TopologicalSpace Carrier]
  /-- The complete hyperbolic structure of the manifold. -/
  hyperbolicStructure : CompleteStructure Carrier
  /-- The hyperbolic volume of the manifold is finite. -/
  volume_lt_top : hyperbolicStructure.volume < ⊤

namespace FiniteVolumeManifold

/-- The topology of a complete hyperbolic 3-manifold of finite volume. -/
instance instTopologicalSpaceCarrier (M : FiniteVolumeManifold) : TopologicalSpace M.Carrier :=
  M.topologicalSpace

/-- The complete hyperbolic 3-manifolds `M` and `N` of finite volume are isometric: there is a
bijection from `M` to `N` that preserves distances, each manifold taken with the distance
function of its hyperbolic structure. -/
def Isometric (M N : FiniteVolumeManifold) : Prop :=
  ∃ e : M.Carrier ≃ N.Carrier, ∀ x y : M.Carrier,
    N.hyperbolicStructure.manifoldDist (e x) (e y) = M.hyperbolicStructure.manifoldDist x y

/-- Every manifold is isometric to itself. -/
theorem Isometric.refl (M : FiniteVolumeManifold) : M.Isometric M :=
  ⟨Equiv.refl _, fun _ _ => rfl⟩

/-- If `M` is isometric to `N`, then `N` is isometric to `M`. -/
theorem Isometric.symm {M N : FiniteVolumeManifold} (h : M.Isometric N) : N.Isometric M := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun x y => by rw [← he, e.apply_symm_apply, e.apply_symm_apply]⟩

/-- If `M` is isometric to `N` and `N` to `P`, then `M` is isometric to `P`. -/
theorem Isometric.trans {M N P : FiniteVolumeManifold} (h : M.Isometric N)
    (h' : N.Isometric P) : M.Isometric P := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', fun x y => (he' (e x) (e y)).trans (he x y)⟩

/-- Isometric manifolds have the same hyperbolic volume: an isometry is covered by an isometry of
hyperbolic 3-space, which conjugates the group of the one onto the group of the other, and a
conjugation of the group does not change the volume. -/
theorem Isometric.volume_eq {M N : FiniteVolumeManifold} (h : M.Isometric N) :
    M.hyperbolicStructure.volume = N.hyperbolicStructure.volume := by
  obtain ⟨e, he⟩ := h
  obtain ⟨g, hg⟩ := M.hyperbolicStructure.exists_isometryEquiv_proj_comp_eq
    N.hyperbolicStructure he e.surjective
  exact (CompleteStructure.volume_eq_of_Γ_eq_map_conj _ _ g
    (CompleteStructure.Γ_eq_map_conj_of_proj_comp_eq _ _ e.injective hg)).symm

/-- Isometry of complete hyperbolic 3-manifolds of finite volume, as an equivalence relation. -/
instance setoid : Setoid FiniteVolumeManifold :=
  ⟨Isometric, Isometric.refl, Isometric.symm, Isometric.trans⟩

end FiniteVolumeManifold

/-- The set `H` whose points are the complete hyperbolic 3-manifolds of finite volume, two of
them being the same point when they are isometric: the set of the classes of these manifolds for
the relation of being isometric. -/
def ManifoldSpace : Type 1 :=
  Quotient FiniteVolumeManifold.setoid

namespace ManifoldSpace

/-- The point of `H` given by the manifold `M`: its isometry class. -/
def mk (M : FiniteVolumeManifold) : ManifoldSpace :=
  Quotient.mk _ M

end ManifoldSpace

end Hyperbolic
