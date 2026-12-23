/-
Points and crossing circles in the first component of a standard surface.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Cancel.Pair
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.Split
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Cover
import Canon.Lemmas.Surface.SphereType

/-!
# The first component

Every point of a covered closed surface lies in the first component of a standard surface, and
two points of that component are in one component.  Circles crossing once cannot lie in a first
component without handles, which is a sphere.

## Main results

* `BordismPresentation.StandardPiece.exists_point_first`: a point in the first component.
* `BordismPresentation.StandardPiece.mem_connectedComponent_of_range_inFirst`: one component.
* `BordismPresentation.StandardPiece.not_crossOnce_inFirst`: no crossing in a sphere.
-/

open scoped Manifold ContDiff
open Set Topology CategoryTheory Bicategory BordismB

noncomputable section

namespace BordismPresentation.StandardPiece

open Generation Surgery

variable {M N P : ClosedOrientedManifold 1} [IsEmpty M.carrier] [IsEmpty N.carrier]
  [IsEmpty P.carrier] {S : BordismB M N} {S' : BordismB N P}

/-- Two points of a connected first surface are in one component. -/
theorem mem_connectedComponent_of_range_inFirst [PreconnectedSpace S.carrier]
    {y z : (toSurface (glue S S')).carrier} (hy : y ∈ range (inFirst S S'))
    (hz : z ∈ range (inFirst S S')) : y ∈ connectedComponent z :=
  (isPreconnected_range (inFirst S S').continuous).subset_connectedComponent hz hy

/-- A point in the component of one of the first surface is in it. -/
theorem mem_range_inFirst_of_mem_connectedComponent {y z : (toSurface (glue S S')).carrier}
    (hy : y ∈ connectedComponent z) (hz : z ∈ range (inFirst S S')) :
    y ∈ range (inFirst S S') :=
  (isClopen_range_inFirst S S').connectedComponent_subset hz hy

/-- **A first surface which is a sphere has no circles crossing once.** -/
theorem not_crossOnce_inFirst (hS : Surface.IsOfType S.carrier 0 0 0)
    {γ δ : C(Circle, (toSurface (glue S S')).carrier)} (hγ : IsEmbedding γ) (hδ : IsEmbedding δ)
    (hγ' : ∀ u, γ u ∈ range (inFirst S S')) (hδ' : ∀ u, δ u ∈ range (inFirst S S')) :
    ¬Surface.CrossOnce (range γ) (range δ) := fun h => by
  obtain ⟨γ₀, rfl⟩ := exists_lift_first hγ'
  obtain ⟨δ₀, rfl⟩ := exists_lift_first hδ'
  obtain ⟨e⟩ := hS.nonempty_homeomorph_sphere
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace (toSurface S).carrier :=
    ((surfaceEquiv S).toHomeomorph.symm.trans e).toHomotopyEquiv.simplyConnectedSpace
  let E : C(S.carrier, (toSurface S).carrier) := (surfaceEquiv S).toHomeomorph
  have hι : IsOpenEmbedding (inFirst S S' ∘ (surfaceEquiv S).symm) :=
    IsOpenEmbedding.comp ⟨isEmbedding_inFirst S S', (isClopen_range_inFirst S S').isOpen⟩
      (surfaceEquiv S).symm.toHomeomorph.isOpenEmbedding
  have hr : ∀ α : C(Circle, S.carrier),
      range ((inFirst S S').comp α) = (inFirst S S' ∘ (surfaceEquiv S).symm) '' range (E.comp α) :=
    fun α => by
      rw [← range_comp]
      exact congrArg range (funext fun u =>
        (congrArg (inFirst S S') ((surfaceEquiv S).symm_apply_apply (α u))).symm)
  rw [hr, hr] at h
  have hemb : ∀ α : C(Circle, S.carrier), IsEmbedding ((inFirst S S').comp α) →
      IsEmbedding (E.comp α) := fun α hα =>
    (surfaceEquiv S).toHomeomorph.isEmbedding.comp
      (IsEmbedding.of_comp α.continuous (inFirst S S').continuous hα)
  exact CrossingPair.not_crossOnce_of_simplyConnected (toSurface S).orientation (hemb _ hγ)
    (hemb _ hδ) (h.of_image hι)

variable {φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)}

/-- **Every point of a covered surface is in the first component of a standard surface.** -/
theorem exists_point_first (hconn : ∀ a, ConnectedSpace (componentValue φ₀ a).carrier)
    (hcover : ∀ L : ClosedOrientedManifold 2, ∃ (hs : List ℕ)
      (f : (standardSurface φ₀ hs).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier),
      (standardSurface φ₀ hs).orientation.Preserves L.orientation f)
    (L : ClosedOrientedManifold 2) (u : L.carrier) :
    ∃ (a : ℕ) (hs : List ℕ)
      (f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface φ₀ (a :: hs)).carrier),
      L.orientation.Preserves (standardSurface φ₀ (a :: hs)).orientation f ∧
      f u ∈ range (inFirst (componentValue φ₀ a) (closedValue φ₀ hs)) := by
  obtain ⟨a, hs, f, hf, w, hw⟩ : ∃ (a : ℕ) (hs : List ℕ)
      (f : (standardSurface φ₀ (a :: hs)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier),
      (standardSurface φ₀ (a :: hs)).orientation.Preserves L.orientation f ∧
      ∃ w, u ∈ connectedComponent (f (inFirst (componentValue φ₀ a) (closedValue φ₀ hs) w)) := by
    rcases exists_first_second φ₀ (fun a => (hconn a).toPreconnectedSpace) hcover L u u with
      ⟨a, hs, f, hf, h⟩ | ⟨a, b, hs, f, hf, h, -⟩
    · obtain ⟨w⟩ : Nonempty (componentValue φ₀ a).carrier :=
        (hconn a).toNonempty
      exact ⟨a, hs, f, hf, w, (h w).1⟩
    · obtain ⟨w⟩ : Nonempty (componentValue φ₀ a).carrier :=
        (hconn a).toNonempty
      exact ⟨a, b :: hs, f, hf, w, h w⟩
  refine ⟨a, hs, f.symm, preserves_symm f hf, mem_range_inFirst_of_mem_connectedComponent ?_
    ⟨w, rfl⟩⟩
  have h := f.symm.continuous.image_connectedComponent_subset _ ⟨u, hw, rfl⟩
  exact (congrArg connectedComponent (f.symm_apply_apply _)) ▸ h

end BordismPresentation.StandardPiece
