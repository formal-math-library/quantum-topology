/-
Sutured manifolds as copies of sides of functions on a manifold without boundary.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Sutured.Basic

/-!
# Copies of sutured sides

A height and a sign on an oriented manifold without boundary cut out the side where the height is
not negative, with the zeros of the sign on its edge as sutures.  A sutured manifold without tori
is a copy of that side when it is embedded onto it keeping the orientation, the sign being
proportional to the coordinate across the annuli and beyond their width on `R±`.  The side need
not be connected, so that the children of a cut form one copy.

## Main definitions

* `Sutured.SuturedManifold.IsSideCopy`
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Sutured.SuturedManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The map `e` exhibits the sutured manifold as a copy of the side `0 ≤ h` of the oriented
manifold `N` with the sign `s` on the edge. -/
structure IsSideCopy (γ : SuturedManifold o) (o₀ : Manifold.Orientation (𝓡 3) N) (h s : N → ℝ)
    (e : M → N) : Prop where
  /-- It is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ e
  /-- It is an immersion, also at the boundary. -/
  injective_mfderiv : ∀ x, Injective (mfderiv (𝓡∂ 3) (𝓡 3) e x)
  /-- It is an embedding. -/
  isEmbedding : Topology.IsEmbedding e
  /-- Its image is the side. -/
  range_eq : range e = {y | 0 ≤ h y}
  /-- The boundary goes to the edge. -/
  image_boundary : e '' (𝓡∂ 3).boundary M = {y | h y = 0}
  /-- It keeps the orientation in the interior. -/
  preservesAt : ∀ x, (𝓡∂ 3).IsInteriorPoint x → o.PreservesAt o₀ e x
  /-- There are no tori. -/
  tori_eq : γ.tori = ∅
  /-- The sign is proportional to the coordinate across the annuli and beyond their width on
  `R±`. -/
  exists_width : ∃ δ ∈ Ioc (0 : ℝ) 1,
    (∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1, s (e (γ.collar i (z, t))) = δ * t) ∧
      (∀ x ∈ γ.rPlus, δ ≤ s (e x)) ∧ ∀ x ∈ γ.rMinus, s (e x) ≤ -δ

variable {γ : SuturedManifold o} {o₀ : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} {e : M → N}

/-- The sign depends on its values on the edge only. -/
theorem IsSideCopy.congr_sign (hc : γ.IsSideCopy o₀ h s e) {s' : N → ℝ}
    (hs : ∀ y, h y = 0 → s' y = s y) : γ.IsSideCopy o₀ h s' e := by
  have hb : ∀ x ∈ (𝓡∂ 3).boundary M, s' (e x) = s (e x) := fun x hx =>
    hs _ (hc.image_boundary.subset (mem_image_of_mem e hx))
  obtain ⟨δ, hδ, hA, hP, hm⟩ := hc.exists_width
  exact { hc with
    exists_width := ⟨δ, hδ,
      fun i z t ht => (hb _ (γ.collar_subset i (mem_range_self _))).trans (hA i z t ht),
      fun x hx => (hP x hx).trans_eq
        (hb x (γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl hx))))).symm,
      fun x hx => (hb x (γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr hx))))).trans_le
        (hm x hx)⟩ }

end Sutured.SuturedManifold
