/-
Making the collars of the two ends of a manifold with boundary disjoint.
-/
import Canon.Bordism.Unoriented.Basic
import Canon.Lemmas.Manifold.ShrunkCollar
import Canon.Lemmas.Bordism.CollarGerm

/-!
# Disjoint collars from any two collars of the ends

Two collars of complementary closed parts of the boundary of a manifold may run into each other
far from the boundary.  Cut down to a small height they are disjoint, so together they are a
collar of the whole boundary, and near the boundary nothing has changed.

## Main results

* `Unoriented.BordismB.exists_disjoint_range_shrunkCollar`: at a small height the shrunk collars
  are disjoint.
* `Supplements.exists_bordism_eq_shrunkCollar`: a compact manifold with two such collars is a
  bordism whose collars are the given ones, cut down to a small height.
* `Unoriented.BordismB.exists_eq_collars_near_boundary`: so its collars agree with the given ones
  near the boundary.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Unoriented

namespace BordismB

variable {m : ℕ} {M N : ClosedManifold m} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  {c : EuclideanHalfSpace 1 × M.carrier → X} {d : EuclideanHalfSpace 1 × N.carrier → X}

omit [ChartedSpace (EuclideanHalfSpace (m + 1)) X] in
/-- Two continuous collars whose feet are disjoint are disjoint once cut down to a small
height. -/
theorem exists_disjoint_range_shrunkCollar (hc : Continuous c) (hd : Continuous d)
    (h : ∀ x y, c (Manifold.halfLineMk 0, x) ≠ d (Manifold.halfLineMk 0, y)) :
    ∃ δ : ℝ, 0 < δ ∧
      Disjoint (range (Manifold.shrunkCollar c δ)) (range (Manifold.shrunkCollar d δ)) := by
  obtain ⟨U, V, hU, hV, hcU, hdV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_range (hc.comp (Continuous.prodMk_right (Manifold.halfLineMk 0))))
    (isCompact_range (hd.comp (Continuous.prodMk_right (Manifold.halfLineMk 0))))
    (Set.disjoint_left.2 (by rintro _ ⟨x, rfl⟩ ⟨y, hy⟩; exact h x y hy.symm))
  obtain ⟨a, ha, ha'⟩ := Manifold.exists_forall_halfLineCoord_lt_mem (hU.preimage hc)
    fun x => hcU ⟨x, rfl⟩
  obtain ⟨b, hb, hb'⟩ := Manifold.exists_forall_halfLineCoord_lt_mem (hV.preimage hd)
    fun y => hdV ⟨y, rfl⟩
  refine ⟨min a b, lt_min ha hb, hUV.mono ?_ ?_⟩
  · rintro _ ⟨p, rfl⟩
    obtain ⟨q, hq, hqp⟩ := Manifold.shrunkCollar_mem_image c (lt_min ha hb) p
    rw [← hqp]
    exact ha' q (lt_of_lt_of_le hq (min_le_left a b))
  · rintro _ ⟨p, rfl⟩
    obtain ⟨q, hq, hqp⟩ := Manifold.shrunkCollar_mem_image d (lt_min ha hb) p
    rw [← hqp]
    exact hb' q (lt_of_lt_of_le hq (min_le_right a b))

end BordismB

end Unoriented

open Unoriented Unoriented.BordismB

variable {m : ℕ} {M N : ClosedManifold m} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [CompactSpace X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
  {c : EuclideanHalfSpace 1 × M.carrier → X} {d : EuclideanHalfSpace 1 × N.carrier → X}

/-- A compact manifold whose boundary is the disjoint union of the feet of two collars, one of
`M` and one of `N`, which may meet elsewhere, is a bordism from `M` to `N` whose collars are the
given ones cut down to a common height. -/
theorem Supplements.exists_bordism_eq_shrunkCollar
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hci : Injective c)
    (hd : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ d) (hdi : Injective d)
    (h : ∀ x y, c (Manifold.halfLineMk 0, x) ≠ d (Manifold.halfLineMk 0, y))
    (hb : (𝓡∂ (m + 1)).boundary X =
      c '' {p | p.1.1 0 = 0} ∪ d '' {p | p.1.1 0 = 0}) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ W : BordismB M N, ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X,
      (∀ p, ψ (W.inCollar p) = Manifold.shrunkCollar c δ p) ∧
      ∀ p, ψ (W.outCollar p) = Manifold.shrunkCollar d δ p := by
  obtain ⟨δ, hδ, hdisj⟩ :=
    exists_disjoint_range_shrunkCollar hc.contMDiff.continuous hd.contMDiff.continuous h
  have hfeet : ∀ {K : Type} (f : EuclideanHalfSpace 1 × K → X),
      Manifold.shrunkCollar f δ '' {p | p.1.1 0 = 0} = f '' {p | p.1.1 0 = 0} := fun f =>
    Set.image_congr fun p hp => Manifold.shrunkCollar_of_lt hδ
      (lt_of_eq_of_lt (hp : p.1.1 0 = 0) (by positivity))
  let W : BordismB M N :=
    { carrier := X
      inCollar := Manifold.shrunkCollar c δ
      outCollar := Manifold.shrunkCollar d δ
      isLocalDiffeomorph_collar := Manifold.isLocalDiffeomorph_elimCollar
          (Manifold.isLocalDiffeomorph_shrunkCollar hc hδ)
          (Manifold.isLocalDiffeomorph_shrunkCollar hd hδ)
      injective_collar := Manifold.injective_elimCollar
          (Manifold.injective_shrunkCollar hci hδ)
          (Manifold.injective_shrunkCollar hdi hδ)
          hdisj
      boundary_eq_image_collar := Unoriented.BordismB.boundary_eq_elimCollar
          (by rw [hfeet, hfeet]; exact hb) }
  exact ⟨δ, hδ, W, Diffeomorph.refl _ X ∞, fun _ => rfl, fun _ => rfl⟩

/-- A compact manifold whose boundary is the disjoint union of the feet of two collars, one of
`M` and one of `N`, which may meet elsewhere, is a bordism from `M` to `N` with collars equal to
the given ones near the boundary. -/
theorem Unoriented.BordismB.exists_eq_collars_near_boundary
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hci : Injective c)
    (hd : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ d) (hdi : Injective d)
    (h : ∀ x y, c (Manifold.halfLineMk 0, x) ≠ d (Manifold.halfLineMk 0, y))
    (hb : (𝓡∂ (m + 1)).boundary X =
      c '' {p | p.1.1 0 = 0} ∪ d '' {p | p.1.1 0 = 0}) :
    ∃ W : BordismB M N, ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X, ∃ ε : ℝ, 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε → ψ (W.inCollar p) = c p) ∧
      ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε → ψ (W.outCollar p) = d p := by
  obtain ⟨δ, hδ, W, ψ, h1, h2⟩ :=
    Supplements.exists_bordism_eq_shrunkCollar hc hci hd hdi h hb
  exact ⟨W, ψ, δ / 4, by positivity,
    fun p hp => (h1 p).trans (Manifold.shrunkCollar_of_lt hδ hp),
    fun p hp => (h2 p).trans (Manifold.shrunkCollar_of_lt hδ hp)⟩
