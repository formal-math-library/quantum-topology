/-
Bordisms with the outgoing collar cut down.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Manifold.ShrunkCollar

/-!
# Cutting down the outgoing collar of a bordism

Cutting the outgoing collar of a bordism down to a given height (`Manifold.shrunkCollar`) changes
it away from the boundary only, and gives a bordism between the same manifolds.

## Main definitions

* `BordismB.shrinkOutCollar S hδ`: the bordism `S` with its outgoing collar cut down.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} {δ : ℝ}

/-- Cutting down a collar does not move its boundary points. -/
theorem shrunkCollar_halfLineMk_zero {F W : Type*} (c : EuclideanHalfSpace 1 × F → W) (hδ : 0 < δ)
    {p : EuclideanHalfSpace 1 × F} (hp : p.1.1 0 = 0) : Manifold.shrunkCollar c δ p = c p :=
  Manifold.shrunkCollar_of_lt hδ (by rw [hp]; linarith)

/-- The boundary points of a collar cut down are those of the collar. -/
theorem image_shrunkCollar_zero {F W : Type*} (c : EuclideanHalfSpace 1 × F → W) (hδ : 0 < δ) :
    Manifold.shrunkCollar c δ '' {p | p.1.1 0 = 0} = c '' {p | p.1.1 0 = 0} :=
  image_congr fun _ hp => shrunkCollar_halfLineMk_zero c hδ hp

/-- The range of a collar cut down lies in the range of the collar. -/
theorem range_shrunkCollar_subset {F W : Type*} (c : EuclideanHalfSpace 1 × F → W) (δ : ℝ) :
    range (Manifold.shrunkCollar c δ) ⊆ range c :=
  range_subset_iff.2 fun _ => mem_range_self _

/-- The bordism `S` with its outgoing collar cut down to the height `δ`. -/
def shrinkOutCollar (S : BordismB M N) (hδ : 0 < δ) : BordismB M N where
  carrier := S.carrier
  orientation := S.orientation
  inCollar := S.inCollar
  outCollar := Manifold.shrunkCollar S.outCollar δ
  isLocalDiffeomorph_inCollar := S.isLocalDiffeomorph_inCollar
  injective_inCollar := S.injective_inCollar
  preserves_inCollar := S.preserves_inCollar
  isLocalDiffeomorph_outCollar :=
    Manifold.isLocalDiffeomorph_shrunkCollar S.isLocalDiffeomorph_outCollar hδ
  injective_outCollar := Manifold.injective_shrunkCollar S.injective_outCollar hδ
  reverses_outCollar := S.reverses_outCollar.shrunkCollar S.isLocalDiffeomorph_outCollar hδ
  disjoint_range := S.disjoint_range.mono_right (range_shrunkCollar_subset _ _)
  boundary_eq := by
    rw [image_shrunkCollar_zero S.outCollar hδ]
    exact S.boundary_eq

end BordismB
