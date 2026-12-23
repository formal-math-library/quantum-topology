/-
An oriented bordism between bordisms with the segments of its two sides run through
reparametrisations.
-/
import Canon.Bordism.TwoBordism
import Canon.Bordism.Unoriented.Witnesses.SideSegments
import Canon.Lemmas.Bordism.TwoForget

/-!
# Other identifications of the sides, with orientations

Let `W` be an oriented bordism between bordisms `S` and `T` from `M` to `N`, and let `ℓ` and `κ`
be reparametrisations of the segment `[0, 1]`: maps given by smooth functions with positive
derivative which are the identity near both ends.  Running the collar of the side of `W` over `M`
through `ℓ` and the collar of the side over `N` through `κ` gives another oriented bordism from
`S` to `T` on the same oriented manifold, with the same source and target collars: only the
identifications of the two sides with the cylinders over `M` and `N` have changed.

## Main definitions

* `BordismB.TwoBordism.reparamSides W hℓ hκ`: the bordism `W` with the segments of its sides run
  through `ℓ` and `κ`.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}

/-- The oriented bordism `W` with the segments of its two sides run through reparametrisations
`ℓ` and `κ` of the segment `[0, 1]`, maps given by smooth functions with positive derivative
which are the identity near both ends: the new collar of the side over `M` sends `(t, (u, x))`
to `W.inCollar (t, (ℓ u, x))`, the new collar of the side over `N` sends `(t, (u, y))` to
`W.outCollar (t, (κ u, y))`; the manifold, its orientation and the collars of the source and of
the target are those of `W`. -/
def reparamSides (W : TwoBordism S T) {ℓ κ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
    (hℓ : ∃ (L : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ L ∧ (∀ u, 0 < deriv L u) ∧
      (∀ u, u ≤ δ → L u = u) ∧ (∀ u, 1 - δ ≤ u → L u = u) ∧ ∀ u, (ℓ u : ℝ) = L u)
    (hκ : ∃ (K : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ K ∧ (∀ u, 0 < deriv K u) ∧
      (∀ u, u ≤ δ → K u = u) ∧ (∀ u, 1 - δ ≤ u → K u = u) ∧ ∀ u, (κ u : ℝ) = K u) :
    TwoBordism S T where
  carrier := W.carrier
  orientation := W.orientation
  sourceCollar := W.sourceCollar
  targetCollar := W.targetCollar
  inCollar := fun q => W.inCollar (q.1, Unoriented.BordismB.cylinderMap M.forget ℓ q.2)
  outCollar := fun q => W.outCollar (q.1, Unoriented.BordismB.cylinderMap N.forget κ q.2)
  isLocalDiffeomorph_sourceCollar := W.isLocalDiffeomorph_sourceCollar
  injective_sourceCollar := W.injective_sourceCollar
  preserves_sourceCollar := W.preserves_sourceCollar
  isLocalDiffeomorph_targetCollar := W.isLocalDiffeomorph_targetCollar
  injective_targetCollar := W.injective_targetCollar
  reverses_targetCollar := W.reverses_targetCollar
  isLocalDiffeomorph_inCollar := (W.forget.reparamSides hℓ hκ).isLocalDiffeomorph_inCollar
  injective_inCollar := (W.forget.reparamSides hℓ hκ).injective_inCollar
  isLocalDiffeomorph_outCollar := (W.forget.reparamSides hℓ hκ).isLocalDiffeomorph_outCollar
  injective_outCollar := (W.forget.reparamSides hℓ hκ).injective_outCollar
  disjoint_range_sourceCollar_targetCollar := W.disjoint_range_sourceCollar_targetCollar
  disjoint_range_inCollar_outCollar :=
    (W.forget.reparamSides hℓ hκ).disjoint_range_inCollar_outCollar
  exists_sourceCollar_inCollar := (W.forget.reparamSides hℓ hκ).exists_sourceCollar_inCollar
  exists_sourceCollar_outCollar := (W.forget.reparamSides hℓ hκ).exists_sourceCollar_outCollar
  exists_targetCollar_inCollar := (W.forget.reparamSides hℓ hκ).exists_targetCollar_inCollar
  exists_targetCollar_outCollar := (W.forget.reparamSides hℓ hκ).exists_targetCollar_outCollar
  boundary_eq := (W.forget.reparamSides hℓ hκ).boundary_eq

end TwoBordism

end BordismB
