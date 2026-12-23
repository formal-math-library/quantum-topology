/-
Forgetting the orientation of a bordism between bordisms.
-/
import Canon.Bordism.TwoBordism
import Canon.Bordism.Unoriented.TwoBordism
import Canon.Bordism.Unoriented.Forget

/-!
# Forgetting the orientation of a bordism between bordisms

An oriented bordism between oriented bordisms has an underlying bordism between bordisms: the
same manifold with the same four collars.  Statements about the collars and the faces which do
not mention orientations can so be proved once, for `Unoriented.BordismB.TwoBordism`.

## Main definitions

* `BordismB.TwoBordism.forget W`: the bordism between bordisms under `W`.

## Main results

* `BordismB.TwoBordism.Equiv.forget`: equivalent oriented bordisms between bordisms lie over
  equivalent bordisms between bordisms.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}

/-- The bordism between bordisms under an oriented one: the same manifold with the same four
collars, the orientation and the two conditions on the collars which mention it being
dropped. -/
def forget (W : TwoBordism S T) : Unoriented.BordismB.TwoBordism S.forget T.forget where
  carrier := W.carrier
  sourceCollar := W.sourceCollar
  targetCollar := W.targetCollar
  inCollar := W.inCollar
  outCollar := W.outCollar
  isLocalDiffeomorph_sourceCollar := W.isLocalDiffeomorph_sourceCollar
  injective_sourceCollar := W.injective_sourceCollar
  isLocalDiffeomorph_targetCollar := W.isLocalDiffeomorph_targetCollar
  injective_targetCollar := W.injective_targetCollar
  isLocalDiffeomorph_inCollar := W.isLocalDiffeomorph_inCollar
  injective_inCollar := W.injective_inCollar
  isLocalDiffeomorph_outCollar := W.isLocalDiffeomorph_outCollar
  injective_outCollar := W.injective_outCollar
  disjoint_range_sourceCollar_targetCollar := W.disjoint_range_sourceCollar_targetCollar
  disjoint_range_inCollar_outCollar := W.disjoint_range_inCollar_outCollar
  exists_sourceCollar_inCollar := W.exists_sourceCollar_inCollar
  exists_sourceCollar_outCollar := W.exists_sourceCollar_outCollar
  exists_targetCollar_inCollar := W.exists_targetCollar_inCollar
  exists_targetCollar_outCollar := W.exists_targetCollar_outCollar
  boundary_eq := W.boundary_eq

/-- Equivalent oriented bordisms between bordisms lie over equivalent bordisms between
bordisms: the diffeomorphism is the same one. -/
theorem Equiv.forget {W W' : TwoBordism S T} (h : W.Equiv W') : W.forget.Equiv W'.forget := by
  obtain ⟨ψ, -, ε, hε, hs, ht, hi, ho⟩ := h
  exact ⟨ψ, ε, hε, hs, ht, hi, ho⟩

end TwoBordism

end BordismB
