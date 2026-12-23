/-
The Iwahori datum of a split loop group and the existence half of the Cartan decomposition.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Generation
import Canon.Lemmas.ClassicalLanglands.Schubert.DoubleCoset

/-!
# Cells of a split loop group

A group with a big cell over an infinite field, with a base of its root datum, gives the data
from which the decomposition of `G(k((t)))` into cells `I t^x G(k⟦t⟧)` follows.

## Main results

* `HopfAlgebra.CellDatum.iwahoriDatum`: the data of translations, arcs and Iwahori subgroup.
* `HopfAlgebra.CellDatum.exists_cartan`: every loop lies in `G(k⟦t⟧) t^x G(k⟦t⟧)`, `x` dominant.
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup)

universe u

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)
  [Infinite k] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X]

/-- The translations, arcs, affine root subgroups and Iwahori subgroup of the loop group. -/
def iwahoriDatum : b.IwahoriDatum (LoopGroup k H k) where
  tpow := D.tpow
  K := (ArcGroup.toLoopGroup k H k).range
  I := D.iwahori b
  T₀ := D.torusArcs
  U := D.loopRoot
  rep i := D.w i
  I_le_K := D.iwahori_le_range b
  T₀_le_I := D.torusArcs_le_iwahori b
  U_le_I _ _ h := D.loopRoot_le_iwahori b h
  I_le_closure := le_rfl
  rep_mem_K := D.w_mem_range
  rep_tpow := D.w_tpow
  tpow_U x _ _ _ h := D.tpow_loopRoot x h
  rep_U j i _ _ h := D.w_loopRoot j i h
  tpow_T₀ x _ h := by rw [D.tpow_torusArcs x h]; exact h
  rep_T₀ j _ h := D.w_torusArcs j h
  wall := D.iwahori_wall
  closure_eq_top := D.closure_arcs_tpow
  K_le_closure := D.range_subset_closure b

/-- Existence in the Cartan decomposition of a split loop group. -/
theorem exists_cartan (g : LoopGroup k H k) :
    ∃ x, b.IsDominantCoweight x ∧ ∃ h h' : ArcGroup k H k,
      g = ArcGroup.toLoopGroup k H k h * D.tpow (ofAdd x) * ArcGroup.toLoopGroup k H k h' := by
  obtain ⟨x, hx, hg⟩ := (D.iwahoriDatum b).exists_isDominant_doubleCoset g
  obtain ⟨_, ⟨h, rfl⟩, _, ⟨h', rfl⟩, he⟩ := DoubleCoset.mem_doubleCoset.1 hg
  exact ⟨x, hx, h, h', he⟩

end HopfAlgebra.CellDatum
