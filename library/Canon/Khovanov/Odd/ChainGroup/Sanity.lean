/-
Tests for the chain group of the odd Khovanov complex.
-/
import Canon.Khovanov.Odd.ChainGroup
import Canon.Diagram.Witnesses.Standard
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# Tests for the odd Khovanov chain group

The chains are counted for the Hopf diagram, for two circles without crossings and for the kink
with a negative crossing.
-/

noncomputable section

namespace OddKhovanov

namespace ChainGroupSanity

open Diagram

/-- Property. Zero in the chains means zero at every vertex. -/
theorem chainGroup_ext {R : Type} [CommRing R] {D : PD} (x : ChainGroup R D) :
    x = 0 ↔ ∀ s, x s = 0 :=
  funext_iff

/-- The exterior algebra over the field with two elements on `n` circles has `2 ^ 2 ^ n`
elements. -/
theorem nat_card_circleExterior (D : PD) (s : D.State) :
    Nat.card (CircleExterior (ZMod 2) D s) = 2 ^ 2 ^ Fintype.card (D.Circle s) := by
  rw [Nat.card_congr (((Finsupp.basisSingleOne (R := ZMod 2)).reindex
    (Fintype.equivFinOfCardEq (rfl : Fintype.card (D.Circle s) = _))).ExteriorAlgebra).equivFun.toEquiv]
  simp

/-- Value. The chains of the Hopf diagram take the four vertices: over the field with two elements
there are `2 ^ (4 + 2 + 2 + 4)` of them. -/
theorem nat_card_chainGroup_hopf :
    Nat.card (ChainGroup (ZMod 2) Example.hopf) = 2 ^ 12 := by
  rw [Nat.card_pi]
  simp only [nat_card_circleExterior]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1

/-- Value. Two circles without crossings have a single vertex, with `2 ^ 4` chains over the field
with two elements: the chains do not come from the edges of the cube. -/
theorem nat_card_chainGroup_twoCircles :
    Nat.card (ChainGroup (ZMod 2) (Example.unlink 2)) = 2 ^ 4 := by
  rw [Nat.card_pi]
  simp only [nat_card_circleExterior]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1

/-- Value. The chains of the negative kink have rank six: two at the vertex with one circle and
four at the vertex with two. -/
theorem finrank_chainGroup_kinkNeg :
    Module.finrank ℤ (ChainGroup ℤ Example.kinkNeg) = 6 := by
  have hb : ∀ s : Example.kinkNeg.State, Module.Free ℤ (CircleExterior ℤ Example.kinkNeg s) ∧
      Module.Finite ℤ (CircleExterior ℤ Example.kinkNeg s) ∧
      Module.finrank ℤ (CircleExterior ℤ Example.kinkNeg s) =
        2 ^ Fintype.card (Example.kinkNeg.Circle s) := fun s => by
    let b := ((Finsupp.basisSingleOne (R := ℤ)).reindex
      (Fintype.equivFinOfCardEq (rfl : Fintype.card (Example.kinkNeg.Circle s) = _))).ExteriorAlgebra
    refine ⟨Module.Free.of_basis b, Module.Finite.of_basis b, ?_⟩
    rw [Module.finrank_eq_card_basis b, Fintype.card_finset, Fintype.card_fin]
  have := fun s => (hb s).1
  have := fun s => (hb s).2.1
  rw [Module.finrank_pi_fintype, Finset.sum_congr rfl fun s _ => (hb s).2.2]
  decide +kernel

end ChainGroupSanity

end OddKhovanov

end
