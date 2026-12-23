/-
The bigraded dimensions of a state against the quantum degrees of its labellings.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.FlatValues
import Canon.Lemmas.Khovanov.MarkedCubeMaps

/-!
# The dimensions of a state in the gradings of the cube

A state with `r` crossings smoothed by one enters the cube as the kernel of its flat word twisted
down by `r`.  Its cohomology is in the bidegrees of height `i - j = r`, and in the weight `-q` it
has as many dimensions as the state has labellings of quantum degree `q`.

## Main results

* `CautisKamnitzer.hasDimensions_shiftTwist_flatWord`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram

open Diagram Diagram.Layered Diagram.Sliced FoamCat KhovanovB

noncomputable section

namespace CautisKamnitzer

/-- The choices of `±(1, 1)` with a given total are the labellings of a given degree. -/
theorem shiftCount_eq_card_qDegree {P : PD} (s : P.State) {m : ℕ}
    (hm : Fintype.card (P.Circle s) = m) (k : ℤ) :
    FlatWord.shiftCount ((1, 1) : ℤ × ℤ) (-1, -1) m (k, k) =
      Fintype.card {ℓ : P.Circle s → Bool //
        (⟨s, ℓ⟩ : EnhancedState P).qDegree = stateHeight s - k} := by
  let e := Fintype.equivFinOfCardEq hm
  refine Fintype.card_congr
    (Equiv.subtypeEquiv (Equiv.arrowCongr e.symm (Equiv.refl Bool)) fun f => ?_)
  have hsum : (∑ c, if f c = true then ((1, 1) : ℤ × ℤ) else (-1, -1)) =
      (((Finset.univ.filter fun C => f (e C) = true).card : ℤ) -
          (Finset.univ.filter fun C => f (e C) = false).card,
        ((Finset.univ.filter fun C => f (e C) = true).card : ℤ) -
          (Finset.univ.filter fun C => f (e C) = false).card) := by
    rw [← e.sum_comp (fun c => if f c = true then ((1, 1) : ℤ × ℤ) else (-1, -1)), Finset.sum_ite]
    simp [sub_eq_add_neg]
  rw [hsum]
  simp only [Prod.mk.injEq, and_self, EnhancedState.qDegree, EnhancedState.height, stateHeight,
    Equiv.arrowCongr_apply, Equiv.coe_refl, Equiv.symm_symm, Function.comp_apply, id_eq]
  omega

variable (w : Fin 2 → ℤ) {N : ℕ}

/-- **The cohomology of the kernel of a state in the cube has, in height the number of ones, the
dimensions of its labellings by quantum degree.** -/
theorem hasDimensions_shiftTwist_flatWord (D : TangleDiagram [] []) (hN : D.width ≤ N)
    (st : (toPD D.toSliced).State) :
    HasDimensions w
      ((GradedRingDiagram.shiftTwist _ 0 (-stateHeight st)).obj
        (flatKernel w (FlatResolution.flatWord D.1 (stateBit st)) 0 (Nat.zero_le N)))
      fun p => if p.1 - p.2 = stateHeight st then
        Fintype.card {ℓ : (toPD D.toSliced).Circle st → Bool //
          (⟨st, ℓ⟩ : EnhancedState (toPD D.toSliced)).qDegree = -p.2} else 0 := fun i j => by
  obtain ⟨hF, hr⟩ := (finrank_bigradedCohomology_flatKernel_flatWord w D hN
    (stateBit st)).shiftTwist 0 (-stateHeight st) i j
  refine ⟨hF, hr.trans ?_⟩
  simp only [add_zero, sub_neg_eq_add]
  split_ifs with h
  · rw [show j + stateHeight st = i by omega,
      shiftCount_eq_card_qDegree st (FlatResolution.card_circle_eq_numCircles D st) i,
      show -j = stateHeight st - i by omega]
  · exact shiftCount_eq_zero_of_ne _ (by omega)

end CautisKamnitzer

end
