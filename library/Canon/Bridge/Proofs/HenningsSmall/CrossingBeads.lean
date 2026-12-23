/-
The elements of the crossing reduction as the beads of crossings and curls.
-/
import Canon.Bridge.Proofs.HenningsSmall.TruncReduction
import Canon.Bridge.Proofs.Hopf.Ribbon
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidBeads.Basic
import Canon.Other.Proofs.Lemmas.QuantumInvariant.HenningsFramingChange

/-!
# Beads of crossings and curls in `u_ζ(sl₂)`

The elements of `QuantumGroup.SmallSlTwo.crossingReduction` put on two positions are the beads of
a letter of a braid word, and those of its kinks are the beads of curls.

## Main results

* `QuantumGroup.SmallSlTwo.pairMap_crossing_eq_letterBeads`.
* `QuantumGroup.SmallSlTwo.curl_eq_curlBead`.
* `QuantumGroup.SmallSlTwo.balancedElement_eq_red`.
-/

noncomputable section

open TensorProduct HenningsSmall Canon Canon.BraidBeads

universe u

namespace QuantumGroup.SmallSlTwo

attribute [local instance] isSmallRoot

variable {k : Type u} [Field k] (ζ : kˣ) (ℓ : ℕ)
  [hodd : Fact (Odd ℓ)] [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)] [NeZero ℓ] (hℓ : 2 ≤ ℓ)

/-- The elements at crossings on two positions are the beads of letters. -/
theorem pairMap_crossing_eq_letterBeads {ι : Type} [DecidableEq ι] {p r : ι} (h : p ≠ r)
    (o : Bool) :
    pairMap k p r ((crossingReduction ζ ℓ hℓ).crossing o) =
      letterBeads (isRibbonElement ζ ℓ).toOther o p r := by
  have hlegs : ∀ (s t : ι) (z : SmallSlTwo ζ ℓ ⊗[k] SmallSlTwo ζ ℓ),
      pairMap k s t z = legs k s t z := fun s t z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add u v hu hv => simp only [map_add, hu, hv]
  cases o
  · have hinv : ((isRibbonElement ζ ℓ).toOther.isUniversalRMatrix.isUnit.unit⁻¹ :
        (SmallSlTwo ζ ℓ ⊗[k] SmallSlTwo ζ ℓ)ˣ).val =
        TensorProduct.comm k _ _ ((crossingReduction ζ ℓ hℓ).crossing false) := by
      refine Units.inv_eq_of_mul_eq_one_left ?_
      rw [IsUnit.unit_spec, (crossingReduction_crossing ζ ℓ hℓ).2]
      exact (rMatrix_mul_comm ζ ℓ).2
    rw [letterBeads, if_neg Bool.false_ne_true, BeadCalculus.crossingElement,
      if_neg Bool.false_ne_true, hinv, ← hlegs, UqSl2.pairMap_comm h.symm]
  · rw [letterBeads, if_pos rfl, BeadCalculus.crossingElement, if_pos rfl, ← hlegs,
      (crossingReduction_crossing ζ ℓ hℓ).1]

/-- The elements at kinks are the beads of curls. -/
theorem curl_eq_curlBead (o : Bool) :
    (crossingReduction ζ ℓ hℓ).curl o = curlBead (isRibbonElement ζ ℓ).toOther o := by
  cases o
  · exact (crossingReduction_curl ζ ℓ hℓ).2
  · rw [curlBead, if_pos rfl]
    exact (Units.inv_eq_of_mul_eq_one_right (by
      rw [IsUnit.unit_spec]; exact (crossingReduction_curl ζ ℓ hℓ).1)).symm

/-- The balanced element is the image of `K`. -/
theorem balancedElement_eq_red :
    Canon.balancedElement (isRibbonElement ζ ℓ).toOther =
      (crossingReduction ζ ℓ hℓ).red ((UqSl2.TruncU.cartanGrading ζ ℓ hℓ).Kz 1) :=
  (Hopf.balancingElement_eq_balancedElement (isRibbonElement ζ ℓ)).symm.trans
    (balancingElement_eq_red ζ ℓ hℓ)

end QuantumGroup.SmallSlTwo

end
