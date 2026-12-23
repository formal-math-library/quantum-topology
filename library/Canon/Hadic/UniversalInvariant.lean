/-
Products of beads in completed tensor powers over a power series ring.
-/
import Canon.Hadic.Core
import Canon.Hopf.UniversalInvariant

/-!
# Products of beads in completed tensor powers

Let `A` be an algebra over the power series ring `k⟦X⟧`, `h = X`, with a linear map `S`, a
two-tensor `R` of the completed tensor square `A ⊗̂ A` and an element `g`.  The universal
invariant of a bottom tangle, `Hadic.bottomTangleInvariant` of `Canon.Hadic.BottomTangleInvariant`,
is computed from lists of beads, one list for each component: the two legs of `R` or of `R⁻¹`
are put at each crossing and `g` or `g⁻¹` at some maxima and minima, and the beads are multiplied
along each component in the completed tensor power `A^{⊗̂ n}`.  This file carries out that last
step for any lists of beads, as `Hopf.beadProduct` of `Canon.Hopf.UniversalInvariant` does in the
algebraic tensor power; here the sums can be infinite and converge in the `h`-adic topology.

## Main definitions

* `Hadic.beadProduct k S R g n code`: the element of `A^{⊗̂ n}` obtained by multiplying beads
  along `n` strands as prescribed by the lists `code`.
-/

open PowerSeries TensorProduct Diagram.Sliced

namespace Hadic

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- The element put at the slot `p`, as an element of the completed tensor product of `N` copies
of `A`, one for each slot.  At the slot of the first leg of a crossing it is the two-tensor `R`,
or `Rinv` for a `crossNeg`, with its first factor in this slot and its second factor in the slot
of the second leg of the same crossing; at a slot of a bead at a minimum or a maximum it is `g` or
`ginv` in this slot; at the slot of a second leg it is `1`, that slot being filled from the first
leg. -/
noncomputable def slotElement (R Rinv : completedTensor k A A) (g ginv : A) (N : ℕ)
    (slots : List (ℕ × Bead)) (p : Fin N) : completedPower k A N :=
  match slots[p.val]? with
  | some (_, Sum.inl (c, false, inv, _)) =>
    if h : Hopf.secondLegSlot slots c < N then
      completionLinearMap k
        (LinearMap.mul' k⟦X⟧ (⨂[k⟦X⟧] _ : Fin N, A) ∘ₗ
          TensorProduct.map
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) p).toLinearMap
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) ⟨_, h⟩).toLinearMap)
        (if inv then Rinv else R)
    else 1
  | some (_, Sum.inr inv) =>
    toCompletion k (⨂[k⟦X⟧] _ : Fin N, A)
      (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) p (if inv then ginv else g))
  | _ => 1

/-- The product of beads along `n` strands, in the completed tensor power `A^{⊗̂ n}`.  The lists
`code` give the beads on each strand.  In the completed tensor product of copies of `A` indexed by
all beads, form the product of the two-tensors `R`, for the crossings `crossPos`, and `R⁻¹`, for
the crossings `crossNeg`, each placed in the two slots of its legs, and of the elements `g` and
`g⁻¹` placed in the slots of the beads at minima and maxima.  Then apply the map `S` in the slots
flagged `anti` and multiply the slots of each strand in their order; this last step is the map
of completions induced by `Hopf.beadMul`.  For `R = ∑ α ⊗ β` and `R⁻¹ = ∑ α' ⊗ β'`, sums that
converge in the `h`-adic topology, the result is the sum, over the choices of a summand for each
crossing, of the tensors `x₁ ⊗ ⋯ ⊗ xₙ`, where `xᵢ` is the product of the beads of the `i`-th
strand.

Convention: `R⁻¹` and `g⁻¹` are `Ring.inverse R` and `Ring.inverse g`, which are `0` for elements that are not invertible; the description by sums holds when every crossing occurs in `code` with exactly one first leg and one second leg. -/
noncomputable def beadProduct (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A) (g : A) (n : ℕ)
    (code : List (List Bead)) : completedPower k A n :=
  completionLinearMap k
    (PiTensorProduct.lift
      (Hopf.beadMul k⟦X⟧ S n (Hopf.beadSlots code).length (Hopf.beadSlots code)))
    (List.ofFn (slotElement k R (Ring.inverse R) g (Ring.inverse g) (Hopf.beadSlots code).length
      (Hopf.beadSlots code))).prod

end Hadic
