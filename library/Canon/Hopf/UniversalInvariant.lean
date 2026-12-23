/-
The universal invariant of a bottom tangle for a ribbon Hopf algebra.
-/
import Canon.Diagram.BottomTangle
import Canon.Hopf.Ribbon
import Mathlib.RingTheory.PiTensorProduct

/-!
# The universal invariant of bottom tangles

Let `A` be a Hopf algebra over a commutative ring `k` with a two-tensor `R` and an element `v`, in
the sources a ribbon Hopf algebra with universal R-matrix `R` and ribbon element `v`.  The
universal invariant of an `n`-component bottom tangle is an element of the `n`-th tensor power of
`A`.  It is computed from a diagram by putting beads on the strands, the two legs of `R` or of
`R⁻¹` at each crossing and the balancing element `g = u v⁻¹` or its inverse at some maxima and
minima, and by multiplying the beads along each component.

## Main definitions

* `Hopf.tangleBeads w n`: the beads read off a sliced diagram of an `n`-component bottom tangle,
  one list for each component, in the order opposite to its direction.
* `Hopf.beadProduct k R g n code`: the element of the `n`-th tensor power of `A` obtained by
  multiplying beads along `n` strands as prescribed by the lists `code`.
* `Hopf.universalInvariant k R v w n`: the universal invariant of the bottom tangle drawn by the
  sliced word `w`.

The tensor powers are the algebraic ones, `PiTensorProduct k (fun _ : Fin n => A)`, as for a
ribbon Hopf algebra of finite dimension.  For a topological ribbon Hopf algebra over a power
series ring the universal invariant lies in a completed tensor power: it is
`Hadic.bottomTangleInvariant` of `Canon.Hadic.BottomTangleInvariant`, and it is the image of
the algebraic one when `R` is an invertible element of the algebraic tensor square.
-/

open TensorProduct Diagram.Sliced

namespace Hopf

/-- The bead that the universal invariant puts on a strand where it enters a piece of the word
`w` at the end `g`, the strand being followed along its direction.  At a crossing it is a leg of
the crossing: the second leg if the strand passes over and the first leg if it passes under,
flagged `inv` at a `crossNeg`, and flagged `anti` if the strand is directed upwards there, which
it is exactly when it enters the crossing from below.  At a maximum and at a minimum entered at
the left end, so that the strand is directed from left to right, it is the bead of that maximum
or minimum.  There is no bead elsewhere. -/
def tangleBeadAt (w : List (List Diagram.Elementary)) (g : ℕ × Bool × ℕ) : List Bead :=
  match pieceAt w g with
  | some (p, Diagram.Elementary.crossPos, l) =>
    [Sum.inl ((g.1, p), Diagram.Elementary.crossPos.over (g.2.1, l), false, !g.2.1)]
  | some (p, Diagram.Elementary.crossNeg, l) =>
    [Sum.inl ((g.1, p), Diagram.Elementary.crossNeg.over (g.2.1, l), true, !g.2.1)]
  | some (_, Diagram.Elementary.max, 0) => [Sum.inr true]
  | some (_, Diagram.Elementary.min, 0) => [Sum.inr false]
  | _ => []

/-- The beads on the components of a diagram of an `n`-component bottom tangle.  The `i`-th
component is followed along its direction, upwards from its right end point, the bottom end
`2 * i + 1` of the word, to its left end point; the `i`-th list contains the beads met on the
way, the last one first, so that it lists the beads of the component in the order opposite to
its direction. -/
def tangleBeads (w : List (List Diagram.Elementary)) (n : ℕ) : List (List Bead) :=
  (List.range n).map fun i =>
    ((orbit w (w.length - 1, false, 2 * i + 1)).flatMap (tangleBeadAt w)).reverse

section Beads

variable (k : Type*) {A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- The beads of all strands in one list, each with the number of its strand: first those of the
strand `0` in their order, then those of the strand `1`, and so on.  The places of this list are
the slots in which the elements of the Hopf algebra are put. -/
def beadSlots (code : List (List Bead)) : List (ℕ × Bead) :=
  code.zipIdx.flatMap fun p => p.1.map fun b => (p.2, b)

/-- The place in the list of slots of the second leg of the crossing `c`. -/
def secondLegSlot (slots : List (ℕ × Bead)) (c : ℕ × ℕ) : ℕ :=
  slots.findIdx fun s =>
    match s.2 with
    | Sum.inl (c', true, _, _) => decide (c' = c)
    | _ => false

/-- The element put at the slot `p`, as an element of the tensor product of `N` copies of `A`, one
for each slot.  At the slot of the first leg of a crossing it is the two-tensor `R`, or `Rinv`
for a `crossNeg`, with its first factor in this slot and its second factor in the slot of the
second leg of the same crossing; at a slot of a bead at a minimum or a maximum it is `g` or
`ginv` in this slot; at the slot of a second leg it is `1`, that slot being filled from the first
leg. -/
noncomputable def slotElement (R Rinv : A ⊗[k] A) (g ginv : A) (N : ℕ) (slots : List (ℕ × Bead))
    (p : Fin N) : PiTensorProduct k (fun _ : Fin N => A) :=
  match slots[p.val]? with
  | some (_, Sum.inl (c, false, inv, _)) =>
    if h : secondLegSlot slots c < N then
      LinearMap.mul' k (PiTensorProduct k (fun _ : Fin N => A))
        (TensorProduct.map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) p).toLinearMap
          (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) ⟨_, h⟩).toLinearMap
          (if inv then Rinv else R))
    else 1
  | some (_, Sum.inr inv) =>
    PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) p (if inv then ginv else g)
  | _ => 1

/-- What is done to the content of a slot before the slots are multiplied: the linear map `S`, in
use the antipode, is applied if the bead of the slot is flagged `anti`, and the result is put in
the factor of the `n`-th tensor power of `A` that belongs to the strand of the slot. -/
noncomputable def slotMap (S : A →ₗ[k] A) (n : ℕ) :
    Option (ℕ × Bead) → A →ₗ[k] PiTensorProduct k (fun _ : Fin n => A)
  | some (i, Sum.inl (_, _, _, true)) =>
    if h : i < n then
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) (⟨i, h⟩ : Fin n)).toLinearMap ∘ₗ S
    else 0
  | some (i, _) =>
    if h : i < n then
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) (⟨i, h⟩ : Fin n)).toLinearMap
    else 0
  | none => 0

/-- The multilinear map that multiplies the contents of the `N` slots along the strands: the
linear map `S`, in use the antipode, is applied to the content of every slot whose bead is flagged
`anti`, and then, for each `i < n`, the contents of the slots of the strand `i` are multiplied in
their order, giving the `i`-th factor of an element of the `n`-th tensor power of `A`. -/
noncomputable def beadMul (S : A →ₗ[k] A) (n N : ℕ) (slots : List (ℕ × Bead)) :
    MultilinearMap k (fun _ : Fin N => A) (PiTensorProduct k (fun _ : Fin n => A)) :=
  (MultilinearMap.mkPiAlgebraFin k N (PiTensorProduct k (fun _ : Fin n => A))).compLinearMap
    fun p => slotMap k S n slots[p.val]?

end Beads

variable (k : Type*) {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- The product of beads along `n` strands.  The lists `code` give the beads on each strand.  In
the tensor product of copies of `A` indexed by all beads, form the product of the two-tensors `R`,
for the crossings `crossPos`, and `R⁻¹`, for the crossings `crossNeg`, each placed in the two slots
of its legs, and of the elements `g` and `g⁻¹` placed in the slots of the beads at minima and
maxima.  Then apply the antipode in the slots flagged `anti` and multiply the slots of each strand
in their order.  For `R = ∑ α ⊗ β` and `R⁻¹ = ∑ α' ⊗ β'` the result is the sum, over the choices
of a summand for each crossing, of the tensors `x₁ ⊗ ⋯ ⊗ xₙ`, where `xᵢ` is the product of the
beads of the `i`-th strand: `α` or `α'` for a first leg, `β` or `β'` for a second leg, with the
antipode applied when flagged, and `g⁻¹` or `g` for the beads at maxima and at minima.

Convention: `R⁻¹` and `g⁻¹` are `Ring.inverse R` and `Ring.inverse g`, which are `0` for elements that are not invertible; the description by sums holds when every crossing occurs in `code` with exactly one first leg and one second leg. -/
noncomputable def beadProduct (R : A ⊗[k] A) (g : A) (n : ℕ) (code : List (List Bead)) :
    PiTensorProduct k (fun _ : Fin n => A) :=
  PiTensorProduct.lift
      (beadMul k (HopfAlgebra.antipode k) n (beadSlots code).length (beadSlots code))
    (List.ofFn (slotElement k R (Ring.inverse R) g (Ring.inverse g) (beadSlots code).length
      (beadSlots code))).prod

/-- The universal invariant `J_T` of the `n`-component bottom tangle `T` drawn by the sliced word
`w`, for a ribbon Hopf algebra `A` with universal R-matrix `R = ∑ α ⊗ β` and ribbon element `v`.
Elements of `A` are put on the strands of the diagram: at a crossing `crossPos` the element `α` on
the strand that passes under and `β` on the strand that passes over, at a crossing `crossNeg` in
the same way the two factors of `R⁻¹`, in both cases with the antipode applied on a strand that is
directed upwards; the balancing element `g = u v⁻¹` at a minimum and `g⁻¹` at a maximum through
which the strand is directed from left to right; nothing elsewhere.  Then
`J_T = ∑ x₁ ⊗ ⋯ ⊗ xₙ`, where `xᵢ` is the product of the elements on the `i`-th component, taken in
the order opposite to its direction, and the sum comes from the sums in `R` and `R⁻¹`.

The trivial bottom tangle has invariant `1`, a component with one positive kink has invariant
`v⁻¹`, and the invariant of the clasp tangle is the clasp element.

See more: habiro-le-unified-simple-lie p.19
See more: habiro-le-unified-simple-lie p.20
Convention: at a crossing `α` sits on the strand passing under and `β` on the one passing over; `g` sits at a minimum and `g⁻¹` at a maximum run from left to right; `R`, `v` are any elements, inverses are `Ring.inverse`; the value is `0` if `w` is not a diagram of an `n`-component bottom tangle. -/
noncomputable def universalInvariant (R : A ⊗[k] A) (v : A) (w : List (List Diagram.Elementary))
    (n : ℕ) : PiTensorProduct k (fun _ : Fin n => A) :=
  haveI := Classical.propDecidable (IsBottomTangle w n)
  if IsBottomTangle w n then beadProduct k R (balancingElement k R v) n (tangleBeads w n) else 0

/-- The linear form `f₁ ⊗ ⋯ ⊗ fₙ` on the `n`-th tensor power of a module `M`, for linear forms
`f₁, …, fₙ` on `M`: it sends `x₁ ⊗ ⋯ ⊗ xₙ` to the product of the numbers `fᵢ xᵢ`. -/
noncomputable def piTensorForm {M : Type*} [AddCommGroup M] [Module k M] {n : ℕ}
    (f : Fin n → M →ₗ[k] k) : PiTensorProduct k (fun _ : Fin n => M) →ₗ[k] k :=
  PiTensorProduct.lift ((MultilinearMap.mkPiRing k (Fin n) (1 : k)).compLinearMap f)

/-- The number `(T_ε₁ ⊗ ⋯ ⊗ T_εₙ)(J_T)` attached to the bottom tangle `T` drawn by the sliced
word `w`, to signs `ε₁, …, εₙ` and to two linear forms `T₊`, `T₋` on a ribbon Hopf algebra with
universal R-matrix `R` and ribbon element `v`: the universal invariant of `T` evaluated by the
form `T₊` in the factors with `εᵢ = 1` and by the form `T₋` in the factors with `εᵢ = -1`.  When
`T₊`, `T₋` are full twist forms and `T` has zero linking matrix, this is the invariant `J_M` of the
integral homology sphere `M` obtained by surgery along the closure of `T` with the framing of the
`i`-th component changed to `εᵢ`.

See more: habiro-le-unified-simple-lie p.24
Convention: the value computed from one presentation `(T; ε₁, …, εₙ)`; that it depends only on the manifold is the theorem of the source, not part of the definition; the same formula is taken for any `R` and `v`, for linear forms that are not full twist forms and for a diagram whose linking matrix is not zero. -/
noncomputable def twistFormInvariant (R : A ⊗[k] A) (v : A) (Tp Tm : A →ₗ[k] k)
    (w : List (List Diagram.Elementary)) {n : ℕ} (ε : Fin n → ℤˣ) : k :=
  piTensorForm k (fun i => if ε i = 1 then Tp else Tm) (universalInvariant k R v w n)

end Hopf
