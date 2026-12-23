/-
Tests for the universal invariant of bottom tangles.
-/
import Canon.Hopf.UniversalInvariant
import Canon.Lemmas.Hadic.BottomTangleInvariant
import Canon.Lemmas.Hadic.UniversalInvariant
import Canon.Lemmas.Hennings.TwistFormValue
import Canon.Lemmas.Hopf.TangleBeads
import Canon.Lemmas.Hopf.UniversalInvariant
import Canon.Lemmas.Hopf.UniversalInvariantMoves

/-!
# Tests for the universal invariant of bottom tangles

* the slots of the beads of the clasp, and where the second leg of each crossing sits; on a
  diagram of a bottom tangle the beads read along the components and listed backwards are those
  from which its linking matrix is computed, read against the components;
* on a diagram of a bottom tangle the universal invariant is the product of the beads, and a
  word that is not such a diagram (a circle, an arc with a circle, the clasp read with one
  component) has the value `0`;
* the universal invariant of the trivial bottom tangles is `1`;
* for a pure tensor `R = a ⊗ b` the universal invariant of the arc with a positive curl is
  `S(a) g⁻¹ S(b)`, and for `R⁻¹ = a ⊗ b` that of the arc with a negative curl is `S(b) g⁻¹ S(a)`:
  these show which factor of `R` sits on which strand, where the antipode is applied, which power
  of the balancing element is used and in which order the beads are multiplied;
* in a ribbon Hopf algebra the arc with a positive curl has universal invariant `v⁻¹`, on
  whichever side the curl is drawn, and the arc with a negative curl has universal invariant `v`;
* the arc with a zigzag, which runs from left to right through a minimum and then through a
  maximum, has universal invariant `g g⁻¹` for every `R` and `v`, and `1` in a ribbon Hopf
  algebra: the balancing element itself sits at such a minimum;
* for a pure tensor `R = a ⊗ b` the arc with a negative curl through a minimum has universal
  invariant `S(a) g b`, and in a ribbon Hopf algebra it has universal invariant `v`: at a crossing
  the antipode is applied only on the strand that is directed upwards;
* the universal invariant of the clasp is the clasp element, for every two-tensor `R`, both
  after pairing with linear forms and in the tensor square itself, and for `R⁻¹ = a ⊗ b` that of
  the clasp with both crossings changed is `S(b) S(a) ⊗ b a`;
* three components, numbered from the left: for `R = a ⊗ b` the clasp with a trivial arc on its
  right has universal invariant `S(a) S(b) ⊗ a b ⊗ 1`, and with a trivial arc on its left
  `1 ⊗ S(a) S(b) ⊗ a b`;
* moves of the diagram: two crossings that cancel may be removed when `R` is invertible, in
  either order, and not for `R = 0`; the universal invariants of the mirror images of the clasp
  and of the arc with a curl are those of the diagrams themselves for the two-tensor `(R⁻¹)₂₁`;
  for a universal R-matrix the universal invariant of the mirror image of the clasp is that of
  the clasp with the antipode of the transmuted Hopf algebra applied to the second component;
  the universal invariants of the clasp and of the arc with a positive curl are invariant under
  the adjoint action;
* over a power series ring, the universal invariant of a diagram of a bottom tangle in the
  completed tensor power, `Hadic.bottomTangleInvariant`, is the image of the algebraic one when `R`
  lies in the algebraic tensor square;
* the number attached to two linear forms `T₊`, `T₋` and signs: `1` for the empty diagram, the
  values at `1` for trivial bottom tangles and for the zigzag, the values at `v⁻¹` for a positive
  curl and at `v` for a negative curl through a minimum, and for the clasp and full twist forms
  the value at `v` or `v⁻¹` of the form of the second component, also when both crossings of the
  clasp are changed;
* full twist forms on diagrams with zero linking matrix: the number is `1` for the trivial
  bottom tangles, for the zigzag and for the two arcs with two cancelling crossings, all of them
  presentations of the 3-sphere; the full twist forms of the group algebra of `ℤ/3` and their
  numbers `-1` and `1 + 2 ζ` on the arc with a positive curl; on a factorizable ribbon Hopf
  algebra of finite dimension with a non-zero left integral full twist forms exist, are unique,
  and their number on a diagram with zero linking matrix is the value of the Hennings invariant.
-/

namespace Hopf.UniversalInvariantSanity

open TensorProduct Diagram.Sliced BottomWord HopfAlgebra Coalgebra

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-! ### Slots -/

/-- The four slots of the clasp: two on each component. -/
theorem beadSlots_clasp :
    beadSlots (tangleBeads clasp 2) =
      [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inl ((2, 1), true, false, true)),
        (1, Sum.inl ((2, 1), false, false, false)), (1, Sum.inl ((1, 1), true, false, false))] := by
  decide

/-- In the clasp the second leg of the upper crossing sits in the last slot and the second leg
of the lower crossing in the slot `1`. -/
theorem secondLegSlot_clasp :
    secondLegSlot (beadSlots (tangleBeads clasp 2)) (1, 1) = 3 ∧
      secondLegSlot (beadSlots (tangleBeads clasp 2)) (2, 1) = 1 := by
  decide

/-- The two slots of the zigzag: the bead at the minimum, then the bead at the second maximum.
The first maximum, through which the arc is directed from right to left, carries no bead. -/
theorem beadSlots_zigzag :
    beadSlots (tangleBeads zigzag 1) = [(0, Sum.inr false), (0, Sum.inr true)] := by
  decide

/-- On a diagram of a bottom tangle the beads that the universal invariant reads, following each
component along its direction from its right end point and listing the beads backwards, are the
beads from which the linking matrix of the word is computed, `Diagram.Sliced.bottomBeads`, which
are read by following each component against its direction from its left end point. -/
theorem tangleBeads_eq_bottomBeads {w : List (List Diagram.Elementary)} {n : ℕ}
    (h : IsBottomTangle w n) : tangleBeads w n = bottomBeads w n :=
  Hopf.tangleBeads_eq_bottomBeads h

/-- The bead of a piece does not depend on the direction in which its strand is followed: read
at the end where the strand leaves the piece, when the strand is followed along its direction,
it is the bead that `Diagram.Sliced.beadAt` reads at the end where the strand enters, when it is
followed against its direction. -/
theorem tangleBeadAt_exit {w : List (List Diagram.Elementary)} {z : ℕ × Bool × ℕ}
    (hz : z.2.2 < Diagram.simpleEnds (layer w z.1) z.2.1) :
    tangleBeadAt w (exit w z) = beadAt w z :=
  Hopf.tangleBeadAt_exit hz

/-- The zigzag and the arc with a curl through a minimum are diagrams of one-component bottom
tangles, the first with the framing `0` and the second with the framing `-1`. -/
theorem isBottomTangle_zigzag_curl :
    IsBottomTangle zigzag 1 ∧ IsBottomTangle curl 1 ∧ bottomLinkingMatrix zigzag 1 = !![0] ∧
      bottomLinkingMatrix curl 1 = !![-1] := by
  decide

/-! ### The universal invariant -/

/-- On a diagram of an `n`-component bottom tangle the universal invariant is the product of the
beads read off the diagram, with the balancing element `u v⁻¹` at the minima and its inverse at
the maxima. -/
theorem universalInvariant_of_isBottomTangle (R : A ⊗[k] A) (v : A)
    {w : List (List Diagram.Elementary)} {n : ℕ} (h : IsBottomTangle w n) :
    universalInvariant k R v w n =
      beadProduct k R (drinfeldElement k R * Ring.inverse v) n (tangleBeads w n) :=
  Hopf.universalInvariant_of_isBottomTangle R v h

/-- A word that is not a diagram of an `n`-component bottom tangle has the value `0`. -/
theorem universalInvariant_of_not_isBottomTangle (R : A ⊗[k] A) (v : A)
    {w : List (List Diagram.Elementary)} {n : ℕ} (h : ¬ IsBottomTangle w n) :
    universalInvariant k R v w n = 0 :=
  Hopf.universalInvariant_of_not_isBottomTangle R v h

open Diagram.Elementary in
/-- Three words that are not diagrams of bottom tangles and have the value `0`: a circle, read as
a diagram without components; an arc with a circle beside it, read as a diagram with one
component; and the clasp, which has two components, read as a diagram with one component. -/
theorem universalInvariant_eq_zero_of_circle (R : A ⊗[k] A) (v : A) :
    universalInvariant k R v [[max], [min]] 0 = 0 ∧
      universalInvariant k R v [[max, max], [id, id, min]] 1 = 0 ∧
      universalInvariant k R v clasp 1 = 0 :=
  ⟨Hopf.universalInvariant_of_not_isBottomTangle R v (by decide),
    Hopf.universalInvariant_of_not_isBottomTangle R v (by decide),
    Hopf.universalInvariant_of_not_isBottomTangle R v (by decide)⟩

/-- The universal invariant of the trivial one-component bottom tangle is `1`. -/
theorem universalInvariant_trivial_one (R : A ⊗[k] A) (v : A) :
    universalInvariant k R v (trivial 1) 1 = 1 :=
  Hopf.universalInvariant_trivial_one R v

/-- The universal invariant of the trivial two-component bottom tangle is `1 ⊗ 1`. -/
theorem universalInvariant_trivial_two (R : A ⊗[k] A) (v : A) :
    universalInvariant k R v (trivial 2) 2 = 1 :=
  Hopf.universalInvariant_trivial_two R v

/-- For a pure tensor `R = a ⊗ b` and any `v`, the universal invariant of the arc with a positive
curl is `S(a) g⁻¹ S(b)`, where `g = S(b) a v⁻¹` is the balancing element: the first factor of `R`
is met first, the antipode is applied to both factors, and `g⁻¹` sits at the maximum between
them. -/
theorem universalInvariant_kink_tmul (a b v : A) :
    universalInvariant k (a ⊗ₜ[k] b) v kink 1 =
      PiTensorProduct.tprod k fun _ =>
        antipode k a * Ring.inverse (antipode k b * a * Ring.inverse v) * antipode k b :=
  Hopf.universalInvariant_kink_tmul a b v

/-- When `R⁻¹` is a pure tensor `a ⊗ b`, the universal invariant of the arc with a negative curl
is `S(b) g⁻¹ S(a)`, with `g` the balancing element: at a `crossNeg` the factors of `R⁻¹` are
used, and here the second factor is met first. -/
theorem universalInvariant_kinkNeg_of_inverse {R : A ⊗[k] A} {a b : A}
    (h1 : R * (a ⊗ₜ[k] b) = 1) (h2 : (a ⊗ₜ[k] b) * R = 1) (v : A) :
    universalInvariant k R v kinkNeg 1 =
      PiTensorProduct.tprod k fun _ =>
        antipode k b * Ring.inverse (balancingElement k R v) * antipode k a :=
  Hopf.universalInvariant_kinkNeg_of_inverse h1 h2 v

/-- In a ribbon Hopf algebra the universal invariant of the arc with a positive curl is `v⁻¹`. -/
theorem universalInvariant_kink {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v) :
    universalInvariant k R v kink 1 = PiTensorProduct.tprod k fun _ => Ring.inverse v :=
  Hopf.universalInvariant_kink hv

/-- In a ribbon Hopf algebra the universal invariant of the arc with a negative curl is `v`. -/
theorem universalInvariant_kinkNeg {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v) :
    universalInvariant k R v kinkNeg 1 = PiTensorProduct.tprod k fun _ => v :=
  Hopf.universalInvariant_kinkNeg hv

/-- For a pure tensor `R = a ⊗ b` and any `v`, the universal invariant of the arc with a positive
curl drawn on the left, where both strands are directed downwards at the crossing, is `a g⁻¹ b`:
no antipode is applied on a strand that is directed downwards. -/
theorem universalInvariant_kinkLeft_tmul (a b v : A) :
    universalInvariant k (a ⊗ₜ[k] b) v kinkLeft 1 =
      PiTensorProduct.tprod k fun _ =>
        a * Ring.inverse (antipode k b * a * Ring.inverse v) * b :=
  Hopf.universalInvariant_kinkLeft_tmul a b v

/-- In a ribbon Hopf algebra the universal invariant of the arc with a positive curl does not
depend on the side on which the curl is drawn: on the left it is `v⁻¹` too. -/
theorem universalInvariant_kinkLeft {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v) :
    universalInvariant k R v kinkLeft 1 = PiTensorProduct.tprod k fun _ => Ring.inverse v :=
  Hopf.universalInvariant_kinkLeft hv

/-- For every two-tensor `R` and every `v`, the universal invariant of the arc with a zigzag is
`g g⁻¹`, where `g` is the balancing element: `g` itself sits at the minimum, through which the
arc is directed from left to right, and `g⁻¹` at the maximum that follows. -/
theorem universalInvariant_zigzag_eq (R : A ⊗[k] A) (v : A) :
    universalInvariant k R v zigzag 1 =
      PiTensorProduct.tprod k fun _ =>
        balancingElement k R v * Ring.inverse (balancingElement k R v) :=
  Hopf.universalInvariant_zigzag_eq R v

/-- In a ribbon Hopf algebra the universal invariant of the arc with a zigzag is `1`, as for the
arc without zigzag: the beads at the minimum and at the maximum cancel. -/
theorem universalInvariant_zigzag {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v) :
    universalInvariant k R v zigzag 1 = 1 :=
  Hopf.universalInvariant_zigzag hv

/-- For a pure tensor `R = a ⊗ b` and any `v`, the universal invariant of the arc with a negative
curl through a minimum is `S(a) g b`, where `g = S(b) a v⁻¹` is the balancing element: the
antipode is applied to the first factor only, on the strand that is directed upwards at the
crossing, and `g` itself sits at the minimum between the two factors. -/
theorem universalInvariant_curl_tmul (a b v : A) :
    universalInvariant k (a ⊗ₜ[k] b) v curl 1 =
      PiTensorProduct.tprod k fun _ =>
        antipode k a * (antipode k b * a * Ring.inverse v) * b :=
  Hopf.universalInvariant_curl_tmul a b v

/-- In a ribbon Hopf algebra the arc with a negative curl through a minimum has universal
invariant `v`, as the arc with a negative curl around a maximum. -/
theorem universalInvariant_curl {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v) :
    universalInvariant k R v curl 1 = PiTensorProduct.tprod k fun _ => v :=
  Hopf.universalInvariant_curl hv

/-- The universal invariant of the clasp is the clasp element `c = (S ⊗ id)(R₂₁ R)`, read in
the tensor power over `Fin 2` with its first factor in the place `0`: for every linear forms `f`,
`g` on `A`, the form `f ⊗ g` takes on it the value `g ((f ⊗ id)(c))`. -/
theorem piTensorForm_universalInvariant_clasp (R : A ⊗[k] A) (v : A) (f : Fin 2 → A →ₗ[k] k) :
    piTensorForm k f (universalInvariant k R v clasp 2) =
      f 1 (TensorProduct.lid k A ((f 0).rTensor A (claspElement k R))) := by
  rw [Hopf.universalInvariant_clasp, piTensorForm_pairTensor]

/-- The universal invariant of the clasp is the clasp element itself, for every two-tensor `R`:
the linear map from the tensor square of `A` to the tensor power over `Fin 2` that sends `a ⊗ b`
to `a ⊗ b`, with `a` in the place `0`, sends `c = (S ⊗ id)(R₂₁ R)` to it. -/
theorem exists_universalInvariant_clasp_eq :
    ∃ P : A ⊗[k] A →ₗ[k] PiTensorProduct k (fun _ : Fin 2 => A),
      (∀ a b : A, P (a ⊗ₜ[k] b) = PiTensorProduct.tprod k ![a, b]) ∧
        ∀ (R : A ⊗[k] A) (v : A), universalInvariant k R v clasp 2 = P (claspElement k R) :=
  ⟨pairTensor k A, pairTensor_tmul, Hopf.universalInvariant_clasp⟩

/-- For pure tensors `R = a ⊗ b`, the universal invariant of the clasp is
`S(a) S(b) ⊗ a b`. -/
theorem universalInvariant_clasp_tmul (a b v : A) :
    universalInvariant k (a ⊗ₜ[k] b) v clasp 2 =
      PiTensorProduct.tprod k ![antipode k a * antipode k b, a * b] := by
  rw [Hopf.universalInvariant_clasp, claspElement, TensorProduct.comm_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul, pairTensor_tmul,
    antipode_mul_antidistrib]

open Diagram.Elementary in
/-- A three-component bottom tangle: the clasp with a trivial arc on its right.  For a pure
tensor `R = a ⊗ b` its universal invariant is `S(a) S(b) ⊗ a b ⊗ 1`: the components are numbered
from the left, and the trivial arc, the last one, contributes `1`. -/
theorem universalInvariant_clasp_trivial_tmul (a b v : A) :
    IsBottomTangle [[max, max, max], [id, crossPos, id, id, id], [id, crossPos, id, id, id]] 3 ∧
      universalInvariant k (a ⊗ₜ[k] b) v
          [[max, max, max], [id, crossPos, id, id, id], [id, crossPos, id, id, id]] 3 =
        PiTensorProduct.tprod k ![antipode k a * antipode k b, a * b, 1] := by
  refine ⟨by decide, ?_⟩
  have hslots : beadSlots (tangleBeads
      [[max, max, max], [id, crossPos, id, id, id], [id, crossPos, id, id, id]] 3) =
      [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inl ((2, 1), true, false, true)),
        (1, Sum.inl ((2, 1), false, false, false)), (1, Sum.inl ((1, 1), true, false, false))] := by
    decide
  rw [Hopf.universalInvariant_of_isBottomTangle _ _ (by decide), beadProduct_eq_of_slots hslots rfl]
  simp [slotElement, List.ofFn_succ, secondLegSlot, List.findIdx_cons, beadMul, slotMap,
    MultilinearMap.mkPiAlgebraFin_apply, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod]
  congr 1
  funext i
  fin_cases i <;> simp

open Diagram.Elementary in
/-- The clasp with a trivial arc on its left.  For a pure tensor `R = a ⊗ b` its universal
invariant is `1 ⊗ S(a) S(b) ⊗ a b`: the trivial arc is now the first component. -/
theorem universalInvariant_trivial_clasp_tmul (a b v : A) :
    IsBottomTangle [[max, max, max], [id, id, id, crossPos, id], [id, id, id, crossPos, id]] 3 ∧
      universalInvariant k (a ⊗ₜ[k] b) v
          [[max, max, max], [id, id, id, crossPos, id], [id, id, id, crossPos, id]] 3 =
        PiTensorProduct.tprod k ![1, antipode k a * antipode k b, a * b] := by
  refine ⟨by decide, ?_⟩
  have hslots : beadSlots (tangleBeads
      [[max, max, max], [id, id, id, crossPos, id], [id, id, id, crossPos, id]] 3) =
      [(1, Sum.inl ((1, 3), false, false, true)), (1, Sum.inl ((2, 3), true, false, true)),
        (2, Sum.inl ((2, 3), false, false, false)), (2, Sum.inl ((1, 3), true, false, false))] := by
    decide
  rw [Hopf.universalInvariant_of_isBottomTangle _ _ (by decide), beadProduct_eq_of_slots hslots rfl]
  simp [slotElement, List.ofFn_succ, secondLegSlot, List.findIdx_cons, beadMul, slotMap,
    MultilinearMap.mkPiAlgebraFin_apply, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod]
  congr 1
  funext i
  fin_cases i <;> simp

/-- When `R⁻¹` is a pure tensor `a ⊗ b`, the universal invariant of the clasp with both crossings
changed is `S(b) S(a) ⊗ b a`: on each component the strand that passes over is met first and
carries the second factor of `R⁻¹`, also where the component is directed downwards, and the
antipode is applied on the first component only, which is directed upwards at both crossings. -/
theorem universalInvariant_claspNeg_of_inverse {R : A ⊗[k] A} {a b : A}
    (h1 : R * (a ⊗ₜ[k] b) = 1) (h2 : (a ⊗ₜ[k] b) * R = 1) (v : A) :
    universalInvariant k R v claspNeg 2 =
      PiTensorProduct.tprod k ![antipode k b * antipode k a, b * a] :=
  Hopf.universalInvariant_claspNeg_of_inverse h1 h2 v

/-! ### Moves of the diagram -/

/-- The two arcs with two cancelling crossings form a two-component bottom tangle with zero
linking matrix. -/
theorem isBottomTangle_reidemeisterTwo :
    IsBottomTangle reidemeisterTwo 2 ∧ bottomLinkingMatrix reidemeisterTwo 2 = 0 := by
  decide

/-- Invariance under a Reidemeister move of the second kind: for an invertible two-tensor `R`
the universal invariant of the two arcs with two cancelling crossings, in either order, is that
of the two arcs without crossings. -/
theorem universalInvariant_reidemeisterTwo {R : A ⊗[k] A} (hR : IsUnit R) (v : A) :
    universalInvariant k R v reidemeisterTwo 2 = universalInvariant k R v (trivial 2) 2 ∧
      universalInvariant k R v reidemeisterTwoNeg 2 = universalInvariant k R v (trivial 2) 2 := by
  rw [Hopf.universalInvariant_reidemeisterTwo hR, Hopf.universalInvariant_reidemeisterTwoNeg hR,
    Hopf.universalInvariant_trivial_two]
  exact ⟨rfl, rfl⟩

/-- Without an inverse the two crossings do not cancel: for `R = 0` the universal invariant of
the two arcs with two cancelling crossings is `0`, not `1`. -/
theorem universalInvariant_reidemeisterTwo_zero (v : A) :
    universalInvariant k (0 : A ⊗[k] A) v reidemeisterTwo 2 = 0 :=
  Hopf.universalInvariant_reidemeisterTwo_zero v

/-- Mirror image. The universal invariant of the clasp with both crossings changed is the
universal invariant of the clasp for the two-tensor `(R⁻¹)₂₁`, the flip of the inverse of `R`,
which is the universal R-matrix of the mirror ribbon structure. -/
theorem universalInvariant_claspNeg_eq_clasp (R : A ⊗[k] A) (v v' : A) :
    universalInvariant k R v claspNeg 2 =
      universalInvariant k (TensorProduct.comm k A A (Ring.inverse R)) v' clasp 2 :=
  Hopf.universalInvariant_claspNeg_eq_clasp R v v'

/-- Mirror image. The universal invariant of the arc with a negative curl is the universal
invariant of the arc with a positive curl for the two-tensor `(R⁻¹)₂₁` and an element `v'` that
gives the same balancing element. -/
theorem universalInvariant_kinkNeg_eq_kink (R : A ⊗[k] A) (v v' : A)
    (hg : balancingElement k (TensorProduct.comm k A A (Ring.inverse R)) v' =
      balancingElement k R v) :
    universalInvariant k R v kinkNeg 1 =
      universalInvariant k (TensorProduct.comm k A A (Ring.inverse R)) v' kink 1 :=
  Hopf.universalInvariant_kinkNeg_eq_kink R v v' hg

/-- Reversed orientation of a component. For a universal R-matrix `R = ∑ α ⊗ β` the universal
invariant of the clasp with both crossings changed is obtained from that of the clasp by the
antipode `S̲ z = ∑ β S(α ▷ z)` of the transmuted Hopf algebra in the second component:
`c₋ = (id ⊗ S̲)(c)`. -/
theorem universalInvariant_claspNeg_eq_map_braidedAntipode {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) (v : A) :
    universalInvariant k R v claspNeg 2 =
      PiTensorProduct.map (fun i : Fin 2 => (![LinearMap.id, braidedAntipode k R] i : A →ₗ[k] A))
        (universalInvariant k R v clasp 2) :=
  hR.universalInvariant_claspNeg_eq_map_braidedAntipode v

/-- Invariance under the adjoint action. The universal invariant of the arc with a positive curl
in a ribbon Hopf algebra, `v⁻¹`, is invariant: `y ▷ v⁻¹ = ε(y) v⁻¹`. -/
theorem adjoint_universalInvariant_kink {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v)
    (y : A) :
    universalInvariant k R v kink 1 = PiTensorProduct.tprod k (fun _ => Ring.inverse v) ∧
      adjoint k y (Ring.inverse v) = counit (R := k) y • Ring.inverse v :=
  ⟨Hopf.universalInvariant_kink hv, hv.adjoint_inverse y⟩

/-- Invariance under the adjoint action. For a universal R-matrix the universal invariant `J` of
the clasp satisfies `(id ⊗ (y ▷ ·))(J) = ((S y ▷ ·) ⊗ id)(J)`: for all linear forms `p`, `q` the
forms `p ⊗ q (y ▷ ·)` and `p (S y ▷ ·) ⊗ q` take the same value on it. -/
theorem piTensorForm_universalInvariant_clasp_adjoint {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) (v y : A) (p q : A →ₗ[k] k) :
    piTensorForm k ![p, q ∘ₗ adjoint k y] (universalInvariant k R v clasp 2) =
      piTensorForm k ![p ∘ₗ adjoint k (antipode k y), q] (universalInvariant k R v clasp 2) :=
  Hopf.piTensorForm_universalInvariant_clasp_adjoint hR v y p q

/-- For a universal R-matrix and an ad-invariant form `φ`, evaluating `φ` on the second component
of the clasp leaves a central element on the first: the forms `p (x ·)` and `p (· x)` on the
first component give the same number. -/
theorem piTensorForm_universalInvariant_clasp_central {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) (v x : A) (p : A →ₗ[k] k) {φ : A →ₗ[k] k}
    (hφ : IsAdInvariant k φ) :
    piTensorForm k ![p ∘ₗ LinearMap.mulLeft k x, φ] (universalInvariant k R v clasp 2) =
      piTensorForm k ![p ∘ₗ LinearMap.mulRight k x, φ] (universalInvariant k R v clasp 2) :=
  Hopf.piTensorForm_universalInvariant_clasp_central hR v x p hφ

/-- Invariance under the adjoint action. The clasp element `c = ∑ c' ⊗ c''` of a universal
R-matrix, the universal invariant of the clasp, is invariant under the adjoint action of `A` on
`A ⊗ A`: `∑ (y₁ ▷ c') ⊗ (y₂ ▷ c'') = ε(y) c`. -/
theorem map₂_adjoint_claspElement {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) (y : A) :
    TensorProduct.map₂ (adjoint k) (adjoint k) (comul (R := k) y) (claspElement k R) =
      counit (R := k) y • claspElement k R :=
  hR.map₂_adjoint_claspElement y

/-! ### The universal invariant in completed tensor powers -/

/-- Link with the universal invariant of a topological ribbon Hopf algebra. For a Hopf algebra
`H` over a power series ring `K⟦X⟧` and an invertible two-tensor `R` of the algebraic tensor
square, the universal invariant `Hadic.bottomTangleInvariant` of a diagram of a bottom tangle, an
element of the completed tensor power, computed with the image of `R` in the completed tensor
square and the balancing element of `R` and `v`, is the image of the algebraic universal
invariant. -/
theorem hadic_universalInvariant_toCompletion {K : Type*} [CommRing K] {H : Type*} [Ring H]
    [HopfAlgebra (PowerSeries K) H] {R : H ⊗[PowerSeries K] H} (hR : IsUnit R) (v : H)
    {w : List (List Diagram.Elementary)} {n : ℕ} (hw : IsBottomTangle w n) :
    Hadic.bottomTangleInvariant K (antipode (PowerSeries K))
        (Hadic.toCompletion K (H ⊗[PowerSeries K] H) R) (balancingElement (PowerSeries K) R v)
        w n =
      Hadic.toCompletion K _ (universalInvariant (PowerSeries K) R v w n) :=
  (Hadic.bottomTangleInvariant_eq_beadProduct K _ _ _ hw).trans
    (Hadic.universalInvariant_toCompletion K hR v hw)

/-! ### The number attached to two linear forms -/

/-- The linear form `f₁ ⊗ ⋯ ⊗ fₙ` sends `x₁ ⊗ ⋯ ⊗ xₙ` to the product of the `fᵢ xᵢ`. -/
theorem piTensorForm_tprod {M : Type*} [AddCommGroup M] [Module k M] {n : ℕ}
    (f : Fin n → M →ₗ[k] k) (x : Fin n → M) :
    piTensorForm k f (PiTensorProduct.tprod k x) = ∏ i, f i (x i) :=
  Hopf.piTensorForm_tprod f x

/-- For the empty diagram, of the bottom tangle without components, the number is `1`. -/
theorem twistFormInvariant_nil (R : A ⊗[k] A) (v : A) (Tp Tm : A →ₗ[k] k) (ε : Fin 0 → ℤˣ) :
    twistFormInvariant k R v Tp Tm [] ε = 1 :=
  Hopf.twistFormInvariant_nil R v Tp Tm ε

/-- For the trivial one-component bottom tangle the number is `T₊ 1` when the sign is `1` and
`T₋ 1` when it is `-1`. -/
theorem twistFormInvariant_trivial_one (R : A ⊗[k] A) (v : A) (Tp Tm : A →ₗ[k] k)
    (ε : Fin 1 → ℤˣ) :
    twistFormInvariant k R v Tp Tm (trivial 1) ε = if ε 0 = 1 then Tp 1 else Tm 1 :=
  Hopf.twistFormInvariant_trivial_one R v Tp Tm ε

/-- For the trivial two-component bottom tangle the number is the product of the values at `1`
of the two forms chosen by the signs. -/
theorem twistFormInvariant_trivial_two (R : A ⊗[k] A) (v : A) (Tp Tm : A →ₗ[k] k)
    (ε : Fin 2 → ℤˣ) :
    twistFormInvariant k R v Tp Tm (trivial 2) ε =
      (if ε 0 = 1 then Tp 1 else Tm 1) * (if ε 1 = 1 then Tp 1 else Tm 1) :=
  Hopf.twistFormInvariant_trivial_two R v Tp Tm ε

/-- For the arc with a positive curl in a ribbon Hopf algebra the number is the value at `v⁻¹`
of the form chosen by the sign. -/
theorem twistFormInvariant_kink {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v)
    (Tp Tm : A →ₗ[k] k) (ε : Fin 1 → ℤˣ) :
    twistFormInvariant k R v Tp Tm kink ε =
      if ε 0 = 1 then Tp (Ring.inverse v) else Tm (Ring.inverse v) :=
  Hopf.twistFormInvariant_kink hv Tp Tm ε

/-- For the arc with a negative curl through a minimum in a ribbon Hopf algebra the number is
the value at `v` of the form chosen by the sign. -/
theorem twistFormInvariant_curl {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v)
    (Tp Tm : A →ₗ[k] k) (ε : Fin 1 → ℤˣ) :
    twistFormInvariant k R v Tp Tm curl ε = if ε 0 = 1 then Tp v else Tm v :=
  Hopf.twistFormInvariant_curl hv Tp Tm ε

/-- For the arc with a zigzag in a ribbon Hopf algebra the number is the same as for the arc
without zigzag: the value at `1` of the form chosen by the sign. -/
theorem twistFormInvariant_zigzag {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v)
    (Tp Tm : A →ₗ[k] k) (ε : Fin 1 → ℤˣ) :
    twistFormInvariant k R v Tp Tm zigzag ε = if ε 0 = 1 then Tp 1 else Tm 1 :=
  Hopf.twistFormInvariant_zigzag hv Tp Tm ε

/-- For the clasp and full twist forms `T₊`, `T₋`: the form of the first component turns the
clasp element into `v` or `v⁻¹`, a full twist on the second component, on which the form of the
second component is then evaluated. -/
theorem twistFormInvariant_clasp {R : A ⊗[k] A} {v : A} {Tp Tm : A →ₗ[k] k}
    (hT : IsFullTwistForms k R v Tp Tm) (ε : Fin 2 → ℤˣ) :
    twistFormInvariant k R v Tp Tm clasp ε =
      (if ε 1 = 1 then Tp else Tm) (if ε 0 = 1 then v else Ring.inverse v) :=
  Hopf.twistFormInvariant_clasp hT ε

/-- For the clasp with both crossings changed and full twist forms `T₊`, `T₋` the number is the
same as for the clasp: the form of the first component turns the universal invariant
`(id ⊗ S̲)(c)` into `S̲(v)` or `S̲(v⁻¹)`, and the antipode `S̲` of the transmuted Hopf algebra
fixes the central elements `v` and `v⁻¹`. -/
theorem twistFormInvariant_claspNeg {R : A ⊗[k] A} {v : A} {Tp Tm : A →ₗ[k] k}
    (hT : IsFullTwistForms k R v Tp Tm) (ε : Fin 2 → ℤˣ) :
    twistFormInvariant k R v Tp Tm claspNeg ε =
      (if ε 1 = 1 then Tp else Tm) (if ε 0 = 1 then v else Ring.inverse v) := by
  have hv := hT.isRibbonElement
  have hR := hv.toIsUniversalRMatrix
  have hmap : ∀ (f : Fin 2 → A →ₗ[k] k) (g : Fin 2 → A →ₗ[k] A),
      piTensorForm k f ∘ₗ PiTensorProduct.map g = piTensorForm k fun i => f i ∘ₗ g i := by
    intro f g
    ext y
    simp [Hopf.piTensorForm_tprod, PiTensorProduct.map_tprod]
  have hS : braidedAntipode k R v = v := by
    rw [hR.braidedAntipode_of_central fun x => (hv.central x).symm, hv.antipode_eq]
  have hS' : braidedAntipode k R (Ring.inverse v) = Ring.inverse v := by
    rw [hR.braidedAntipode_of_central fun x =>
      (ringInverse_central hv.isUnit_ribbon hv.central x).symm,
      antipode_ringInverse hv.isUnit_ribbon, hv.antipode_eq]
  rw [Hopf.twistFormInvariant_eq, hR.universalInvariant_claspNeg_eq_map_braidedAntipode,
    ← LinearMap.comp_apply, hmap, Hopf.universalInvariant_clasp, Hopf.piTensorForm_pairTensor]
  by_cases h0 : ε 0 = 1
  · simp [h0, hT.apply_pos, hS]
  · simp [h0, hT.apply_neg, hS']

/-! ### Full twist forms and diagrams with zero linking matrix -/

/-- For full twist forms the number attached to the trivial one-component bottom tangle is `1`
for both signs, as for the empty diagram: surgery on the 3-sphere along the unknot with framing
`1` or `-1` gives the 3-sphere again. -/
theorem twistFormInvariant_trivial_one_of_isFullTwistForms {R : A ⊗[k] A} {v : A}
    {Tp Tm : A →ₗ[k] k} (hT : IsFullTwistForms k R v Tp Tm) (ε : Fin 1 → ℤˣ) (ε₀ : Fin 0 → ℤˣ) :
    twistFormInvariant k R v Tp Tm (trivial 1) ε = 1 ∧
      twistFormInvariant k R v Tp Tm (trivial 1) ε = twistFormInvariant k R v Tp Tm [] ε₀ := by
  rw [hT.twistFormInvariant_trivial_one, Hopf.twistFormInvariant_nil]
  exact ⟨rfl, rfl⟩

/-- For full twist forms the number attached to the trivial two-component bottom tangle and to
the arc with a zigzag is `1`, for all signs. -/
theorem twistFormInvariant_trivial_two_of_isFullTwistForms {R : A ⊗[k] A} {v : A}
    {Tp Tm : A →ₗ[k] k} (hT : IsFullTwistForms k R v Tp Tm) (ε : Fin 2 → ℤˣ) (ε' : Fin 1 → ℤˣ) :
    twistFormInvariant k R v Tp Tm (trivial 2) ε = 1 ∧
      twistFormInvariant k R v Tp Tm zigzag ε' = 1 :=
  ⟨hT.twistFormInvariant_trivial_two ε, hT.twistFormInvariant_zigzag ε'⟩

/-- Full twist forms on a diagram with crossings and zero linking matrix: for the two arcs with
two cancelling crossings the number is `1`, for all signs, as for the two arcs without
crossings. -/
theorem twistFormInvariant_reidemeisterTwo_of_isFullTwistForms {R : A ⊗[k] A} {v : A}
    {Tp Tm : A →ₗ[k] k} (hT : IsFullTwistForms k R v Tp Tm) (ε : Fin 2 → ℤˣ) :
    bottomLinkingMatrix reidemeisterTwo 2 = 0 ∧
      twistFormInvariant k R v Tp Tm reidemeisterTwo ε = 1 :=
  ⟨by decide, hT.twistFormInvariant_reidemeisterTwo ε⟩

/-- The group algebra of `ℤ/3` with the R-matrix of a primitive cube root of unity `ζ` and the
ribbon element `v = u`. It has full twist forms, `T₊` with the values `1`, `ζ²`, `ζ²` and `T₋`
with the values `1`, `ζ`, `ζ` at `1`, `g`, `g²`, and for every pair of full twist forms the
number attached to the arc with a positive curl is `T₊(v⁻¹) = -1` for the sign `1` and
`T₋(v⁻¹) = 1 + 2 ζ` for the sign `-1`, while the trivial arc has the number `1` for both
signs. -/
theorem twistFormInvariant_cyclicThree {K : Type*} [Field K] [Invertible (3 : K)] {ζ : K}
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (∃ Tp Tm : MonoidAlgebra K (Multiplicative (ZMod 3)) →ₗ[K] K,
        IsFullTwistForms K (CyclicThree.rMatrix K ζ (CyclicThree.gen K))
          (drinfeldElement K (CyclicThree.rMatrix K ζ (CyclicThree.gen K))) Tp Tm) ∧
      ∀ Tp Tm : MonoidAlgebra K (Multiplicative (ZMod 3)) →ₗ[K] K,
        IsFullTwistForms K (CyclicThree.rMatrix K ζ (CyclicThree.gen K))
          (drinfeldElement K (CyclicThree.rMatrix K ζ (CyclicThree.gen K))) Tp Tm →
        twistFormInvariant K (CyclicThree.rMatrix K ζ (CyclicThree.gen K))
            (drinfeldElement K (CyclicThree.rMatrix K ζ (CyclicThree.gen K))) Tp Tm kink ![1] =
            -1 ∧
          twistFormInvariant K (CyclicThree.rMatrix K ζ (CyclicThree.gen K))
            (drinfeldElement K (CyclicThree.rMatrix K ζ (CyclicThree.gen K))) Tp Tm kink ![-1] =
            1 + 2 * ζ ∧
          twistFormInvariant K (CyclicThree.rMatrix K ζ (CyclicThree.gen K))
            (drinfeldElement K (CyclicThree.rMatrix K ζ (CyclicThree.gen K))) Tp Tm (trivial 1)
            ![1] = 1 ∧
          twistFormInvariant K (CyclicThree.rMatrix K ζ (CyclicThree.gen K))
            (drinfeldElement K (CyclicThree.rMatrix K ζ (CyclicThree.gen K))) Tp Tm (trivial 1)
            ![-1] = 1 := by
  constructor
  · obtain ⟨Tp, p0, p1, p2⟩ := CyclicThree.exists_linearMap_gen K 1 (ζ ^ 2) (ζ ^ 2)
    obtain ⟨Tm, m0, m1, m2⟩ := CyclicThree.exists_linearMap_gen K 1 ζ ζ
    exact ⟨Tp, Tm,
      (CyclicThree.isFullTwistForms_rMatrix_gen_iff hζ Tp Tm).mpr ⟨⟨p0, p1, p2⟩, m0, m1, m2⟩⟩
  · intro Tp Tm hT
    exact ⟨(CyclicThree.twistFormInvariant_kink_rMatrix_gen hζ hT).1,
      (CyclicThree.twistFormInvariant_kink_rMatrix_gen hζ hT).2,
      hT.twistFormInvariant_trivial_one _, hT.twistFormInvariant_trivial_one _⟩

/-- A factorizable ribbon Hopf algebra of finite dimension over a field, with a non-zero left
integral `λ`, has full twist forms, they are unique, and on every diagram with zero linking
matrix the number attached to them and to signs `ε` is the value
`λ(v⁻¹)^(-σ₊) λ(v)^(-σ₋) (λ ⊗ ⋯ ⊗ λ)((v^(-ε₁) ⊗ ⋯ ⊗ v^(-εₙ)) J_T)` of the Hennings invariant on
the same diagram with the framings `ε`. -/
theorem exists_isFullTwistForms_twistFormInvariant_eq_surgeryValue {K : Type*} {B : Type*}
    [Field K] [Ring B] [HopfAlgebra K B] [Module.Finite K B] {R : B ⊗[K] B} {v : B}
    (hv : IsRibbonElement K R v) (hF : IsFactorizable K R) {lam : B →ₗ[K] K}
    (hlam : IsLeftIntegralOn K lam) (hlam0 : lam ≠ 0) :
    ∃ Tp Tm : B →ₗ[K] K, IsFullTwistForms K R v Tp Tm ∧
      (∀ Tp' Tm' : B →ₗ[K] K, IsFullTwistForms K R v Tp' Tm' → Tp' = Tp ∧ Tm' = Tm) ∧
      ∀ (n : ℕ) (w : List (List Diagram.Elementary)) (ε : Fin n → ℤˣ),
        bottomLinkingMatrix w n = 0 →
        twistFormInvariant K R v Tp Tm w ε =
          Hennings.surgeryValue K R v lam w (fun i => (ε i : ℤ)) := by
  obtain ⟨-, -, -, L, -, -, hT, huniq, h⟩ :=
    Hennings.exists_claspForm_twistFormInvariant_eq_surgeryValue K B R v hv hF lam hlam hlam0
  exact ⟨L v, L (Ring.inverse v), hT, huniq, h⟩

end Hopf.UniversalInvariantSanity
