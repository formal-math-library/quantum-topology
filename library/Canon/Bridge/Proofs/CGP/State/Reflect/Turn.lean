import Canon.Bridge.Proofs.CGP.State.Reflect.Graph

/-!
# Sliced diagrams turned over

A sliced diagram is turned over by reading its slices from the top to the bottom and each line from
right to left: maxima become minima, a crossing keeps its strands and changes the upper one, and
a coupon takes the turned label. The directions of the ends stay, so ends of one direction are
still joined as in the diagram.

## Main definitions

* `Canon.SlicedTangle.turned`.

## Main results

* `Canon.SlicedTangle.turned_id`.
-/

noncomputable section

namespace Canon.SlicedTangle

variable {r : ℕ} [r.AtLeastTwo]

/-- An elementary tangle turned over. -/
def Generator.turnedOver :
    Generator (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) →
      Generator (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
  | .crossing a b o => .crossing a b !o
  | .cup a => .cap a.flip
  | .cap a => .cup a.flip
  | @Generator.coupon _ _ s t box => .coupon (turnedLabel ⟨s, t, box⟩).box

lemma Generator.src_turned
    (g : Generator (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))) :
    g.turnedOver.src = g.tgt.reverse := by
  cases g with
  | crossing a b o => rfl
  | cup a => simp [turnedOver, src, tgt]
  | cap a => rfl
  | @coupon s t box => exact bottom_turnedLabel ⟨s, t, box⟩

lemma Generator.tgt_turned
    (g : Generator (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))) :
    g.turnedOver.tgt = g.src.reverse := by
  cases g with
  | crossing a b o => rfl
  | cup a => rfl
  | cap a => simp [turnedOver, src, tgt]
  | @coupon s t box => exact top_turnedLabel ⟨s, t, box⟩

/-- A slice turned over. -/
def Slice.turnedOver (x : Slice (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))) :
    Slice (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) where
  left := x.right.reverse
  gen := x.gen.turnedOver
  right := x.left.reverse

lemma Slice.src_turned
    (x : Slice (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))) :
    x.turnedOver.src = x.tgt.reverse := by
  simp [turnedOver, src, tgt, Generator.src_turned]

lemma Slice.tgt_turned
    (x : Slice (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))) :
    x.turnedOver.tgt = x.src.reverse := by
  simp [turnedOver, src, tgt, Generator.tgt_turned]

lemma IsPath.turnedOver :
    ∀ {w : List (Slice (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)))}
      {s t : List (TangleEnd (UnrolledWeightModule r))},
      IsPath s w t → IsPath t.reverse (w.reverse.map Slice.turnedOver) s.reverse
  | [], _, _, h => congrArg List.reverse h.symm
  | x :: w, s, t, h => by
    rw [List.reverse_cons, List.map_append]
    exact (IsPath.turnedOver h.2).append ⟨x.src_turned, h.1 ▸ x.tgt_turned⟩

variable {s t : List (TangleEnd (UnrolledWeightModule r))}

/-- A sliced diagram turned over. -/
def turned (d : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t) :
    SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      t.reverse s.reverse :=
  ⟨d.slices.reverse.map Slice.turnedOver, d.isPath.turnedOver⟩

@[simp]
lemma slices_turned
    (d : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t) :
    d.turned.slices = d.slices.reverse.map Slice.turnedOver :=
  rfl

/-- Vertical strands turned over are vertical strands. -/
lemma turned_id : (SlicedTangle.id s :
    SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s s).turned =
      SlicedTangle.id s.reverse :=
  rfl

end Canon.SlicedTangle

end
