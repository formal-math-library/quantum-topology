import Canon.GaussDiagram.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Reidemeister moves on Gauss diagrams and virtual links

The three Reidemeister moves, read on Gauss diagrams, make sense for every Gauss diagram, whether
or not it comes from a diagram in the plane.  Gauss diagrams up to these moves are virtual links.

## Main definitions

* `GaussDiagramB.next`: the permutation of the arrow ends that steps along the circles.
* `GaussDiagramB.IsSubdiagram`: the diagram induced on a subset of the arrows.
* `GaussDiagramB.Iso`: renumbering of the circles and of the arrows.
* `GaussDiagramB.VirtualEquiv.IsOmega1Move`, `GaussDiagramB.VirtualEquiv.IsOmega2Move`,
  `GaussDiagramB.VirtualEquiv.IsOmega3Move`: the moves.
* `GaussDiagramB.VirtualEquiv.Step`: a renumbering, or one move.
* `GaussDiagramB.VirtualEquiv`: the equivalence relation that the steps generate.  Its classes
  on `n` circles are the virtual links with `n` components, and the virtual knots for `n = 1`.
-/

namespace GaussDiagramB

variable {n : ℕ}

/-- The permutation of the arrow ends that sends each end to the one after it on its oriented
circle. -/
def next (D : GaussDiagramB n) : Equiv.Perm (Fin D.arrows × Bool) :=
  (List.ofFn fun i => (D.circle i).formPerm (D.nodup i)).prod

/-- The ends `x` and `y` are neighbours on a circle: one of them comes right after the other. -/
def Adjacent (D : GaussDiagramB n) (x y : Fin D.arrows × Bool) : Prop :=
  D.next x = y ∨ D.next y = x

instance (D : GaussDiagramB n) (x y : Fin D.arrows × Bool) : Decidable (D.Adjacent x y) := by
  unfold Adjacent; infer_instance

/-- Filtering two lists that are rotations of each other gives rotations of each other. -/
theorem isRotated_filter {α : Type*} (p : α → Bool) {l₁ l₂ : List α} (h : l₁ ~r l₂) :
    l₁.filter p ~r l₂.filter p := by
  obtain ⟨k, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod, List.filter_append]
  have e : l₁.filter p =
      (l₁.take (k % l₁.length)).filter p ++ (l₁.drop (k % l₁.length)).filter p := by
    rw [← List.filter_append, List.take_append_drop]
  rw [e]
  exact List.isRotated_append

/-- The elements of a cyclic word that satisfy `p`, in their cyclic order. -/
def filterCycle {α : Type*} (p : α → Bool) : Cycle α → Cycle α :=
  Quotient.map' (List.filter p) fun _ _ h => isRotated_filter p h

/-- `D` is the diagram that `D'` induces on the arrows in the range of the injection `ι`: on every
circle the word of `D`, with its arrows renamed by `ι`, is the word of `D'` without the ends of the
arrows outside the range of `ι`, and `ι` respects the signs. -/
def IsSubdiagram (D D' : GaussDiagramB n) (ι : Fin D.arrows → Fin D'.arrows) : Prop :=
  Function.Injective ι ∧
    (∀ i, (D.circle i).map (Prod.map ι id) =
      filterCycle (fun e => decide (∃ b, ι b = e.1)) (D'.circle i)) ∧
    ∀ b, D.sign b = D'.sign (ι b)

instance (D D' : GaussDiagramB n) (ι : Fin D.arrows → Fin D'.arrows) :
    Decidable (IsSubdiagram D D' ι) := by
  unfold IsSubdiagram; infer_instance

/-- Two Gauss diagrams differ only in the numbering of their circles and of their arrows: a
permutation `ρ` of the circles and a bijection `σ` between the arrows carry the cyclic word of each
circle `i` of `D` to the cyclic word of the circle `ρ i` of `D'`, and keep the signs.  Since the
circles are stored as cyclic words, this is the relation of being carried to each other by an
orientation-preserving homeomorphism between the unions of the circles. -/
def Iso (D D' : GaussDiagramB n) : Prop :=
  ∃ (ρ : Equiv.Perm (Fin n)) (σ : Fin D.arrows ≃ Fin D'.arrows),
    (∀ i, (D.circle i).map (Prod.map σ id) = D'.circle (ρ i)) ∧ ∀ a, D.sign a = D'.sign (σ a)

instance (D D' : GaussDiagramB n) : Decidable (D.Iso D') := by
  unfold Iso; infer_instance

/-- The end `x` comes right before `y` on a circle if `o = 1`, and right after `y` if `o = -1`. -/
def Follows (D : GaussDiagramB n) (o : ℤˣ) (x y : Fin D.arrows × Bool) : Prop :=
  (o = 1 ∧ D.next x = y) ∨ (o = (-1) ∧ D.next y = x)

instance (D : GaussDiagramB n) (o : ℤˣ) (x y : Fin D.arrows × Bool) :
    Decidable (D.Follows o x y) := by
  unfold Follows; infer_instance

/-- The exchange of arrow ends in a triangle move on the arrows `a`, `b`, `c`: the tails of `a`
and `b`, the head of `a` and the tail of `c`, and the heads of `b` and `c` change places. -/
def triangleSwap {m : ℕ} (a b c : Fin m) : Equiv.Perm (Fin m × Bool) :=
  Equiv.swap (tail a) (tail b) * Equiv.swap (head a) (tail c) * Equiv.swap (head b) (head c)

namespace VirtualEquiv

/-- The first Reidemeister move on Gauss diagrams: `D'` is `D` with one more arrow `a`, whose two
ends are neighbours on a circle.  The new arrow may have either sign and either direction. -/
def IsOmega1Move (D D' : GaussDiagramB n) : Prop :=
  ∃ (a : Fin D'.arrows) (ι : Fin D.arrows → Fin D'.arrows),
    (∀ x, (∃ y, ι y = x) ↔ x ≠ a) ∧ D'.Adjacent (tail a) (head a) ∧ IsSubdiagram D D' ι

instance (D D' : GaussDiagramB n) : Decidable (IsOmega1Move D D') := by
  unfold IsOmega1Move; infer_instance

/-- The second Reidemeister move on Gauss diagrams: `D'` is `D` with two more arrows `a` and `b`
of opposite signs, whose tails are neighbours on a circle and whose heads are neighbours on a
circle. -/
def IsOmega2Move (D D' : GaussDiagramB n) : Prop :=
  ∃ (a b : Fin D'.arrows) (ι : Fin D.arrows → Fin D'.arrows),
    a ≠ b ∧ (∀ x, (∃ y, ι y = x) ↔ x ≠ a ∧ x ≠ b) ∧ D'.sign a * D'.sign b = (-1) ∧
      D'.Adjacent (tail a) (tail b) ∧ D'.Adjacent (head a) (head b) ∧ IsSubdiagram D D' ι

instance (D D' : GaussDiagramB n) : Decidable (IsOmega2Move D D') := by
  unfold IsOmega2Move; infer_instance

/-- The third Reidemeister move on Gauss diagrams, in all its oriented versions.  Three strands
`T`, `M`, `B` (top, middle, bottom) cross in pairs: arrow `a` runs from `T` to `M`, arrow `b` from
`T` to `B` and arrow `c` from `M` to `B`, and on each strand the two ends are neighbours.  The move
exchanges the two ends on each strand, keeps all signs, and allows the arrows to be renumbered.
In a triangle drawn in the plane the signs fix the orders up to reversing all three: if `b` comes
before `c` on `B` for `o = 1` and after it for `o = -1`, then the order of `a`, `b` on `T` is
given by `o * sign a * sign c` and that of `a`, `c` on `M` by `o * sign a * sign b`. -/
def IsOmega3Move (D D' : GaussDiagramB n) : Prop :=
  ∃ (a b c : Fin D.arrows) (o : ℤˣ) (σ : Fin D.arrows ≃ Fin D'.arrows),
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      D.Follows (o * D.sign a * D.sign c) (tail a) (tail b) ∧
      D.Follows (o * D.sign a * D.sign b) (head a) (tail c) ∧
      D.Follows o (head b) (head c) ∧
      (∀ i, D'.circle i = (D.circle i).map (Prod.map σ id ∘ triangleSwap a b c)) ∧
      ∀ x, D'.sign (σ x) = D.sign x

instance (D D' : GaussDiagramB n) : Decidable (IsOmega3Move D D') := by
  unfold IsOmega3Move; infer_instance

/-- One step between Gauss diagrams: a renumbering of the circles and of the arrows, or one of
the three moves, the first and the second from the diagram with fewer arrows to the one with
more. -/
def Step (D D' : GaussDiagramB n) : Prop :=
  D.Iso D' ∨ IsOmega1Move D D' ∨ IsOmega2Move D D' ∨ IsOmega3Move D D'

instance (D D' : GaussDiagramB n) : Decidable (Step D D') := by
  unfold Step; infer_instance

end VirtualEquiv

/-- Two Gauss diagrams on `n` circles give the same virtual link, a virtual knot if `n = 1`: they
are joined by a finite chain of renumberings and Reidemeister moves on Gauss diagrams, each applied
in either direction.

See more: cdm-vassiliev-book p.35
Convention: diagrams are taken up to renumbering of the circles and of the arrows, so components are not numbered; each move is taken in all its oriented versions, the third in all eight, which generate the same equivalence as the two versions drawn in the book, by the result of Östlund quoted there. -/
def VirtualEquiv (D D' : GaussDiagramB n) : Prop :=
  Relation.EqvGen VirtualEquiv.Step D D'

end GaussDiagramB
