/-
A link diagram cut open along a window with two arcs.
-/
import Canon.Lemmas.BarNatan.HoleCut
import Canon.Lemmas.BarNatan.RegionCriterion

/-!
# A saddle in a window

A record without ends is cut into small disks around its crossings and a window with four ends.
The arcs and regions outside are given on the ends and the darts, with the criterion that makes
them the regions of a picture, and the conditions under which a record is that picture with one
of the crossingless diagrams in the window.

## Main definitions

* `BarNatan.SaddleCut`;
* `BarNatan.SaddleCut.Fits`.
-/

noncomputable section

namespace BarNatan

/-- The seam of a window: the ends are paired by `τ`. -/
def windowSeam {D : Type*} (τ : Fin 4 → Fin 4) : Fin 4 ⊕ D → Fin 4 ⊕ D := Sum.map τ id

theorem windowSeam_involutive {D : Type*} {τ : Fin 4 → Fin 4} (hτ : Function.Involutive τ) :
    Function.Involutive (windowSeam (D := D) τ) := by
  rintro (q | d)
  exacts [congrArg Sum.inl (hτ q), rfl]

/-- The ends and darts around the holes: one further on the same circle. -/
def windowRot {n : ℕ} : Fin 4 ⊕ (Fin n × ZMod 4) → Fin 4 ⊕ (Fin n × ZMod 4) :=
  Sum.map (· + 1) fun d => (d.1, d.2 + 1)

/-- The arcs and regions outside a window of a record, between its ends and the darts. -/
structure SaddleCut (X : OrientedTangleDiagram []) where
  /-- Whether the strand at the end `0` enters the window. -/
  enters : Bool
  /-- The arc at an end or dart. -/
  next : Fin 4 ⊕ (Fin X.numCrossings × ZMod 4) → Fin 4 ⊕ (Fin X.numCrossings × ZMod 4)
  next_next : ∀ x, next (next x) = x
  /-- Whether an arc starts at an end or dart. -/
  start : Fin 4 ⊕ (Fin X.numCrossings × ZMod 4) → Bool
  start_inl : ∀ q, start (Sum.inl q) = ![!enters, enters, !enters, enters] q
  start_inr : ∀ d, start (Sum.inr d) = X.start (Sum.inr ⟨d.1, d.2⟩)
  start_next : ∀ x, start (next x) = !start x
  /-- The number of closed arcs. -/
  loops : ℕ
  /-- The number of regions. -/
  regions : ℕ
  /-- The region on the piece of circle that ends at an end or dart. -/
  region : Fin 4 ⊕ (Fin X.numCrossings × ZMod 4) → Fin regions
  /-- The outer region. -/
  outer : Fin regions
  /-- The two sides of a closed arc. -/
  sides : Fin loops → Sym2 (Fin regions)
  /-- The left side of a closed arc. -/
  left : Fin loops → Fin regions
  left_mem : ∀ l, left l ∈ sides l
  face : ∀ x, region (windowRot (next x)) = region x
  connected : ∀ f : Fin regions → Bool, (∀ x, f (region (next x)) = f (region x)) →
    (∀ l, ((sides l).map f).IsDiag) → ∀ r r', f r = f r'
  potential : ∀ z : Fin 4 ⊕ (Fin X.numCrossings × ZMod 4) → ZMod 2, (∀ x, z (next x) = z x) →
    (∀ c, ∑ p : ZMod 4, z (Sum.inr (c, p)) = 0) → ∑ q, z (Sum.inl q) = 0 →
    ∀ m : Fin loops → ZMod 2, ∃ f : Fin regions → ZMod 2,
      (∀ x, f (region x) + f (region (next x)) = z x) ∧ ∀ l, sideSum f (sides l) = m l

namespace SaddleCut

variable {X : OrientedTangleDiagram []} (C : SaddleCut X)

theorem next_involutive : Function.Involutive C.next := C.next_next

/-- The closed curves through the window when its ends are paired by `τ`. -/
abbrev Through {τ : Fin 4 → Fin 4} (hτ : Function.Involutive τ) : Type :=
  ClosedCurve C.next_involutive (windowSeam_involutive (D := Fin X.numCrossings × ZMod 4) hτ)

/-- A record `U` has the arcs, regions and closed curves of the picture with the ends paired by
`τ` and the window's regions numbered by `ρ`. -/
structure Fits {τ : Fin 4 → Fin 4} (hτ : Function.Involutive τ) (ρ : Fin 4 → Fin 3)
    (U : OrientedTangleDiagram []) where
  /-- The crossing that a crossing becomes. -/
  crossing : Fin X.numCrossings ≃ Fin U.numCrossings
  /-- The rotation at a crossing. -/
  turn : Fin X.numCrossings → Fin 4
  pair : ∀ d d', through C.next (windowSeam τ) (Sum.inr d) = Sum.inr d' →
    U.arcs.pair (TangleDiagram.relabel crossing turn (Sum.inr ⟨d.1, d.2⟩)) =
      TangleDiagram.relabel crossing turn (Sum.inr ⟨d'.1, d'.2⟩)
  over : ∀ c, U.oddOver (crossing c) = (X.oddOver c != decide (turn c = 1 ∨ turn c = 3))
  start : ∀ d : Fin X.numCrossings × ZMod 4,
    U.start (TangleDiagram.relabel crossing turn (Sum.inr ⟨d.1, d.2⟩)) = C.start (Sum.inr d)
  /-- The region that a region lies in. -/
  val : Fin C.regions → Fin U.regions
  val_region : ∀ d : Fin X.numCrossings × ZMod 4, val (C.region (Sum.inr d)) =
    U.region (TangleDiagram.relabel crossing turn (Sum.inr ⟨d.1, d.2⟩))
  val_port : ∀ q q', ρ (q - 1) = ρ (q' - 1) →
    val (C.region (Sum.inl q)) = val (C.region (Sum.inl q'))
  val_outer : val C.outer = U.base none
  /-- The closed curve that a closed arc or a closed curve through the window becomes. -/
  loop : Fin C.loops ⊕ C.Through hτ ≃ Fin U.arcs.loops
  sides_arc : ∀ l, U.sides (loop (Sum.inl l)) = (C.sides l).map val
  left_arc : ∀ l, U.left (loop (Sum.inl l)) = val (C.left l)
  sides_through : ∀ x (c : C.Through hτ), Quotient.mk _ x = c.1 →
    U.sides (loop (Sum.inr c)) = s(val (C.region x), val (C.region (C.next x)))
  left_through : ∀ x (c : C.Through hτ), Quotient.mk _ x = c.1 → C.start x = true →
    U.left (loop (Sum.inr c)) = val (C.region (C.next x))

end SaddleCut

end BarNatan

end
