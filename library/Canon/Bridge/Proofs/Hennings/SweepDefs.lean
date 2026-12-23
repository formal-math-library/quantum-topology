/-
Sweeping a picture of closed curves from the bottom: the lines of edges and the word of slices.
-/
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadState.Steps
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Sweeping a picture of closed curves

A picture of `n` closed curves is given by events on every curve, `N i` of them on the `i`-th one
in their cyclic order. An event is the passage of a curve through a crossing or an extremum of
the height. The edge with the number of an event runs from it to the next one and is monotone in
the height. A sweep takes the events one by one from the bottom and keeps the line of edges that
are cut; it gives a word of slices.

## Main definitions

* `Canon.BeadCalculus.Sweep.succEv`: the next event on the same curve.
* `Canon.BeadCalculus.Sweep.Picture`: the directions, crossings and turns of a picture.
* `Canon.BeadCalculus.Sweep.Steps`: the sweeps of a picture, as an inductive relation.
* `Canon.BeadCalculus.Sweep.Picture.value`: the bead of an event for chosen legs.
-/

noncomputable section

namespace Canon.BeadCalculus.Sweep

open SlicedTangle

variable {n : ℕ} {N : Fin n → ℕ}

/-- The events of `n` curves, `N i` of them on the `i`-th; also the edges that start at them. -/
abbrev Ev (N : Fin n → ℕ) : Type := Σ i, Fin (N i)

/-- The next event on the same curve. -/
def succEv (e : Ev N) : Ev N := ⟨e.1, finRotate _ e.2⟩

/-- What a sweep needs to know of a picture: the direction of every edge (`true` upwards), for
every passage of a crossing the crossing and whether it passes over, for every crossing whether
the strand from the lower left to the upper right is on top, and for every extremum its turn
(`1` for a minimum and `-1` for a maximum run from left to right, `0` for the others). -/
structure Picture (N : Fin n → ℕ) (C : Type) where
  /-- The edge after an event points upwards. -/
  up : Ev N → Bool
  /-- The crossing of a passage and whether it passes over; `none` at an extremum. -/
  kind : Ev N → Option (C × Bool)
  /-- The strand from the lower left to the upper right is on top. -/
  leftOver : C → Bool
  /-- The turn at an extremum. -/
  turn : Ev N → ℤ

variable {C : Type} (P : Picture N C)

namespace Picture

/-- The upper event of an edge. -/
def upper (e : Ev N) : Ev N := if P.up e then succEv e else e

/-- The lower event of an edge. -/
def lower (e : Ev N) : Ev N := if P.up e then e else succEv e

/-- The end that an edge has on a line, coloured by its curve. -/
def ty (e : Ev N) : TangleEnd (Fin n) := (e.1, P.up e)

/-- The upper event of an edge lies on its curve. -/
theorem upper_fst (P : Picture N C) (e : Ev N) : (P.upper e).1 = e.1 := by
  unfold Picture.upper
  split <;> rfl

/-- The lower event of an edge lies on its curve. -/
theorem lower_fst (P : Picture N C) (e : Ev N) : (P.lower e).1 = e.1 := by
  unfold Picture.lower
  split <;> rfl

end Picture

/-- `Steps P w L B D`: the word `w` is the sweep of the events `B`, among them the crossings `D`,
and `L` is the line of edges above it. -/
inductive Steps [DecidableEq C] : List (Slice (Fin n) (NoCoupon (Fin n))) → List (Ev N) →
    Finset (Ev N) → Finset C → Prop
  | nil : Steps [] [] ∅ ∅
  | cross {w : List (Slice (Fin n) (NoCoupon (Fin n)))} {A R : List (Ev N)} {B : Finset (Ev N)}
      {D : Finset C} {a b a' b' : Ev N} {c : C} :
      Steps w (A ++ a :: b :: R) B D →
      P.upper a ∉ B → P.upper b ∉ B → P.upper a ≠ P.upper b → c ∉ D →
      P.kind (P.upper a) = some (c, P.leftOver c) →
      P.kind (P.upper b) = some (c, !P.leftOver c) →
      P.lower a' = P.upper a → P.lower b' = P.upper b → P.up a' = P.up a → P.up b' = P.up b →
      P.upper a' ∉ insert (P.upper a) (insert (P.upper b) B) →
      P.upper b' ∉ insert (P.upper a) (insert (P.upper b) B) →
      Steps (w ++ [⟨A.map P.ty, .crossing (P.ty a) (P.ty b) (P.leftOver c), R.map P.ty⟩])
        (A ++ b' :: a' :: R) (insert (P.upper a) (insert (P.upper b) B)) (insert c D)
  | cup {w : List (Slice (Fin n) (NoCoupon (Fin n)))} {A R : List (Ev N)} {B : Finset (Ev N)}
      {D : Finset C} {a b : Ev N} :
      Steps w (A ++ R) B D →
      P.lower a ∉ B → P.lower b = P.lower a → P.up b = (!P.up a) →
      P.kind (P.lower a) = none → P.turn (P.lower a) = (if P.up a then 0 else 1) →
      P.upper a ∉ insert (P.lower a) B → P.upper b ∉ insert (P.lower a) B →
      Steps (w ++ [⟨A.map P.ty, .cup (P.ty a), R.map P.ty⟩])
        (A ++ a :: b :: R) (insert (P.lower a) B) D
  | cap {w : List (Slice (Fin n) (NoCoupon (Fin n)))} {A R : List (Ev N)} {B : Finset (Ev N)}
      {D : Finset C} {a b : Ev N} :
      Steps w (A ++ a :: b :: R) B D →
      P.upper a ∉ B → P.upper b = P.upper a → P.up b = (!P.up a) →
      P.kind (P.upper a) = none → P.turn (P.upper a) = (if P.up a then -1 else 0) →
      Steps (w ++ [⟨A.map P.ty, .cap (P.ty a), R.map P.ty⟩])
        (A ++ R) (insert (P.upper a) B) D

/-- A word of slices is a path from the empty line to its line of edges. -/
theorem Steps.isPath [DecidableEq C] {w : List (Slice (Fin n) (NoCoupon (Fin n)))} {L : List (Ev N)}
    {B : Finset (Ev N)} {D : Finset C} (h : Steps P w L B D) :
    IsPath [] w (L.map P.ty) := by
  induction h with
  | nil => rfl
  | cross _ _ _ _ _ _ _ hla hlb ha hb _ _ ih =>
    refine ih.append ⟨?_, ?_⟩
    · simp [Slice.src, Generator.src]
    · have ea := congrArg Sigma.fst hla
      have eb := congrArg Sigma.fst hlb
      rw [Picture.lower_fst, Picture.upper_fst] at ea eb
      simp [IsPath, Slice.tgt, Generator.tgt, Picture.ty, ha, hb, ea, eb]
  | cup _ _ hlo hb _ _ _ _ ih =>
    have eb := congrArg Sigma.fst hlo
    rw [Picture.lower_fst, Picture.lower_fst] at eb
    refine ih.append ⟨?_, ?_⟩
    · simp [Slice.src, Generator.src]
    · simp [IsPath, Slice.tgt, Generator.tgt, Picture.ty, TangleEnd.flip, hb, eb]
  | cap _ _ hup hb _ _ ih =>
    have eb := congrArg Sigma.fst hup
    rw [Picture.upper_fst, Picture.upper_fst] at eb
    refine ih.append ⟨?_, ?_⟩
    · simp [Slice.src, Generator.src, Picture.ty, TangleEnd.flip, hb, eb]
    · simp [IsPath, Slice.tgt, Generator.tgt]

section Beads

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : TensorProduct k H H} {v : H}

/-- The bead at an extremum with the given turn. -/
def turnValue (hv : IsRibbonElement R v) (t : ℤ) : H :=
  if t = 1 then balancedElement hv
  else if t = -1 then HopfAlgebra.antipode k (balancedElement hv) else 1

theorem turnValue_cup (hv : IsRibbonElement R v) (up : Bool) :
    turnValue hv (if up then 0 else 1) = cupValue hv up := by
  cases up <;> simp [turnValue, cupValue]

theorem turnValue_cap (hv : IsRibbonElement R v) (up : Bool) :
    turnValue hv (if up then -1 else 0) = capValue hv up := by
  cases up <;> simp [turnValue, capValue]

/-- The bead of an event when the pair `f c` of legs is chosen at each crossing `c`: the second
leg on the upper strand, the first on the lower, the antipode acting on upward strands. -/
def Picture.value (hv : IsRibbonElement R v) (f : C → H × H) (p : Ev N) : H :=
  match P.kind p with
  | some (c, o) => BeadState.leg (k := k) (P.up p) (if o then (f c).2 else (f c).1)
  | none => turnValue hv (P.turn p)

/-- The product of the beads of the `m` events after the event `a`, later ones to the left. -/
def runProd {H : Type*} [Ring H] (g : Ev N → H) (a : Ev N) : ℕ → H
  | 0 => 1
  | m + 1 => g (succEv^[m + 1] a) * runProd g a m

end Beads

/-- The value of a linear form on the product of all events of the `i`-th curve. -/
def curveValue {k H : Type*} [CommRing k] [Ring H] [Algebra k H] (μ : H →ₗ[k] k) (g : Ev N → H)
    (i : Fin n) : k :=
  if h : 0 < N i then μ (runProd g ⟨i, ⟨N i - 1, by omega⟩⟩ (N i)) else μ 1

end Canon.BeadCalculus.Sweep

end
