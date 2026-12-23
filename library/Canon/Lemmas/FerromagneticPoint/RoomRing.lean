/-
Rings of four rooms in a network.
-/
import Canon.Lemmas.FerromagneticPoint.BestGuess

/-!
# Rings of four rooms in a network

Four square rooms of the plane are mapped to a network such that they form a ring: each room has a
gate in its left side, which is a gate of the room before, and a gate in its upper side, which leads
to the next one.  The gates can be moved.

## Main definitions

* `AdditionalLemmas.RandomBond.planeEnds`: the square lattice.
* `AdditionalLemmas.RandomBond.IsRoomRing`: a ring of four rooms.
-/

open ComparisonTheorems.RandomBond

namespace AdditionalLemmas.RandomBond

/-- The two faces at a bond of the plane. -/
def planeEnds (e : ℤ × ℤ × Fin 2) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((e.1, e.2.1), if e.2.2 = 0 then (e.1, e.2.1 - 1) else (e.1 - 1, e.2.1))

/-- The hidden faces of a square room of width `m` in the plane, between the gap above the face `g`
in its left side and the gap to the right of the face `g'` in its upper side. -/
def planeCore (m : ℤ) (g g' : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {v | (g.1 < v.1 ∧ v.1 < g.1 + m) ∧ g'.2 - m < v.2 ∧ v.2 < g'.2}

/-- The told faces on the rim of the room between the two gaps. -/
def planeArc (g g' : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {v | v.1 = g.1 ∧ g.2 < v.2 ∧ v.2 ≤ g'.2 ∨ v.2 = g'.2 ∧ g.1 ≤ v.1 ∧ v.1 ≤ g'.1}

variable {V E X : Type*}

/-- **A ring of four rooms** in a network.  The frames `φ i` and `χ i` map the faces and the bonds
of the plane to the network.  For every choice `w` of four gates the room `i` lies in the frame `i`,
between the gate `left (w i)` in its left side and the gate `top (w (i + 1))` in its upper side. All
spins outside the open rooms are told, and the class `u` is represented by a wall that runs through
the rooms and through at most `N` further bonds. -/
structure IsRoomRing (ends : E → V × V) (K₀ : Set V) (u : E → ZMod 2) (φ : Fin 4 → ℤ × ℤ → V)
    (χ : Fin 4 → ℤ × ℤ × Fin 2 → E) (left top : X → ℤ × ℤ) (M m N : ℕ) : Prop where
  ends_eq (i : Fin 4) (e : ℤ × ℤ × Fin 2) : ends (χ i e) = Prod.map (φ i) (φ i) (planeEnds e) ∨
    ends (χ i e) = (Prod.map (φ i) (φ i) (planeEnds e)).swap
  exists_eq (i : Fin 4) (v : ℤ × ℤ) (e : E) (h : (ends e).1 = φ i v ∨ (ends e).2 = φ i v) :
    ∃ e', χ i e' = e ∧ ((planeEnds e').1 = v ∨ (planeEnds e').2 = v)
  injOn (i : Fin 4) : Set.InjOn (φ i) {v | (-M ≤ v.1 ∧ v.1 ≤ M + m) ∧ -M - m ≤ v.2 ∧ v.2 ≤ M}
  injOn' (i : Fin 4) :
    Set.InjOn (χ i) {e | (-M ≤ e.1 ∧ e.1 ≤ M + m) ∧ -M - m ≤ e.2.1 ∧ e.2.1 ≤ M}
  le_card : M ^ 2 ≤ Nat.card X
  left_injective : Function.Injective left
  top_injective : Function.Injective top
  le_left (x : X) : -M ≤ (left x).1 ∧ (left x).1 ≤ M
  le_top (x : X) : -M ≤ (top x).2 ∧ (top x).2 ≤ M
  le_sub (x y : X) : ((left x).2 + 4 * M < (top y).2 ∧ (top y).2 + 4 * M ≤ (left x).2 + m) ∧
    (left x).1 + 4 * M ≤ (top y).1 ∧ (top y).1 + 4 * M ≤ (left x).1 + m
  /-- The hidden spins of a room are neither in another room nor on its rim. -/
  ne (w : Fin 4 → X) (i j : Fin 4) (hij : i ≠ j) (v v' : ℤ × ℤ)
    (hv : v ∈ planeCore m (left (w i)) (top (w (i + 1))))
    (hv' : ((left (w j)).1 ≤ v'.1 ∧ v'.1 ≤ (left (w j)).1 + m) ∧
      (top (w (j + 1))).2 - m ≤ v'.2 ∧ v'.2 ≤ (top (w (j + 1))).2) : φ i v ≠ φ j v'
  /-- The spins in `K₀` are told. -/
  notMem (w : Fin 4 → X) (i : Fin 4) (v : ℤ × ℤ)
    (hv : v ∈ planeCore m (left (w i)) (top (w (i + 1)))) : φ i v ∉ K₀
  /-- The wall. -/
  wall (w : Fin 4 → X) : ∃ σ : V → ZMod 2, (∀ v ∈ K₀, σ v = 0) ∧
    (∀ i e, ((planeEnds e).1 ∈ planeCore m (left (w i)) (top (w (i + 1))) ∨
        (planeEnds e).2 ∈ planeCore m (left (w i)) (top (w (i + 1)))) →
      u (χ i e) + cut ends σ (χ i e) =
        border planeEnds (planeArc (left (w i)) (top (w (i + 1)))) e) ∧
    ∃ S : Finset E, S.card ≤ N ∧ ∀ e ∉ S, (∀ i, ∀ v ∈ planeCore m (left (w i)) (top (w (i + 1))),
      (ends e).1 ≠ φ i v ∧ (ends e).2 ≠ φ i v) → u e + cut ends σ e = 0

end AdditionalLemmas.RandomBond
