import Mathlib.Data.Int.Notation

/-!
# The discs that generate the operations of a Calabi–Yau A∞ category

For a set `Λ` of objects, an open interval runs from one object to another.  A disc with marked
intervals on its boundary, each incoming or outgoing, is an operation; the free parts of the
boundary are labelled by objects.

## Main definitions

* `ChainFactorization.arcs`: the intervals between consecutive members of a sequence of objects.
* `ChainFactorization.Disc`: the generating operations, with their intervals and their degree.
-/

universe u

namespace ChainFactorization

variable {Λ : Type u}

/-- The intervals between consecutive members of a sequence of objects. -/
def arcs (L : List Λ) : List (Λ × Λ) := L.zip L.tail

theorem arcs_cons_cons (a b : Λ) (L : List Λ) : arcs (a :: b :: L) = (a, b) :: arcs (b :: L) :=
  rfl

theorem arcs_append (L : List Λ) (M : List Λ) (hL : L ≠ []) (hM : M ≠ []) :
    arcs (L ++ M) = arcs L ++ (L.getLast hL, M.head hM) :: arcs M := by
  induction L with
  | nil => exact absurd rfl hL
  | cons a L ih =>
    rcases L with _ | ⟨b, L⟩
    · rcases M with _ | ⟨c, M⟩
      · exact absurd rfl hM
      · rfl
    · rw [List.cons_append, List.cons_append, arcs_cons_cons,
        ← List.cons_append, ih (List.cons_ne_nil _ _), arcs_cons_cons, List.cons_append,
        List.getLast_cons (List.cons_ne_nil _ _)]

variable (Λ) in
/-- The generating discs: the operation on a path of at least two composable intervals, the unit
at an object, the pairing and the copairing of two opposite intervals.

See more: costello-tcft-calabi-yau p.36
See more: costello-tcft-calabi-yau p.35
Convention: the disc with one input and one output is the identity, so it is no generator; relations and symmetries are imposed on the functors, not on the discs. -/
inductive Disc : Type u
  /-- The operation on the intervals between consecutive members of `L`. -/
  | mult (L : List Λ) (h : 3 ≤ L.length) : Disc
  /-- The unit at `a`. -/
  | unit (a : Λ) : Disc
  /-- The pairing of `(a, b)` with `(b, a)`. -/
  | pairing (a b : Λ) : Disc
  /-- The inverse of the pairing. -/
  | copairing (a b : Λ) : Disc

/-- The first and last member of a sequence, as one interval. -/
def span (L : List Λ) (h : L ≠ []) : Λ × Λ := (L.head h, L.getLast h)

namespace Disc

/-- The incoming intervals of a disc. -/
def source : Disc Λ → List (Λ × Λ)
  | mult L _ => arcs L
  | unit _ => []
  | pairing a b => [(a, b), (b, a)]
  | copairing _ _ => []

/-- The outgoing intervals of a disc. -/
def target : Disc Λ → List (Λ × Λ)
  | mult L h => [span L (List.ne_nil_of_length_pos (by omega))]
  | unit a => [(a, a)]
  | pairing _ _ => []
  | copairing a b => [(a, b), (b, a)]

/-- The homological degree of a disc in dimension `d`: the operation on `n` inputs has degree
`n - 2`, the pairing `d`, the copairing `-d`. -/
def deg (d : ℤ) : Disc Λ → ℤ
  | mult L _ => (L.length : ℤ) - 3
  | unit _ => 0
  | pairing _ _ => d
  | copairing _ _ => -d

end Disc

end ChainFactorization
