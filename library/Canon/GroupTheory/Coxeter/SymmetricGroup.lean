import Canon.CategoryTheory.Coherence.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Lattice.Nat

namespace Equiv.Perm

variable (n : ℕ)

noncomputable def coxeterLength (w : Perm (Fin (n + 1))) : ℕ :=
  sInf {m | ∃ l : List (Fin n), l.length = m ∧ (l.map (coxeterGen n)).prod = w}

def IsReducedWord (l : List (Fin n)) : Prop :=
  coxeterLength n (l.map (coxeterGen n)).prod = l.length

noncomputable def longestElement : Perm (Fin (n + 1)) :=
  Classical.choose (Finite.exists_max (coxeterLength n))

def youngSubgroup (J : Set (Fin n)) : Subgroup (Perm (Fin (n + 1))) :=
  Subgroup.closure (coxeterGen n '' J)

def minLengthLeftCosetReps (J : Set (Fin n)) : Set (Perm (Fin (n + 1))) :=
  {w | ∀ u ∈ youngSubgroup n J, coxeterLength n w ≤ coxeterLength n (w * u)}

def minLengthRightCosetReps (J : Set (Fin n)) : Set (Perm (Fin (n + 1))) :=
  {w | ∀ u ∈ youngSubgroup n J, coxeterLength n w ≤ coxeterLength n (u * w)}

def kroneckerDeltaOne (R : Type*) [Zero R] [One R] (w : Perm (Fin (n + 1))) : R :=
  (Pi.single (1 : Perm (Fin (n + 1))) (1 : R) : Perm (Fin (n + 1)) → R) w

def wiringLevel (l : List (Fin n)) (t : ℕ) : Perm (Fin (n + 1)) :=
  ((l.drop (l.length - t)).map (coxeterGen n)).prod

def wiringCrossings (l : List (Fin n)) (a b : Fin (n + 1)) : ℕ :=
  ((Finset.range l.length).filter fun t =>
    ¬(wiringLevel n l t a < wiringLevel n l t b ↔
      wiringLevel n l (t + 1) a < wiringLevel n l (t + 1) b)).card

end Equiv.Perm
