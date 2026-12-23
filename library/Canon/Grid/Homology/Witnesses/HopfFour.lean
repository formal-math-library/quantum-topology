/-
Hat grid homology of the four by four diagram of the Hopf link in its lower Alexander gradings.
-/
import Canon.Grid.Homology
import Canon.Lemmas.Grid.HopfFour
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Hat grid homology of the Hopf link diagram

For `Grid.Diagram.hopfFour`, with the variables of the columns `0` and `1` (one on each of the two
components) set to zero, the generators and rectangles of three bidegrees are listed and the lists
are checked by evaluation.  Over the field with two elements each of the groups in the bidegrees
`(0, (-1/2, 1/2))`, `(0, (1/2, -1/2))` and `(-1, (-1/2, -1/2))` has dimension one, the first entry
of a multi-grading belonging to the component of column `0`.

* `Grid.Diagram.hopfFour_blockedHomology_lowHigh`, `Grid.Diagram.hopfFour_blockedHomology_highLow`,
  `Grid.Diagram.hopfFour_blockedHomology_low`: these three groups.
-/

namespace Grid

namespace Diagram

/-- The multi-grading with value `a` on the component of column `0` and `b` on every other
component, for a diagram of positive grid number. -/
def splitDegree {n : ℕ} [NeZero n] (G : Diagram n) (a b : ℚ) : G.Component → ℚ :=
  fun c => if c = G.comp 0 then a else b

/-- A family lists all generators of a bidegree of `Grid.Diagram.hopfFour` once it contains those
of total degree less than `N`, where `N` exceeds every total degree that can occur. -/
theorem hopfFour_range_eq_generators (Z : Finset (Fin 4)) (d : ℤ) (s : hopfFour.Component → ℚ)
    (N : ℕ) {q : ℕ} (b : Fin q → Equiv.Perm (Fin 4) × (Fin 4 → ℕ))
    (h1 : ∀ j, (∀ i ∈ Z, (b j).2 i = 0) ∧ hopfFour.generatorDegree (b j) = (d, s))
    (hN : ∀ x, ∑ c, hopfFour.alexander x c - ∑ c, s c < N)
    (h2 : ∀ x, ∀ k : Fin N, ∀ m ∈ List.Nat.antidiagonalTuple 4 k.1, (∀ i ∈ Z, m i = 0) →
      hopfFour.generatorDegree (x, m) = (d, s) → ∃ j, b j = (x, m)) :
    Set.range b = {g | (∀ i ∈ Z, g.2 i = 0) ∧ hopfFour.generatorDegree g = (d, s)} := by
  ext ⟨x, m⟩
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, hj⟩
    have := h1 j
    rwa [hj] at this
  · rintro ⟨hZ, hdeg⟩
    have hsum := hopfFour.sum_generatorDegree_snd (x, m)
    rw [hdeg] at hsum
    have hlt : ∑ i, m i < N := by
      have h := hN x
      have h' : ((∑ i, m i : ℕ) : ℚ) < (N : ℚ) := by
        push_cast
        linarith
      exact_mod_cast h'
    exact h2 x ⟨_, hlt⟩ m (by simp [List.Nat.mem_antidiagonalTuple]) hZ hdeg

/-- The source generators for the bidegree `lowHigh` of the hat complex of the Hopf link diagram. -/
def hopfFourLowHighSource : Fin 0 → Equiv.Perm (Fin 4) × (Fin 4 → ℕ) :=
  Fin.elim0

/-- The middle generators for the bidegree `lowHigh` of the hat complex of the Hopf link diagram. -/
def hopfFourLowHighMiddle : Fin 2 → Equiv.Perm (Fin 4) × (Fin 4 → ℕ) :=
  ![(⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩, ![0, 0, 0, 0]),
    (⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩, ![0, 0, 0, 0])]

/-- The target generators for the bidegree `lowHigh` of the hat complex of the Hopf link diagram. -/
def hopfFourLowHighTarget : Fin 1 → Equiv.Perm (Fin 4) × (Fin 4 → ℕ) :=
  ![(⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩, ![0, 0, 1, 0])]

set_option maxRecDepth 100000 in
/-- In bidegree `(0, lowHigh)` the hat grid homology of `Grid.Diagram.hopfFour` over the field
with two elements has dimension one. -/
theorem hopfFour_blockedHomology_lowHigh (S : EmptyRectB 4 → ℤˣ) :
    Nonempty (hopfFour.blockedHomology (ZMod 2) S {0, 1} (0)
      (hopfFour.splitDegree (-1 / 2) (1 / 2)) ≃ₗ[ZMod 2] ZMod 2) := by
  obtain ⟨e⟩ := hopfFour.nonempty_blockedHomology_linearEquiv_of_hints S {0, 1} (0) (1)
    rfl (hopfFour.splitDegree (-1 / 2) (1 / 2)) hopfFourLowHighSource
    hopfFourLowHighMiddle hopfFourLowHighTarget (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (hopfFour_range_eq_generators _ _ _ 4 _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel))
    (hopfFour_range_eq_generators _ _ _ 4 _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel))
    (fun i => i.elim0)
    (![[((2, 3), 0)],
    [((1, 0), 0)]])
    (by decide +kernel) (by decide +kernel) (!![1; 1] : Matrix (Fin 2) (Fin 1) (ZMod 2))
    (!![1, 0])
    (0)
    (!![0; 1])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨e.trans (LinearEquiv.funUnique (Fin 1) (ZMod 2) (ZMod 2))⟩

/-- The source generators for the bidegree `highLow` of the hat complex of the Hopf link diagram. -/
def hopfFourHighLowSource : Fin 0 → Equiv.Perm (Fin 4) × (Fin 4 → ℕ) :=
  Fin.elim0

/-- The middle generators for the bidegree `highLow` of the hat complex of the Hopf link diagram. -/
def hopfFourHighLowMiddle : Fin 2 → Equiv.Perm (Fin 4) × (Fin 4 → ℕ) :=
  ![(⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩, ![0, 0, 0, 0]),
    (⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩, ![0, 0, 0, 0])]

/-- The target generators for the bidegree `highLow` of the hat complex of the Hopf link diagram. -/
def hopfFourHighLowTarget : Fin 1 → Equiv.Perm (Fin 4) × (Fin 4 → ℕ) :=
  ![(⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩, ![0, 0, 0, 1])]

set_option maxRecDepth 100000 in
/-- In bidegree `(0, highLow)` the hat grid homology of `Grid.Diagram.hopfFour` over the field
with two elements has dimension one. -/
theorem hopfFour_blockedHomology_highLow (S : EmptyRectB 4 → ℤˣ) :
    Nonempty (hopfFour.blockedHomology (ZMod 2) S {0, 1} (0)
      (hopfFour.splitDegree (1 / 2) (-1 / 2)) ≃ₗ[ZMod 2] ZMod 2) := by
  obtain ⟨e⟩ := hopfFour.nonempty_blockedHomology_linearEquiv_of_hints S {0, 1} (0) (1)
    rfl (hopfFour.splitDegree (1 / 2) (-1 / 2)) hopfFourHighLowSource
    hopfFourHighLowMiddle hopfFourHighLowTarget (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (hopfFour_range_eq_generators _ _ _ 4 _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel))
    (hopfFour_range_eq_generators _ _ _ 4 _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel))
    (fun i => i.elim0)
    (![[((3, 0), 0)],
    [((2, 1), 0)]])
    (by decide +kernel) (by decide +kernel) (!![1; 1] : Matrix (Fin 2) (Fin 1) (ZMod 2))
    (!![1, 0])
    (0)
    (!![0; 1])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨e.trans (LinearEquiv.funUnique (Fin 1) (ZMod 2) (ZMod 2))⟩

/-- The source generators for the bidegree `low` of the hat complex of the Hopf link diagram. -/
def hopfFourLowSource : Fin 2 → Equiv.Perm (Fin 4) × (Fin 4 → ℕ) :=
  ![(⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩, ![0, 0, 0, 0]),
    (⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩, ![0, 0, 0, 0])]

/-- The middle generators for the bidegree `low` of the hat complex of the Hopf link diagram. -/
def hopfFourLowMiddle : Fin 8 → Equiv.Perm (Fin 4) × (Fin 4 → ℕ) :=
  ![(⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩, ![0, 0, 0, 0]),
    (⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩, ![0, 0, 0, 0]),
    (⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩, ![0, 0, 0, 0]),
    (⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩, ![0, 0, 0, 0]),
    (⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩, ![0, 0, 0, 0]),
    (⟨![2, 1, 3, 0], ![3, 1, 0, 2], by decide, by decide⟩, ![0, 0, 0, 0]),
    (⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩, ![0, 0, 0, 0]),
    (⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩, ![0, 0, 0, 0])]

/-- The target generators for the bidegree `low` of the hat complex of the Hopf link diagram. -/
def hopfFourLowTarget : Fin 6 → Equiv.Perm (Fin 4) × (Fin 4 → ℕ) :=
  ![(⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩, ![0, 0, 0, 0]),
    (⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩, ![0, 0, 1, 0]),
    (⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩, ![0, 0, 1, 0]),
    (⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩, ![0, 0, 0, 0]),
    (⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩, ![0, 0, 0, 1]),
    (⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩, ![0, 0, 0, 1])]

set_option maxRecDepth 100000 in
/-- In bidegree `(-1, low)` the hat grid homology of `Grid.Diagram.hopfFour` over the field
with two elements has dimension one. -/
theorem hopfFour_blockedHomology_low (S : EmptyRectB 4 → ℤˣ) :
    Nonempty (hopfFour.blockedHomology (ZMod 2) S {0, 1} (-1)
      (hopfFour.splitDegree (-1 / 2) (-1 / 2)) ≃ₗ[ZMod 2] ZMod 2) := by
  obtain ⟨e⟩ := hopfFour.nonempty_blockedHomology_linearEquiv_of_hints S {0, 1} (-1) (0)
    rfl (hopfFour.splitDegree (-1 / 2) (-1 / 2)) hopfFourLowSource
    hopfFourLowMiddle hopfFourLowTarget (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (hopfFour_range_eq_generators _ _ _ 4 _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel))
    (hopfFour_range_eq_generators _ _ _ 4 _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel))
    (![[((0, 1), 5), ((1, 2), 3), ((2, 3), 2), ((3, 0), 0)],
    [((0, 1), 1), ((1, 2), 7), ((2, 3), 6), ((3, 0), 4)]])
    (![[((1, 2), 0), ((2, 0), 5)],
    [((2, 3), 0), ((3, 0), 4)],
    [((0, 1), 3), ((1, 3), 1), ((3, 0), 5)],
    [((2, 3), 1), ((3, 0), 0)],
    [((1, 2), 3), ((2, 3), 2), ((3, 1), 4)],
    [((2, 3), 3)],
    [((0, 1), 0), ((2, 0), 2)],
    [((3, 0), 3)]])
    (by decide +kernel) (by decide +kernel) (!![0; 0; 0; 0; 0; 1; 0; 1] : Matrix (Fin 8) (Fin 1) (ZMod 2))
    (!![1, 0, 0, 0, 0, 1, 0, 0])
    (!![1, 0, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 1, 0, 1])
    (!![0, 0, 0, 0, 0, 0; 1, 1, 1, 1, 0, 0; 1, 1, 1, 0, 1, 0; 1, 0, 1, 0, 1, 0; 1, 1, 1, 1, 1, 0; 0, 0, 0, 0, 0, 0; 1, 1, 0, 1, 1, 0; 0, 0, 0, 0, 0, 0])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨e.trans (LinearEquiv.funUnique (Fin 1) (ZMod 2) (ZMod 2))⟩

end Diagram

end Grid
