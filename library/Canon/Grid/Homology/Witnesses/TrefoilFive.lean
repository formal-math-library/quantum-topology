/-
Grid homology of a grid diagram of the trefoil knot of grid number five.
-/
import Canon.Lemmas.Grid.HomologyCertificate
import Canon.Lemmas.Grid.TrefoilFive
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Field.Rat

/-!
# Hat grid homology of the `5 × 5` diagram of a trefoil

For `Grid.Diagram.trefoilFive`, with the variable of column `0` set to zero, the generators of
the bidegrees of Alexander grading at least `-1` and the rectangles leaving them are listed, and
the lists are checked by evaluation.  The results, in Alexander gradings at least `-1`:

* no group in Alexander grading greater than `1`
  (`Grid.Diagram.trefoilFive_blockedHomology_subsingleton_of_lt`);
* in Alexander grading `1`, a free module of rank one in Maslov grading `2` and nothing else, over
  any commutative ring and for any sign function
  (`Grid.Diagram.trefoilFive_blockedHomology_two_one`,
  `Grid.Diagram.trefoilFive_blockedHomology_one_subsingleton`);
* over the field with two elements, in Alexander grading `0`, dimension one in Maslov grading `1`
  and nothing else (`Grid.Diagram.trefoilFive_blockedHomology_one_zero`,
  `Grid.Diagram.trefoilFive_blockedHomology_zero_subsingleton`);
* over the field with two elements, in Alexander grading `-1`, dimension one in Maslov grading
  `0` and nothing else (`Grid.Diagram.trefoilFive_blockedHomology_zero_negOne`,
  `Grid.Diagram.trefoilFive_blockedHomology_negOne_subsingleton`).

These are the ranks of the knot Floer homology of the trefoil: one in each of the Alexander
gradings `1`, `0`, `-1`.
-/

namespace Grid

namespace Diagram

/-- The component of the link of `Grid.Diagram.trefoilFive`. -/
theorem trefoilFive_nonempty_component : Nonempty trefoilFive.Component :=
  ⟨trefoilFive.comp 0⟩

/-- The generators of bidegree `(2, 1)` of `Grid.Diagram.trefoilFive` with the variable of
column `0` set to zero. -/
def trefoilFiveGens_2_1 : Fin 1 → Equiv.Perm (Fin 5) × (Fin 5 → ℕ) :=
  ![(⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, ![0, 0, 0, 0, 0])]

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveGens_2_1` has no repetition. -/
theorem trefoilFiveGens_2_1_injective : Function.Injective trefoilFiveGens_2_1 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveGens_2_1` consists of all generators of its bidegree. -/
theorem trefoilFiveGens_2_1_range :
    Set.range trefoilFiveGens_2_1 = {g | (∀ i ∈ ({0} : Finset (Fin 5)), g.2 i = 0) ∧
      trefoilFive.generatorDegree g = (2, fun _ => ((1 : ℤ) : ℚ))} :=
  haveI := trefoilFive_nonempty_component
  trefoilFive.range_eq_generators_of_table trefoilFiveMaslov trefoilFiveAlexander
    trefoilFive_maslov trefoilFive_alexander trefoilFive_columns {0} (2) (1) trefoilFiveGens_2_1
    (by decide +kernel) (by decide +kernel)

/-- The generators of bidegree `(2, 0)` of `Grid.Diagram.trefoilFive` with the variable of
column `0` set to zero. -/
def trefoilFiveGens_2_0 : Fin 0 → Equiv.Perm (Fin 5) × (Fin 5 → ℕ) :=
  Fin.elim0

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveGens_2_0` has no repetition. -/
theorem trefoilFiveGens_2_0_injective : Function.Injective trefoilFiveGens_2_0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveGens_2_0` consists of all generators of its bidegree. -/
theorem trefoilFiveGens_2_0_range :
    Set.range trefoilFiveGens_2_0 = {g | (∀ i ∈ ({0} : Finset (Fin 5)), g.2 i = 0) ∧
      trefoilFive.generatorDegree g = (2, fun _ => ((0 : ℤ) : ℚ))} :=
  haveI := trefoilFive_nonempty_component
  trefoilFive.range_eq_generators_of_table trefoilFiveMaslov trefoilFiveAlexander
    trefoilFive_maslov trefoilFive_alexander trefoilFive_columns {0} (2) (0) trefoilFiveGens_2_0
    (by decide +kernel) (by decide +kernel)

/-- The generators of bidegree `(1, 0)` of `Grid.Diagram.trefoilFive` with the variable of
column `0` set to zero. -/
def trefoilFiveGens_1_0 : Fin 5 → Equiv.Perm (Fin 5) × (Fin 5 → ℕ) :=
  ![(⟨![1, 3, 4, 0, 2], ![3, 0, 4, 1, 2], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![2, 3, 0, 4, 1], ![2, 4, 0, 1, 3], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![2, 3, 4, 1, 0], ![4, 3, 0, 1, 2], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![2, 4, 3, 0, 1], ![3, 4, 0, 2, 1], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![3, 2, 4, 0, 1], ![3, 4, 1, 0, 2], by decide, by decide⟩, ![0, 0, 0, 0, 0])]

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveGens_1_0` has no repetition. -/
theorem trefoilFiveGens_1_0_injective : Function.Injective trefoilFiveGens_1_0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveGens_1_0` consists of all generators of its bidegree. -/
theorem trefoilFiveGens_1_0_range :
    Set.range trefoilFiveGens_1_0 = {g | (∀ i ∈ ({0} : Finset (Fin 5)), g.2 i = 0) ∧
      trefoilFive.generatorDegree g = (1, fun _ => ((0 : ℤ) : ℚ))} :=
  haveI := trefoilFive_nonempty_component
  trefoilFive.range_eq_generators_of_table trefoilFiveMaslov trefoilFiveAlexander
    trefoilFive_maslov trefoilFive_alexander trefoilFive_columns {0} (1) (0) trefoilFiveGens_1_0
    (by decide +kernel) (by decide +kernel)

/-- The generators of bidegree `(0, 0)` of `Grid.Diagram.trefoilFive` with the variable of
column `0` set to zero. -/
def trefoilFiveGens_0_0 : Fin 4 → Equiv.Perm (Fin 5) × (Fin 5 → ℕ) :=
  ![(⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, ![0, 0, 0, 0, 1]),
    (⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, ![0, 0, 0, 1, 0]),
    (⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, ![0, 0, 1, 0, 0]),
    (⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, ![0, 1, 0, 0, 0])]

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveGens_0_0` has no repetition. -/
theorem trefoilFiveGens_0_0_injective : Function.Injective trefoilFiveGens_0_0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveGens_0_0` consists of all generators of its bidegree. -/
theorem trefoilFiveGens_0_0_range :
    Set.range trefoilFiveGens_0_0 = {g | (∀ i ∈ ({0} : Finset (Fin 5)), g.2 i = 0) ∧
      trefoilFive.generatorDegree g = (0, fun _ => ((0 : ℤ) : ℚ))} :=
  haveI := trefoilFive_nonempty_component
  trefoilFive.range_eq_generators_of_table trefoilFiveMaslov trefoilFiveAlexander
    trefoilFive_maslov trefoilFive_alexander trefoilFive_columns {0} (0) (0) trefoilFiveGens_0_0
    (by decide +kernel) (by decide +kernel)

/-- The generators of bidegree `(-1, 0)` of `Grid.Diagram.trefoilFive` with the variable of
column `0` set to zero. -/
def trefoilFiveGens_Neg1_0 : Fin 0 → Equiv.Perm (Fin 5) × (Fin 5 → ℕ) :=
  Fin.elim0

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveGens_Neg1_0` has no repetition. -/
theorem trefoilFiveGens_Neg1_0_injective : Function.Injective trefoilFiveGens_Neg1_0 := by
  decide +kernel

/-- The generators of bidegree `(3, -1)` of `Grid.Diagram.trefoilFive` with the variable of
column `0` set to zero. -/
def trefoilFiveGens_3_Neg1 : Fin 0 → Equiv.Perm (Fin 5) × (Fin 5 → ℕ) :=
  Fin.elim0

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveGens_3_Neg1` has no repetition. -/
theorem trefoilFiveGens_3_Neg1_injective : Function.Injective trefoilFiveGens_3_Neg1 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveGens_3_Neg1` consists of all generators of its bidegree. -/
theorem trefoilFiveGens_3_Neg1_range :
    Set.range trefoilFiveGens_3_Neg1 = {g | (∀ i ∈ ({0} : Finset (Fin 5)), g.2 i = 0) ∧
      trefoilFive.generatorDegree g = (3, fun _ => ((-1 : ℤ) : ℚ))} :=
  haveI := trefoilFive_nonempty_component
  trefoilFive.range_eq_generators_of_table trefoilFiveMaslov trefoilFiveAlexander
    trefoilFive_maslov trefoilFive_alexander trefoilFive_columns {0} (3) (-1) trefoilFiveGens_3_Neg1
    (by decide +kernel) (by decide +kernel)

/-- The generators of bidegree `(2, -1)` of `Grid.Diagram.trefoilFive` with the variable of
column `0` set to zero. -/
def trefoilFiveGens_2_Neg1 : Fin 1 → Equiv.Perm (Fin 5) × (Fin 5 → ℕ) :=
  ![(⟨![3, 4, 0, 1, 2], ![2, 3, 4, 0, 1], by decide, by decide⟩, ![0, 0, 0, 0, 0])]

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveGens_2_Neg1` has no repetition. -/
theorem trefoilFiveGens_2_Neg1_injective : Function.Injective trefoilFiveGens_2_Neg1 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveGens_2_Neg1` consists of all generators of its bidegree. -/
theorem trefoilFiveGens_2_Neg1_range :
    Set.range trefoilFiveGens_2_Neg1 = {g | (∀ i ∈ ({0} : Finset (Fin 5)), g.2 i = 0) ∧
      trefoilFive.generatorDegree g = (2, fun _ => ((-1 : ℤ) : ℚ))} :=
  haveI := trefoilFive_nonempty_component
  trefoilFive.range_eq_generators_of_table trefoilFiveMaslov trefoilFiveAlexander
    trefoilFive_maslov trefoilFive_alexander trefoilFive_columns {0} (2) (-1) trefoilFiveGens_2_Neg1
    (by decide +kernel) (by decide +kernel)

/-- The generators of bidegree `(1, -1)` of `Grid.Diagram.trefoilFive` with the variable of
column `0` set to zero. -/
def trefoilFiveGens_1_Neg1 : Fin 5 → Equiv.Perm (Fin 5) × (Fin 5 → ℕ) :=
  ![(⟨![2, 4, 0, 1, 3], ![2, 3, 0, 4, 1], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![3, 0, 4, 1, 2], ![1, 3, 4, 0, 2], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![3, 4, 0, 2, 1], ![2, 4, 3, 0, 1], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![3, 4, 1, 0, 2], ![3, 2, 4, 0, 1], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![4, 3, 0, 1, 2], ![2, 3, 4, 1, 0], by decide, by decide⟩, ![0, 0, 0, 0, 0])]

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveGens_1_Neg1` has no repetition. -/
theorem trefoilFiveGens_1_Neg1_injective : Function.Injective trefoilFiveGens_1_Neg1 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveGens_1_Neg1` consists of all generators of its bidegree. -/
theorem trefoilFiveGens_1_Neg1_range :
    Set.range trefoilFiveGens_1_Neg1 = {g | (∀ i ∈ ({0} : Finset (Fin 5)), g.2 i = 0) ∧
      trefoilFive.generatorDegree g = (1, fun _ => ((-1 : ℤ) : ℚ))} :=
  haveI := trefoilFive_nonempty_component
  trefoilFive.range_eq_generators_of_table trefoilFiveMaslov trefoilFiveAlexander
    trefoilFive_maslov trefoilFive_alexander trefoilFive_columns {0} (1) (-1) trefoilFiveGens_1_Neg1
    (by decide +kernel) (by decide +kernel)

/-- The generators of bidegree `(0, -1)` of `Grid.Diagram.trefoilFive` with the variable of
column `0` set to zero. -/
def trefoilFiveGens_0_Neg1 : Fin 20 → Equiv.Perm (Fin 5) × (Fin 5 → ℕ) :=
  ![(⟨![0, 3, 4, 1, 2], ![0, 3, 4, 1, 2], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![1, 2, 4, 0, 3], ![3, 0, 1, 4, 2], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![1, 3, 0, 4, 2], ![2, 0, 4, 1, 3], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![1, 3, 4, 2, 0], ![4, 0, 3, 1, 2], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![1, 4, 3, 0, 2], ![3, 0, 4, 2, 1], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![2, 0, 3, 4, 1], ![1, 4, 0, 2, 3], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![2, 0, 4, 1, 3], ![1, 3, 0, 4, 2], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![2, 3, 0, 1, 4], ![2, 3, 0, 1, 4], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![2, 3, 1, 4, 0], ![4, 2, 0, 1, 3], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![2, 4, 0, 3, 1], ![2, 4, 0, 3, 1], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![2, 4, 1, 0, 3], ![3, 2, 0, 4, 1], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![2, 4, 3, 1, 0], ![4, 3, 0, 2, 1], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![3, 0, 4, 2, 1], ![1, 4, 3, 0, 2], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![3, 1, 4, 0, 2], ![3, 1, 4, 0, 2], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![3, 2, 0, 4, 1], ![2, 4, 1, 0, 3], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![3, 2, 4, 1, 0], ![4, 3, 1, 0, 2], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![3, 4, 2, 0, 1], ![3, 4, 2, 0, 1], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![4, 2, 3, 0, 1], ![3, 4, 1, 2, 0], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![4, 3, 0, 2, 1], ![2, 4, 3, 1, 0], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![4, 3, 1, 0, 2], ![3, 2, 4, 1, 0], by decide, by decide⟩, ![0, 0, 0, 0, 0])]

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveGens_0_Neg1` has no repetition. -/
theorem trefoilFiveGens_0_Neg1_injective : Function.Injective trefoilFiveGens_0_Neg1 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveGens_0_Neg1` consists of all generators of its bidegree. -/
theorem trefoilFiveGens_0_Neg1_range :
    Set.range trefoilFiveGens_0_Neg1 = {g | (∀ i ∈ ({0} : Finset (Fin 5)), g.2 i = 0) ∧
      trefoilFive.generatorDegree g = (0, fun _ => ((-1 : ℤ) : ℚ))} :=
  haveI := trefoilFive_nonempty_component
  trefoilFive.range_eq_generators_of_table trefoilFiveMaslov trefoilFiveAlexander
    trefoilFive_maslov trefoilFive_alexander trefoilFive_columns {0} (0) (-1) trefoilFiveGens_0_Neg1
    (by decide +kernel) (by decide +kernel)

/-- The generators of bidegree `(-1, -1)` of `Grid.Diagram.trefoilFive` with the variable of
column `0` set to zero. -/
def trefoilFiveGens_Neg1_Neg1 : Fin 25 → Equiv.Perm (Fin 5) × (Fin 5 → ℕ) :=
  ![(⟨![0, 3, 4, 2, 1], ![0, 4, 3, 1, 2], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![1, 3, 4, 0, 2], ![3, 0, 4, 1, 2], by decide, by decide⟩, ![0, 0, 0, 0, 1]),
    (⟨![1, 3, 4, 0, 2], ![3, 0, 4, 1, 2], by decide, by decide⟩, ![0, 0, 0, 1, 0]),
    (⟨![1, 3, 4, 0, 2], ![3, 0, 4, 1, 2], by decide, by decide⟩, ![0, 0, 1, 0, 0]),
    (⟨![1, 3, 4, 0, 2], ![3, 0, 4, 1, 2], by decide, by decide⟩, ![0, 1, 0, 0, 0]),
    (⟨![2, 0, 4, 3, 1], ![1, 4, 0, 3, 2], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![2, 1, 4, 0, 3], ![3, 1, 0, 4, 2], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![2, 3, 0, 4, 1], ![2, 4, 0, 1, 3], by decide, by decide⟩, ![0, 0, 0, 0, 1]),
    (⟨![2, 3, 0, 4, 1], ![2, 4, 0, 1, 3], by decide, by decide⟩, ![0, 0, 0, 1, 0]),
    (⟨![2, 3, 0, 4, 1], ![2, 4, 0, 1, 3], by decide, by decide⟩, ![0, 0, 1, 0, 0]),
    (⟨![2, 3, 0, 4, 1], ![2, 4, 0, 1, 3], by decide, by decide⟩, ![0, 1, 0, 0, 0]),
    (⟨![2, 3, 1, 0, 4], ![3, 2, 0, 1, 4], by decide, by decide⟩, ![0, 0, 0, 0, 0]),
    (⟨![2, 3, 4, 1, 0], ![4, 3, 0, 1, 2], by decide, by decide⟩, ![0, 0, 0, 0, 1]),
    (⟨![2, 3, 4, 1, 0], ![4, 3, 0, 1, 2], by decide, by decide⟩, ![0, 0, 0, 1, 0]),
    (⟨![2, 3, 4, 1, 0], ![4, 3, 0, 1, 2], by decide, by decide⟩, ![0, 0, 1, 0, 0]),
    (⟨![2, 3, 4, 1, 0], ![4, 3, 0, 1, 2], by decide, by decide⟩, ![0, 1, 0, 0, 0]),
    (⟨![2, 4, 3, 0, 1], ![3, 4, 0, 2, 1], by decide, by decide⟩, ![0, 0, 0, 0, 1]),
    (⟨![2, 4, 3, 0, 1], ![3, 4, 0, 2, 1], by decide, by decide⟩, ![0, 0, 0, 1, 0]),
    (⟨![2, 4, 3, 0, 1], ![3, 4, 0, 2, 1], by decide, by decide⟩, ![0, 0, 1, 0, 0]),
    (⟨![2, 4, 3, 0, 1], ![3, 4, 0, 2, 1], by decide, by decide⟩, ![0, 1, 0, 0, 0]),
    (⟨![3, 2, 4, 0, 1], ![3, 4, 1, 0, 2], by decide, by decide⟩, ![0, 0, 0, 0, 1]),
    (⟨![3, 2, 4, 0, 1], ![3, 4, 1, 0, 2], by decide, by decide⟩, ![0, 0, 0, 1, 0]),
    (⟨![3, 2, 4, 0, 1], ![3, 4, 1, 0, 2], by decide, by decide⟩, ![0, 0, 1, 0, 0]),
    (⟨![3, 2, 4, 0, 1], ![3, 4, 1, 0, 2], by decide, by decide⟩, ![0, 1, 0, 0, 0]),
    (⟨![4, 3, 2, 0, 1], ![3, 4, 2, 1, 0], by decide, by decide⟩, ![0, 0, 0, 0, 0])]

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveGens_Neg1_Neg1` has no repetition. -/
theorem trefoilFiveGens_Neg1_Neg1_injective : Function.Injective trefoilFiveGens_Neg1_Neg1 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveGens_Neg1_Neg1` consists of all generators of its bidegree. -/
theorem trefoilFiveGens_Neg1_Neg1_range :
    Set.range trefoilFiveGens_Neg1_Neg1 = {g | (∀ i ∈ ({0} : Finset (Fin 5)), g.2 i = 0) ∧
      trefoilFive.generatorDegree g = (-1, fun _ => ((-1 : ℤ) : ℚ))} :=
  haveI := trefoilFive_nonempty_component
  trefoilFive.range_eq_generators_of_table trefoilFiveMaslov trefoilFiveAlexander
    trefoilFive_maslov trefoilFive_alexander trefoilFive_columns {0} (-1) (-1)
    trefoilFiveGens_Neg1_Neg1
    (by decide +kernel) (by decide +kernel)

/-- The generators of bidegree `(-2, -1)` of `Grid.Diagram.trefoilFive` with the variable of
column `0` set to zero. -/
def trefoilFiveGens_Neg2_Neg1 : Fin 10 → Equiv.Perm (Fin 5) × (Fin 5 → ℕ) :=
  ![(⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, ![0, 0, 0, 0, 2]),
    (⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, ![0, 0, 0, 1, 1]),
    (⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, ![0, 0, 0, 2, 0]),
    (⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, ![0, 0, 1, 0, 1]),
    (⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, ![0, 0, 1, 1, 0]),
    (⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, ![0, 0, 2, 0, 0]),
    (⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, ![0, 1, 0, 0, 1]),
    (⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, ![0, 1, 0, 1, 0]),
    (⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, ![0, 1, 1, 0, 0]),
    (⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, ![0, 2, 0, 0, 0])]

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveGens_Neg2_Neg1` has no repetition. -/
theorem trefoilFiveGens_Neg2_Neg1_injective : Function.Injective trefoilFiveGens_Neg2_Neg1 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveGens_Neg2_Neg1` consists of all generators of its bidegree. -/
theorem trefoilFiveGens_Neg2_Neg1_range :
    Set.range trefoilFiveGens_Neg2_Neg1 = {g | (∀ i ∈ ({0} : Finset (Fin 5)), g.2 i = 0) ∧
      trefoilFive.generatorDegree g = (-2, fun _ => ((-1 : ℤ) : ℚ))} :=
  haveI := trefoilFive_nonempty_component
  trefoilFive.range_eq_generators_of_table trefoilFiveMaslov trefoilFiveAlexander
    trefoilFive_maslov trefoilFive_alexander trefoilFive_columns {0} (-2) (-1)
    trefoilFiveGens_Neg2_Neg1
    (by decide +kernel) (by decide +kernel)

/-- The generators of bidegree `(-3, -1)` of `Grid.Diagram.trefoilFive` with the variable of
column `0` set to zero. -/
def trefoilFiveGens_Neg3_Neg1 : Fin 0 → Equiv.Perm (Fin 5) × (Fin 5 → ℕ) :=
  Fin.elim0

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveGens_Neg3_Neg1` has no repetition. -/
theorem trefoilFiveGens_Neg3_Neg1_injective : Function.Injective trefoilFiveGens_Neg3_Neg1 := by
  decide +kernel

/-- The rectangles leaving the generators of bidegree `(2, 0)` that the blocked differential
counts: the columns of each rectangle and the index of the generator reached. -/
def trefoilFiveHints_2_0 : Fin 0 → List ((Fin 5 × Fin 5) × Fin 5) :=
  Fin.elim0

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveHints_2_0` is a complete account of these rectangles. -/
theorem trefoilFiveHints_2_0_ok (i : Fin 0) :
    trefoilFive.HintOK {0} trefoilFiveGens_1_0 (trefoilFiveGens_2_0 i)
      (trefoilFiveHints_2_0 i) := by
  revert i
  decide +kernel

/-- The rectangles leaving the generators of bidegree `(1, 0)` that the blocked differential
counts: the columns of each rectangle and the index of the generator reached. -/
def trefoilFiveHints_1_0 : Fin 5 → List ((Fin 5 × Fin 5) × Fin 4) :=
  ![[((0, 4), 3), ((4, 0), 0)],
    [((2, 3), 2), ((3, 2), 0)],
    [((3, 4), 1)],
    [((1, 2), 3), ((2, 1), 1)],
    [((1, 0), 2)]]

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveHints_1_0` is a complete account of these rectangles. -/
theorem trefoilFiveHints_1_0_ok (i : Fin 5) :
    trefoilFive.HintOK {0} trefoilFiveGens_0_0 (trefoilFiveGens_1_0 i)
      (trefoilFiveHints_1_0 i) := by
  revert i
  decide +kernel

/-- The rectangles leaving the generators of bidegree `(0, 0)` that the blocked differential
counts: the columns of each rectangle and the index of the generator reached. -/
def trefoilFiveHints_0_0 : Fin 4 → List ((Fin 5 × Fin 5) × Fin 0) :=
  ![[],
    [],
    [],
    []]

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveHints_0_0` is a complete account of these rectangles. -/
theorem trefoilFiveHints_0_0_ok (i : Fin 4) :
    trefoilFive.HintOK {0} trefoilFiveGens_Neg1_0 (trefoilFiveGens_0_0 i)
      (trefoilFiveHints_0_0 i) := by
  revert i
  decide +kernel

/-- The rectangles leaving the generators of bidegree `(3, -1)` that the blocked differential
counts: the columns of each rectangle and the index of the generator reached. -/
def trefoilFiveHints_3_Neg1 : Fin 0 → List ((Fin 5 × Fin 5) × Fin 1) :=
  Fin.elim0

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveHints_3_Neg1` is a complete account of these rectangles. -/
theorem trefoilFiveHints_3_Neg1_ok (i : Fin 0) :
    trefoilFive.HintOK {0} trefoilFiveGens_2_Neg1 (trefoilFiveGens_3_Neg1 i)
      (trefoilFiveHints_3_Neg1 i) := by
  revert i
  decide +kernel

/-- The rectangles leaving the generators of bidegree `(2, -1)` that the blocked differential
counts: the columns of each rectangle and the index of the generator reached. -/
def trefoilFiveHints_2_Neg1 : Fin 1 → List ((Fin 5 × Fin 5) × Fin 5) :=
  ![[((0, 1), 4), ((1, 2), 1), ((2, 3), 3), ((3, 4), 2), ((4, 0), 0)]]

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveHints_2_Neg1` is a complete account of these rectangles. -/
theorem trefoilFiveHints_2_Neg1_ok (i : Fin 1) :
    trefoilFive.HintOK {0} trefoilFiveGens_1_Neg1 (trefoilFiveGens_2_Neg1 i)
      (trefoilFiveHints_2_Neg1 i) := by
  revert i
  decide +kernel

/-- The rectangles leaving the generators of bidegree `(1, -1)` that the blocked differential
counts: the columns of each rectangle and the index of the generator reached. -/
def trefoilFiveHints_1_Neg1 : Fin 5 → List ((Fin 5 × Fin 5) × Fin 20) :=
  ![[((1, 2), 6), ((2, 3), 10), ((3, 4), 9), ((4, 1), 7)],
    [((0, 1), 0), ((1, 3), 13), ((3, 4), 12), ((4, 0), 6)],
    [((0, 1), 18), ((1, 2), 12), ((2, 3), 16), ((3, 0), 9)],
    [((0, 1), 19), ((1, 2), 13), ((2, 4), 16), ((4, 0), 10)],
    [((0, 2), 0), ((2, 3), 19), ((3, 4), 18), ((4, 0), 7)]]

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveHints_1_Neg1` is a complete account of these rectangles. -/
theorem trefoilFiveHints_1_Neg1_ok (i : Fin 5) :
    trefoilFive.HintOK {0} trefoilFiveGens_0_Neg1 (trefoilFiveGens_1_Neg1 i)
      (trefoilFiveHints_1_Neg1 i) := by
  revert i
  decide +kernel

/-- The rectangles leaving the generators of bidegree `(0, -1)` that the blocked differential
counts: the columns of each rectangle and the index of the generator reached. -/
def trefoilFiveHints_0_Neg1 : Fin 20 → List ((Fin 5 × Fin 5) × Fin 25) :=
  ![[((3, 4), 0), ((4, 0), 12)],
    [((0, 1), 6), ((1, 4), 3), ((4, 0), 20)],
    [((0, 4), 10), ((2, 3), 3), ((3, 2), 1), ((4, 0), 7)],
    [((0, 3), 15), ((3, 4), 2), ((4, 0), 0)],
    [((0, 4), 19), ((1, 2), 4), ((2, 1), 2), ((4, 0), 16)],
    [((1, 2), 10), ((2, 3), 5), ((3, 1), 16)],
    [((1, 3), 6), ((3, 4), 5), ((4, 1), 12)],
    [((2, 3), 11), ((3, 4), 8), ((4, 2), 12)],
    [((2, 3), 14), ((3, 4), 11)],
    [((1, 2), 5), ((2, 3), 18), ((3, 1), 8)],
    [((1, 2), 6), ((2, 4), 18), ((4, 1), 11)],
    [((1, 2), 15), ((2, 1), 13), ((3, 4), 17)],
    [((0, 1), 0), ((1, 3), 23), ((3, 0), 5)],
    [((1, 4), 23), ((4, 0), 6)],
    [((1, 0), 9), ((2, 3), 22), ((3, 2), 20)],
    [((1, 0), 14), ((3, 4), 21)],
    [((0, 1), 24), ((1, 2), 23), ((2, 0), 18)],
    [((1, 2), 24), ((2, 0), 21)],
    [((0, 2), 0), ((2, 3), 24), ((3, 0), 8)],
    [((2, 4), 24), ((4, 0), 11)]]

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveHints_0_Neg1` is a complete account of these rectangles. -/
theorem trefoilFiveHints_0_Neg1_ok (i : Fin 20) :
    trefoilFive.HintOK {0} trefoilFiveGens_Neg1_Neg1 (trefoilFiveGens_0_Neg1 i)
      (trefoilFiveHints_0_Neg1 i) := by
  revert i
  decide +kernel

/-- The rectangles leaving the generators of bidegree `(-1, -1)` that the blocked differential
counts: the columns of each rectangle and the index of the generator reached. -/
def trefoilFiveHints_Neg1_Neg1 : Fin 25 → List ((Fin 5 × Fin 5) × Fin 10) :=
  ![[((3, 0), 1)],
    [((0, 4), 6), ((4, 0), 0)],
    [((0, 4), 7), ((4, 0), 1)],
    [((0, 4), 8), ((4, 0), 3)],
    [((0, 4), 9), ((4, 0), 6)],
    [((1, 3), 8), ((3, 1), 1)],
    [((1, 4), 8)],
    [((2, 3), 3), ((3, 2), 0)],
    [((2, 3), 4), ((3, 2), 1)],
    [((2, 3), 5), ((3, 2), 3)],
    [((2, 3), 8), ((3, 2), 6)],
    [((2, 4), 4)],
    [((3, 4), 1)],
    [((3, 4), 2)],
    [((3, 4), 4)],
    [((3, 4), 7)],
    [((1, 2), 6), ((2, 1), 1)],
    [((1, 2), 7), ((2, 1), 2)],
    [((1, 2), 8), ((2, 1), 4)],
    [((1, 2), 9), ((2, 1), 7)],
    [((1, 0), 3)],
    [((1, 0), 4)],
    [((1, 0), 5)],
    [((1, 0), 8)],
    [((2, 0), 4)]]

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveHints_Neg1_Neg1` is a complete account of these rectangles. -/
theorem trefoilFiveHints_Neg1_Neg1_ok (i : Fin 25) :
    trefoilFive.HintOK {0} trefoilFiveGens_Neg2_Neg1 (trefoilFiveGens_Neg1_Neg1 i)
      (trefoilFiveHints_Neg1_Neg1 i) := by
  revert i
  decide +kernel

/-- The rectangles leaving the generators of bidegree `(-2, -1)` that the blocked differential
counts: the columns of each rectangle and the index of the generator reached. -/
def trefoilFiveHints_Neg2_Neg1 : Fin 10 → List ((Fin 5 × Fin 5) × Fin 0) :=
  ![[],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]

set_option maxRecDepth 100000 in
/-- The list `Grid.Diagram.trefoilFiveHints_Neg2_Neg1` is a complete account of these rectangles. -/
theorem trefoilFiveHints_Neg2_Neg1_ok (i : Fin 10) :
    trefoilFive.HintOK {0} trefoilFiveGens_Neg3_Neg1 (trefoilFiveGens_Neg2_Neg1 i)
      (trefoilFiveHints_Neg2_Neg1 i) := by
  revert i
  decide +kernel

/-- A matrix of the certificate for bidegree `(1, 0)`: cycles representing a basis of the
homology. -/
def trefoilFiveCert_1_0Z : Matrix (Fin 5) (Fin 1) (ZMod 2) :=
  Matrix.of ![![1],
    ![1],
    ![1],
    ![1],
    ![1]]

/-- A matrix of the certificate for bidegree `(1, 0)`: the coordinates of a cycle in that basis. -/
def trefoilFiveCert_1_0Phi : Matrix (Fin 1) (Fin 5) (ZMod 2) :=
  Matrix.of ![![0, 0, 0, 0, 1]]

/-- A matrix of the certificate for bidegree `(1, 0)`: a primitive of the boundaries. -/
def trefoilFiveCert_1_0H : Matrix (Fin 0) (Fin 5) (ZMod 2) :=
  0

/-- A matrix of the certificate for bidegree `(1, 0)`: a partial inverse of the differential. -/
def trefoilFiveCert_1_0T : Matrix (Fin 5) (Fin 4) (ZMod 2) :=
  Matrix.of ![![1, 0, 1, 0],
    ![0, 0, 1, 0],
    ![1, 1, 1, 1],
    ![1, 0, 1, 1],
    ![0, 0, 0, 0]]

set_option maxRecDepth 1000000 in
/-- The hat grid homology of `Grid.Diagram.trefoilFive` over the field with two elements has
dimension `1` in bidegree `(1, 0)`. -/
theorem trefoilFive_blockedHomology_linearEquiv_1_0 (S : EmptyRectB 5 → ℤˣ) :
    Nonempty (trefoilFive.blockedHomology (ZMod 2) S {0} (1) (fun _ => ((0 : ℤ) : ℚ)) ≃ₗ[ZMod 2]
      (Fin 1 → ZMod 2)) :=
  trefoilFive.nonempty_blockedHomology_linearEquiv_of_hints S {0} (1) (2) (by norm_num) _
    trefoilFiveGens_2_0 trefoilFiveGens_1_0 trefoilFiveGens_0_0
    trefoilFiveGens_2_0_injective trefoilFiveGens_1_0_injective trefoilFiveGens_0_0_injective
    trefoilFiveGens_2_0_range trefoilFiveGens_1_0_range
    trefoilFiveHints_2_0 trefoilFiveHints_1_0 trefoilFiveHints_2_0_ok trefoilFiveHints_1_0_ok
    trefoilFiveCert_1_0Z trefoilFiveCert_1_0Phi trefoilFiveCert_1_0H trefoilFiveCert_1_0T
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A matrix of the certificate for bidegree `(0, 0)`: cycles representing a basis of the
homology. -/
def trefoilFiveCert_0_0Z : Matrix (Fin 4) (Fin 0) (ZMod 2) :=
  0

/-- A matrix of the certificate for bidegree `(0, 0)`: the coordinates of a cycle in that basis. -/
def trefoilFiveCert_0_0Phi : Matrix (Fin 0) (Fin 4) (ZMod 2) :=
  0

/-- A matrix of the certificate for bidegree `(0, 0)`: a primitive of the boundaries. -/
def trefoilFiveCert_0_0H : Matrix (Fin 5) (Fin 4) (ZMod 2) :=
  Matrix.of ![![1, 0, 1, 0],
    ![0, 0, 1, 0],
    ![1, 1, 1, 1],
    ![1, 0, 1, 1],
    ![0, 0, 0, 0]]

/-- A matrix of the certificate for bidegree `(0, 0)`: a partial inverse of the differential. -/
def trefoilFiveCert_0_0T : Matrix (Fin 4) (Fin 0) (ZMod 2) :=
  0

set_option maxRecDepth 1000000 in
/-- The hat grid homology of `Grid.Diagram.trefoilFive` over the field with two elements has
dimension `0` in bidegree `(0, 0)`. -/
theorem trefoilFive_blockedHomology_linearEquiv_0_0 (S : EmptyRectB 5 → ℤˣ) :
    Nonempty (trefoilFive.blockedHomology (ZMod 2) S {0} (0) (fun _ => ((0 : ℤ) : ℚ)) ≃ₗ[ZMod 2]
      (Fin 0 → ZMod 2)) :=
  trefoilFive.nonempty_blockedHomology_linearEquiv_of_hints S {0} (0) (1) (by norm_num) _
    trefoilFiveGens_1_0 trefoilFiveGens_0_0 trefoilFiveGens_Neg1_0
    trefoilFiveGens_1_0_injective trefoilFiveGens_0_0_injective trefoilFiveGens_Neg1_0_injective
    trefoilFiveGens_1_0_range trefoilFiveGens_0_0_range
    trefoilFiveHints_1_0 trefoilFiveHints_0_0 trefoilFiveHints_1_0_ok trefoilFiveHints_0_0_ok
    trefoilFiveCert_0_0Z trefoilFiveCert_0_0Phi trefoilFiveCert_0_0H trefoilFiveCert_0_0T
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A matrix of the certificate for bidegree `(2, -1)`: cycles representing a basis of the
homology. -/
def trefoilFiveCert_2_Neg1Z : Matrix (Fin 1) (Fin 0) (ZMod 2) :=
  0

/-- A matrix of the certificate for bidegree `(2, -1)`: the coordinates of a cycle in that basis. -/
def trefoilFiveCert_2_Neg1Phi : Matrix (Fin 0) (Fin 1) (ZMod 2) :=
  0

/-- A matrix of the certificate for bidegree `(2, -1)`: a primitive of the boundaries. -/
def trefoilFiveCert_2_Neg1H : Matrix (Fin 0) (Fin 1) (ZMod 2) :=
  0

/-- A matrix of the certificate for bidegree `(2, -1)`: a partial inverse of the differential. -/
def trefoilFiveCert_2_Neg1T : Matrix (Fin 1) (Fin 5) (ZMod 2) :=
  Matrix.of ![![0, 0, 0, 0, 1]]

set_option maxRecDepth 1000000 in
/-- The hat grid homology of `Grid.Diagram.trefoilFive` over the field with two elements has
dimension `0` in bidegree `(2, -1)`. -/
theorem trefoilFive_blockedHomology_linearEquiv_2_Neg1 (S : EmptyRectB 5 → ℤˣ) :
    Nonempty (trefoilFive.blockedHomology (ZMod 2) S {0} (2) (fun _ => ((-1 : ℤ) : ℚ)) ≃ₗ[ZMod 2]
      (Fin 0 → ZMod 2)) :=
  trefoilFive.nonempty_blockedHomology_linearEquiv_of_hints S {0} (2) (3) (by norm_num) _
    trefoilFiveGens_3_Neg1 trefoilFiveGens_2_Neg1 trefoilFiveGens_1_Neg1
    trefoilFiveGens_3_Neg1_injective trefoilFiveGens_2_Neg1_injective
    trefoilFiveGens_1_Neg1_injective
    trefoilFiveGens_3_Neg1_range trefoilFiveGens_2_Neg1_range
    trefoilFiveHints_3_Neg1 trefoilFiveHints_2_Neg1 trefoilFiveHints_3_Neg1_ok
    trefoilFiveHints_2_Neg1_ok
    trefoilFiveCert_2_Neg1Z trefoilFiveCert_2_Neg1Phi trefoilFiveCert_2_Neg1H
    trefoilFiveCert_2_Neg1T
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A matrix of the certificate for bidegree `(1, -1)`: cycles representing a basis of the
homology. -/
def trefoilFiveCert_1_Neg1Z : Matrix (Fin 5) (Fin 0) (ZMod 2) :=
  0

/-- A matrix of the certificate for bidegree `(1, -1)`: the coordinates of a cycle in that basis. -/
def trefoilFiveCert_1_Neg1Phi : Matrix (Fin 0) (Fin 5) (ZMod 2) :=
  0

/-- A matrix of the certificate for bidegree `(1, -1)`: a primitive of the boundaries. -/
def trefoilFiveCert_1_Neg1H : Matrix (Fin 1) (Fin 5) (ZMod 2) :=
  Matrix.of ![![0, 0, 0, 0, 1]]

/-- A matrix of the certificate for bidegree `(1, -1)`: a partial inverse of the differential. -/
def trefoilFiveCert_1_Neg1T : Matrix (Fin 5) (Fin 20) (ZMod 2) :=
  Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

set_option maxRecDepth 1000000 in
/-- The hat grid homology of `Grid.Diagram.trefoilFive` over the field with two elements has
dimension `0` in bidegree `(1, -1)`. -/
theorem trefoilFive_blockedHomology_linearEquiv_1_Neg1 (S : EmptyRectB 5 → ℤˣ) :
    Nonempty (trefoilFive.blockedHomology (ZMod 2) S {0} (1) (fun _ => ((-1 : ℤ) : ℚ)) ≃ₗ[ZMod 2]
      (Fin 0 → ZMod 2)) :=
  trefoilFive.nonempty_blockedHomology_linearEquiv_of_hints S {0} (1) (2) (by norm_num) _
    trefoilFiveGens_2_Neg1 trefoilFiveGens_1_Neg1 trefoilFiveGens_0_Neg1
    trefoilFiveGens_2_Neg1_injective trefoilFiveGens_1_Neg1_injective
    trefoilFiveGens_0_Neg1_injective
    trefoilFiveGens_2_Neg1_range trefoilFiveGens_1_Neg1_range
    trefoilFiveHints_2_Neg1 trefoilFiveHints_1_Neg1 trefoilFiveHints_2_Neg1_ok
    trefoilFiveHints_1_Neg1_ok
    trefoilFiveCert_1_Neg1Z trefoilFiveCert_1_Neg1Phi trefoilFiveCert_1_Neg1H
    trefoilFiveCert_1_Neg1T
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A matrix of the certificate for bidegree `(0, -1)`: cycles representing a basis of the
homology. -/
def trefoilFiveCert_0_Neg1Z : Matrix (Fin 20) (Fin 1) (ZMod 2) :=
  Matrix.of ![![1],
    ![0],
    ![0],
    ![0],
    ![0],
    ![0],
    ![0],
    ![1],
    ![1],
    ![1],
    ![0],
    ![0],
    ![1],
    ![0],
    ![0],
    ![1],
    ![1],
    ![1],
    ![0],
    ![0]]

/-- A matrix of the certificate for bidegree `(0, -1)`: the coordinates of a cycle in that basis. -/
def trefoilFiveCert_0_Neg1Phi : Matrix (Fin 1) (Fin 20) (ZMod 2) :=
  Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]]

/-- A matrix of the certificate for bidegree `(0, -1)`: a primitive of the boundaries. -/
def trefoilFiveCert_0_Neg1H : Matrix (Fin 5) (Fin 20) (ZMod 2) :=
  Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- A matrix of the certificate for bidegree `(0, -1)`: a partial inverse of the differential. -/
def trefoilFiveCert_0_Neg1T : Matrix (Fin 20) (Fin 25) (ZMod 2) :=
  Matrix.of ![![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

set_option maxRecDepth 1000000 in
/-- The hat grid homology of `Grid.Diagram.trefoilFive` over the field with two elements has
dimension `1` in bidegree `(0, -1)`. -/
theorem trefoilFive_blockedHomology_linearEquiv_0_Neg1 (S : EmptyRectB 5 → ℤˣ) :
    Nonempty (trefoilFive.blockedHomology (ZMod 2) S {0} (0) (fun _ => ((-1 : ℤ) : ℚ)) ≃ₗ[ZMod 2]
      (Fin 1 → ZMod 2)) :=
  trefoilFive.nonempty_blockedHomology_linearEquiv_of_hints S {0} (0) (1) (by norm_num) _
    trefoilFiveGens_1_Neg1 trefoilFiveGens_0_Neg1 trefoilFiveGens_Neg1_Neg1
    trefoilFiveGens_1_Neg1_injective trefoilFiveGens_0_Neg1_injective
    trefoilFiveGens_Neg1_Neg1_injective
    trefoilFiveGens_1_Neg1_range trefoilFiveGens_0_Neg1_range
    trefoilFiveHints_1_Neg1 trefoilFiveHints_0_Neg1 trefoilFiveHints_1_Neg1_ok
    trefoilFiveHints_0_Neg1_ok
    trefoilFiveCert_0_Neg1Z trefoilFiveCert_0_Neg1Phi trefoilFiveCert_0_Neg1H
    trefoilFiveCert_0_Neg1T
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A matrix of the certificate for bidegree `(-1, -1)`: cycles representing a basis of the
homology. -/
def trefoilFiveCert_Neg1_Neg1Z : Matrix (Fin 25) (Fin 0) (ZMod 2) :=
  0

/-- A matrix of the certificate for bidegree `(-1, -1)`: the coordinates of a cycle in that
basis. -/
def trefoilFiveCert_Neg1_Neg1Phi : Matrix (Fin 0) (Fin 25) (ZMod 2) :=
  0

/-- A matrix of the certificate for bidegree `(-1, -1)`: a primitive of the boundaries. -/
def trefoilFiveCert_Neg1_Neg1H : Matrix (Fin 20) (Fin 25) (ZMod 2) :=
  Matrix.of ![![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- A matrix of the certificate for bidegree `(-1, -1)`: a partial inverse of the differential. -/
def trefoilFiveCert_Neg1_Neg1T : Matrix (Fin 25) (Fin 10) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 1, 1, 1, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![1, 0, 0, 1, 0, 1, 1, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![1, 0, 0, 1, 0, 1, 1, 0, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 1, 0, 0, 1],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

set_option maxRecDepth 1000000 in
/-- The hat grid homology of `Grid.Diagram.trefoilFive` over the field with two elements has
dimension `0` in bidegree `(-1, -1)`. -/
theorem trefoilFive_blockedHomology_linearEquiv_Neg1_Neg1 (S : EmptyRectB 5 → ℤˣ) :
    Nonempty (trefoilFive.blockedHomology (ZMod 2) S {0} (-1) (fun _ => ((-1 : ℤ) : ℚ)) ≃ₗ[ZMod 2]
      (Fin 0 → ZMod 2)) :=
  trefoilFive.nonempty_blockedHomology_linearEquiv_of_hints S {0} (-1) (0) (by norm_num) _
    trefoilFiveGens_0_Neg1 trefoilFiveGens_Neg1_Neg1 trefoilFiveGens_Neg2_Neg1
    trefoilFiveGens_0_Neg1_injective trefoilFiveGens_Neg1_Neg1_injective
    trefoilFiveGens_Neg2_Neg1_injective
    trefoilFiveGens_0_Neg1_range trefoilFiveGens_Neg1_Neg1_range
    trefoilFiveHints_0_Neg1 trefoilFiveHints_Neg1_Neg1 trefoilFiveHints_0_Neg1_ok
    trefoilFiveHints_Neg1_Neg1_ok
    trefoilFiveCert_Neg1_Neg1Z trefoilFiveCert_Neg1_Neg1Phi trefoilFiveCert_Neg1_Neg1H
    trefoilFiveCert_Neg1_Neg1T
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A matrix of the certificate for bidegree `(-2, -1)`: cycles representing a basis of the
homology. -/
def trefoilFiveCert_Neg2_Neg1Z : Matrix (Fin 10) (Fin 0) (ZMod 2) :=
  0

/-- A matrix of the certificate for bidegree `(-2, -1)`: the coordinates of a cycle in that
basis. -/
def trefoilFiveCert_Neg2_Neg1Phi : Matrix (Fin 0) (Fin 10) (ZMod 2) :=
  0

/-- A matrix of the certificate for bidegree `(-2, -1)`: a primitive of the boundaries. -/
def trefoilFiveCert_Neg2_Neg1H : Matrix (Fin 25) (Fin 10) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 1, 1, 1, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![1, 0, 0, 1, 0, 1, 1, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![1, 0, 0, 1, 0, 1, 1, 0, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 1, 0, 0, 1],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- A matrix of the certificate for bidegree `(-2, -1)`: a partial inverse of the differential. -/
def trefoilFiveCert_Neg2_Neg1T : Matrix (Fin 10) (Fin 0) (ZMod 2) :=
  0

set_option maxRecDepth 1000000 in
/-- The hat grid homology of `Grid.Diagram.trefoilFive` over the field with two elements has
dimension `0` in bidegree `(-2, -1)`. -/
theorem trefoilFive_blockedHomology_linearEquiv_Neg2_Neg1 (S : EmptyRectB 5 → ℤˣ) :
    Nonempty (trefoilFive.blockedHomology (ZMod 2) S {0} (-2) (fun _ => ((-1 : ℤ) : ℚ)) ≃ₗ[ZMod 2]
      (Fin 0 → ZMod 2)) :=
  trefoilFive.nonempty_blockedHomology_linearEquiv_of_hints S {0} (-2) (-1) (by norm_num) _
    trefoilFiveGens_Neg1_Neg1 trefoilFiveGens_Neg2_Neg1 trefoilFiveGens_Neg3_Neg1
    trefoilFiveGens_Neg1_Neg1_injective trefoilFiveGens_Neg2_Neg1_injective
    trefoilFiveGens_Neg3_Neg1_injective
    trefoilFiveGens_Neg1_Neg1_range trefoilFiveGens_Neg2_Neg1_range
    trefoilFiveHints_Neg1_Neg1 trefoilFiveHints_Neg2_Neg1 trefoilFiveHints_Neg1_Neg1_ok
    trefoilFiveHints_Neg2_Neg1_ok
    trefoilFiveCert_Neg2_Neg1Z trefoilFiveCert_Neg2_Neg1Phi trefoilFiveCert_Neg2_Neg1H
    trefoilFiveCert_Neg2_Neg1T
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- The Alexander function of `Grid.Diagram.trefoilFive` is at most `1`. -/
theorem trefoilFiveAlexander_le (x : Equiv.Perm (Fin 5)) : trefoilFiveAlexander x ≤ 1 := by
  revert x
  decide +kernel

set_option maxRecDepth 100000 in
/-- The Maslov gradings of the generators of `Grid.Diagram.trefoilFive` of Alexander grading `1`,
`0` and `-1`. -/
theorem trefoilFive_table_cases (x : Equiv.Perm (Fin 5)) :
    (0 ≤ trefoilFiveAlexander x - 1 → trefoilFiveMaslov x - 2 * (trefoilFiveAlexander x - 1) = 2) ∧
    (0 ≤ trefoilFiveAlexander x - 0 → trefoilFiveMaslov x - 2 * (trefoilFiveAlexander x - 0) = 1 ∨
      trefoilFiveMaslov x - 2 * (trefoilFiveAlexander x - 0) = 0) ∧
    (0 ≤ trefoilFiveAlexander x - (-1) →
      trefoilFiveMaslov x - 2 * (trefoilFiveAlexander x - (-1)) = 2 ∨
      trefoilFiveMaslov x - 2 * (trefoilFiveAlexander x - (-1)) = 1 ∨
      trefoilFiveMaslov x - 2 * (trefoilFiveAlexander x - (-1)) = 0 ∨
      trefoilFiveMaslov x - 2 * (trefoilFiveAlexander x - (-1)) = -1 ∨
      trefoilFiveMaslov x - 2 * (trefoilFiveAlexander x - (-1)) = -2) := by
  revert x
  decide +kernel

set_option maxRecDepth 100000 in
/-- No rectangle counted by the hat differential leaves the generator of bidegree `(2, 1)`: each
of the five empty rectangles leaving its state contains an `X`. -/
theorem trefoilFiveGens_2_1_not_rectAllowed (j : Fin 1) (a c : Fin 5) :
    ¬ trefoilFive.RectAllowed {0} (trefoilFiveGens_2_1 j).1 a c := by
  revert j a c
  decide +kernel

section Values

variable (k : Type*) [CommRing k] (S : EmptyRectB 5 → ℤˣ)

/-- The hat grid homology of `Grid.Diagram.trefoilFive` vanishes in Alexander gradings greater
than `1`, over any commutative ring and for any sign function. -/
theorem trefoilFive_blockedHomology_subsingleton_of_lt (d : ℤ) (s : trefoilFive.Component → ℚ)
    (hs : ∀ c, 1 < s c) : Subsingleton (trefoilFive.blockedHomology k S {0} d s) := by
  refine trefoilFive.blockedHomology_subsingleton_of_forall_ne k S {0} d s ?_
  rintro ⟨x, m⟩ - hdeg
  have h := congrFun (congrArg Prod.snd hdeg) (trefoilFive.comp 0)
  simp only [generatorDegree, trefoilFive_alexander] at h
  have h1 : (trefoilFiveAlexander x : ℚ) ≤ 1 := by exact_mod_cast trefoilFiveAlexander_le x
  have h2 : (0 : ℚ) ≤ ∑ i ∈ trefoilFive.columns (trefoilFive.comp 0), (m i : ℚ) :=
    Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  have h3 := hs (trefoilFive.comp 0)
  linarith

/-- The hat grid homology of `Grid.Diagram.trefoilFive` in bidegree `(2, 1)` is free of rank one,
over any commutative ring and for any sign function. -/
theorem trefoilFive_blockedHomology_two_one :
    Nonempty (trefoilFive.blockedHomology k S {0} 2 (fun _ => 1) ≃ₗ[k] k) := by
  have := trefoilFive_nonempty_component
  have hs : (fun _ : trefoilFive.Component => (((1 : ℤ)) : ℚ)) = fun _ => 1 := by
    funext c
    norm_num
  have hrange := trefoilFiveGens_2_1_range
  rw [hs] at hrange
  obtain ⟨e⟩ := trefoilFive.nonempty_blockedHomology_linearEquiv_of_isolated k S {0} 2 (fun _ => 1)
    trefoilFiveGens_2_1 trefoilFiveGens_2_1_injective
    (fun g _ => by
      rw [← hs]
      exact trefoilFive.generatorDegree_ne_of_table trefoilFiveMaslov trefoilFiveAlexander
        trefoilFive_maslov trefoilFive_alexander trefoilFive_columns (2 + 1) 1
        (fun x hx => by
          rw [(trefoilFive_table_cases x).1 hx]
          norm_num) g)
    hrange trefoilFiveGens_2_1_not_rectAllowed
  exact ⟨e.trans (LinearEquiv.funUnique (Fin 1) k k)⟩

/-- In Alexander grading `1`, the hat grid homology of `Grid.Diagram.trefoilFive` vanishes in
every Maslov grading other than `2`, over any commutative ring and for any sign function. -/
theorem trefoilFive_blockedHomology_one_subsingleton (d : ℤ) (hd : d ≠ 2) :
    Subsingleton (trefoilFive.blockedHomology k S {0} d (fun _ => 1)) := by
  have := trefoilFive_nonempty_component
  have hs : (fun _ : trefoilFive.Component => (((1 : ℤ)) : ℚ)) = fun _ => 1 := by
    funext c
    norm_num
  rw [← hs]
  refine trefoilFive.blockedHomology_subsingleton_of_table trefoilFiveMaslov trefoilFiveAlexander
    trefoilFive_maslov trefoilFive_alexander trefoilFive_columns k S {0} d 1 fun x hx => ?_
  rw [(trefoilFive_table_cases x).1 hx]
  exact fun h => hd h.symm

end Values

section ZModTwo

variable (S : EmptyRectB 5 → ℤˣ)

/-- Over the field with two elements, the hat grid homology of `Grid.Diagram.trefoilFive` in
bidegree `(1, 0)` has dimension one. -/
theorem trefoilFive_blockedHomology_one_zero :
    Nonempty (trefoilFive.blockedHomology (ZMod 2) S {0} 1 (fun _ => 0) ≃ₗ[ZMod 2] ZMod 2) := by
  have hs : (fun _ : trefoilFive.Component => (((0 : ℤ)) : ℚ)) = fun _ => 0 := by
    funext c
    norm_num
  obtain ⟨e⟩ := trefoilFive_blockedHomology_linearEquiv_1_0 S
  rw [hs] at e
  exact ⟨e.trans (LinearEquiv.funUnique (Fin 1) (ZMod 2) (ZMod 2))⟩

/-- Over the field with two elements, in Alexander grading `0`, the hat grid homology of
`Grid.Diagram.trefoilFive` vanishes in every Maslov grading other than `1`. -/
theorem trefoilFive_blockedHomology_zero_subsingleton (d : ℤ) (hd : d ≠ 1) :
    Subsingleton (trefoilFive.blockedHomology (ZMod 2) S {0} d (fun _ => 0)) := by
  have := trefoilFive_nonempty_component
  have hs : (fun _ : trefoilFive.Component => (((0 : ℤ)) : ℚ)) = fun _ => 0 := by
    funext c
    norm_num
  rw [← hs]
  by_cases h0 : d = 0
  · subst h0
    obtain ⟨e⟩ := trefoilFive_blockedHomology_linearEquiv_0_0 S
    exact e.toEquiv.subsingleton
  · refine trefoilFive.blockedHomology_subsingleton_of_table trefoilFiveMaslov trefoilFiveAlexander
      trefoilFive_maslov trefoilFive_alexander trefoilFive_columns (ZMod 2) S {0} d 0
      fun x hx => ?_
    rcases (trefoilFive_table_cases x).2.1 hx with h | h <;> rw [h]
    · exact fun h' => hd h'.symm
    · exact fun h' => h0 h'.symm

/-- Over the field with two elements, the hat grid homology of `Grid.Diagram.trefoilFive` in
bidegree `(0, -1)` has dimension one. -/
theorem trefoilFive_blockedHomology_zero_negOne :
    Nonempty (trefoilFive.blockedHomology (ZMod 2) S {0} 0 (fun _ => -1) ≃ₗ[ZMod 2] ZMod 2) := by
  have hs : (fun _ : trefoilFive.Component => (((-1 : ℤ)) : ℚ)) = fun _ => -1 := by
    funext c
    norm_num
  obtain ⟨e⟩ := trefoilFive_blockedHomology_linearEquiv_0_Neg1 S
  rw [hs] at e
  exact ⟨e.trans (LinearEquiv.funUnique (Fin 1) (ZMod 2) (ZMod 2))⟩

/-- Over the field with two elements, in Alexander grading `-1`, the hat grid homology of
`Grid.Diagram.trefoilFive` vanishes in every Maslov grading other than `0`. -/
theorem trefoilFive_blockedHomology_negOne_subsingleton (d : ℤ) (hd : d ≠ 0) :
    Subsingleton (trefoilFive.blockedHomology (ZMod 2) S {0} d (fun _ => -1)) := by
  have := trefoilFive_nonempty_component
  have hs : (fun _ : trefoilFive.Component => (((-1 : ℤ)) : ℚ)) = fun _ => -1 := by
    funext c
    norm_num
  rw [← hs]
  by_cases h2 : d = 2
  · subst h2
    obtain ⟨e⟩ := trefoilFive_blockedHomology_linearEquiv_2_Neg1 S
    exact e.toEquiv.subsingleton
  by_cases h1 : d = 1
  · subst h1
    obtain ⟨e⟩ := trefoilFive_blockedHomology_linearEquiv_1_Neg1 S
    exact e.toEquiv.subsingleton
  by_cases hm1 : d = -1
  · subst hm1
    obtain ⟨e⟩ := trefoilFive_blockedHomology_linearEquiv_Neg1_Neg1 S
    exact e.toEquiv.subsingleton
  by_cases hm2 : d = -2
  · subst hm2
    obtain ⟨e⟩ := trefoilFive_blockedHomology_linearEquiv_Neg2_Neg1 S
    exact e.toEquiv.subsingleton
  · refine trefoilFive.blockedHomology_subsingleton_of_table trefoilFiveMaslov trefoilFiveAlexander
      trefoilFive_maslov trefoilFive_alexander trefoilFive_columns (ZMod 2) S {0} d (-1)
      fun x hx => ?_
    rcases (trefoilFive_table_cases x).2.2 hx with h | h | h | h | h <;> rw [h]
    · exact fun h' => h2 h'.symm
    · exact fun h' => h1 h'.symm
    · exact fun h' => hd h'.symm
    · exact fun h' => hm1 h'.symm
    · exact fun h' => hm2 h'.symm

end ZModTwo

end Diagram

end Grid
