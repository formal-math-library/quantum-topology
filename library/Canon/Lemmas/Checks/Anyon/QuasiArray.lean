/-
The quasi-one-dimensional array of measurement-only quantum computing.
-/
import Canon.Anyon.MeasurementOnly.Configuration

/-!
# The quasi-one-dimensional array as a layout

The source's array of stationary anyons has a linear row of computational anyons of one charge and a
maximally entangled pair between neighbours.  It is a layout of the library, and in the order of the
line the computational anyons stand at every third point with the two anyons of a pair between them.

## Main results

* `Checks.Anyon.quasiArray`: the array as a layout.
* `Checks.Anyon.charges_quasiArray`: its computational anyons and its pairs.
* `Checks.Anyon.getElem?_allCharges_quasiArray`: the charges at its points.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory Anyon

namespace Checks.Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a]

/-- The array of `n + 1` computational anyons of charge `a` with a pair between neighbours. -/
def quasiArray (p : UnitaryDual a) : ℕ → List (Slot C)
  | 0 => [.anyon ‹Simple a›]
  | n + 1 => .anyon ‹Simple a› :: .pair ‹Simple a› p :: quasiArray p n

/-- The array has `n + 1` computational anyons and `n` pairs, all of charge `a`. -/
theorem charges_quasiArray (p : UnitaryDual a) : ∀ n,
    computationalCharges (quasiArray p n) = List.replicate (n + 1) a ∧
      ancillaryCharges (quasiArray p n) = List.replicate n a
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => ⟨congrArg (List.cons a) (charges_quasiArray p n).1,
      congrArg (List.cons a) (charges_quasiArray p n).2⟩

/-- The charges of the `3 n + 1` points of the array: the computational anyons are the points `3 k`,
and between two of them stand the two anyons of a pair, with charges `a` and `ā`. -/
theorem getElem?_allCharges_quasiArray (p : UnitaryDual a) : ∀ n k : ℕ,
    (allCharges (quasiArray p n))[k]? =
      if k < 3 * n + 1 then some (if k % 3 = 2 then p.dual else a) else none
  | 0, k => by cases k <;> simp [quasiArray, allCharges]
  | n + 1, 0 | n + 1, 1 | n + 1, 2 => by simp [quasiArray, allCharges] <;> omega
  | n + 1, k + 3 => by
    have h := getElem?_allCharges_quasiArray p n k
    simp only [quasiArray, allCharges, List.getElem?_cons_succ, h, Nat.add_mod_right]
    exact if_congr (by omega) rfl rfl

end Checks.Anyon
