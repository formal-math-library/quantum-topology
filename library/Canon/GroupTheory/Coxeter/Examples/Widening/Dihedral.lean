import Canon.GroupTheory.Coxeter.Examples
import Mathlib.GroupTheory.SpecificGroups.Dihedral

open DihedralGroup

namespace CoxeterWidening.Dihedral

/-- A homomorphism from the dihedral Coxeter group `I₂(n)` to Mathlib's `DihedralGroup n`:
`s ↦ sr 0`, `r ↦ sr 1`.


See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, Example (C), §2.3, p. 4.
Catalogue: rt-def-dihedral-group-i2. -/
def dihedralRealisation (n : ℕ) (hn : 2 ≤ n) :
    (CoxeterMatrix.dihedral n hn).Group →* DihedralGroup n :=
  (CoxeterMatrix.dihedral n hn).toCoxeterSystem.lift ⟨fun i => sr ((i : ℕ) : ZMod n), by
    intro i i'
    fin_cases i <;> fin_cases i' <;>
      simp [CoxeterMatrix.dihedral, sr_mul_sr, ← inv_r]⟩

/-- The realisation sends the generator of index `i` to `sr i`.


See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, Example (C), §2.3, p. 4.
Catalogue: rt-def-dihedral-group-i2. -/
theorem dihedralRealisation_simple (n : ℕ) (hn : 2 ≤ n) (i : Fin 2) :
    dihedralRealisation n hn ((CoxeterMatrix.dihedral n hn).simple i) =
      sr ((i : ℕ) : ZMod n) :=
  CoxeterSystem.lift_apply_simple _ _ i

/-- Fact 1, the declaration evaluated at the instance `n = 2`: the two generators `s` and `r` of
`(CoxeterMatrix.dihedral 2 le_rfl).Group` commute, since `(sr)² = e` and `s² = r² = e`.

See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, Example (C), §2.3, p. 4.
Catalogue: rt-def-dihedral-group-i2. -/
theorem dihedral_two_simple_commute :
    (CoxeterMatrix.dihedral 2 le_rfl).simple 0 * (CoxeterMatrix.dihedral 2 le_rfl).simple 1 =
      (CoxeterMatrix.dihedral 2 le_rfl).simple 1 *
        (CoxeterMatrix.dihedral 2 le_rfl).simple 0 := by
  have h := (CoxeterMatrix.dihedral 2 le_rfl).toCoxeterSystem.simple_mul_simple_pow 0 1
  have h2 : (CoxeterMatrix.dihedral 2 le_rfl) 0 1 = 2 := rfl
  rw [h2, pow_two] at h
  have h3 := eq_inv_of_mul_eq_one_left h
  rw [mul_inv_rev, CoxeterSystem.inv_simple, CoxeterSystem.inv_simple] at h3
  exact h3

/-- Fact 1, continued: at `n = 2` the two generators are distinct, so the group is not the
degenerate one where `s = r`; they go to the distinct elements `sr 0` and `sr 1` of
`DihedralGroup 2`.

See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, Example (C), §2.3, p. 4.
Catalogue: rt-def-dihedral-group-i2. -/
theorem dihedral_two_simple_ne :
    (CoxeterMatrix.dihedral 2 le_rfl).simple 0 ≠ (CoxeterMatrix.dihedral 2 le_rfl).simple 1 := by
  intro h
  have h' := congrArg (dihedralRealisation 2 le_rfl) h
  rw [dihedralRealisation_simple, dihedralRealisation_simple] at h'
  exact absurd h' (by decide)

/-- Fact 2, the source's assumption negated at the same instance: the source reads `I₂(n)` as
the symmetry group of a regular `n`-sided polygon, and a polygon
has at least `3` sides; the instance `n = 2` is not at least `3`.

See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, Example (C), §2.3, p. 4.
Catalogue: rt-def-dihedral-group-i2. -/
theorem dihedral_two_not_polygon : ¬ (3 ≤ 2) := by
  omega

/-- The printed case back: at `n = 3`, the symmetry group of the triangle, the two generators
do not commute: their images `sr 0 * sr 1 = r 1` and `sr 1 * sr 0 = r 2` in `DihedralGroup 3`
differ.

See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, Example (C), §2.3, p. 4.
Catalogue: rt-def-dihedral-group-i2. -/
theorem dihedral_three_simple_not_commute :
    (CoxeterMatrix.dihedral 3 (Nat.le_succ 2)).simple 0 *
        (CoxeterMatrix.dihedral 3 (Nat.le_succ 2)).simple 1 ≠
      (CoxeterMatrix.dihedral 3 (Nat.le_succ 2)).simple 1 *
        (CoxeterMatrix.dihedral 3 (Nat.le_succ 2)).simple 0 := by
  intro h
  have h' := congrArg (dihedralRealisation 3 (Nat.le_succ 2)) h
  rw [map_mul, map_mul, dihedralRealisation_simple, dihedralRealisation_simple] at h'
  exact absurd h' (by decide)

end CoxeterWidening.Dihedral
