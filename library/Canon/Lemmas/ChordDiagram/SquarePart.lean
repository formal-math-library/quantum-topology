/-
The total degrees of the tensor square of the enveloping algebra of the Drinfeld–Kohno Lie algebra.
-/
import Canon.ChordDiagram.DrinfeldKohnoEnveloping

/-!
# Total degrees of the tensor square

The products of `d` generators of `U(t_n) ⊗ U(t_n)` span the sum of the `U_i ⊗ U_j` with
`i + j = d`.

## Main results

* `ChordDiagram.DrinfeldKohnoLieAlgebra.squarePart_eq_iSup`: the total degree.
-/

open scoped TensorProduct
open Finset.HasAntidiagonal (antidiagonal mem_antidiagonal)
open Algebra.TensorProduct (includeLeft includeRight)

namespace ChordDiagram.DrinfeldKohnoLieAlgebra

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The part of total degree `d` is the sum of the `U_i ⊗ U_j` with `i + j = d`. -/
theorem squarePart_eq_iSup (d : ℕ) :
    squarePart R n d = ⨆ p ∈ antidiagonal d, Submodule.map₂ (TensorProduct.mk R _ _)
      (envelopingPart R n p.1) (envelopingPart R n p.2) := by
  have hmul (M N : Submodule R (UniversalEnvelopingAlgebra R (DrinfeldKohnoLieAlgebra R n))) :
      M.map (includeLeft (S := R)).toLinearMap * N.map includeRight.toLinearMap =
        Submodule.map₂ (TensorProduct.mk R _ _) M N := by
    refine le_antisymm (Submodule.mul_le.2 ?_) (Submodule.map₂_le.2 fun a ha b hb => ?_)
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      simpa using Submodule.apply_mem_map₂ (TensorProduct.mk R _ _) ha hb
    · simpa using Submodule.mul_mem_mul
        (Submodule.mem_map_of_mem (f := (includeLeft (S := R)).toLinearMap) ha)
        (Submodule.mem_map_of_mem (f := includeRight.toLinearMap) hb)
  have hcomm : Commute ((envelopingGens R n).map (includeLeft (S := R)).toLinearMap)
      ((envelopingGens R n).map includeRight.toLinearMap) := by
    refine Submodule.mul_comm_of_commute ?_
    rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩
    simp [Commute, SemiconjBy]
  have hsum (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → Submodule R
      (UniversalEnvelopingAlgebra R (DrinfeldKohnoLieAlgebra R n) ⊗[R]
        UniversalEnvelopingAlgebra R (DrinfeldKohnoLieAlgebra R n))) :
      ∑ p ∈ s, f p = ⨆ p ∈ s, f p := by
    rw [← Finset.sup_eq_iSup]
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s h ih => rw [Finset.sum_cons, Finset.sup_cons, ih, Submodule.add_eq_sup]
  rw [squarePart, squareGens, ← Submodule.add_eq_sup, hcomm.add_pow', hsum]
  refine iSup_congr fun p => iSup_congr fun hp => ?_
  rw [nsmul_eq_self (Nat.choose_pos (by have := mem_antidiagonal.1 hp; omega)).ne',
    ← Submodule.map_pow, ← Submodule.map_pow, hmul, envelopingPart, envelopingPart]

end ChordDiagram.DrinfeldKohnoLieAlgebra
