/-
The blocks of a designed grid from one of them on.
-/
import Canon.Lemmas.Dowlin.DesignedGrid
import Canon.Lemmas.Dowlin.PairFactorisation
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The remaining blocks of a designed grid

The cube of a designed grid is resolved block by block.  This file names the blocks that remain
after the first `k` and the choice of the oriented smoothing at every block, and shows that cyclic
homology does not see a renaming of the basis.

## Main declarations

* `Grid.BraidGrid.orientedChoice`: the choice of the oriented smoothing.
* `Grid.BraidGrid.restBlock`: the blocks from one of them on.

## Main results

* `Dowlin.isCyclicHomology_submatrix`: cyclic homology of a renamed matrix.
-/

open Function

namespace Dowlin

/-- Cyclic homology does not see a renaming of the basis. -/
theorem isCyclicHomology_submatrix {R α β : Type} [CommRing R] [Fintype α] [Fintype β]
    (e : α ≃ β) {M : Matrix β β R} {K : Ideal R} {z : β → R}
    (h : LinearMap.IsCyclicHomology M.vecMulLinear ⊥ K z) :
    LinearMap.IsCyclicHomology (M.submatrix e e).vecMulLinear ⊥ K (z ∘ e) := by
  let u := LinearEquiv.funCongrLeft R R e
  have hu : ∀ x : β → R, (M.submatrix e e).vecMulLinear (u x) = u (M.vecMulLinear x) := fun x => by
    funext a
    rw [Matrix.vecMulLinear_apply, Matrix.submatrix_vecMul_equiv]
    simp [u, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Function.comp_def]
  exact h.of_homotopyEquivalence
    { toMap := u.toLinearMap
      invMap := u.symm.toLinearMap
      homotopy := 0
      homotopy' := 0
      toMap_comm := hu
      invMap_comm := fun x => u.injective (by
        simp only [LinearEquiv.coe_coe, ← hu, LinearEquiv.apply_symm_apply])
      invMap_toMap := fun x => by simp
      toMap_invMap := fun x => by simp }

end Dowlin

namespace Grid.BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The choice of the oriented smoothing at every block. -/
abbrev orientedChoice : Fin w.length → Bool := fun t => !sgn w t

/-- The blocks from `k` on. -/
def restBlock {k r : ℕ} (hr : k + r = w.length) (i : Fin r) : Fin w.length :=
  ⟨k + i, by omega⟩

/-- The blocks from `k` on are different. -/
theorem restBlock_injective {k r : ℕ} (hr : k + r = w.length) : Injective (restBlock w hr) :=
  fun i i' h => Fin.ext (by simpa [restBlock] using congrArg Fin.val h)

/-- The blocks after the first of them. -/
theorem restBlock_comp_succAbove {k r : ℕ} (hr : k + (r + 1) = w.length) :
    restBlock w hr ∘ (0 : Fin (r + 1)).succAbove =
      restBlock w (show (k + 1) + r = w.length by omega) :=
  funext fun i => Fin.ext (by simp [restBlock]; omega)

end Grid.BraidGrid
