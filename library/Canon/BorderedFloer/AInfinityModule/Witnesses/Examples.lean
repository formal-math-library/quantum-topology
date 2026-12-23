/-
Small A-infinity modules.
-/
import Canon.BorderedFloer.AInfinityModule.Witnesses.DGModule
import Canon.BorderedFloer.GroundedAlgebra.Sanity

/-!
# Small modules

## Main definitions

* `BorderedFloer.AInfinityModuleTest.rows`: row vectors, over matrices whose differential is a
  commutator.
* `BorderedFloer.AInfinityModuleTest.acyclic`: two generators joined by the differential.
* `BorderedFloer.AInfinityModuleTest.nothing`: no generators.
-/

namespace BorderedFloer.AInfinityModuleTest

open GroundedAlgebraTest FurtherNotions
open _root_.BorderedFloer.TorusAlgebra (e₀)

/-- The rows of a matrix. -/
noncomputable def rowsOf (m : Matrix (Fin 2) (Fin 2) (ZMod 2)) (x : Fin 2) : Fin 2 →₀ ZMod 2 :=
  Finsupp.equivFunOnFinite.symm (m x)

/-- Products of matrices by rows. -/
theorem rowsOf_mul (m n : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    rowsOf (m * n) = rowMul (rowsOf m) (rowsOf n) := by
  ext x y
  rw [rowMul_apply_eq_sum]
  rfl

/-- The identity matrix by rows. -/
theorem rowsOf_one : rowsOf 1 = rowOne :=
  funext fun x => Finsupp.ext fun y => by rw [rowOne_apply]; exact Matrix.one_apply

/-- Sums of matrices by rows. -/
theorem rowsOf_add (m n : Matrix (Fin 2) (Fin 2) (ZMod 2)) : rowsOf (m + n) = rowsOf m + rowsOf n :=
  funext fun _ => Finsupp.ext fun _ => rfl

/-- The row vectors over the matrices whose differential is a commutator: the differential of
the module is multiplication by the corner, and the relations need the differential of the
algebra. -/
noncomputable def rows : AInfinityModule matrixDGA :=
  ofDGModule (fun _ : Fin 2 => ()) (rowsOf corner) rowsOf rowsOf_add rowsOf_one rowsOf_mul
    (fun _ => rowsOf_one.trans (funext fun _ => (if_pos rfl).symm))
    (by rw [← rowsOf_mul, show corner * corner = 0 by decide +kernel]; ext; rfl)
    fun a => by rw [← rowsOf_mul, ← rowsOf_mul, ← rowsOf_add]; rfl

/-- Two generators joined by the differential: an acyclic module. -/
noncomputable def acyclic : AInfinityModule torusDGA :=
  ofDGModule (fun _ : Fin 2 => 0) (rowsOf corner) (fun a x => Finsupp.single x (e₀ a))
    (fun a b => funext fun x => by simp [TorusAlgebra.add_def])
    (funext fun x => by simp [TorusAlgebra.one_def, rowOne])
    (fun a b => funext fun x => by simp [TorusAlgebra.mul_def, rowMul])
    (fun i => funext fun x => by
      obtain rfl | rfl := zmodTwo i <;> simp [TorusAlgebra.ι, rowIdem, torusDGA])
    (by rw [← rowsOf_mul, show corner * corner = 0 by decide +kernel]; ext; rfl)
    fun a => funext fun x => by
      have h : rowMul (rowsOf corner) (fun x => Finsupp.single x (e₀ a)) x =
          rowMul (fun x => Finsupp.single x (e₀ a)) (rowsOf corner) x := by
        ext y
        rw [rowMul_apply_eq_sum, rowMul_apply_eq_sum]
        simp [Finsupp.single_apply, mul_comm]
      rw [Pi.add_apply, h, ZModModule.add_self]
      simp [torusDGA, TorusAlgebra.zero_def]

/-- No generators at all. -/
noncomputable def nothing : AInfinityModule torusDGA :=
  ofDGModule (G := Empty) Empty.elim 0 0 (fun _ _ => by simp) (funext (·.elim))
    (fun _ _ => by simp) (fun _ => funext (·.elim)) (by simp) fun _ => by simp

/-- The acyclic module has a contraction. -/
theorem exists_contraction : ∃ s : acyclic.Gen → acyclic.Gen →₀ ZMod 2, ∀ as,
    AInfinityModule.boundary acyclic acyclic (withoutInputs s) as =
      AInfinityModule.identity acyclic as := by
  refine ⟨rowsOf !![0, 0; 1, 0], fun as => (boundary_withoutInputs _ as).trans ?_⟩
  rcases as with _ | ⟨a, _ | ⟨b, t⟩⟩
  · have e : rowMul (rowsOf !![0, 0; 1, 0]) (rowsOf corner) +
        rowMul (rowsOf corner) (rowsOf !![0, 0; 1, 0]) = rowsOf 1 := by
      rw [← rowsOf_mul, ← rowsOf_mul, ← rowsOf_add]
      exact congrArg rowsOf (by decide +kernel)
    exact e.trans rowsOf_one
  · have e (m : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
        rowMul (rowsOf m) (fun x => Finsupp.single x (e₀ a)) +
          rowMul (fun x => Finsupp.single x (e₀ a)) (rowsOf m) = 0 := by
      ext x y
      rw [Pi.add_apply, Finsupp.add_apply, rowMul_apply_eq_sum, rowMul_apply_eq_sum]
      simp [Finsupp.single_apply, mul_comm, CharTwo.add_self_eq_zero]
    exact e _
  · exact (congrArg₂ (· + ·) (rowMul_zero _) (zero_rowMul _)).trans (add_zero _)

end BorderedFloer.AInfinityModuleTest
