import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Cubes split into two cubes

A family of loops over a cube is a map of a larger cube, whose coordinates are split between the
loops and the parameter.

## Main definitions

* `CobordismProgram.joinCube`: a point of a cube from its two halves.
* `CobordismProgram.succSplit`: the splitting after a suspension.
-/

open scoped unitInterval

noncomputable section

namespace CobordismProgram

/-- A point of a cube from its two halves. -/
def joinCube {k l m : ℕ} (e : Fin k ⊕ Fin l ≃ Fin m) :
    C((Fin k → I) × (Fin l → I), Fin m → I) :=
  ⟨fun p i => Sum.elim p.1 p.2 (e.symm i), continuous_pi fun i => by
    rcases e.symm i with j | j
    · exact (continuous_apply j).comp continuous_fst
    · exact (continuous_apply j).comp continuous_snd⟩

/-- The first half of a joined point. -/
theorem joinCube_inl {k l m : ℕ} (e : Fin k ⊕ Fin l ≃ Fin m) (p : (Fin k → I) × (Fin l → I)) :
    (fun i => joinCube e p (e (.inl i))) = p.1 :=
  funext fun i => by simp [joinCube]

/-- The second half of a joined point. -/
theorem joinCube_inr {k l m : ℕ} (e : Fin k ⊕ Fin l ≃ Fin m) (p : (Fin k → I) × (Fin l → I)) :
    (fun i => joinCube e p (e (.inr i))) = p.2 :=
  funext fun i => by simp [joinCube]

/-- A joined point is on the boundary when one half is. -/
theorem joinCube_mem_boundary {k l m : ℕ} (e : Fin k ⊕ Fin l ≃ Fin m)
    {p : (Fin k → I) × (Fin l → I)}
    (h : p.1 ∈ Cube.boundary (Fin k) ∨ p.2 ∈ Cube.boundary (Fin l)) :
    joinCube e p ∈ Cube.boundary (Fin m) := by
  rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact ⟨e (.inl i), by simpa [joinCube] using hi⟩
  · exact ⟨e (.inr i), by simpa [joinCube] using hi⟩

/-- The splitting of a suspended cube: the new coordinate belongs to the loops. -/
def succSplit {k l m : ℕ} (e : Fin k ⊕ Fin l ≃ Fin m) : Fin (k + 1) ⊕ Fin l ≃ Fin (m + 1) where
  toFun := Sum.elim (Fin.cases 0 fun i => (e (.inl i)).succ) fun j => (e (.inr j)).succ
  invFun := Fin.cases (.inl 0) fun i => Sum.map Fin.succ id (e.symm i)
  left_inv x := by
    rcases x with i | j
    · induction i using Fin.cases <;> simp
    · simp
  right_inv i := by
    induction i using Fin.cases with
    | zero => simp
    | succ i =>
      have := e.apply_symm_apply i
      rcases h : e.symm i with j | j <;> rw [h] at this <;> simp [h, this]

end CobordismProgram
