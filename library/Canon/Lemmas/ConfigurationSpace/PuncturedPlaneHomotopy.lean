import Canon.Lemmas.ConfigurationSpace.PuncturedPlaneContraction
import Canon.Lemmas.HomotopyGroup.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The higher homotopy groups of the plane without finitely many integers are trivial

The covering of the plane without `0, …, n - 1` has trivial homotopy groups, because its compact
families contract; a covering map is an isomorphism on the homotopy groups of dimension at least
two, and the plane without finitely many points is path connected.

## Main results

* `PuncturedPlane.pathConnectedSpace`: the punctured plane is path connected.
* `PuncturedPlane.subsingleton_homotopyGroup`: its homotopy groups of dimension at least two are
  trivial.
-/

open Set
open scoped unitInterval Topology Topology.Homotopy

namespace PuncturedPlane

/-- The plane without finitely many integers is path connected. -/
theorem pathConnectedSpace (n : ℕ) : PathConnectedSpace (Points n) := by
  have h : IsPathConnected ((fun k : Fin n => ((k : ℕ) : ℂ)) '' univ)ᶜ :=
    ((countable_univ).image _).isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) (E := ℂ)
  have : {z : ℂ | ∀ k < n, z ≠ (k : ℂ)} = ((fun k : Fin n => ((k : ℕ) : ℂ)) '' univ)ᶜ := by
    ext z
    simp [eq_comm, Fin.forall_iff]
  rw [← this] at h
  exact isPathConnected_iff_pathConnectedSpace.1 h

/-- The homotopy groups of dimension at least two of the plane without finitely many integers are
trivial. -/
theorem subsingleton_homotopyGroup (n : ℕ) (N : Type*) [Fintype N] [DecidableEq N] [Nontrivial N]
    (x : Points n) : Subsingleton (HomotopyGroup N (Points n) x) := by
  let z : Points n := ⟨Complex.I, fun k _ h => by simpa using congrArg Complex.im h⟩
  let e : Cover n := ⟨z, 1⟩
  have he : e ∈ piece n (true, 1) := mem_piece_true.2 ⟨by simp [e, z], rfl⟩
  have hz : Subsingleton (HomotopyGroup N (Points n) z) := by
    refine (isCoveringMap (n := n)).subsingleton_homotopyGroup_iff e |>.2 ?_
    exact HomotopyGroup.subsingleton_iff.2 fun g => homotopicRel_const g.1 _ e he g.2
  exact HomotopyGroup.subsingleton_of_joined ((pathConnectedSpace n).joined z x) hz

end PuncturedPlane
