import Canon.Algebra.Homology.MultiGradedEuler
import Mathlib.LinearAlgebra.Dimension.Finrank


universe u v w

namespace MultiGraded.Widening

theorem eulerCoeff_of_subsingleton {Γ : Type w} {k : Type u} [Ring k] [Subsingleton k]
    (C : ℤ → Γ → Type v) [∀ i s, AddCommGroup (C i s)] [∀ i s, Module k (C i s)] (s : Γ) :
    eulerCoeff k C s = 0 := by
  rw [eulerCoeff]
  apply finsum_of_infinite_support
  refine Set.infinite_of_injective_forall_mem (f := fun i : ℤ => i) (fun _ _ h => h) fun i => ?_
  rw [Function.mem_support, Module.finrank_subsingleton, Nat.cast_one, mul_one]
  exact Units.ne_zero _

end MultiGraded.Widening
