import Canon.Algebra.Lie.TangentialDerivation
import Mathlib.Algebra.Ring.Int.Field

example : ¬ IsField ℤ ∧
    LieDerivation.inner ℤ (FreeLieAlgebra ℤ (Fin 2)) (FreeLieAlgebra ℤ (Fin 2))
        (FreeLieAlgebra.of ℤ 0) ∈
      FreeLieAlgebra.tangentialDerivations ℤ 2 :=
  ⟨Int.not_isField,
    (LieDerivation.mem_tangential ℤ _ _).2 fun _ => ⟨FreeLieAlgebra.of ℤ 0, by simp⟩⟩
