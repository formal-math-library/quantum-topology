import Canon.Algebra.Lie.TangentialDerivation.Completed

example :
    (0 : LieDerivation ℤ (FreeLieAlgebra.completion ℤ ℕ) (FreeLieAlgebra.completion ℤ ℕ)) ∈
      FreeLieAlgebra.completion.tangentialDerivations ℤ ℕ :=
  zero_mem _

example :
    (FreeLieAlgebra.completion.gen ℤ ℕ 0 : FreeLieAlgebra.completion ℤ ℕ) ∈
      (⊤ : LieSubalgebra ℤ (FreeLieAlgebra.completion ℤ ℕ)) :=
  LieSubalgebra.mem_top _
