import Canon.Algebra.Lie.Free.Lyndon

noncomputable section

/-- `x₁x₂ ↦ ⁅x₁, x₂⁆`. -/
theorem FreeMonoid.lyndonBracket_x1x2 :
    FreeMonoid.lyndonBracket ℤ (FreeMonoid.ofList [(0 : Fin 2), 1]) =
      ⁅FreeLieAlgebra.of ℤ (0 : Fin 2), FreeLieAlgebra.of ℤ (1 : Fin 2)⁆ := rfl

/-- `x₁x₁x₂ ↦ ⁅x₁, ⁅x₁, x₂⁆⁆` (standard factorisation `x₁ · x₁x₂`). -/
theorem FreeMonoid.lyndonBracket_x1x1x2 :
    FreeMonoid.lyndonBracket ℤ (FreeMonoid.ofList [(0 : Fin 2), 0, 1]) =
      ⁅FreeLieAlgebra.of ℤ (0 : Fin 2),
        ⁅FreeLieAlgebra.of ℤ (0 : Fin 2), FreeLieAlgebra.of ℤ (1 : Fin 2)⁆⁆ := rfl

/-- The Lyndon basis element of `x₁x₂x₂` is `⁅⁅x₁, x₂⁆, x₂⁆` (standard factorisation
`x₁x₂ · x₂`). -/
theorem FreeMonoid.lyndonBasis_x1x2x2 :
    FreeMonoid.lyndonBasis ℤ ⟨FreeMonoid.ofList [(0 : Fin 2), 1, 1], by decide⟩ =
      ⁅⁅FreeLieAlgebra.of ℤ (0 : Fin 2), FreeLieAlgebra.of ℤ (1 : Fin 2)⁆,
        FreeLieAlgebra.of ℤ (1 : Fin 2)⁆ := rfl

end
