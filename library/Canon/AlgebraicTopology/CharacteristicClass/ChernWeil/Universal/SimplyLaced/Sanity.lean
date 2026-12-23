import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil.Universal.SimplyLaced
import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil.Universal.Sanity

namespace CartanMatrix.Sanity

open MvPolynomial

/-- `A₂`, the Cartan matrix of `SU(3)`, is a simply-laced Cartan matrix of finite type. -/
theorem isSimplyLacedFiniteType_A_two : IsSimplyLacedFiniteType (CartanMatrix.A 2) :=
  Or.inl ⟨1, Equiv.refl _, rfl⟩

/-- `D₃ = A₃` up to reindexing: the hypothesis holds for `D 3` although `n ≥ 4` fails. -/
theorem isSimplyLacedFiniteType_D_three : IsSimplyLacedFiniteType (CartanMatrix.D 3) :=
  Or.inl ⟨2, Equiv.swap 0 1, by decide⟩

/-- `E₈` is a simply-laced Cartan matrix of finite type. -/
theorem isSimplyLacedFiniteType_E₈ : IsSimplyLacedFiniteType E₈ :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨Equiv.refl _, rfl⟩

/-- Mathlib's `A₂` is the Cartan matrix of `SU(3)`. -/
theorem A_two_eq : CartanMatrix.A 2 = !![2, -1; -1, 2] := by decide

/-- Mathlib's `D₄` is the Cartan matrix of `Spin(8)`: the node `1` is joined to `0`, `2`, `3`. -/
theorem D_four_eq :
    CartanMatrix.D 4 = !![2, -1, 0, 0; -1, 2, -1, -1; 0, -1, 2, 0; 0, -1, 0, 2] := by decide

/-- The determinants of Mathlib's `E₆`, `E₇`, `E₈` are `3`, `2`, `1`, the orders of the centres
of the simply connected groups. -/
theorem det_E₆_E₇_E₈ : E₆.det = 3 ∧ E₇.det = 2 ∧ E₈.det = 1 :=
  ⟨E₆_det, E₇_det, E₈_det⟩

/-- For `SU(3)` the class of the generator takes the value `1` at `(x₁, x₂) = (1, 0)`. -/
theorem eval_torusClassOfGeneratorADE_A_two_one_zero :
    eval ![1, 0] (torusClassOfGeneratorADE (CartanMatrix.A 2) isSimplyLacedFiniteType_A_two)
      = 1 := by
  rw [torusClassOfGeneratorADE, eval_torusClassOfGenerator_A_two]
  norm_num

/-- `B₂` is not simply laced, and on it the printed sum is not integral: its value at
`(x₁, x₂) = (1, 1)` is `1/2`, where the sum with the weights of the coroots has the value `1`. -/
theorem not_isSimplyLacedFiniteType_B_two :
    ¬ IsSimplyLacedFiniteType (CartanMatrix.B 2) ∧
      ∑ i, ∑ j, (CartanMatrix.B 2 i j : ℚ) / 2 = 1 / 2 ∧
      eval ![1, 1] (torusClassOfGenerator (CartanMatrix.B 2)) = 1 := by
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have hs : (CartanMatrix.B 2 : Matrix (Fin 2) (Fin 2) ℤ).IsSymm := by
      rcases h with ⟨n, e, h⟩ | ⟨n, e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ <;> rw [h]
      exacts [(A_isSymm _).submatrix _, (D_isSymm _).submatrix _, E₆_isSymm.submatrix _,
        E₇_isSymm.submatrix _, E₈_isSymm.submatrix _]
    have := congrFun (congrFun hs.eq 0) 1
    revert this
    decide
  · norm_num [B_two, Fin.sum_univ_two]
  · rw [eval_torusClassOfGenerator_B_two]
    norm_num

/-- `G₂` is not simply laced, and on it the printed sum is degenerate: its value at
`(x₁, x₂) = (1, 1)` is `0`, where the sum with the weights of the coroots has the value `1`. -/
theorem not_isSimplyLacedFiniteType_G₂ :
    ¬ IsSimplyLacedFiniteType G₂ ∧ ∑ i, ∑ j, (G₂ i j : ℚ) / 2 = 0 ∧
      eval ![1, 1] (torusClassOfGenerator G₂) = 1 := by
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have hs : (G₂ : Matrix (Fin 2) (Fin 2) ℤ).IsSymm := by
      rcases h with ⟨n, e, h⟩ | ⟨n, e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ <;> rw [h]
      exacts [(A_isSymm _).submatrix _, (D_isSymm _).submatrix _, E₆_isSymm.submatrix _,
        E₇_isSymm.submatrix _, E₈_isSymm.submatrix _]
    have := congrFun (congrFun hs.eq 0) 1
    revert this
    decide
  · norm_num [G₂, Fin.sum_univ_two]
  · rw [eval_torusClassOfGenerator_G₂]
    norm_num

/-- The `1 × 1` matrix `(1)` is no Cartan matrix, and on it the sum is `½ x²`, not integral. -/
theorem not_isSimplyLacedFiniteType_one :
    ¬ IsSimplyLacedFiniteType !![(1 : ℤ)] ∧
      eval ![1] (torusClassOfGenerator !![(1 : ℤ)]) = 1 / 2 := by
  refine ⟨fun h => ?_, ?_⟩
  · have h00 : (!![(1 : ℤ)] : Matrix (Fin 1) (Fin 1) ℤ) 0 0 = 2 := by
      rcases h with ⟨n, e, h⟩ | ⟨n, e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ <;>
        rw [h, Matrix.submatrix_apply]
      exacts [congrFun (A_diag _) _, D_diag _ _, E₆_diag _, E₇_diag _, E₈_diag _]
    revert h00
    decide
  · rw [torusClassOfGenerator, corootWeights_eq_one (by decide)]
    norm_num

/-- `A₀`, the empty matrix, is excluded: the hypothesis asks for at least one row. -/
theorem not_isSimplyLacedFiniteType_A_zero : ¬ IsSimplyLacedFiniteType (CartanMatrix.A 0) :=
  by rintro (⟨n, e, -⟩ | ⟨n, e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩) <;> exact (e.symm 0).elim0

/-- `D₂ = A₁ × A₁` is decomposable, and excluded: the only `2 × 2` candidate is `A₂`. -/
theorem not_isSimplyLacedFiniteType_D_two : ¬ IsSimplyLacedFiniteType (CartanMatrix.D 2) := by
  rintro (⟨n, e, h⟩ | ⟨n, e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩)
  · obtain rfl : n = 1 := by
      have := Fintype.card_congr e
      simp only [Fintype.card_fin] at this
      omega
    have hA : ∀ a b : Fin 2, a ≠ b → CartanMatrix.A 2 a b = -1 := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
    have h01 := (congrFun (congrFun h 0) 1).trans (hA (e 0) (e 1) (e.injective.ne (by decide)))
    revert h01
    decide
  all_goals
    have := Fintype.card_congr e
    simp only [Fintype.card_fin] at this
    omega

end CartanMatrix.Sanity
