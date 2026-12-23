import Canon.Khovanov.GradedFrobeniusAlgebra
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Tests for the graded Frobenius algebra of a circle

The pieces of `V`, its quantum dimension `q + q⁻¹`, the four structure maps on `v₊ = 1` and
`v₋ = ε`, and the degrees by which they shift the grading: `-1` for `m` and `Δ`, `+1` for the unit
and the trace.  The product does not preserve degrees.
-/

namespace KhovanovB

open scoped TensorProduct DualNumber LaurentPolynomial
open LaurentPolynomial

variable (k : Type*) [Field k]

/-- `v₊` is in degree `1`, and this piece is its line. -/
theorem grading_one : (gradedFrobeniusAlgebra k).2.1 1 = k ∙ (1 : k[ε]) :=
  show degreePiece k 1 (-1) 1 = _ from if_pos rfl

/-- `v₋` is in degree `-1`, and this piece is its line. -/
theorem grading_neg_one : (gradedFrobeniusAlgebra k).2.1 (-1) = k ∙ (ε : k[ε]) :=
  show degreePiece k 1 (-1) (-1) = _ from (if_neg (by decide)).trans (if_pos rfl)

/-- There is nothing in the other degrees, in particular in degree `0`. -/
theorem grading_eq_bot {d : ℤ} (h₁ : d ≠ 1) (h₂ : d ≠ -1) :
    (gradedFrobeniusAlgebra k).2.1 d = ⊥ :=
  show degreePiece k 1 (-1) d = _ from (if_neg h₁).trans (if_neg h₂)

/-- `v₊` is homogeneous of degree `1` and `v₋` of degree `-1`; `v₊` has not degree `-1`. -/
theorem mem_grading_generators :
    (1 : k[ε]) ∈ (gradedFrobeniusAlgebra k).2.1 1 ∧
      (ε : k[ε]) ∈ (gradedFrobeniusAlgebra k).2.1 (-1) ∧
      (1 : k[ε]) ∉ (gradedFrobeniusAlgebra k).2.1 (-1) := by
  rw [grading_one, grading_neg_one]
  refine ⟨Submodule.mem_span_singleton_self _, Submodule.mem_span_singleton_self _, fun h => ?_⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
  simpa using congrArg TrivSqZeroExt.fst ha

/-- The quantum dimension of `V` is `q + q⁻¹`. -/
theorem qdim_eq : ∑ d ∈ ({-2, -1, 0, 1, 2} : Finset ℤ),
      (Module.finrank k ((gradedFrobeniusAlgebra k).2.1 d) : ℤ[T;T⁻¹]) * T d =
    T 1 + T (-1) := by
  have h₁ : (1 : k[ε]) ≠ 0 := one_ne_zero
  have h₂ : (ε : k[ε]) ≠ 0 := fun h => by simpa using congrArg TrivSqZeroExt.snd h
  have e₁ : Module.finrank k ((gradedFrobeniusAlgebra k).2.1 1) = 1 := by
    rw [grading_one]; exact finrank_span_singleton h₁
  have e₂ : Module.finrank k ((gradedFrobeniusAlgebra k).2.1 (-1)) = 1 := by
    rw [grading_neg_one]; exact finrank_span_singleton h₂
  have e : ∀ d : ℤ, d ≠ 1 → d ≠ -1 →
      Module.finrank k ((gradedFrobeniusAlgebra k).2.1 d) = 0 := fun d hd hd' => by
    rw [grading_eq_bot k hd hd']; exact finrank_bot k _
  simp [e₁, e₂, e (-2) (by decide) (by decide), e 0 (by decide) (by decide),
    e 2 (by decide) (by decide), add_comm]

/-- The algebra is `k[X]/(X²)`: spanned by `1` and `ε` with `ε * ε = 0`, and of dimension two. -/
theorem algebra_values :
    ((gradedFrobeniusAlgebra k).1 : Type _) = k[ε] ∧ (ε : k[ε]) * ε = 0 ∧
      (1 : k[ε]) * ε = ε ∧ Module.finrank k k[ε] = 2 :=
  ⟨rfl, DualNumber.eps_mul_eps, one_mul _, by
    show Module.finrank k (k × k) = 2
    rw [Module.finrank_prod, Module.finrank_self]⟩

/-- The comultiplication and the trace on `v₊` and `v₋`. -/
theorem coalgebra_values :
    Coalgebra.comul (R := k) (A := (gradedFrobeniusAlgebra k).1) (1 : k[ε]) =
        (1 : k[ε]) ⊗ₜ[k] (ε : k[ε]) + (ε : k[ε]) ⊗ₜ[k] (1 : k[ε]) ∧
      Coalgebra.comul (R := k) (A := (gradedFrobeniusAlgebra k).1) (ε : k[ε]) =
        (ε : k[ε]) ⊗ₜ[k] (ε : k[ε]) ∧
      Coalgebra.counit (R := k) (A := (gradedFrobeniusAlgebra k).1) (1 : k[ε]) = 0 ∧
      Coalgebra.counit (R := k) (A := (gradedFrobeniusAlgebra k).1) (ε : k[ε]) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show comul k 1 = _
    simp [comul]
  · show comul k ε = _
    simp [comul]
  · show counit k 1 = _
    simp [counit]
  · show counit k ε = _
    simp [counit]

theorem eq_smul_of_mem {d : ℤ} {x : k[ε]} (hx : x ∈ degreePiece k 1 (-1) d) :
    (∃ a : k, x = a • (1 : k[ε]) ∧ d = 1) ∨ (∃ a : k, x = a • (ε : k[ε]) ∧ d = -1) ∨ x = 0 := by
  unfold degreePiece at hx
  split_ifs at hx with h₁ h₂
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact Or.inl ⟨a, rfl, h₁⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact Or.inr (Or.inl ⟨a, rfl, h₂⟩)
  · exact Or.inr (Or.inr ((Submodule.mem_bot k).1 hx))

theorem degreePiece_generators :
    (1 : k[ε]) ∈ degreePiece k 1 (-1) 1 ∧ (ε : k[ε]) ∈ degreePiece k 1 (-1) (-1) :=
  ⟨(mem_grading_generators k).1, (mem_grading_generators k).2.1⟩

/-- The product lowers the degree by one. -/
theorem mul_mem_grading {i j : ℤ} {x y : k[ε]} (hx : x ∈ (gradedFrobeniusAlgebra k).2.1 i)
    (hy : y ∈ (gradedFrobeniusAlgebra k).2.1 j) :
    x * y ∈ (gradedFrobeniusAlgebra k).2.1 (i + j - 1) := by
  show x * y ∈ degreePiece k 1 (-1) (i + j - 1)
  rcases eq_smul_of_mem k hx with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | rfl <;>
    rcases eq_smul_of_mem k hy with ⟨b, rfl, rfl⟩ | ⟨b, rfl, rfl⟩ | rfl <;>
    simp only [zero_mul, mul_zero, smul_mul_smul_comm, one_mul, mul_one, DualNumber.eps_mul_eps,
      smul_zero] <;>
    first
      | exact Submodule.zero_mem _
      | exact Submodule.smul_mem _ _ (by simpa using (degreePiece_generators k).1)
      | exact Submodule.smul_mem _ _ (by simpa using (degreePiece_generators k).2)

/-- The product does not preserve the degree: `v₊ v₊ = v₊` has not degree `2`. -/
theorem mul_not_mem_grading_two :
    (1 : k[ε]) * 1 ∉ (gradedFrobeniusAlgebra k).2.1 2 := fun h => by
  rcases eq_smul_of_mem k (d := 2) h with ⟨a, -, h'⟩ | ⟨a, -, h'⟩ | h'
  · exact absurd h' (by decide)
  · exact absurd h' (by decide)
  · simp at h'

/-- The unit raises the degree by one: it takes `k`, which is in degree `0`, to degree `1`. -/
theorem algebraMap_mem_grading (a : k) :
    algebraMap k k[ε] a ∈ (gradedFrobeniusAlgebra k).2.1 1 := by
  show algebraMap k k[ε] a ∈ degreePiece k 1 (-1) 1
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ (degreePiece_generators k).1

/-- The trace raises the degree by one: it is zero outside degree `-1`. -/
theorem counit_eq_zero_of_mem {d : ℤ} (hd : d ≠ -1) {x : k[ε]}
    (hx : x ∈ (gradedFrobeniusAlgebra k).2.1 d) :
    Coalgebra.counit (R := k) (A := (gradedFrobeniusAlgebra k).1) x = 0 := by
  show counit k x = 0
  rcases eq_smul_of_mem k hx with ⟨a, rfl, -⟩ | ⟨a, -, rfl⟩ | rfl
  · simp [counit]
  · exact absurd rfl hd
  · simp

theorem comul_mem_degreePiece {d : ℤ} {x : k[ε]} (hx : x ∈ degreePiece k 1 (-1) d) :
    comul k x ∈ ⨆ i : ℤ, LinearMap.range (TensorProduct.map
      (degreePiece k 1 (-1) i).subtype (degreePiece k 1 (-1) (d - 1 - i)).subtype) := by
  rcases eq_smul_of_mem k hx with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | rfl
  · rw [map_smul, show comul k (1 : k[ε]) =
      (1 : k[ε]) ⊗ₜ[k] (ε : k[ε]) + (ε : k[ε]) ⊗ₜ[k] (1 : k[ε]) by simp [comul]]
    refine Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.mem_iSup_of_mem (1 : ℤ) ?_)
      (Submodule.mem_iSup_of_mem (-1 : ℤ) ?_))
    · exact ⟨⟨1, (degreePiece_generators k).1⟩ ⊗ₜ[k]
        ⟨ε, by simpa using (degreePiece_generators k).2⟩, rfl⟩
    · exact ⟨⟨ε, (degreePiece_generators k).2⟩ ⊗ₜ[k]
        ⟨1, by simpa using (degreePiece_generators k).1⟩, rfl⟩
  · rw [map_smul, show comul k (ε : k[ε]) = (ε : k[ε]) ⊗ₜ[k] (ε : k[ε]) by simp [comul]]
    refine Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (-1 : ℤ) ?_)
    exact ⟨⟨ε, (degreePiece_generators k).2⟩ ⊗ₜ[k]
      ⟨ε, by simpa using (degreePiece_generators k).2⟩, rfl⟩
  · simp

/-- The comultiplication lowers the degree by one. -/
theorem comul_mem_grading {d : ℤ} {x : (gradedFrobeniusAlgebra k).1}
    (hx : x ∈ (gradedFrobeniusAlgebra k).2.1 d) :
    Coalgebra.comul (R := k) x ∈ ⨆ i : ℤ, LinearMap.range (TensorProduct.map
      ((gradedFrobeniusAlgebra k).2.1 i).subtype
      ((gradedFrobeniusAlgebra k).2.1 (d - 1 - i)).subtype) :=
  comul_mem_degreePiece k hx

/-- `V` is commutative and cocommutative. -/
theorem comm_cocomm (x y : k[ε]) :
    x * y = y * x ∧ TensorProduct.comm k k[ε] k[ε] (comul k x) = comul k x :=
  ⟨mul_comm x y, by simp [comul, map_add, map_smul, add_comm]⟩

end KhovanovB
