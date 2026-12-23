import Canon.Braid.Arnold.Grading
import Canon.Braid.Arnold.Sanity

/-!
# Tests for the grading of Arnold's algebra

The unit has degree zero, a generator degree one and no other degree zero, products add degrees,
and on two points there is nothing in degree two.
-/

namespace Braid.ArnoldGradingSanity

open ArnoldAlgebra

/-- The unit has degree zero. -/
theorem one_mem_zero (n : ℕ) : (1 : ArnoldAlgebra n) ∈ grading n 0 := by
  rw [grading, Submodule.pow_zero]
  exact Submodule.one_le.1 le_rfl

/-- A generator has degree one. -/
theorem gen_mem_one {n : ℕ} (i j : Fin n) : gen i j ∈ grading n 1 := by
  rw [grading, Submodule.pow_one]
  exact Submodule.subset_span ⟨(i, j), rfl⟩

/-- Degree zero consists of the multiples of the unit. -/
theorem mem_zero_iff {n : ℕ} (x : ArnoldAlgebra n) :
    x ∈ grading n 0 ↔ ∃ c : ℤ, algebraMap ℤ (ArnoldAlgebra n) c = x := by
  rw [grading, Submodule.pow_zero]
  exact Submodule.mem_one

/-- Degrees add under multiplication. -/
theorem mul_mem {n p q : ℕ} {x y : ArnoldAlgebra n} (hx : x ∈ grading n p) (hy : y ∈ grading n q) :
    x * y ∈ grading n (p + q) := by
  rcases q with _ | q
  · obtain ⟨c, rfl⟩ := (mem_zero_iff y).1 hy
    rw [← Algebra.commutes, ← Algebra.smul_def]
    exact Submodule.smul_mem _ c hx
  · rw [grading, Submodule.pow_add _ (Nat.succ_ne_zero q)]
    exact Submodule.mul_mem_mul hx hy

/-- A product of two generators has degree two. -/
theorem gen_mul_gen_mem_two {n : ℕ} (i j k l : Fin n) : gen i j * gen k l ∈ grading n 2 :=
  mul_mem (gen_mem_one i j) (gen_mem_one k l)

/-- A generator of a pair does not have degree zero. -/
theorem gen_not_mem_zero : gen (0 : Fin 2) 1 ∉ grading 2 0 := by
  intro h
  obtain ⟨c, hc⟩ := (mem_zero_iff _).1 h
  obtain ⟨Φ, hΦ⟩ := ArnoldSanity.exists_coefficient (0 : Fin 2) 1
  have := congrArg (TrivSqZeroExt.snd (R := ℤ) (M := ℤ)) (congrArg Φ hc)
  rw [AlgHom.commutes, hΦ 0 1 (by decide), if_pos rfl] at this
  simp at this

/-- On two points all products of two generators vanish, so nothing has degree two. -/
theorem two_two_eq_bot : grading 2 2 = ⊥ := by
  have key : Submodule.span ℤ (Set.range fun p : Fin 2 × Fin 2 => gen p.1 p.2) ≤
      ℤ ∙ gen (0 : Fin 2) 1 := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    fin_cases i <;> fin_cases j
    · simp [ArnoldSanity.gen_self]
    · exact Submodule.mem_span_singleton_self _
    · simp [ArnoldSanity.gen_comm (1 : Fin 2) 0]
    · simp [ArnoldSanity.gen_self]
  rw [grading, Submodule.pow_succ, Submodule.pow_one, eq_bot_iff]
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (key hx)
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 (key hy)
  rw [smul_mul_smul_comm, ArnoldSanity.gen_mul_self, smul_zero]
  exact Submodule.zero_mem _

end Braid.ArnoldGradingSanity
