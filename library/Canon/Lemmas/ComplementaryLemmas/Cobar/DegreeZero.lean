import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Algebras in degree zero
-/

namespace ComplementaryLemmas.Cobar

variable (k A : Type*) [CommRing k] [Ring A] [Algebra k A]

/-- The grading of an algebra for which all its elements have degree zero. -/
def degreeZero (i : ℕ) : Submodule k A :=
  if i = 0 then ⊤ else ⊥

variable {k A}

theorem mem_degreeZero (a : A) : a ∈ degreeZero k A 0 :=
  trivial

theorem eq_zero_of_mem_degreeZero {i : ℕ} {a : A} (ha : a ∈ degreeZero k A i) (hi : i ≠ 0) :
    a = 0 := by
  rw [degreeZero, if_neg hi] at ha
  exact ha

instance gradedAlgebra_degreeZero : GradedAlgebra (degreeZero k A) where
  one_mem := mem_degreeZero 1
  mul_mem := fun i j a b ha hb => by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi hj
        exact mem_degreeZero _
      · rw [eq_zero_of_mem_degreeZero hb hj, mul_zero]
        exact zero_mem _
    · rw [eq_zero_of_mem_degreeZero ha hi, zero_mul]
      exact zero_mem _
  decompose' a := DirectSum.of (fun i => degreeZero k A i) 0 ⟨a, mem_degreeZero a⟩
  left_inv a := DirectSum.coeAddMonoidHom_of _ _ _
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero]; exact map_zero (DirectSum.of (fun i => degreeZero k A i) 0)
    | of i x =>
      by_cases hi : i = 0
      · subst hi
        rw [DirectSum.coeAddMonoidHom_of]
      · have hx : x = 0 := Subtype.ext (eq_zero_of_mem_degreeZero x.2 hi)
        rw [hx, map_zero, map_zero]
        exact map_zero (DirectSum.of (fun i => degreeZero k A i) 0)
    | add x y hx hy =>
      rw [map_add]
      exact (map_add (DirectSum.of (fun i => degreeZero k A i) 0) ⟨_, trivial⟩ ⟨_, trivial⟩).trans
        (congrArg₂ (· + ·) hx hy)

end ComplementaryLemmas.Cobar
