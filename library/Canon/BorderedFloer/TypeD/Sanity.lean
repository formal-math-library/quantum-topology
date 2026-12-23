import Canon.BorderedFloer.TypeD
import Canon.BorderedFloer.TypeDStructure
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for type D structures
-/

namespace BorderedFloer.TypeDTest

noncomputable section

open BorderedFloer TorusAlgebra

/-- The invariant of a solid torus: one generator in `ι₀` with `δ x = ρ₁₂ x`. -/
def solid : TypeD (Fin 1) where
  idem _ := 0
  δ := !![ρ {1, 2}]
  idem_mul_δ_mul_idem x y := by fin_cases x <;> fin_cases y <;> decide +kernel
  δ_mul_δ := by decide +kernel

/-- The same solid torus from a finger move: `a → ρ₁ b`, `c → b`, `c → ρ₂ a`. -/
def finger : TypeD (Fin 3) where
  idem := ![0, 1, 1]
  δ := !![0, ρ {1}, 0; 0, 0, 0; ρ {2}, 1 * ι 1, 0]
  idem_mul_δ_mul_idem x y := by fin_cases x <;> fin_cases y <;> decide +kernel
  δ_mul_δ := by decide +kernel

/-- The structure with one generator and no differential. -/
def single (i : ZMod 2) : TypeD (Fin 1) where
  idem _ := i
  δ := 0
  idem_mul_δ_mul_idem _ _ := by simp
  δ_mul_δ := by simp

/-- Cancelling the arrow with coefficient one gives the first structure. -/
theorem finger_isHomotopyEquivalent : finger.IsHomotopyEquivalent solid := by
  refine ⟨!![ι 0; ρ {2}; 0], !![ι 0, 0, ρ {1}],
    !![0, 0, 0; 0, 0, ι 1; 0, 0, 0], 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | (intro x y; fin_cases x <;> fin_cases y <;> decide +kernel) | decide +kernel)

/-- Homotopy equivalence is reflexive. -/
theorem isHomotopyEquivalent_refl : solid.IsHomotopyEquivalent solid := by
  refine ⟨solid.idMatrix, solid.idMatrix, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | (intro x y; fin_cases x <;> fin_cases y <;> decide +kernel) | decide +kernel)

section Relation

variable {G G' G'' : Type*} [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G'] [Fintype G'']
  [DecidableEq G''] {N : TypeD G} {N' : TypeD G'} {N'' : TypeD G''}

theorem ι_mul_self (i : ZMod 2) : ι i * ι i = ι i := by
  revert i
  decide +kernel

theorem idMatrix_mul {f : Matrix G G' TorusAlgebra} (hf : N.IsCompatible N' f) :
    N.idMatrix * f = f := by
  refine Matrix.ext fun x y => ?_
  rw [TypeD.idMatrix, Matrix.diagonal_mul, ← hf x y, ← mul_assoc, ← mul_assoc, ι_mul_self]

theorem mul_idMatrix {f : Matrix G G' TorusAlgebra} (hf : N.IsCompatible N' f) :
    f * N'.idMatrix = f := by
  refine Matrix.ext fun x y => ?_
  rw [TypeD.idMatrix, Matrix.mul_diagonal, ← hf x y, mul_assoc, ι_mul_self]

theorem isCompatible_mul {f : Matrix G G' TorusAlgebra} {f' : Matrix G' G'' TorusAlgebra}
    (hf : N.IsCompatible N' f) (hf' : N'.IsCompatible N'' f') :
    N.IsCompatible N'' (f * f') := by
  intro x z
  have h : N.idMatrix * (f * f') * N''.idMatrix = f * f' := by
    rw [← Matrix.mul_assoc, idMatrix_mul hf, Matrix.mul_assoc, mul_idMatrix hf']
  conv_rhs => rw [← h]
  simp [TypeD.idMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem isCompatible_add {a b : Matrix G G' TorusAlgebra} (ha : N.IsCompatible N' a)
    (hb : N.IsCompatible N' b) : N.IsCompatible N' (a + b) := fun x y => by
  rw [Matrix.add_apply, mul_add, add_mul, ha x y, hb x y]

theorem add_self_matrix {α β : Type*} (a : Matrix α β TorusAlgebra) : a + a = 0 := by
  refine Matrix.ext fun x y => ?_
  simp [TorusAlgebra.add_def, TorusAlgebra.zero_def, CharTwo.add_self_eq_zero]

theorem eq_of_add_eq_zero {α β : Type*} {a b : Matrix α β TorusAlgebra} (h : a + b = 0) :
    a = b :=
  add_right_cancel (h.trans (add_self_matrix b).symm)

/-- Homotopy equivalence is symmetric. -/
theorem isHomotopyEquivalent_symm (H : N.IsHomotopyEquivalent N') :
    N'.IsHomotopyEquivalent N := by
  obtain ⟨f, g, h, k, hf, hg, hh, hk, h1, h2, h3, h4⟩ := H
  exact ⟨g, f, k, h, hg, hf, hk, hh, h2, h1, h4, h3⟩

theorem comp_homotopy {f : Matrix G G' TorusAlgebra} {g : Matrix G' G TorusAlgebra}
    {f' : Matrix G' G'' TorusAlgebra} {g' : Matrix G'' G' TorusAlgebra}
    {h : Matrix G G TorusAlgebra} {h' : Matrix G' G' TorusAlgebra}
    (hf : N.IsCompatible N' f) (hfd : N.δ * f + f * N'.δ = 0) (hgd : N'.δ * g + g * N.δ = 0)
    (e : f * g = N.idMatrix + N.δ * h + h * N.δ)
    (e' : f' * g' = N'.idMatrix + N'.δ * h' + h' * N'.δ) :
    f * f' * (g' * g) = N.idMatrix + N.δ * (h + f * h' * g) + (h + f * h' * g) * N.δ := by
  have a := eq_of_add_eq_zero hfd
  have b := eq_of_add_eq_zero hgd
  calc f * f' * (g' * g) = f * (f' * g') * g := by simp only [Matrix.mul_assoc]
    _ = f * g + f * N'.δ * h' * g + f * h' * (N'.δ * g) := by
        rw [e', Matrix.mul_add, Matrix.mul_add, mul_idMatrix hf, Matrix.add_mul, Matrix.add_mul]
        simp only [Matrix.mul_assoc]
    _ = N.idMatrix + N.δ * (h + f * h' * g) + (h + f * h' * g) * N.δ := by
        rw [e, ← a, b, Matrix.mul_add, Matrix.add_mul]
        simp only [Matrix.mul_assoc]; abel

/-- Homotopy equivalence is transitive. -/
theorem isHomotopyEquivalent_trans (H : N.IsHomotopyEquivalent N')
    (H' : N'.IsHomotopyEquivalent N'') : N.IsHomotopyEquivalent N'' := by
  obtain ⟨f, g, h, k, hf, hg, hh, hk, h1, h2, h3, h4⟩ := H
  obtain ⟨f', g', h', k', hf', hg', hh', hk', h1', h2', h3', h4'⟩ := H'
  refine ⟨f * f', g' * g, h + f * h' * g, k' + g' * k * f', isCompatible_mul hf hf',
    isCompatible_mul hg' hg, isCompatible_add hh (isCompatible_mul (isCompatible_mul hf hh') hg),
    isCompatible_add hk' (isCompatible_mul (isCompatible_mul hg' hk) hf'), ?_, ?_,
    comp_homotopy hf h1 h2 h3 h3', comp_homotopy hg' h2' h1' h4' h4⟩
  · rw [← Matrix.mul_assoc, eq_of_add_eq_zero h1, Matrix.mul_assoc, eq_of_add_eq_zero h1',
      ← Matrix.mul_assoc]
    exact add_self_matrix _
  · rw [← Matrix.mul_assoc, eq_of_add_eq_zero h2', Matrix.mul_assoc, eq_of_add_eq_zero h2,
      ← Matrix.mul_assoc]
    exact add_self_matrix _

end Relation

section GeneralAlgebra

variable {G G' : Type} [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G']

/-- The torus algebra as a differential algebra over its two idempotents, with differential zero. -/
def zeroDGA : GroundedDGA TorusAlgebra (ZMod 2) where
  d := 0
  d_d _ := rfl
  d_mul _ _ := by simp
  ι := ι
  ι_mul_ι := by decide +kernel
  sum_ι := by decide +kernel
  d_ι _ := rfl
  ι_ne_zero := by decide +kernel

/-- The same generators and coefficients, as a type D structure over the differential algebra. -/
def overDGA (N : TypeD G) : TypeDStructure zeroDGA where
  Gen := G
  idem := N.idem
  δ := N.δ
  idem_mul_δ_mul_idem := N.idem_mul_δ_mul_idem
  relation := by
    rw [N.δ_mul_δ]
    exact Matrix.ext fun _ _ => add_zero 0

/-- The boundary of a map has no third summand, because the torus algebra has no differential. -/
theorem boundary_overDGA (N : TypeD G) (N' : TypeD G') (f : Matrix G G' TorusAlgebra) :
    TypeDStructure.boundary (overDGA N) (overDGA N') f = N.δ * f + f * N'.δ :=
  Matrix.ext fun _ _ => add_zero _

/-- Homotopy equivalence over the torus algebra is the one for type D structures over an arbitrary
differential algebra. -/
theorem isHomotopyEquivalent_iff_overDGA (N : TypeD G) (N' : TypeD G') :
    N.IsHomotopyEquivalent N' ↔
      TypeDStructure.IsHomotopyEquivalent (overDGA N) (overDGA N') := by
  have move : ∀ {α : Type} (a b c d : Matrix α α TorusAlgebra),
      a = b + c + d ↔ a - b = c + d := fun a b c d => by
    rw [sub_eq_iff_eq_add', add_assoc]
  constructor
  · rintro ⟨f, g, h, k, cf, cg, ch, ck, bf, bg, eh, ek⟩
    exact ⟨f, g, ⟨cf, (boundary_overDGA N N' f).trans bf⟩, ⟨cg, (boundary_overDGA N' N g).trans bg⟩,
      ⟨h, ch, ((move _ _ _ _).1 eh).trans (boundary_overDGA N N h).symm⟩,
      ⟨k, ck, ((move _ _ _ _).1 ek).trans (boundary_overDGA N' N' k).symm⟩⟩
  · rintro ⟨f, g, ⟨cf, bf⟩, ⟨cg, bg⟩, ⟨h, ch, eh⟩, k, ck, ek⟩
    exact ⟨f, g, h, k, cf, cg, ch, ck, (boundary_overDGA N N' f).symm.trans bf,
      (boundary_overDGA N' N g).symm.trans bg,
      (move _ _ _ _).2 (eh.trans (boundary_overDGA N N h)),
      (move _ _ _ _).2 (ek.trans (boundary_overDGA N' N' k))⟩

end GeneralAlgebra

/-- The two idempotents are not homotopy equivalent. -/
theorem single_not_isHomotopyEquivalent : ¬ (single 0).IsHomotopyEquivalent (single 1) := by
  rintro ⟨f, g, h, k, hf, hg, -, -, -, -, hfg, -⟩
  have h1 := congrFun (congrFun hfg 0) 0
  have hf0 := hf 0 0
  have hg0 := hg 0 0
  simp [single, Matrix.mul_apply, TypeD.idMatrix] at h1 hf0 hg0
  have he := congrArg TorusAlgebra.e₀ h1
  have he' := congrArg TorusAlgebra.e₀ hf0
  simp [TorusAlgebra.mul_def, TorusAlgebra.ι] at he he'
  simp [← he'] at he

/-- A structure with a differential is not equivalent to one without. -/
theorem solid_not_isHomotopyEquivalent : ¬ solid.IsHomotopyEquivalent (single 0) := by
  rintro ⟨f, g, h, k, hf, hg, hh, -, hdf, -, hfg, -⟩
  have hm : ∀ A B : Matrix (Fin 1) (Fin 1) TorusAlgebra, (A * B) 0 0 = A 0 0 * B 0 0 := by
    intro A B; simp [Matrix.mul_apply]
  have hδ : solid.δ 0 0 = ρ {1, 2} := rfl
  have h1 := congrFun (congrFun hfg 0) 0
  have h2 := congrFun (congrFun hdf 0) 0
  simp only [Matrix.add_apply, hm, hδ, Matrix.zero_apply] at h1 h2
  have a := congrArg TorusAlgebra.e₀ h1
  have b := congrArg TorusAlgebra.r₁₂ h2
  simp [single, solid, TypeD.idMatrix, TorusAlgebra.mul_def, TorusAlgebra.add_def,
    TorusAlgebra.zero_def, TorusAlgebra.ι, TorusAlgebra.ρ] at a b
  rw [a.1, if_neg (by decide)] at b
  exact absurd b (by decide)

/-- A coefficient vanishes against the wrong idempotent on the left. -/
theorem ι_succ_mul_δ :
    ∀ (N : TypeD (Fin 1)) (x y : Fin 1), ι (N.idem x + 1) * N.δ x y = 0 := by
  intro N x y
  have h : ∀ i, ι (i + 1) * ι i = (0 : TorusAlgebra) := by decide
  rw [← N.idem_mul_δ_mul_idem x y, ← mul_assoc, ← mul_assoc, h, zero_mul, zero_mul]

/-- The chord `ρ₁` leads from `ι₀` to `ι₁`: it is the coefficient of `y` in `δ¹ x` in some type D
structure exactly when `x` lies in `ι₀` and `y` in `ι₁`. -/
theorem exists_coefficient_iff :
    ∀ i j : ZMod 2, (∃ N : TypeD (Fin 2), N.idem = ![i, j] ∧ N.δ 0 1 = ρ {1}) ↔
      i = 0 ∧ j = 1 := by
  have key : ∀ i j : ZMod 2, ι i * ρ {1} * ι j = ρ {1} → i = 0 ∧ j = 1 := by decide +kernel
  refine fun i j => ⟨?_, ?_⟩
  · rintro ⟨N, h, hδ⟩
    have e := N.idem_mul_δ_mul_idem 0 1
    rw [h, hδ] at e
    exact key i j e
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨![0, 1], !![0, ρ {1}; 0, 0],
      fun x y => by fin_cases x <;> fin_cases y <;> decide +kernel, by decide +kernel⟩, rfl, rfl⟩

/-- The type D structures with one generator: without differential, or the chord from the
idempotent of the generator back to itself, which is `ρ₁₂` at `ι₀` and `ρ₂₃` at `ι₁`. -/
theorem exists_one_generator_iff :
    ∀ (i : ZMod 2) (a : TorusAlgebra), (∃ N : TypeD (Fin 1), N.idem 0 = i ∧ N.δ 0 0 = a) ↔
      a = 0 ∨ i = 0 ∧ a = ρ {1, 2} ∨ i = 1 ∧ a = ρ {2, 3} := by
  have key : ∀ i x₀ x₁ y₁ y₂ y₃ y₁₂ y₂₃ y₁₂₃ : ZMod 2,
      ι i * ofCoeffs x₀ x₁ y₁ y₂ y₃ y₁₂ y₂₃ y₁₂₃ * ι i = ofCoeffs x₀ x₁ y₁ y₂ y₃ y₁₂ y₂₃ y₁₂₃ ∧
        ofCoeffs x₀ x₁ y₁ y₂ y₃ y₁₂ y₂₃ y₁₂₃ * ofCoeffs x₀ x₁ y₁ y₂ y₃ y₁₂ y₂₃ y₁₂₃ = 0 ↔
      ofCoeffs x₀ x₁ y₁ y₂ y₃ y₁₂ y₂₃ y₁₂₃ = 0 ∨
        i = 0 ∧ ofCoeffs x₀ x₁ y₁ y₂ y₃ y₁₂ y₂₃ y₁₂₃ = ρ {1, 2} ∨
        i = 1 ∧ ofCoeffs x₀ x₁ y₁ y₂ y₃ y₁₂ y₂₃ y₁₂₃ = ρ {2, 3} := by
    decide +kernel
  intro i a
  rw [← ofCoeffs_coeff a, ← key, ofCoeffs_coeff]
  constructor
  · rintro ⟨N, rfl, rfl⟩
    refine ⟨N.idem_mul_δ_mul_idem 0 0, ?_⟩
    simpa [Matrix.mul_apply] using congrFun (congrFun N.δ_mul_δ 0) 0
  · rintro ⟨h, h'⟩
    exact ⟨⟨fun _ => i, Matrix.of fun _ _ => a, fun _ _ => h,
      Matrix.ext fun x y => by simpa [Matrix.mul_apply] using h'⟩, rfl, rfl⟩

/-- A coefficient whose square is not zero is not a type D structure. -/
theorem not_exists_loop_idempotent : ¬ ∃ N : TypeD (Fin 1), N.δ 0 0 = ι 0 := by
  rintro ⟨N, h⟩
  have e := congrFun (congrFun N.δ_mul_δ 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one, h, Matrix.zero_apply] at e
  exact absurd e (by decide +kernel)

/-- Coefficients are multiplied in the order of application: an arrow `ρ₂` may be followed by an
arrow `ρ₁`, but an arrow `ρ₁` not by an arrow `ρ₂` alone, since `ρ₁ ρ₂ = ρ₁₂` is not zero. -/
theorem exists_consecutive_and_not :
    (∃ N : TypeD (Fin 3), N.δ = !![0, ρ {2}, 0; 0, 0, ρ {1}; 0, 0, 0]) ∧
      ¬ ∃ N : TypeD (Fin 3), N.δ = !![0, ρ {1}, 0; 0, 0, ρ {2}; 0, 0, 0] := by
  refine ⟨⟨⟨![1, 0, 1], !![0, ρ {2}, 0; 0, 0, ρ {1}; 0, 0, 0], ?_, by decide +kernel⟩, rfl⟩, ?_⟩
  · intro x y
    fin_cases x <;> fin_cases y <;> decide +kernel
  · rintro ⟨N, h⟩
    have e := N.δ_mul_δ
    rw [h] at e
    exact absurd e (by decide +kernel)

/-- Two generators joined by an idempotent cancel to no generators. -/
theorem exists_equivalent_empty :
    ∃ (N : TypeD (Fin 2)) (N' : TypeD (Fin 0)), N.IsHomotopyEquivalent N' := by
  refine ⟨⟨![0, 0], !![0, ι 0; 0, 0], ?_, ?_⟩, ⟨fun x => x.elim0, 0, fun x => x.elim0, by simp⟩,
    0, 0, !![0, 0; ι 0, 0], 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | (intro x y; fin_cases x <;> fin_cases y <;> decide +kernel) | decide +kernel)

/-- One generator is not equivalent to none. -/
theorem exists_empty_not_equivalent :
    ∃ (N : TypeD (Fin 0)) (N' : TypeD (Fin 1)), ¬ N.IsHomotopyEquivalent N' := by
  refine ⟨⟨fun x => x.elim0, 0, fun x => x.elim0, by simp⟩, single 0, ?_⟩
  rintro ⟨f, g, h, k, -, -, -, -, -, -, -, e⟩
  have e' := congrArg TorusAlgebra.e₀ (congrFun (congrFun e 0) 0)
  simp [single, TypeD.idMatrix, Matrix.mul_apply, TorusAlgebra.add_def, TorusAlgebra.zero_def,
    TorusAlgebra.ι] at e'

/-- A structure with a differential can differ from the one without in the same idempotent. -/
theorem exists_same_idem_not_equivalent :
    ∃ N N' : TypeD (Fin 1), N.idem = N'.idem ∧ N'.δ = 0 ∧ ¬ N.IsHomotopyEquivalent N' :=
  ⟨solid, single 0, rfl, rfl, solid_not_isHomotopyEquivalent⟩

end

end BorderedFloer.TypeDTest
