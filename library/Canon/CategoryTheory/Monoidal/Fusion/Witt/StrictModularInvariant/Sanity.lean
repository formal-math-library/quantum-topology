import Canon.CategoryTheory.Monoidal.Fusion.Witt.StrictModularInvariant

universe v u

namespace CategoryTheory.StrictModularInvariantSanity

open MonoidalCategory

/-- The (unnormalised) `S`-matrix `s` of the semion category. -/
def semionS : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]

/-- The matrix `T = diag(θ⁻¹) = diag(1, -i)` of the semion category. -/
def semionT : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -Complex.I]

/-- The wider predicate admits the zero matrix and `-1`, for every `S` and `T`: the wider gloss
does not single out the physical invariants. -/
theorem isModularInvariant_zero_and_neg_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S T : Matrix ι ι ℂ) :
    Matrix.IsModularInvariant S T 0 ∧ Matrix.IsModularInvariant S T (-1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [Commute, SemiconjBy, Matrix.map_neg, Matrix.map_one]

/-- The zero matrix is no strict modular invariant, whatever `S`, `T` and the unit index: its
unit entry is `0`. Catalogue: qt-def-modular-invariant-2. -/
theorem zero_not_isStrictModularInvariant {ι : Type*} [Fintype ι] (S T : Matrix ι ι ℂ)
    (i₀ : ι) : ¬ Matrix.IsStrictModularInvariant S T i₀ 0 := by
  rintro ⟨-, -, h⟩
  simp at h

/-- For the semion data the identity is the only strict modular invariant: `T` forces `Z`
diagonal, `S` equalises the diagonal, and the unit entry is `1`.
Catalogue: qt-def-modular-invariant-2. -/
theorem semion_isStrictModularInvariant_iff (Z : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix.IsStrictModularInvariant semionS semionT 0 Z ↔ Z = 1 := by
  constructor
  · rintro ⟨⟨hS, hT⟩, -, h00⟩
    have t01 := congrFun (congrFun hT.eq 0) 1
    have t10 := congrFun (congrFun hT.eq 1) 0
    have s01 := congrFun (congrFun hS.eq 0) 1
    simp [semionS, semionT, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] at t01 t10 s01
    have s01' : ((Z 0 0 - Z 0 1 : ℤ) : ℝ) = ((Z 0 1 + Z 1 1 : ℤ) : ℝ) := by
      push_cast
      rw [sub_eq_add_neg]
      exact s01
    have s01'' : Z 0 0 - Z 0 1 = Z 0 1 + Z 1 1 := Int.cast_injective s01'
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> omega
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [Matrix.map_one _ Int.cast_zero Int.cast_one]
      exact Commute.one_left _
    · rw [Matrix.map_one _ Int.cast_zero Int.cast_one]
      exact Commute.one_left _
    · intro i j
      fin_cases i <;> fin_cases j <;> simp
    · simp

/-- The strict modular invariants are not closed under addition: `1` is one, `1 + 1` is not
(its unit entry is `2`). Catalogue: qt-def-modular-invariant-2. -/
theorem not_closed_add {ι : Type*} [Fintype ι] [DecidableEq ι] (S T : Matrix ι ι ℂ) (i₀ : ι) :
    Matrix.IsStrictModularInvariant S T i₀ 1 ∧
      ¬ Matrix.IsStrictModularInvariant S T i₀ (1 + 1) := by
  refine ⟨⟨⟨?_, ?_⟩, fun i j => ?_, by simp⟩, ?_⟩
  · rw [Matrix.map_one _ Int.cast_zero Int.cast_one]
    exact Commute.one_left _
  · rw [Matrix.map_one _ Int.cast_zero Int.cast_one]
    exact Commute.one_left _
  · by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · rintro ⟨-, -, h⟩
    simp at h

/-- The strict modular invariants are not closed under multiplication: at `S = T = 1`, the
all-ones matrix is one, its square is not (its unit entry is `2`).
Catalogue: qt-def-modular-invariant-2. -/
theorem not_closed_mul :
    Matrix.IsStrictModularInvariant (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 !![1, 1; 1, 1] ∧
      ¬ Matrix.IsStrictModularInvariant (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0
        (!![1, 1; 1, 1] * !![1, 1; 1, 1]) := by
  refine ⟨⟨⟨Commute.one_right _, Commute.one_right _⟩, fun i j => ?_, by simp⟩, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp
  · rintro ⟨-, -, h⟩
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h

/-- A negative entry is refused even where everything else holds: at `S = T = 1` the matrix
`!![1, -1; 0, 1]` commutes and has unit entry `1`, yet it is no strict modular invariant.
Catalogue: qt-def-modular-invariant-2. -/
theorem not_isStrictModularInvariant_neg_entry :
    ¬ Matrix.IsStrictModularInvariant (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 !![1, -1; 0, 1] := by
  rintro ⟨-, h, -⟩
  have := h 0 1
  simp at this

section Ribbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] [Preadditive C] [Linear ℂ C]
  [IsAbsolutelySimple ℂ (𝟙_ C)] [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]

/-- The identity matrix (the diagonal invariant) is a strict modular invariant of every modular
category: it commutes with everything, its entries are `0` or `1`, and its diagonal is `1`. -/
theorem isStrictModularInvariant_one : RibbonCategory.IsStrictModularInvariant (C := C) 1 := by
  refine ⟨?_, fun i j => ?_, fun o _ => by simp⟩
  · unfold RibbonCategory.IsModularInvariant Matrix.IsModularInvariant
    rw [Matrix.map_one _ Int.cast_zero Int.cast_one]
    exact ⟨Commute.one_left _, Commute.one_left _⟩
  · by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- The zero matrix is a strict modular invariant of a modular category exactly when no simple
class contains `𝟙`: the categorical unit clause is vacuous there. -/
theorem isStrictModularInvariant_zero_iff :
    RibbonCategory.IsStrictModularInvariant (C := C) 0 ↔
      ∀ o : SimpleClass C, IsEmpty (o.1.out ≅ 𝟙_ C) := by
  constructor
  · rintro ⟨-, -, h⟩ o
    refine ⟨fun e => ?_⟩
    have := h o ⟨e⟩
    simp at this
  · intro h
    refine ⟨?_, fun _ _ => le_rfl, fun o ⟨e⟩ => (h o).elim e⟩
    unfold RibbonCategory.IsModularInvariant Matrix.IsModularInvariant
    simp [Commute, SemiconjBy]

end Ribbon

end CategoryTheory.StrictModularInvariantSanity

