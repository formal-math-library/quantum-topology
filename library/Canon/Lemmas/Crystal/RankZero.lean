/-
The negative part of a quantum group without generators.
-/
import Canon.Lemmas.Crystal.Infinity
import Canon.Lemmas.QuantumGroup.VermaRelations
import Canon.Lemmas.QuantumGroup.WeightGrading
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# The negative part in rank zero

For a Cartan datum on an empty index set the algebra `f` has no generators: it is the line
through `1`, it is its own weight space of weight zero, and the lattice spanned by the monomials
in Kashiwara's operators is `A₀ 1`.  These facts give the smallest crystal lattice, on which the
conditions that quantify over the index set hold for want of an index.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I) [IsEmpty I]

/-- Without generators, `f` is its weight space of weight zero. -/
theorem weightSpace_zero_eq_top_of_isEmpty : weightSpace C 0 = ⊤ := by
  rw [← iSup_weightSpace C]
  refine le_antisymm (le_iSup (fun ν : I →₀ ℕ => weightSpace C ν) 0) (iSup_le fun ν => ?_)
  rw [Subsingleton.elim ν 0]

/-- Without generators, `f` is the line through `1`. -/
theorem span_one_eq_top_of_isEmpty :
    Submodule.span (RatFunc ℚ) {(1 : LusztigAlgebraB C)} = ⊤ := by
  rw [← weightSpace_zero, weightSpace_zero_eq_top_of_isEmpty]

/-- Without generators, the lattice spanned by the monomials in Kashiwara's operators is
`A₀ 1`. -/
theorem monomialSpan_eq_span_one_of_isEmpty :
    Crystal.monomialSpan (kashiwaraF C) 1 =
      Submodule.span Crystal.regularAtZero {(1 : LusztigAlgebraB C)} := by
  have h : (Set.range fun l : List I => (l.map (kashiwaraF C)).prod (1 : LusztigAlgebraB C)) =
      {1} := by
    ext x
    constructor
    · rintro ⟨l, rfl⟩
      cases l with
      | nil => exact Set.mem_singleton_iff.mpr rfl
      | cons i _ => exact isEmptyElim i
    · rintro rfl
      exact ⟨[], rfl⟩
  rw [Crystal.monomialSpan, h]

/-- Without generators, the lattice spanned by the monomials in Kashiwara's operators is the
`A₀`-span of a basis of `f` over `ℚ(q)`: the basis `{1}`. -/
theorem exists_basis_monomialSpan_of_isEmpty :
    ∃ S : Set (LusztigAlgebraB C),
      LinearIndependent (RatFunc ℚ) (fun x : S => (x : LusztigAlgebraB C)) ∧
        Submodule.span (RatFunc ℚ) S = ⊤ ∧
          Crystal.monomialSpan (kashiwaraF C) 1 = Submodule.span Crystal.regularAtZero S :=
  ⟨{1}, (linearIndepOn_singleton_iff (RatFunc ℚ) (v := id)).mpr one_ne_zero,
    span_one_eq_top_of_isEmpty C,
    monomialSpan_eq_span_one_of_isEmpty C⟩

/-- Without generators, the lattice spanned by the monomials in Kashiwara's operators is the sum
of its parts in the weight spaces: it lies in the weight space of weight zero. -/
theorem monomialSpan_eq_iSup_of_isEmpty :
    Crystal.monomialSpan (kashiwaraF C) 1 =
      ⨆ ν, Crystal.monomialSpan (kashiwaraF C) 1 ⊓
        (weightSpace C ν).restrictScalars Crystal.regularAtZero := by
  refine le_antisymm ?_ (iSup_le fun ν => inf_le_left)
  refine le_trans ?_ (le_iSup (fun ν : I →₀ ℕ => Crystal.monomialSpan (kashiwaraF C) 1 ⊓
    (weightSpace C ν).restrictScalars Crystal.regularAtZero) 0)
  rw [weightSpace_zero_eq_top_of_isEmpty, Submodule.restrictScalars_top, inf_top_eq]

end LusztigAlgebraB

end QuantumGroup
