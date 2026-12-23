import Canon.DerivedGeometry.Representation.Complex
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# A character as a complex of comodules

The ground field in one degree with the coaction of a group-like element, and the group-like
generator of the Laurent polynomials `ℚ[ℤ]`, a character of the multiplicative group different
from `1`.
-/

universe u

open scoped TensorProduct

namespace DerivedGeometry

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]

/-- The ground field in degree `n`, with the coaction of the group-like element `g`. -/
noncomputable abbrev characterLine (g : H) (hg : IsGroupLikeElem k g) (n : ℤ) : ComoduleComplex k H where
  toComod :=
    { carrier := k
      coact := (TensorProduct.mk k k H).flip g
      coassoc := by
        ext
        simp [hg.comul_eq_tmul_self]
      counit := by
        ext
        simp [hg.counit_eq_one] }
  deg m := if m = n then ⊤ else ⊥
  isInternal := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun i => ?_)
      (eq_top_iff.2 (le_iSup_of_le n (by simp)))
    by_cases hi : i = n
    · have : ⨆ (j : ℤ) (_ : j ≠ i), (if j = n then (⊤ : Submodule k k) else ⊥) = ⊥ := by
        simp only [iSup_eq_bot]
        intro j hj
        simp [show j ≠ n from hi ▸ hj]
      rw [this]
      exact disjoint_bot_right
    · simp [hi]
  coact_mem {m x} hx := ⟨(⟨x, hx⟩ : ↥(if m = n then (⊤ : Submodule k k) else ⊥)) ⊗ₜ[k] g, rfl⟩
  d := 0
  d_mem _ := zero_mem _
  d_d := CategoryTheory.Limits.comp_zero

/-- The coaction of a character is `c ↦ c ⊗ g`. -/
theorem characterLine_coact (g : H) (hg : IsGroupLikeElem k g)
    (n : ℤ) (c : (characterLine g hg n).toComod.carrier) :
    (characterLine g hg n).toComod.coact c = c ⊗ₜ[k] g :=
  rfl

/-- The generator `T` of `ℚ[T, T⁻¹]`. -/
noncomputable abbrev laurentGenerator : MonoidAlgebra ℚ (Multiplicative ℤ) :=
  MonoidAlgebra.single (Multiplicative.ofAdd 1) 1

/-- `T` is group-like. -/
theorem isGroupLikeElem_laurentGenerator : IsGroupLikeElem ℚ laurentGenerator :=
  MonoidAlgebra.isGroupLikeElem_single_one _

/-- `T` differs from `1`. -/
theorem laurentGenerator_ne_one : laurentGenerator ≠ 1 := fun h => by
  simp [laurentGenerator, MonoidAlgebra.one_def, MonoidAlgebra.single_left_inj] at h

end DerivedGeometry
