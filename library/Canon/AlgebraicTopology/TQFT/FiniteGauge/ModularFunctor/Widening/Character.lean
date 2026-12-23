import Canon.AlgebraicTopology.TQFT.FiniteGauge.ModularFunctor
import Mathlib.Data.ZMod.Basic

noncomputable section

namespace ModularFunctorWidening.Character

/-- The assumption that the declaration drops, negated at the instance: the print's module is
finite-dimensional over a field, so free; `ℤ/2` is not a free `ℤ`-module (`2 • 1 = 0` with
`2 ≠ 0` and `1 ≠ 0`).
Catalogue: qt-def-character-of-a-representation-2. -/
theorem not_free_int_zmod_two : ¬Module.Free ℤ (ZMod 2) := by
  intro hfree
  have hreg : IsSMulRegular (ZMod 2) (2 : ℤ) :=
    (IsRegular.of_ne_zero (two_ne_zero : (2 : ℤ) ≠ 0)).isSMulRegular
  exact absurd (hreg (show (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • (0 : ZMod 2) by decide))
    (by decide)

/-- The instance: `ℤ` acting on `ℤ/2`. The trace of the identity is `0` by `LinearMap.trace`'s
convention, since `ℤ/2` has no finite `ℤ`-basis.
Catalogue: qt-def-character-of-a-representation-2. -/
theorem character_int_zmod_two : Module.character ℤ ℤ (ZMod 2) 1 = 0 := by
  have h : ¬∃ s : Finset (ZMod 2), Nonempty (Module.Basis s ℤ (ZMod 2)) :=
    fun ⟨_, ⟨b⟩⟩ => not_free_int_zmod_two (Module.Free.of_basis b)
  classical
  rw [Module.character, LinearMap.trace, dif_neg h, LinearMap.zero_apply]

/-- The action of `1` on `ℤ/2` is the identity of a nonzero module: the value `0` above is the
trace convention, not the dimension.
Catalogue: qt-def-character-of-a-representation-2. -/
theorem toLinearMap_one_zmod_two :
    DistribSMul.toLinearMap ℤ (ZMod 2) (1 : ℤ) = LinearMap.id ∧ (1 : ZMod 2) ≠ 0 :=
  ⟨LinearMap.ext fun x => one_smul ℤ x, by decide⟩

/-- The printed case back: `ℂ` acting on the line `ℂ`, a finite-dimensional complex
representation, has `χ(1) = dim ℂ = 1`.
Catalogue: qt-def-character-of-a-representation-2. -/
theorem character_complex_one : Module.character ℂ ℂ ℂ 1 = 1 := by
  have h : DistribSMul.toLinearMap ℂ ℂ (1 : ℂ) = LinearMap.id :=
    LinearMap.ext fun x => one_smul ℂ x
  rw [Module.character, h, LinearMap.trace_id, Module.finrank_self, Nat.cast_one]

end ModularFunctorWidening.Character
