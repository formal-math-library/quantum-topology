/-
The planar BMW algebra whose closed strings are zero.
-/
import Canon.Lemmas.PlanarAlgebra.ChargeTensor
import Canon.PlanarAlgebra.BMW
import Mathlib.Data.Complex.Basic

/-!
# The planar BMW algebra whose closed strings are zero

In the general planar algebra BMW with the non-zero parameters `a` and `x` a closed string is
`(a + a⁻¹) / x - 1` times the empty tangle.  The closed strings of a planar algebra in the sense of
Jones are not zero, so BMW is none when `a + a⁻¹ = x`.

## Main results

* `PlanarAlgebraB.BMW.not_isPlanar`: BMW with `a + a⁻¹ = x` is not a planar algebra.
* `PlanarAlgebraB.BMW.not_forall_isPlanar`: so BMW is not a planar algebra for all `a` and `x`.
-/

noncomputable section

namespace PlanarAlgebraB.BMW

/-- The relations (i) to (v) of BMW and the value `(a + a⁻¹) / x - 1` of a closed string. -/
def closedRelations (a x : ℂˣ) : Set (Σ j : ℕ, MonoidAlgebra ℂ (TangleB Label false j j)) :=
  insert ⟨0, MonoidAlgebra.of ℂ _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
    algebraMap ℂ _ (((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) / x - 1)⟩ (relations a x)

/-- **For `a + a⁻¹ = x` the general planar algebra BMW is not a planar algebra**: its closed strings
are zero. -/
theorem not_isPlanar {a x : ℂˣ} (h : (a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ) = x)
    (Φ : Presentation ℂ Label (fun k => Presented ℂ (closedRelations a x) k)
      (Presented.incl ℂ (closedRelations a x)))
    (hΦ : ∀ k, Φ.toFun k = Presented.mk ℂ (closedRelations a x) k) : ¬ Φ.IsPlanar := by
  rintro ⟨-, -, h0, -⟩
  refine h0 ?_
  have h1 := Presented.mk_eq_zero_of_mem ℂ (closedRelations a x) (Set.mem_insert _ _)
  rw [h, div_self x.ne_zero, sub_self, map_zero, sub_zero] at h1
  rw [hΦ]
  exact h1

/-- BMW is not a planar algebra for every choice of non-zero parameters. -/
theorem not_forall_isPlanar : ¬ ∀ a x : ℂˣ,
    ∃ Φ : Presentation ℂ Label (fun k => Presented ℂ (closedRelations a x) k)
      (Presented.incl ℂ (closedRelations a x)),
      (∀ k, Φ.toFun k = Presented.mk ℂ (closedRelations a x) k) ∧ Φ.IsPlanar := fun h => by
  obtain ⟨Φ, h1, h2⟩ := h 1 (Units.mk0 2 two_ne_zero)
  exact not_isPlanar (by norm_num) Φ h1 h2

end PlanarAlgebraB.BMW
