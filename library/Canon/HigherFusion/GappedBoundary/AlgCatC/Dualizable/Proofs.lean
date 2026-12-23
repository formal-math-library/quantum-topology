/-
Proof of the dualizability characterisation of fusion categories.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Dualizable.Statements
import Canon.Lemmas.HigherFusion.GappedBoundary.MultifusionDualizable
import Canon.Lemmas.HigherFusion.GappedBoundary.RegularTwoDualizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Theorem B of Freed and Teleman

* `HigherFusion.isMultifusion_iff_fullDualizability_and_isTwoDualizable_proved`
-/

namespace HigherFusion

open CategoryTheory TensorCat

/-- A tensor category over `ℂ` is multifusion if and only if it is fully dualizable in
`Alg₁(Cat_ℂ)` and its regular left module is 2-dualizable.

Route: forward, `TensorCat.IsMultifusion.isSeparable_of_charZero` (Etingof–Nikshych–Ostrik) and the
full dualizability of separable tensor categories of Douglas, Schommer-Pries and Snyder, as
`fullDualizability_and_isTwoDualizable_of_isMultifusion`. Converse,
`isMultifusion_of_isTwoDualizable`: the source's bordism pictures are replaced by algebra, so
neither cobordism hypothesis enters, and Proposition 3.3 is proved on `Ψ` itself. The adjoint of
the regular module, which the source's Proposition 2.24 names, enters only through a generator
(`exists_regular_adjoint_generator`): it reads the unit and counit as unit and multiplication of
`Ψ` (`regularMultiplication`), whose adjoints give semisimplicity
(`isFiniteAbelian_and_isSemisimple_of_module_adjoints`, in place of the source's Theorem B.1) and
duals (`nonempty_hasRightDual_of_adjunction`, in place of the Frobenius criterion of its Theorem
C.1). Full dualizability of `Ψ` is not used there. -/
theorem isMultifusion_iff_fullDualizability_and_isTwoDualizable_proved (Ψ : TensorCatC ℂ) :
    IsMultifusion ℂ Ψ.carrier ↔ Nonempty Ψ.FullDualizability ∧
      ∃ M : BimodCatC ℂ (TensorCatC.vect ℂ) Ψ, M.IsLeftRegular ∧ M.IsTwoDualizable :=
  ⟨fun h => fullDualizability_and_isTwoDualizable_of_isMultifusion Ψ (h := h),
    fun ⟨_, _, hM, h⟩ => isMultifusion_of_isTwoDualizable hM h⟩

end HigherFusion
