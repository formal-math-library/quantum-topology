import Canon.Lemmas.ComplementaryLemmas.OneParameter.GeneralLinear
import Canon.NumberTheory.Automorphic.ArthurClassification.SmoothFunction

/-!
# Smooth functions on `GL(n, ℝ)`

On `GL(n, ℝ)` the smooth functions are the `C^∞` functions of the matrix entries.
-/

open scoped ContDiff MatrixGroups

namespace ComplementaryLemmas

/-- The smooth functions on `GL(n, ℝ)` are the `C^∞` functions of the entries: `F` is any function
on matrices that agrees with `f` on the invertible ones. -/
theorem isSmoothFunction_iff_contDiffOn {n : Type*} [Fintype n] [DecidableEq n] {f : GL n ℝ → ℂ}
    {F : (n → n → ℝ) → ℂ} (hF : ∀ g : GL n ℝ, F (fun i j => g i j) = f g) :
    IsSmoothFunction f ↔ ContDiffOn ℝ ∞ F {M | (Matrix.of M).det ≠ 0} := by
  rw [← generalLinear_oneParameter_iff hF]
  refine ⟨fun h k X g => h.1 k X g (.id ℂ ℂ), fun h => ⟨fun k X g l =>
    (l.restrictScalars ℝ).contDiff.comp (h k X g), ?_⟩⟩
  obtain ⟨U, hU, h⟩ := generalLinear_exists_nhds_forall_subgroup (n := n)
  refine ⟨U, hU, fun K hK g k hk => ?_⟩
  rw [h K hK, Subgroup.mem_bot] at hk
  rw [hk, mul_one]

end ComplementaryLemmas
