import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.GenusOne
import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.HeckeCoefficients

/-!
# The Hecke operators at level `11`

The space `S₂(Γ₀(11))` has dimension at most one. So `Tₙ` acts on it by the `n`-th coefficient of
the cusp form with first coefficient `1`.

## Main results

* `ComplementaryLemmas.WeightTwoPeriods.gamma0Hecke_eleven`
-/

noncomputable section

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace ComplementaryLemmas.WeightTwoPeriods

/-- `Tₙ` acts on `S₂(Γ₀(11))` by the `n`-th coefficient of the normalised cusp form. -/
theorem gamma0Hecke_eleven {f : CuspForm (Gamma0 11) 2} (hf : (qExpansion 1 f).coeff 1 = 1)
    {n : ℕ} (hn : n ≠ 0) : CuspForm.gamma0Hecke 11 n = (qExpansion 1 f).coeff n • 1 := by
  have hfn : CuspForm.gamma0Hecke 11 n f = (qExpansion 1 f).coeff n • f := by
    have h := coeff_one_smul_eq f (CuspForm.gamma0Hecke 11 n f)
    rwa [hf, one_smul, coeff_one_gamma0Hecke f hn] at h
  refine LinearMap.ext fun g ↦ ?_
  have hg := coeff_one_smul_eq f g
  rw [hf, one_smul] at hg
  rw [hg, map_smul, hfn, LinearMap.smul_apply, Module.End.one_apply, smul_comm]

end ComplementaryLemmas.WeightTwoPeriods
