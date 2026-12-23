import Canon.RingTheory.FormalGroup.Law
import Canon.RingTheory.FormalGroup.Law.Sanity

noncomputable section

namespace HT.Witnesses.RingTheory.FormalGroup.Law

open MvFormalGroup MvFormalGroup.Sanity

/-- The multiplicative formal group law `X + Y + XY` over `ℤ`, `1`-dimensional. -/
def multiplicativeInt : MvFormalGroup ℤ 1 :=
  formalGroupEquiv (FormalGroup.𝔾ₘ (R := ℤ))

/-- The multiplicative formal group law over `ℤ` is commutative. -/
theorem multInt_isComm : multiplicativeInt.IsComm :=
  (isComm_formalGroupEquiv_iff _).2 inferInstance

/-- The multiplicative law over `ℤ` is not the additive law `X + Y`. -/
theorem multiplicativeInt_ne_additive : multiplicativeInt ≠ additive ℤ 1 := by
  intro h
  have h1 := congrArg (fun G : MvFormalGroup ℤ 1 ↦ formalGroupEquiv.symm G) h
  simp only [multiplicativeInt, Equiv.symm_apply_apply] at h1
  have h2 := congrArg (fun F : FormalGroup ℤ ↦
    MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) F.toPowerSeries) h1
  simp [FormalGroup.𝔾ₘ, formalGroupEquiv, toFormalGroup, additive] at h2
  rw [MvPowerSeries.X_def, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial] at h2
  simp [MvPowerSeries.coeff_X, MvPowerSeries.coeff_monomial, finProdFinOne,
    Finsupp.ext_iff, Fin.forall_fin_two] at h2

end HT.Witnesses.RingTheory.FormalGroup.Law

