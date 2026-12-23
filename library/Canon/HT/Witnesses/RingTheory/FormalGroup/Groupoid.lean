import Canon.RingTheory.FormalGroup.Groupoid
import Canon.RingTheory.FormalGroup.Groupoid.Sanity

noncomputable section

namespace HT.Witnesses.RingTheory.FormalGroup.Groupoid

open _root_.FormalGroup

/-- The multiplicative formal group law `x + y + xy` over `ℤ`, regarded as an object of
`fgl(ℤ)`. -/
def multiplicativeFGL : FGL ℤ := { toFormalGroup := 𝔾ₘ }

/-- The multiplicative law is not the additive law: its `xy` coefficient is `1`, not `0`. -/
theorem multiplicativeFGL_ne_additive :
    multiplicativeFGL.toFormalGroup ≠ 𝔾ₐ := by
  intro h
  have h3 := congrArg (fun F : FormalGroup ℤ ↦
    MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) F.toPowerSeries) h
  simp [multiplicativeFGL, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial,
    MvPowerSeries.coeff_monomial] at h3

/-- `f(x) = 2x` over `ℚ` has no constant term. -/
theorem two_constantCoeff :
    (PowerSeries.C (2 : ℚ) * PowerSeries.X).constantCoeff = 0 := by
  simp

/-- `f'(0) = 2` is a unit of `ℚ`. -/
theorem two_isUnit : IsUnit (PowerSeries.coeff 1 (PowerSeries.C (2 : ℚ) * PowerSeries.X)) := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one]
  exact isUnit_iff_ne_zero.2 two_ne_zero

/-- The coordinate change `f(x) = 2x` over `ℚ`, as an isomorphism of formal group laws from `𝔾ₘ`
to its transport `2(x/2 + y/2 + xy/4) = x + y + xy/2`. -/
def gmTwoIso : Iso (𝔾ₘ (R := ℚ))
    (FGL.transport { toFormalGroup := 𝔾ₘ } _ two_constantCoeff two_isUnit).toFormalGroup :=
  FGL.transportIso { toFormalGroup := 𝔾ₘ } _ two_constantCoeff two_isUnit

/-- The isomorphism `gmTwoIso` has series `2x`, so it is not the identity series `x`. -/
theorem gmTwoIso_hom : gmTwoIso.hom = PowerSeries.C (2 : ℚ) * PowerSeries.X ∧
    gmTwoIso.hom ≠ PowerSeries.X := by
  have hh : gmTwoIso.hom = PowerSeries.C (2 : ℚ) * PowerSeries.X := rfl
  refine ⟨hh, fun h ↦ ?_⟩
  have h1 := congrArg (PowerSeries.coeff 1) (hh.symm.trans h)
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one] at h1
  norm_num at h1

/-- The automorphism `[-1](x) = -x` of the additive law `𝔾ₐ` over `ℤ`, its own inverse. -/
def negGaIso : Iso (𝔾ₐ (R := ℤ)) 𝔾ₐ :=
  have sneg {σ : Type} (a : MvPowerSeries σ ℤ) (ha : PowerSeries.HasSubst a)
      (f : PowerSeries ℤ) : (-f).subst a = -(f.subst a) := by
    rw [← PowerSeries.coe_substAlgHom ha, map_neg]
  have hs : PowerSeries.HasSubst (-PowerSeries.X : PowerSeries ℤ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hn : (-PowerSeries.X : PowerSeries ℤ).subst (-PowerSeries.X : PowerSeries ℤ) =
      PowerSeries.X := by
    rw [sneg _ hs, PowerSeries.subst_X hs, neg_neg]
  have hm : (-PowerSeries.X : PowerSeries ℤ).subst (𝔾ₐ (R := ℤ)).toPowerSeries =
      (𝔾ₐ (R := ℤ)).toPowerSeries.subst fun i ↦
        (-PowerSeries.X : PowerSeries ℤ).subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℤ) := by
    have hX (i : Fin 2) : PowerSeries.HasSubst (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℤ) :=
      PowerSeries.HasSubst.X i
    have hv : MvPowerSeries.HasSubst fun i : Fin 2 ↦
        (-PowerSeries.X : PowerSeries ℤ).subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℤ) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
        PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _ (by simp)
    have hG := PowerSeries.HasSubst.of_constantCoeff_zero (𝔾ₐ (R := ℤ)).zero_constantCoeff
    simp only [𝔾ₐ_toPowerSeries] at hG ⊢
    rw [sneg _ hG, PowerSeries.subst_X hG, MvPowerSeries.subst_add hv,
      MvPowerSeries.subst_X hv, MvPowerSeries.subst_X hv, sneg _ (hX 0), sneg _ (hX 1),
      PowerSeries.subst_X (hX 0), PowerSeries.subst_X (hX 1), neg_add]
  Iso.mk (-PowerSeries.X) (-PowerSeries.X) (by simp) (by simp) hn hn hm hm

end HT.Witnesses.RingTheory.FormalGroup.Groupoid

