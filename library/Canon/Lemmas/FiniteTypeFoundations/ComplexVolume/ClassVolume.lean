/-
The volume as the Bloch–Wigner function of the class of an ideal triangulation.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.Independence
import Canon.Lemmas.FiniteTypeFoundations.BlochWignerHom
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.GaugeExistence
import Canon.Lemmas.FiniteTypeFoundations.SpinLift.Lift

/-!
# The volume is the Bloch–Wigner function of the class

The imaginary part of the extended Rogers dilogarithm of a flattening is the Bloch–Wigner function
of its shape plus half of the area form at its two log-parameters. The area form factors over the
exterior square, so on the class of an ideal triangulation, which lies in the extended Bloch group,
the second terms cancel. The imaginary part of the Rogers sum is the volume.

## Main results

* `FiniteTypeFoundations.im_extendedRogers`
* `Hyperbolic.HasDegreeOne.blochWignerHom_eq_volume`: the Bloch–Wigner function of the class of a
  map of degree one is the volume.
-/

noncomputable section

open Complex
open scoped Real

namespace FiniteTypeFoundations

open FlattenedBloch RogersSheets FurtherTheory.ChernSimons

/-- The imaginary part of a class modulo the real number `π²`. -/
def imModPiSq : ℂ ⧸ AddSubgroup.zmultiples ((π : ℂ) ^ 2) →+ ℝ :=
  QuotientAddGroup.lift _ imAddGroupHom <| AddSubgroup.zmultiples_le.2 <| by
    simp [AddMonoidHom.mem_ker, ← ofReal_pow]

/-- The imaginary part of a class is that of any representative. -/
theorem imModPiSq_mk (u : ℂ) : imModPiSq (QuotientAddGroup.mk u) = u.im :=
  rfl

/-- The area form `Re a Im b - Im a Re b` on the exterior square of the additive group of `ℂ`. -/
def areaForm : ⋀[ℤ]^2 ℂ →ₗ[ℤ] ℝ :=
  exteriorPower.alternatingMapLinearEquiv
    { basisOneI.det.toMultilinearMap.restrictScalars ℤ with
      map_eq_zero_of_eq' := basisOneI.det.map_eq_zero_of_eq' }

/-- The area form at two complex numbers. -/
theorem areaForm_ιMulti (a b : ℂ) :
    areaForm (exteriorPower.ιMulti ℤ 2 ![a, b]) = a.re * b.im - a.im * b.re := by
  rw [areaForm, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  exact (Module.Basis.det_apply _ _).trans ((Matrix.det_fin_two _).trans
    (by simp [Module.Basis.toMatrix_apply, mul_comm]))

/-- **The imaginary part of the extended Rogers dilogarithm** is the Bloch–Wigner function of the
shape plus half of the area form at the log-parameters. -/
theorem im_extendedRogers (F : Flattening) :
    imModPiSq (extendedRogers F) = blochWignerHom (PreBloch.Group.symbol F.z) +
      areaForm (exteriorPower.ιMulti ℤ 2 ![F.logParam 0, F.logParam 1]) / 2 := by
  have hz : exp (log F.z.1) = F.z.1 := exp_log F.z.2.1
  have h : (log F.z.1, log (1 - F.z.1)) ∈ curve := by
    simp [curve, hz, exp_log (sub_ne_zero.2 F.z.2.2.symm)]
  rw [blochWignerHom_symbol, wignerShape, wignerValue, value_eq_mk_sheet h, imMod_mk,
    areaForm_ιMulti, extendedRogers, imModPiSq_mk, sheet, hz]
  simp [Flattening.logParam, pow_two]
  ring

/-- The imaginary part of the dilogarithm of a class of flattenings. -/
theorem im_rogersHom_flatteningClass {N : ℕ} (ε : Fin N → ℤ) (F : Fin N → Flattening) :
    imModPiSq (rogersHom (flatteningClass ε F)) =
      blochWignerHom (toPreBloch (flatteningClass ε F)) +
        areaForm (nu (flatteningClass ε F)) / 2 := by
  have hp : ∀ t, toPreBloch (PreBlochGroup.symbol (F t)) = PreBloch.Group.symbol (F t).z := fun t =>
    (Finsupp.liftAddHom_apply_single _ _ _).trans (one_zsmul _)
  have hn : ∀ t, nu (PreBlochGroup.symbol (F t)) =
      exteriorPower.ιMulti ℤ 2 ![(F t).logParam 0, (F t).logParam 1] := fun t =>
    (Finsupp.liftAddHom_apply_single _ _ _).trans (one_zsmul _)
  rw [rogersHom_flatteningClass]
  simp only [flatteningClass, map_sum, map_zsmul, im_extendedRogers, hp, hn, smul_add,
    Finset.sum_add_distrib, Finset.sum_div, smul_div_assoc]

end FiniteTypeFoundations

namespace Hyperbolic

open FiniteTypeFoundations FurtherTheory.ChernSimons
open scoped MatrixGroups

/-- **The Bloch–Wigner function of the class of a map of degree one is the volume.** -/
theorem HasDegreeOne.blochWignerHom_eq_volume {X : Type*} [TopologicalSpace X]
    {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}
    (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (hvol : S.volume < ⊤)
    {K : OrderedGluing} {ε : Fin K.numTet → ℤ} {φ : C(K.Space, CuspCompactification S.Γ)}
    (hφ : HasDegreeOne K ε φ) (I : IdealizationData S.Γ K φ) :
    blochWignerHom (∑ t, ε t • PreBloch.Group.symbol (I.shape t)) = S.volume.toReal := by
  let _ := CompleteStructure.cuspAction hΓ
  obtain ⟨D, Ω, Λ, hD⟩ := CompleteStructure.exists_smoothData hΓ h
  obtain ⟨ρ, hρ⟩ := SpinLift.exists_lift_SL2 hΓ h
  obtain ⟨f, hf⟩ := exists_isGauge hΓ h hρ
  obtain ⟨F, hF, hs⟩ := h.exists_flattenings hΓ φ.continuous I hφ.isOrientation
  obtain ⟨W, -, -, hW⟩ := h.exists_refined_value hΓ
  have hE := hD.isFundamentalDomain
  have hν : FlattenedBloch.nu (FlattenedBloch.flatteningClass ε F) = 0 :=
    (hW K φ φ.continuous I ε hφ.isOrientation F hF hs).2.1
  have e := im_rogersHom_flatteningClass ε F
  rw [rogersHom_flatteningClass, sum_extendedRogers_eq_chernSimonsIntegral hΓ h hvol.ne hf hE hφ I
    hF hs, imModPiSq_mk, im_chernSimonsIntegral_eq_volume hΓ h hf hvol.ne hE, hν, map_zero,
    zero_div, add_zero, FlattenedBloch.toPreBloch_flatteningClass] at e
  exact (e.trans (congrArg blochWignerHom (Finset.sum_congr rfl fun t _ => by rw [hF t]))).symm

end Hyperbolic

end
