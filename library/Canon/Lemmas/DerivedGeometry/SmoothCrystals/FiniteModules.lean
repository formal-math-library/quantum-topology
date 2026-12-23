import Canon.Lemmas.ClassicalLanglands.LocalFrame.LocallyDomain
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImage
import Canon.Lemmas.RingTheory.Derivation.Connection
import Canon.Lemmas.RingTheory.RegularLocal.SmoothOfRegular

/-!
# Modules over the operators that are finite over the functions

A module over the differential operators of a smooth algebra in characteristic zero that is finite
over the functions is projective over them.

## Main results

* `DerivedGeometry.SmoothCrystals.projective_of_finite`
-/

noncomputable section

universe u

open TensorProduct

namespace DerivedGeometry.SmoothCrystals

attribute [local instance] functionsModule

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]
  (M : ModuleCat.{u} (differentialOperators k R)) [Module.Finite R M]

/-- Modules over the operators of a smooth domain that are finite over the functions. -/
private theorem projective_of_finite_of_isDomain [IsDomain R] : Module.Projective R M :=
  Module.projective_of_connections (k := k) fun δ =>
    let P : differentialOperators k R :=
      ⟨(δ : R →ₗ[k] R), 1, Derivation.isDifferentialOperatorLE_one δ⟩
    have h (r : R) : P * mulOperator r = mulOperator (δ r) + mulOperator r * P :=
      Subtype.ext (LinearMap.ext fun a => by
        change δ (r * a) = δ r * a + r * δ a
        rw [δ.leibniz, smul_eq_mul, smul_eq_mul]
        ring)
    ⟨DistribSMul.toAddMonoidHom M P, fun r m => by
      change P • (mulOperator r : differentialOperators k R) • m =
        (mulOperator (δ r) : differentialOperators k R) • m +
          (mulOperator r : differentialOperators k R) • P • m
      rw [← mul_smul, h, add_smul, mul_smul]⟩

/-- **Modules over the operators of a smooth algebra that are finite over the functions** are
projective over them. -/
theorem projective_of_finite : Module.Projective R M := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have : IsRegularRing R := (Algebra.smooth_iff_isRegularRing k _).1 inferInstance
  have : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  have hs : Ideal.span {g : R | IsDomain (Localization.Away g)} = ⊤ := by
    by_contra h
    obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ h
    have : IsDomain (Localization.AtPrime p) := IsRegularLocalRing.isDomain _
    obtain ⟨g, hg, hdom⟩ := exists_away_isDomain p
    exact hg (hle (Ideal.subset_span (hdom (Localization.Away g))))
  have : Module.Flat R M := by
    refine Module.flat_of_isLocalized_span R M _ hs
      (fun g => Localization.Away g.1 ⊗[R] M) (fun g => TensorProduct.mk R _ M 1) fun g => ?_
    let S := Localization.Away g.1
    have : IsDomain S := g.2
    have : Algebra.Smooth k S := .comp k R S
    let N := (inverseImage k R S).obj M
    let e : N ≃ₗ[S] S ⊗[R] M := inverseImageFunctions M
    have : Module.Finite S N := .equiv e.symm
    have := projective_of_finite_of_isDomain N
    have : Module.Projective S (S ⊗[R] M) := .of_equiv e
    exact .trans R S (S ⊗[R] M)
  exact Module.Flat.projective_of_finitePresentation

end DerivedGeometry.SmoothCrystals

end
