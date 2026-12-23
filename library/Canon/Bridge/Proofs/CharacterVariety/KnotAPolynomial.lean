/-
The A-polynomial of a knot in the two parts of the library.
-/
import Canon.Bridge.Proofs.CharacterVariety.APolynomial
import Canon.Bridge.Proofs.Knot.SeifertFramed
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.QHolonomic.KnotAPolynomial
import Canon.Lemmas.APolynomial.LineFactor
import Canon.Other.Proofs.CharacterVariety.KnotAPolynomial
import Canon.Other.Proofs.Lemmas.CharacterVariety.APolynomial.Isotopy
import Canon.Other.Proofs.Lemmas.CharacterVariety.CurvePart

/-!
# The A-polynomial of a knot in the two parts of the library

A zero-framed orientation preserving tube of a knot is a tube of the other part of the library with the same
meridian and longitude, and an A-polynomial of a group with two elements that vanishes somewhere
is one of the other part of the library.

## Main results

* `IsAPolynomial.isAPolynomialOf`: the algebraic statement.
* `Knot.IsAPolynomial.isKnotAPolynomial`: the statement for knots.
* `Knot.IsAPolynomial.isReducedKnotAPolynomial`: the same without the factor `L - 1`.
-/

noncomputable section

open scoped Manifold Polynomial
open Metric

open APolynomial MvPolynomial in
/-- An A-polynomial of a group with two elements that has a zero is an A-polynomial in the other
part of the library. -/
theorem IsAPolynomial.isAPolynomialOf {G : Type*} [Group G] {ℓ μ : G}
    {A : MvPolynomial (Fin 2) ℤ} (hA : IsAPolynomial G ℓ μ A)
    (hz : (zeroLocus ℂ (Ideal.span {MvPolynomial.map (Int.castRingHom ℂ) A})).Nonempty) :
    Canon.CharacterVariety.IsAPolynomialOf μ ℓ
      (toIterated (MvPolynomial.map (Int.castRingHom ℂ) A)) := by
  set f := MvPolynomial.map (Int.castRingHom ℂ) A with hf
  have hzero : zeroLocus ℂ (Ideal.span {f}) = purePart ℂ 1 (eigenvalueSet G ℓ μ) :=
    hA.2.2.trans (purePart_zeroLocus_vanishingIdeal 1 _)
  obtain ⟨x₀, hx₀⟩ := hz
  have hbot : Canon.CharacterVariety.planeVanishingIdeal
      (Canon.CharacterVariety.eigenvalueSet μ ℓ) ≠ ⊥ := fun hbot => by
    have hI : vanishingIdeal ℂ (eigenvalueSet G ℓ μ) = ⊥ := by
      rw [← comap_planeVanishingIdeal, hbot]
      exact Ideal.comap_bot_of_injective _ toIterated.injective
    rw [hzero] at hx₀
    obtain ⟨P, hP, hd, -⟩ := mem_purePart.1 hx₀
    have hP0 : P = ⊥ := by
      rw [hI] at hP
      exact le_antisymm (hP.2 ⟨Ideal.isPrime_bot, le_rfl⟩ bot_le) bot_le
    subst hP0
    rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot (MvPolynomial (Fin 2) ℂ)),
      MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_fin] at hd
    exact absurd hd (by norm_num)
  obtain ⟨B, hB⟩ := Canon.CharacterVariety.exists_isAPolynomialOf hbot
  have hBzero : zeroLocus ℂ (Ideal.span {toIterated.symm B}) =
      purePart ℂ 1 (eigenvalueSet G ℓ μ) := by
    ext x
    have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
    rw [zeroLocus_span, hx, ← mem_curvePart_iff_mem_purePart (x 0, x 1),
      hB.curvePart_eigenvalueSet]
    simp only [Set.mem_singleton_iff, forall_eq, Set.mem_ofPred_eq]
    rw [← evalEval_toIterated, RingEquiv.apply_symm_apply]
  obtain ⟨c, hc, hfc⟩ := PlaneLocus.exists_C_mul_eq_of_zeroLocus_eq
    (PlaneLocus.squarefree_ringEquiv toIterated.symm hB.1) hA.2.1 (hBzero.trans hzero.symm)
  have hu : IsUnit (Polynomial.C (Polynomial.C c) : ℂ[X][X]) :=
    Polynomial.isUnit_C.2 (Polynomial.isUnit_C.2 (IsUnit.mk0 c hc))
  have hfB : toIterated f = Polynomial.C (Polynomial.C c) * B := by
    rw [show f = MvPolynomial.C c * toIterated.symm B from hfc, map_mul, RingEquiv.apply_symm_apply]
    congr 1
    simp [toIterated]
  have hassoc : Associated B (toIterated f) :=
    hfB ▸ (associated_unit_mul_left B _ hu).symm
  obtain ⟨hsq, hX, hCX, hirr, -⟩ := hB
  refine ⟨hsq.squarefree_of_dvd hassoc.symm.dvd, fun h => hX (hassoc.dvd_iff_dvd_right.2 h),
    fun h => hCX (hassoc.dvd_iff_dvd_right.2 h), fun p hp hax => ?_, toIterated A, ?_, ?_⟩
  · exact (hassoc.dvd_iff_dvd_right.symm).trans (hirr p hp hax)
  · refine RingHom.congr_fun (show (Polynomial.mapRingHom (Polynomial.mapRingHom
      (Int.castRingHom ℂ))).comp (toIterated (R := ℤ)).toRingHom =
        (toIterated (R := ℂ)).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℂ)) from ?_) A
    exact MvPolynomial.ringHom_ext (fun a => by simp [toIterated]) fun i => by
      fin_cases i <;> simp [toIterated]
  · intro n hn
    have h : toIterated (MvPolynomial.C n) ∣ toIterated A := by
      rwa [show toIterated (MvPolynomial.C n : MvPolynomial (Fin 2) ℤ) =
        Polynomial.C (Polynomial.C n) by simp [toIterated]]
    exact hA.1 n (map_dvd_iff toIterated |>.1 h)

namespace Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- An A-polynomial of a knot with a zero is an A-polynomial of its image in the other part of the library. -/
theorem IsAPolynomial.isKnotAPolynomial {A : MvPolynomial (Fin 2) ℤ} (hA : IsAPolynomial K A)
    (hz : (MvPolynomial.zeroLocus ℂ
      (Ideal.span {MvPolynomial.map (Int.castRingHom ℂ) A})).Nonempty) :
    Canon.CharacterVariety.IsKnotAPolynomial K.carrier
      (APolynomial.toIterated (MvPolynomial.map (Int.castRingHom ℂ) A)) := by
  obtain ⟨x, μ, ℓ, ⟨T, h0, hT, γ, hμ, hℓ⟩, hA⟩ := hA
  rw [← hμ, ← hℓ] at hA
  have hA₁ : _root_.IsAPolynomial (FundamentalGroup K.complement (T.basePoint 0))
      (T.parallelClass 0) (T.meridianClass 0) A :=
    (_root_.IsAPolynomial.mulEquiv_iff (ℓ := T.parallelClass 0) (μ := T.meridianClass 0)
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ)).1 hA
  obtain ⟨e, hm, hl⟩ := T.exists_mulEquiv_solidTorus
  have hA₂ := hA₁.isAPolynomialOf hz
  unfold Canon.CharacterVariety.IsAPolynomialOf at hA₂
  rw [← hm, ← hl, Canon.CharacterVariety.eigenvalueSet_mulEquiv] at hA₂
  exact ⟨T.solidTorus, T.isTube_solidTorus, T.isOrientationPreservingTube_solidTorus hT,
    T.isSeifertFramed_solidTorus h0 hT, T.tubeCore_solidTorus, hA₂⟩

/-- If `(L - 1) * A₀` is an A-polynomial of the image in the sphere of a knot of space, then
`A₀` is a reduced A-polynomial of the knot in the other part of the library. -/
theorem IsAPolynomial.isReducedKnotAPolynomial
    {K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {A₀ : MvPolynomial (Fin 2) ℤ}
    (hA : IsAPolynomial K₀.toSphere ((MvPolynomial.X 0 - 1) * A₀)) :
    Canon.CharacterVariety.IsReducedKnotAPolynomial K₀.toPeriodOne.sphereImage
      (APolynomial.toIterated (MvPolynomial.map (Int.castRingHom ℂ) A₀)) := by
  have hz : (MvPolynomial.zeroLocus ℂ (Ideal.span {MvPolynomial.map (Int.castRingHom ℂ)
      ((MvPolynomial.X 0 - 1) * A₀)})).Nonempty := ⟨![1, 1], by
    simp [MvPolynomial.zeroLocus_span]⟩
  have h := hA.isKnotAPolynomial hz
  rw [Link.sphereImage_toPeriodOne]
  rw [Canon.CharacterVariety.IsReducedKnotAPolynomial]
  convert h using 2
  simp [APolynomial.toIterated]

end Knot
