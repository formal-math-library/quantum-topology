/-
Lê's theorem on two-bridge knots, moved to a knot of the 3-sphere.
-/
import Canon.Bridge.Proofs.QHolonomic.Common
import Canon.Other.Proofs.KnotPolynomial.AJProperty.TwoBridge.Proofs
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Bivariate

/-!
# Lê's theorem on two-bridge knots for a knot of the sphere

For a knot `K` of the 3-sphere isotopic to the image of a knot `K₀` of space whose period-one form
is two-bridge of type `p, ± m` in the other part of the library, the conclusions of Lê's theorem hold for
every coloured Jones function, recurrence polynomial and A-polynomial of `K`; for a twist knot
`K₀` also the irreducibility and the degree of the A-polynomial.

## Main results

* `QHolonomic.le_twoBridge_of_isTwoBridgeOfType`: degree, zero set and AJ property.
* `QHolonomic.le_twistKnot_of_isTwistKnot`: the twist knots.
-/

noncomputable section

open scoped Manifold LaurentPolynomial
open Metric Polynomial

namespace APolynomial

/-- The iterated form commutes with the inclusion of the integers in the complex numbers. -/
theorem map_toIterated (A : MvPolynomial (Fin 2) ℤ) :
    (toIterated A).map (mapRingHom (Int.castRingHom ℂ)) =
      toIterated (MvPolynomial.map (Int.castRingHom ℂ) A) := by
  induction A using MvPolynomial.induction_on with
  | C a => simp [toIterated]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, hp, MvPolynomial.map_X]
    fin_cases i <;> simp [toIterated]

/-- The degree in the outer variable of the iterated form is the degree in `X 0`. -/
theorem natDegree_toIterated {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R) :
    (toIterated p).natDegree = p.degreeOf 0 := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_) ?_
  · ext j
    rw [coeff_coeff_toIterated, Polynomial.coeff_zero]
    by_contra h
    have := MvPolynomial.monomial_le_degreeOf (R := R) 0 (MvPolynomial.mem_support_iff.2 h)
    simp at this
    omega
  · refine MvPolynomial.degreeOf_le_iff.2 fun e he => ?_
    by_contra hlt
    refine MvPolynomial.mem_support_iff.1 he ?_
    have h := congrArg (fun q : R[X] => q.coeff (e 1))
      (coeff_eq_zero_of_natDegree_lt (p := toIterated p) (not_le.1 hlt))
    simp only [coeff_coeff_toIterated, Polynomial.coeff_zero] at h
    rwa [show Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1) = e from
      Finsupp.ext fun k => by fin_cases k <;> simp] at h

/-- The factor `L - 1` in the iterated form. -/
theorem toIterated_map_X_sub_one_mul (A₀ : MvPolynomial (Fin 2) ℤ) :
    toIterated (MvPolynomial.map (Int.castRingHom ℂ) ((MvPolynomial.X 0 - 1) * A₀)) =
      (X - 1) * toIterated (MvPolynomial.map (Int.castRingHom ℂ) A₀) := by
  simp [toIterated]

/-- An integral polynomial without integral constant factors that is, over `ℂ`, a constant multiple
of an irreducible integral polynomial of positive degree is irreducible. -/
theorem irreducible_of_map_eq {B B' : ℤ[X][X]} (hB : Irreducible B) (hdeg : 0 < B.natDegree)
    (hprim : ∀ n : ℤ, C (C n) ∣ B' → IsUnit n) {d : ℂ}
    (h : B'.map (mapRingHom (Int.castRingHom ℂ)) =
      C (C d) * B.map (mapRingHom (Int.castRingHom ℂ))) :
    Irreducible B' := by
  have hd : d ≠ 0 := fun hd => by
    have : B' = 0 := Polynomial.map_injective _ (Polynomial.map_injective _ Int.cast_injective)
      (by rw [h, hd]; simp)
    exact absurd (hprim 2 (this ▸ dvd_zero _)) (by decide)
  have hco : ∀ i j, (((B'.coeff i).coeff j : ℤ) : ℂ) = d * ((B.coeff i).coeff j : ℤ) := fun i j => by
    simpa [Polynomial.coeff_map] using congrArg (fun P : ℂ[X][X] => (P.coeff i).coeff j) h
  obtain ⟨i, hi⟩ : ∃ i, B.coeff i ≠ 0 := ⟨_, leadingCoeff_ne_zero.2 hB.ne_zero⟩
  obtain ⟨j, hj⟩ : ∃ j, (B.coeff i).coeff j ≠ 0 := ⟨_, leadingCoeff_ne_zero.2 hi⟩
  obtain ⟨g, a, b, hg, hgcd, ha, hb⟩ := Int.exists_gcd_one' (m := (B'.coeff i).coeff j)
    (n := (B.coeff i).coeff j) (Int.gcd_pos_of_ne_zero_right _ hj)
  have hab : ∀ k l, b * (B'.coeff k).coeff l = a * (B.coeff k).coeff l := fun k l => by
    have h1 : (B'.coeff i).coeff j * (B.coeff k).coeff l =
        (B'.coeff k).coeff l * (B.coeff i).coeff j := by
      apply Int.cast_injective (α := ℂ)
      push_cast
      rw [hco, hco k l]
      ring
    rw [ha, hb] at h1
    exact mul_right_cancel₀ (b := (g : ℤ)) (by omega) (by linear_combination -h1)
  have hB1 : ∀ n : ℤ, C (C n) ∣ B → IsUnit n := fun n ⟨q, hq⟩ => by
    rcases hB.isUnit_or_isUnit hq with hu | hu
    · exact Polynomial.isUnit_C.1 (Polynomial.isUnit_C.1 hu)
    · rw [hq] at hdeg
      have := hdeg.trans_le ((natDegree_C_mul_le _ _).trans_eq (natDegree_eq_zero_of_isUnit hu))
      omega
  have hb1 : IsUnit b := hB1 b ((C_dvd_iff_dvd_coeff _ _).2 fun k => (C_dvd_iff_dvd_coeff _ _).2
    fun l => (Int.dvd_of_dvd_mul_right_of_gcd_one (dvd_mul_of_eq (hab k l))
      (Int.gcd_comm a b ▸ hgcd)))
  have ha1 : IsUnit a := hprim a ((C_dvd_iff_dvd_coeff _ _).2 fun k => (C_dvd_iff_dvd_coeff _ _).2
    fun l => (Int.dvd_of_dvd_mul_right_of_gcd_one (dvd_mul_of_eq (hab k l).symm) hgcd))
  have hassoc : Associated B B' := by
    have he : C (C b) * B' = C (C a) * B := by
      ext k l
      simp only [coeff_C_mul]
      exact hab k l
    exact ((associated_unit_mul_left B' _ ((hb1.map C).map C)).symm.trans
      (he ▸ associated_unit_mul_left B _ ((ha1.map C).map C))).symm
  exact hassoc.irreducible hB
where
  dvd_mul_of_eq {x y u v : ℤ} (h : x * y = u * v) : x ∣ u * v := ⟨y, h.symm⟩

end APolynomial

namespace QHolonomic

open APolynomial

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- Lê's theorem on two-bridge knots for a knot of the sphere. -/
theorem le_twoBridge_of_isTwoBridgeOfType (hK : K.IsotopicB K₀.toSphere) {p m : ℕ} (hp : Odd p)
    (hm : Odd m) (hmp : m < p)
    (h : K₀.toPeriodOneKnot.1.IsTwoBridgeOfType p m ∨
      K₀.toPeriodOneKnot.1.IsTwoBridgeOfType p (-m))
    {J : ℤ → ℂ[T;T⁻¹]} (hJ : ColoredJones.IsJonesFunction K J)
    {t : ℂ[T;T⁻¹]ˣ} (ht : (t : ℂ[T;T⁻¹]) = LaurentPolynomial.T 1) {α : ℂ[T;T⁻¹][X][X]}
    (hα : IsRecurrencePolynomial t J α) {A₀ : MvPolynomial (Fin 2) ℤ}
    (hA : Knot.IsAPolynomial K ((MvPolynomial.X 0 - 1) * A₀)) :
    α.natDegree ≤ (p + 1) / 2 ∧
      (∃ I : Ideal (MvPolynomial (Fin 2) ℂ),
        MvPolynomial.zeroLocus ℂ I ⊆ MvPolynomial.zeroLocus ℂ
          (Ideal.span {MvPolynomial.map (Int.castRingHom ℂ) ((MvPolynomial.X 0 - 1) * A₀)}) ∧
        IsMEssentiallyEqualSet
          {v : Fin 2 → ℂ | Polynomial.evalEval (v 1) (v 0)
            (α.map (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1)))) = 0}
          (MvPolynomial.zeroLocus ℂ I)) ∧
      (Irreducible A₀ → A₀.degreeOf 0 = (p - 1) / 2 →
        IsMEssentiallyEqual (α.map (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1))))
          (MvPolynomial.aeval ![Polynomial.X, Polynomial.C Polynomial.X]
            ((MvPolynomial.X 0 - 1) * A₀))) := by
  obtain ⟨K₁, D, hK₁, hD⟩ := Knot.exists_isotopicB_represents K
  replace hD : D.Represents K₀.toPeriodOne := hD.of_isIsotopic
    (Knot.Link.isIsotopic_toPeriodOne_iff_equivalent.2
      ((Knot.Link.equivalent_toSphere_iff).1 (hK₁.symm.trans hK).equivalent))
  have hA₀ := (hK.isAPolynomial_iff.1 hA).isReducedKnotAPolynomial
  obtain ⟨hall, hAJ⟩ := (Canon.KnotPolynomial.aj_twoBridge_proved.1 p m K₀.toPeriodOneKnot hp hm
    hmp h).2 _ hA₀
  obtain ⟨⟨β, hβ⟩, hprop⟩ := hall D hD
  obtain ⟨hdeg, S, hS, hsub, hess⟩ := hprop β hβ
  obtain ⟨hnat, c, hc, hred⟩ := hJ.exists_reduceAtNegOne_eq ht hα hK hD hβ
  obtain ⟨I, hI⟩ := Canon.CharacterVariety.exists_zeroLocus_eq_of_planeZariskiClosure_eq hS
  refine ⟨hnat ▸ hdeg, ⟨I, fun v hv => ?_, hess.isMEssentiallyEqualSet hI hc hred⟩,
    fun hirr hd => ?_⟩
  · rw [hI] at hv
    have h0 := hsub hv
    rw [Set.mem_ofPred_eq, ← toIterated_map_X_sub_one_mul] at h0
    have e : ![v 0, v 1] = v := List.ofFn_inj.1 rfl
    rw [MvPolynomial.zeroLocus_span]
    simp only [Set.mem_singleton_iff, forall_eq, Set.mem_ofPred_eq]
    rw [← e, ← evalEval_toIterated]
    exact h0
  · refine isMEssentiallyEqual_of_hasAJProperty hK (hAJ
      ⟨toIterated A₀, hirr.map toIterated, map_toIterated A₀⟩ ?_) hJ ht hα hA
    rw [← map_toIterated, natDegree_map_eq_of_injective (Polynomial.map_injective _
      Int.cast_injective), natDegree_toIterated]
    exact hd

/-- The twist knots: the type, the A-polynomial and the AJ property. -/
theorem le_twistKnot_of_isTwistKnot (hK : K.IsotopicB K₀.toSphere)
    (h : K₀.toPeriodOneKnot.IsTwistKnot) (hu : ¬ K₀.toPeriodOneKnot.1.IsUnknot)
    {J : ℤ → ℂ[T;T⁻¹]} (hJ : ColoredJones.IsJonesFunction K J)
    {t : ℂ[T;T⁻¹]ˣ} (ht : (t : ℂ[T;T⁻¹]) = LaurentPolynomial.T 1) {α : ℂ[T;T⁻¹][X][X]}
    (hα : IsRecurrencePolynomial t J α) {A₀ : MvPolynomial (Fin 2) ℤ}
    (hA : Knot.IsAPolynomial K ((MvPolynomial.X 0 - 1) * A₀)) :
    (∃ p m : ℕ, Odd p ∧ Odd m ∧ m < p ∧
      (K₀.toPeriodOneKnot.1.IsTwoBridgeOfType p m ∨
        K₀.toPeriodOneKnot.1.IsTwoBridgeOfType p (-m)) ∧
      Irreducible A₀ ∧ A₀.degreeOf 0 = (p - 1) / 2) ∧
    IsMEssentiallyEqual (α.map (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1))))
      (MvPolynomial.aeval ![Polynomial.X, Polynomial.C Polynomial.X]
        ((MvPolynomial.X 0 - 1) * A₀)) := by
  obtain ⟨⟨p, m, hp, hm, hmp, htype, A, hAred, ⟨B, hB, hBA⟩, hdeg⟩, hAJ⟩ :=
    Canon.KnotPolynomial.aj_twoBridge_proved.2 K₀.toPeriodOneKnot h hu
  refine ⟨⟨p, m, hp, hm, hmp, htype, ?_⟩,
    isMEssentiallyEqual_of_hasAJProperty hK hAJ hJ ht hα hA⟩
  obtain ⟨d, hd, he⟩ := exists_C_mul_toIterated_eq hK hA hAred
  rw [toIterated_map_X_sub_one_mul, mul_left_comm] at he
  have he' := mul_left_cancel₀ (show (X - 1 : ℂ[X][X]) ≠ 0 by
    simpa using Polynomial.X_sub_C_ne_zero (1 : ℂ[X])) he
  have hdeg' : A₀.degreeOf 0 = (p - 1) / 2 := by
    rw [← natDegree_toIterated, ← natDegree_map_eq_of_injective (f := mapRingHom (Int.castRingHom ℂ))
      (Polynomial.map_injective _ Int.cast_injective), map_toIterated, he',
      natDegree_C_mul (Polynomial.C_ne_zero.2 hd), hdeg]
  refine ⟨(MulEquiv.irreducible_iff toIterated).1 ?_, hdeg'⟩
  refine irreducible_of_map_eq hB ?_ (fun n hn => ?_)
    ((map_toIterated A₀).trans (he'.trans (by rw [hBA])))
  · have h1 : B.natDegree = (p - 1) / 2 := by
      rw [← hdeg, ← hBA, natDegree_map_eq_of_injective (Polynomial.map_injective _ Int.cast_injective)]
    obtain ⟨k, rfl⟩ := hp
    obtain ⟨l, rfl⟩ := hm
    omega
  · obtain ⟨x, μ, ℓ, -, hA'⟩ := hA
    refine hA'.1 n (dvd_mul_of_dvd_right ?_ _)
    rw [← map_dvd_iff toIterated]
    simpa [toIterated] using hn

end QHolonomic

end
