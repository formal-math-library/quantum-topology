/-
The data of the AJ statements for a knot of the 3-sphere, in the two parts of the library.
-/
import Canon.Bridge.Proofs.CharacterVariety.KnotAPolynomial
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Bridge.Proofs.KnotPolynomial.KnotJones
import Canon.Bridge.Proofs.QHolonomic.KnotAPolynomial
import Canon.Bridge.Proofs.QHolonomic.Recurrence
import Canon.Lemmas.APolynomial.LineFactor
import Canon.Lemmas.ColoredJones.RecurrenceIdeal
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.QHolonomic.RecurrenceCriteria
import Canon.QHolonomic.MEssentialEquality
import Canon.Other.Proofs.CharacterVariety.MEssentialSets
import Canon.Other.Proofs.KnotPolynomial.AJProperty
import Canon.Other.Proofs.Lemmas.CharacterVariety.APolynomial.Reduced
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Recurrence.Existence

/-!
# The data of the AJ statements in the two parts of the library

The statements on the AJ conjecture begin with the existence of the coloured Jones function, of
its recurrence polynomial, of a peripheral pair and of the A-polynomial with its factor `L - 1`,
and then speak of these data. Here are these clauses, and the passage of the data to the other
part of the library: a knot of the 3-sphere is isotopic to the image of a knot of space with a diagram, whose
coloured Jones function gives the given one, recurrence polynomials differ by a unit, and the
A-polynomials by a sign.

## Main results

* `ColoredJones.exists_isJonesFunction`: every knot has a coloured Jones function.
* `ColoredJones.IsJonesFunction.exists_recurrence`: it satisfies a recurrence and has a
  recurrence polynomial.
* `Knot.exists_isAPolynomial_X_sub_one_mul`: every knot has an A-polynomial with the factor
  `L - 1`.
* `ColoredJones.IsJonesFunction.exists_reduceAtNegOne_eq`: a recurrence polynomial and one of the
  other part of the library for a diagram of the knot have one degree in `L` and, at `t = -1`, differ by a
  nonzero constant.
* `QHolonomic.isMEssentiallyEqual_of_hasAJProperty`: the AJ property of the other part of the library gives
  that of this one for every choice of the data.
* `Canon.MEssentiallyEqual.isMEssentiallyEqual`,
  `Canon.CharacterVariety.MEssentiallyEqualSets.isMEssentiallyEqualSet`: the two notions of
  `M`-essential equality.
-/

noncomputable section

open scoped Manifold LaurentPolynomial
open Metric Polynomial LaurentPolynomial

namespace Knot

/-- A knot of the sphere is isotopic to the image of a knot of space that has a diagram. -/
theorem exists_isotopicB_represents
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (D : Canon.LinkDiagram),
      K.IsotopicB K₀.toSphere ∧ D.Represents K₀.toPeriodOne := by
  obtain ⟨K₀, hK⟩ := Link.exists_isotopic_toSphere K
  obtain ⟨m, w, hw⟩ := ColoredJones.exists_isClosure_mk K₀
  exact ⟨K₀, _, hK, hw.closureDiagram_represents⟩

/-- Every knot of the sphere has an A-polynomial with the factor `L - 1`. -/
theorem exists_isAPolynomial_X_sub_one_mul
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ A₀ : MvPolynomial (Fin 2) ℤ, IsAPolynomial K ((MvPolynomial.X 0 - 1) * A₀) := by
  obtain ⟨K₀, D, hK, -⟩ := exists_isotopicB_represents K
  obtain ⟨A, hA⟩ := exists_isAPolynomial K₀.toSphere
  obtain ⟨B, hB⟩ := Canon.CharacterVariety.exists_isReducedKnotAPolynomial K₀.toPeriodOneKnot
  have hB' : Canon.CharacterVariety.IsKnotAPolynomial K₀.toSphere.carrier ((X - 1) * B) := by
    rw [← Link.sphereImage_toPeriodOne]
    exact hB
  obtain ⟨c, hc, h⟩ := hA.exists_C_mul_toIterated_eq hB'
  obtain ⟨A₀, rfl⟩ : (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) ∣ A := by
    refine PlaneLocus.X_sub_one_dvd_of_map
      ⟨APolynomial.toIterated.symm (Polynomial.C (Polynomial.C c) * B),
        APolynomial.toIterated.injective ?_⟩
    rw [h, map_mul, RingEquiv.apply_symm_apply, mul_left_comm]
    simp [APolynomial.toIterated]
  exact ⟨A₀, hK.isAPolynomial_iff.2 hA⟩

end Knot

namespace ColoredJones

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Every knot of the sphere has a coloured Jones function. -/
theorem exists_isJonesFunction (R : Type*) [CommRing R]
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ J : ℤ → R[T;T⁻¹], IsJonesFunction K J := by
  obtain ⟨K₀, hK⟩ := Knot.Link.exists_isotopic_toSphere K
  obtain ⟨m, w, hw⟩ := exists_isClosure_mk K₀
  exact ⟨_, isJonesFunction_wordFunction hK hw⟩

/-- A coloured Jones function over `ℂ` satisfies a nontrivial recurrence and has a recurrence
polynomial. -/
theorem IsJonesFunction.exists_recurrence {J : ℤ → ℂ[T;T⁻¹]} (hJ : IsJonesFunction K J)
    (t : ℂ[T;T⁻¹]ˣ) (ht : (t : ℂ[T;T⁻¹]) = T 1) :
    (∃ P : Skein.QuantumTorus ℂ[T;T⁻¹] t Skein.detForm,
        P ≠ 0 ∧ P ∈ QHolonomic.recurrenceIdeal t J) ∧
      ∃ α : ℂ[T;T⁻¹][X][X], QHolonomic.IsRecurrencePolynomial t J α := by
  obtain ⟨K₀, m, w, -, -, rfl⟩ := hJ
  have hne := recurrenceIdeal_wordFunction_ne_bot t ht m w
  obtain ⟨P, hP, hP0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨⟨P, hP0, hP⟩,
    (QHolonomic.exists_isRecurrencePolynomial_laurent_iff_ne_bot t _).2 hne⟩

/-- A coloured Jones function over `ℂ` is the complexified function of every diagram. -/
theorem IsJonesFunction.eq_laurentComplexification_coloredJones {J : ℤ → ℂ[T;T⁻¹]}
    (hJ : IsJonesFunction K J) {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {D : Canon.LinkDiagram} (hK : K.IsotopicB K₀.toSphere) (hD : D.Represents K₀.toPeriodOne) :
    J = fun n => Canon.laurentComplexification (D.coloredJones n) := by
  funext n
  rw [hJ.apply_eq_coloredJones hK hD (isUnit_T 1).unit (IsUnit.unit_spec _) n,
    Canon.laurentComplexification_eq_eval₂ (isUnit_T 1).unit (IsUnit.unit_spec _)]

/-- A recurrence polynomial of a coloured Jones function and a recurrence polynomial of a diagram
of the knot in the other part of the library have one degree in `L` and differ at `t = -1` by a nonzero
constant. -/
theorem IsJonesFunction.exists_reduceAtNegOne_eq {J : ℤ → ℂ[T;T⁻¹]} (hJ : IsJonesFunction K J)
    {t : ℂ[T;T⁻¹]ˣ} (ht : (t : ℂ[T;T⁻¹]) = T 1) {α : ℂ[T;T⁻¹][X][X]}
    (hα : QHolonomic.IsRecurrencePolynomial t J α)
    {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {D : Canon.LinkDiagram}
    (hK : K.IsotopicB K₀.toSphere) (hD : D.Represents K₀.toPeriodOne)
    {β : ℤ[T;T⁻¹][X][X]} (hβ : Canon.IsRecurrencePolynomial Canon.laurentComplexification
      Canon.variableSquare (fun n => Canon.laurentComplexification (D.coloredJones n)) β) :
    α.natDegree = β.natDegree ∧
      ∃ c : ℂ, c ≠ 0 ∧ α.map (mapRingHom (eval₂ (RingHom.id ℂ) (-1))) =
        Polynomial.C (Polynomial.C c) * Canon.reduceAtNegOne β := by
  rw [← hJ.eq_laurentComplexification_coloredJones hK hD] at hβ
  obtain ⟨u, hu⟩ :=
    (QHolonomic.isRecurrencePolynomial_of_canon t ht hβ).exists_unit_mul_laurent hα
  refine ⟨?_, eval₂ (RingHom.id ℂ) (-1) (u : ℂ[T;T⁻¹]), (u.isUnit.map _).ne_zero, ?_⟩
  · rw [hu, natDegree_C_mul (Polynomial.C_ne_zero.2 u.ne_zero),
      natDegree_map_eq_of_injective (Polynomial.map_injective _
        Canon.laurentComplexification_injective)]
  · rw [hu, Polynomial.map_mul, Polynomial.map_C, coe_mapRingHom, Polynomial.map_C,
      Polynomial.map_map, Polynomial.mapRingHom_comp, Canon.reduceAtNegOne, coe_mapRingHom]
    congr 3
    rw [Canon.laurentComplexification_eq_eval₂ t ht]
    rw [Canon.atNegOne, QHolonomic.eval₂_comp_eval₂_intCast t ht (RingHom.id ℂ) (-1)]

end ColoredJones

namespace Canon

/-- Polynomials `M`-essentially equal in the other part of the library are `M`-essentially equal. -/
theorem MEssentiallyEqual.isMEssentiallyEqual {k : Type*} [CommRing k] [IsDomain k]
    {f g f' g' : k[X][X]} (h : MEssentiallyEqual f g) {c d : k} (hc : c ≠ 0) (hd : d ≠ 0)
    (hf : f' = Polynomial.C (Polynomial.C c) * f) (hg : g' = Polynomial.C (Polynomial.C d) * g) :
    QHolonomic.IsMEssentiallyEqual f' g' := by
  obtain ⟨-, -, a, b, ha, hb, e⟩ := h
  refine ⟨Polynomial.C d * a, Polynomial.C c * b, mul_ne_zero (Polynomial.C_ne_zero.2 hd) ha,
    mul_ne_zero (Polynomial.C_ne_zero.2 hc) hb, ?_⟩
  rw [hf, hg, map_mul, map_mul]
  linear_combination (Polynomial.C (Polynomial.C c) * Polynomial.C (Polynomial.C d)) * e

namespace CharacterVariety

/-- A closed set of pairs is the zero set of an ideal, read at the points `![l, m]`. -/
theorem exists_zeroLocus_eq_of_planeZariskiClosure_eq {S : Set (ℂ × ℂ)}
    (hS : planeZariskiClosure S = S) :
    ∃ I : Ideal (MvPolynomial (Fin 2) ℂ),
      MvPolynomial.zeroLocus ℂ I = {v : Fin 2 → ℂ | (v 0, v 1) ∈ S} := by
  refine ⟨MvPolynomial.vanishingIdeal ℂ {v : Fin 2 → ℂ | (v 0, v 1) ∈ S},
    Set.Subset.antisymm (fun v hv => ?_) fun v hv p hp => hp v hv⟩
  rw [Set.mem_ofPred_eq, ← hS]
  intro p hp
  have hev : ∀ w : Fin 2 → ℂ, MvPolynomial.aeval w (APolynomial.toIterated.symm p) =
      p.evalEval (w 1) (w 0) := fun w => by
    have e : ![w 0, w 1] = w := List.ofFn_inj.1 rfl
    rw [← e, ← APolynomial.evalEval_toIterated, RingEquiv.apply_symm_apply]
    rfl
  rw [← hev]
  exact hv _ (MvPolynomial.mem_vanishingIdeal_iff.2 fun w hw => (hev w).trans (hp _ hw))

/-- Sets `M`-essentially equal in the other part of the library, one of them closed and the other the zero
set of a polynomial, are `M`-essentially equal algebraic sets. -/
theorem MEssentiallyEqualSets.isMEssentiallyEqualSet {f : ℂ[X][X]} {S : Set (ℂ × ℂ)}
    (h : MEssentiallyEqualSets {x : ℂ × ℂ | (f.eval (Polynomial.C x.1)).eval x.2 = 0} S)
    {I : Ideal (MvPolynomial (Fin 2) ℂ)}
    (hI : MvPolynomial.zeroLocus ℂ I = {v : Fin 2 → ℂ | (v 0, v 1) ∈ S})
    {c : ℂ} (hc : c ≠ 0) {g : ℂ[X][X]} (hg : g = Polynomial.C (Polynomial.C c) * f) :
    QHolonomic.IsMEssentiallyEqualSet {v : Fin 2 → ℂ | g.evalEval (v 1) (v 0) = 0}
      (MvPolynomial.zeroLocus ℂ I) := by
  obtain ⟨F, hF⟩ := h
  have hset : {v : Fin 2 → ℂ | g.evalEval (v 1) (v 0) = 0} =
      {v : Fin 2 → ℂ | (f.eval (Polynomial.C (v 0))).eval (v 1) = 0} := by
    ext v
    simp [hg, Polynomial.evalEval_mul, Polynomial.evalEval_C, hc]
  refine ⟨⟨Ideal.span {APolynomial.toIterated.symm g}, ?_⟩, ⟨I, rfl⟩, F, F, ?_⟩
  · ext v
    have e : ![v 0, v 1] = v := List.ofFn_inj.1 rfl
    rw [MvPolynomial.zeroLocus_span]
    simp only [Set.mem_singleton_iff, forall_eq, Set.mem_ofPred_eq]
    rw [← e, ← APolynomial.evalEval_toIterated, RingEquiv.apply_symm_apply]
    rfl
  · rw [hI, hset]
    ext v
    simpa using Set.ext_iff.1 hF (v 0, v 1)

end CharacterVariety

end Canon

namespace APolynomial

/-- The substitution of `L` and `M` is the iterated form. -/
theorem aeval_eq_toIterated_map (A : MvPolynomial (Fin 2) ℤ) :
    (MvPolynomial.aeval ![(Polynomial.X : ℂ[X][X]), Polynomial.C Polynomial.X] A) =
      toIterated (MvPolynomial.map (Int.castRingHom ℂ) A) := by
  induction A using MvPolynomial.induction_on with
  | C a => simp [toIterated]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.map_X]
    fin_cases i <;> simp [toIterated]

end APolynomial

namespace QHolonomic

open APolynomial

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- An A-polynomial of a knot of the sphere and an A-polynomial of the other part of the library of the knot
of space differ by a constant. -/
theorem exists_C_mul_toIterated_eq (hK : K.IsotopicB K₀.toSphere) {A : MvPolynomial (Fin 2) ℤ}
    (hA : Knot.IsAPolynomial K A) {B : ℂ[X][X]}
    (hB : Canon.CharacterVariety.IsKnotAPolynomial K₀.toPeriodOneKnot.1.sphereImage B) :
    ∃ c : ℂ, c ≠ 0 ∧
      toIterated (MvPolynomial.map (Int.castRingHom ℂ) A) =
        Polynomial.C (Polynomial.C c) * B := by
  refine (hK.isAPolynomial_iff.1 hA).exists_C_mul_toIterated_eq ?_
  rw [← Knot.Link.sphereImage_toPeriodOne]
  exact hB

/-- The AJ property in the other part of the library gives it for every choice of the data. -/
theorem isMEssentiallyEqual_of_hasAJProperty (hK : K.IsotopicB K₀.toSphere)
    (h : K₀.toPeriodOneKnot.HasAJProperty) {J : ℤ → ℂ[T;T⁻¹]}
    (hJ : ColoredJones.IsJonesFunction K J) {t : ℂ[T;T⁻¹]ˣ} (ht : (t : ℂ[T;T⁻¹]) = T 1)
    {α : ℂ[T;T⁻¹][X][X]} (hα : IsRecurrencePolynomial t J α) {A : MvPolynomial (Fin 2) ℤ}
    (hA : Knot.IsAPolynomial K A) :
    IsMEssentiallyEqual (α.map (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1))))
      (MvPolynomial.aeval ![Polynomial.X, Polynomial.C Polynomial.X] A) := by
  obtain ⟨B, hB, D, hD, β, hβ, hess⟩ := h
  obtain ⟨-, c, hc, hred⟩ := hJ.exists_reduceAtNegOne_eq ht hα hK hD hβ
  obtain ⟨d, hd, hAB⟩ := exists_C_mul_toIterated_eq hK hA hB
  exact hess.isMEssentiallyEqual hc hd hred ((aeval_eq_toIterated_map A).trans hAB)

end QHolonomic

end
