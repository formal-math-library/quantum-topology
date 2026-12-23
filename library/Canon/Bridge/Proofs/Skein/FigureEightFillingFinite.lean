/-
Finite generation of the skein modules of the fillings of the figure-eight knot over a
localisation of `ℂ[A, A⁻¹]`.
-/
import Canon.Bridge.Proofs.FigureEightSkein.CoeffRelations
import Canon.Bridge.Proofs.FigureEightSkein.NegOneDegree
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Manifold3.SlamDunk.Basic
import Canon.Lemmas.Skein.SurgeryFilling.Data
import Canon.Lemmas.Skein.SurgeryFilling.FigureEightFinite
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Finiteness of the skein modules of the fillings of the figure-eight knot

For a slope other than `±4` and `0` the skein module of the filling is finitely generated once
one coefficient of the relations of the complement is inverted, and that coefficient does not
vanish at `A = -1`.

## Main results

* `Skein.exists_finite_skeinModule_figureEight_surgery`
-/

open scoped Manifold ContDiff LaurentPolynomial
open Metric Polynomial

noncomputable section

namespace Skein

/-- The filled skein module is finitely generated over every ring with the relations of the
complement and an invertible leading coefficient. -/
theorem moduleFinite_skeinModule_surgery_of_relations {p : ℕ} {q : ℤ} (hp : p ≠ 0)
    (h4a : (p : ℤ) ≠ 4 * q) (h4b : (p : ℤ) ≠ -(4 * q))
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(p : ℤ)] ![q] oM)
    (h : IsCollarOfEnd Surface.torusOrientation
      ((Manifold.sphereOrientation 3).restrictOpens K.complement) (tubeCollar T.conj))
    (R : Type) [CommRing R] (A : Rˣ) (S : Fin 3 → KnotSkeinModule K R A)
    (hz : peripheralAction h R A (DAHA.RankOne.FigureEight.relationElement A)
      (KnotSkeinModule.empty K R A) = 0)
    (hspan : ∀ v, ∃ d : Fin 3 → R[X],
      v = ∑ j, aeval (peripheralAction h R A (QuantumTorus.threaded A detForm (1, 0))) (d j) (S j))
    (c : Matrix (Fin 3) (Fin 3) R[X])
    (hc : ∀ i, peripheralAction h R A (![1, QuantumTorus.threaded A detForm (0, 1),
        QuantumTorus.threaded A detForm (1, 1)] i) (KnotSkeinModule.empty K R A) =
      ∑ j, aeval (peripheralAction h R A (QuantumTorus.threaded A detForm (1, 0))) (c i j) (S j))
    (hdeg : c.det.natDegree ≤ 5) (hunit : IsUnit (c.det.coeff 5)) :
    Module.Finite R (SkeinModule oM R A) := by
  obtain ⟨h', ε, r, s, hrs, hε, hfac⟩ := exists_fillingMap hM R A
  exact moduleFinite_filling_of_figureEight_relations hrs hp h4a h4b (peripheralAction h R A)
    ε hε hfac (KnotSkeinModule.empty K R A) hz S hspan c hc hdeg hunit

/-- **Finiteness.** Away from a Laurent polynomial which does not vanish at `-1` the skein module
of a filling of the figure-eight knot at a slope other than `±4` and `0` is finitely generated. -/
theorem exists_finite_skeinModule_figureEight_surgery {p q : ℤ} (hp : p ≠ 0)
    (h4 : |p| ≠ 4 * |q|) {T : Knot.Tube Knot.figureEight.toSphere} (hT : T.IsZeroFramed)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM) :
    ∃ d : ℂ[T;T⁻¹], LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1 : ℂˣ) d ≠ 0 ∧
      Module.Finite (Localization.Away d) (SkeinModule oM (Localization.Away d)
        (Units.map (algebraMap ℂ[T;T⁻¹] (Localization.Away d)).toMonoidHom (LaurentPolynomial.isUnit_T (R := ℂ) 1).unit)) := by
  -- a coefficient pair with positive first entry
  obtain ⟨p', q', hp', h4a, h4b, hM'⟩ : ∃ (p' : ℕ) (q' : ℤ), p' ≠ 0 ∧ (p' : ℤ) ≠ 4 * q' ∧
      (p' : ℤ) ≠ -(4 * q') ∧
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(p' : ℤ)] ![q'] oM := by
    refine ⟨p.natAbs, if 0 < p then q else -q, Int.natAbs_ne_zero.2 hp, ?_, ?_, ?_⟩
    · rw [Int.natCast_natAbs]
      intro h
      apply h4
      rcases lt_or_gt_of_ne hp with hp0 | hp0
      · rw [abs_of_neg hp0, if_neg hp0.not_gt] at h
        rw [abs_of_neg hp0, abs_of_nonpos (show q ≤ 0 by omega)]
        omega
      · rw [abs_of_pos hp0, if_pos hp0] at h
        rw [abs_of_pos hp0, abs_of_nonneg (show 0 ≤ q by omega)]
        omega
    · rw [Int.natCast_natAbs]
      intro h
      apply h4
      rcases lt_or_gt_of_ne hp with hp0 | hp0
      · rw [abs_of_neg hp0, if_neg hp0.not_gt] at h
        rw [abs_of_neg hp0, abs_of_nonneg (show 0 ≤ q by omega)]
        omega
      · rw [abs_of_pos hp0, if_pos hp0] at h
        rw [abs_of_pos hp0, abs_of_nonpos (show q ≤ 0 by omega)]
        omega
    · refine hM.neg_coefficients fun i => ?_
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rcases lt_or_gt_of_ne hp with hp0 | hp0
      · exact Or.inr ⟨by simp [abs_of_neg hp0], by simp [hp0.not_gt]⟩
      · exact Or.inl ⟨by simp [abs_of_pos hp0], by simp [hp0]⟩
  have hT' := (Knot.Tube.isZeroFramed_conj_iff T).2 hT
  obtain ⟨h, -⟩ := exists_fillingMap hM' ℂ[T;T⁻¹] (LaurentPolynomial.isUnit_T (R := ℂ) 1).unit
  obtain ⟨c, hdeg, hrel⟩ :=
    exists_figureEight_relations_coeffChange h (Knot.Link.IsotopicB.refl _) hT'
  refine ⟨c.det.coeff 5, ?_, ?_⟩
  · -- at `A = -1` the degree is five
    set ev : ℂ[T;T⁻¹] →+* ℂ := LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1 : ℂˣ)
    obtain ⟨S, -, hspan, hc⟩ := hrel ℂ ev (-1) (by simp [ev])
    have h5 := five_le_natDegree_det_neg_one (Knot.Link.IsotopicB.refl _)
      (A := (-1 : ℂˣ)) (by simp) ⟨T.conj, hT', h, rfl⟩ S hspan _ hc
    rw [show (c.map (Polynomial.map ev)).det = c.det.map ev from
      ((Polynomial.mapRingHom ev).map_det c).symm] at h5
    have hle : (c.det.map ev).natDegree ≤ 5 := Polynomial.natDegree_map_le.trans hdeg
    intro h0
    have hne : c.det.map ev ≠ 0 := fun hz => by
      rw [hz, Polynomial.natDegree_zero] at h5
      omega
    refine Polynomial.leadingCoeff_ne_zero.2 hne ?_
    rw [Polynomial.leadingCoeff, show (c.det.map ev).natDegree = 5 by omega, Polynomial.coeff_map]
    exact h0
  · have hmap : ∀ f : ℂ[T;T⁻¹] →+* Localization.Away (c.det.coeff 5),
        (c.map (Polynomial.map f)).det = c.det.map f :=
      fun f => ((Polynomial.mapRingHom f).map_det c).symm
    obtain ⟨S, hz, hspan, hc⟩ := hrel (Localization.Away (c.det.coeff 5))
      (algebraMap ℂ[T;T⁻¹] (Localization.Away (c.det.coeff 5)))
      (Units.map (algebraMap ℂ[T;T⁻¹] (Localization.Away (c.det.coeff 5))).toMonoidHom (LaurentPolynomial.isUnit_T (R := ℂ) 1).unit) rfl
    refine moduleFinite_skeinModule_surgery_of_relations hp' h4a h4b hM' h
      (Localization.Away (c.det.coeff 5)) _ S hz hspan _ hc ?_ ?_
    · rw [hmap]
      exact Polynomial.natDegree_map_le.trans hdeg
    · rw [hmap, Polynomial.coeff_map]
      exact IsLocalization.Away.algebraMap_isUnit _

end Skein

end
