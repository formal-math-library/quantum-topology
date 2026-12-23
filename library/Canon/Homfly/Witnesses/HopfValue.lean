/-
The values of the HOMFLY polynomial on the two Hopf links.
-/
import Canon.Lemmas.Homfly.LinkInvariant
import Canon.Lemmas.Diagram.HopfProjection
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.LinkPoly.HomflyExistence
import Canon.Lemmas.LinkPoly.HomflyMove
import Canon.Diagram.Witnesses.SkeinTriples
import Mathlib.Tactic.LinearCombination

/-!
# The HOMFLY polynomial of the Hopf links

The standard Hopf link `Knot.hopfLink` has linking number `-1`, and its mirror image has linking
number `1`.  A HOMFLY polynomial `P` with the relation `a P(L₊) - a⁻¹ P(L₋) = z P(L₀)` takes on
them the values

`P(hopfLink) = a² δ - a z` and `P(hopfLink.mirror) = a⁻¹ z + a⁻² δ`,

where `δ` is the value of two unlinked circles, `z δ = a - a⁻¹`.  Both are read off the standard
diagram of the Hopf link with two crossings: the skein relation at one crossing relates it to a
diagram of two unlinked circles and to a diagram of the unknot.

## Main results

* `Homfly.hopfLink_value`: the value on the standard Hopf link of the 3-sphere.
* `Homfly.hopfLink_mirror_value`: the value on its mirror image.
-/

open scoped Manifold

namespace Homfly

variable {R : Type*} [CommRing R]

section Diagrams

open Diagram Diagram.PD Diagram.Example LinkPoly

variable {a : Rˣ} {z : R} {F : (Σ D : PD, D.Orientation) → R}

/-- A function with the HOMFLY-PT relations has the value `δ` with `z δ = a - a⁻¹` on a diagram
of two circles without crossings. -/
private theorem mul_unlink_two (h : IsHomflyPT a z F) :
    z * F ⟨unlink 2, unlinkOrientation 2 fun _ => true⟩ = (a : R) - ((a⁻¹ : Rˣ) : R) := by
  have h1 := h.skein ⟨kink, kinkOrientation⟩ _ _ Fact.out isSkeinTriple_kink
  have h0 : F ⟨kink, kinkOrientation⟩ = 1 :=
    (h.invariant ⟨unlink 1, unlinkOrientation 1 fun _ => true⟩ ⟨kink, kinkOrientation⟩
      Fact.out Fact.out
      (Or.inr ⟨_, (isOrientedMove_unknot_kink _).isOrientedReidemeisterMove_of_loops rfl⟩)).symm.trans (h.unknot _ rfl rfl)
  have h2 : F ⟨kink.crossingChange (0 : Fin 1), kinkOrientation.crossingChange (0 : Fin 1)⟩ = 1 :=
    (h.invariant ⟨unlink 1, unlinkOrientation 1 fun _ => true⟩ _ Fact.out Fact.out
      (Or.inr ⟨_, (isOrientedMove_unknot_kinkChanged _).isOrientedReidemeisterMove_of_loops rfl⟩)).symm.trans (h.unknot _ rfl rfl)
  have h3 : F ⟨kink.resolve (0 : Fin 1) false, kinkSmoothed⟩ =
      F ⟨unlink 2, unlinkOrientation 2 fun _ => true⟩ :=
    h.invariant _ _ Fact.out Fact.out
      (Or.inl (isoCarrying_of_numCrossings_eq_zero _ _ kinkSmoothed_data.1 rfl
        kinkSmoothed_data.2 _ _))
  rw [h0, h2, h3] at h1
  linear_combination -h1

/-- The standard diagram of the Hopf link with two negative crossings:
`a⁻¹ z F = a² - 1 - z²`. -/
private theorem mul_hopfNeg (h : IsHomflyPT a z F) :
    ((a⁻¹ : Rˣ) : R) * z * F ⟨hopf, hopfOrientationNeg⟩ = (a : R) ^ 2 - 1 - z ^ 2 := by
  have h1 := h.skein
    ⟨hopf.crossingChange (0 : Fin 2), hopfOrientationNeg.crossingChange (0 : Fin 2)⟩ _ _ Fact.out
    isSkeinTriple_hopfNeg
  have h2 := h.invariant ⟨unlink 2, unlinkOrientation 2 fun _ => true⟩ _ Fact.out Fact.out
    (Or.inr ⟨_, (isOrientedMove_unlink_hopfNegChanged _).isOrientedReidemeisterMove_of_loops rfl⟩)
  have h3 : F ⟨(hopf.crossingChange (0 : Fin 2)).resolve (0 : Fin 2) false, hopfNegSmoothed⟩ = 1 :=
    (h.invariant ⟨unlink 1, unlinkOrientation 1 fun _ => true⟩ _ Fact.out Fact.out
      (Or.inr ⟨_, (isOrientedMove_unknot_hopfNegSmoothed _).isOrientedReidemeisterMove_of_loops rfl⟩)).symm.trans
      (h.unknot _ rfl rfl)
  have h4 := mul_unlink_two h
  have ha : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := Units.mul_inv a
  rw [← h2, h3] at h1
  linear_combination -z * h1 + (a : R) * h4 - ha

/-- The standard diagram of the Hopf link with two positive crossings:
`a z F = z² + 1 - a⁻²`. -/
private theorem mul_hopfPos (h : IsHomflyPT a z F) :
    (a : R) * z * F ⟨hopf, hopfOrientation⟩ = z ^ 2 + 1 - ((a⁻¹ : Rˣ) : R) ^ 2 := by
  have h1 := h.skein ⟨hopf, hopfOrientation⟩ _ _ Fact.out isSkeinTriple_hopf
  have h2 := h.invariant ⟨unlink 2, unlinkOrientation 2 fun _ => true⟩ _ Fact.out Fact.out
    (Or.inr ⟨_, (isOrientedMove_unlink_hopfChanged _).isOrientedReidemeisterMove_of_loops rfl⟩)
  have h3 : F ⟨hopf.resolve (0 : Fin 2) false, hopfSmoothed⟩ = 1 :=
    (h.invariant ⟨unlink 1, unlinkOrientation 1 fun _ => true⟩ _ Fact.out Fact.out
      (Or.inr ⟨_, (isOrientedMove_unknot_hopfSmoothed _).isOrientedReidemeisterMove_of_loops rfl⟩)).symm.trans (h.unknot _ rfl rfl)
  have h4 := mul_unlink_two h
  have ha : ((a⁻¹ : Rˣ) : R) * (a : R) = 1 := Units.inv_mul a
  rw [← h2, h3] at h1
  linear_combination z * h1 + ((a⁻¹ : Rˣ) : R) * h4 + ha

/-- The mirror image of the Hopf code with two negative crossings is, up to the names of its
crossings and darts, the Hopf code with two positive crossings: a function with the HOMFLY-PT
relations has the same value on both. -/
private theorem mirror_hopfCode_eq (h : IsHomflyPT a z F) :
    F ⟨hopfCode.mirror, ⟨hopfCodeOrientation.out, hopfCodeOrientation.out_edge,
      hopfCodeOrientation.out_opp, hopfCodeOrientation.loopDir⟩⟩ = F ⟨hopf, hopfOrientation⟩ :=
  h.invariant _ _ Fact.out Fact.out
    (Or.inl ⟨by decide, (Equiv.swap (0 : Fin 2) 1 : Fin 2 ≃ Fin 2),
      fun c : Fin 2 => if c = 0 then (1 : ZMod 4) else 3, by decide, by decide, by decide⟩)

end Diagrams

open Diagram Diagram.PD Diagram.Example

/-- **The HOMFLY polynomial of the Hopf link.**  A function with `Homfly.IsHomflyPolynomial a z`
takes the value `a² δ - a z` on the standard Hopf link of the 3-sphere, whose linking number is
`-1`, when `z δ = a - a⁻¹`. -/
theorem hopfLink_value {a : Rˣ} {z δ : R} (hδ : z * δ = (a : R) - ((a⁻¹ : Rˣ) : R))
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R}
    (h : IsHomflyPolynomial a z P) :
    P 1 Knot.hopfLink.toSphere = (a : R) ^ 2 * δ - (a : R) * z := by
  obtain ⟨F, hF⟩ := LinkPoly.exists_isHomflyPT a z δ hδ
  obtain ⟨P', hP', hval⟩ := exists_isHomflyPolynomial_of_isHomflyPT h.2.2.2 hF
  rw [IsHomflyPolynomial.ext h hP', hval 1 _ ⟨hopfCode, hopfCodeOrientation⟩
    isDiagramOf_hopfCode_hopfLink.toSphere]
  have h1 : ((a⁻¹ : Rˣ) : R) * z * F ⟨hopfCode, hopfCodeOrientation⟩ = (a : R) ^ 2 - 1 - z ^ 2 :=
    mul_hopfNeg hF
  have ha : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := Units.mul_inv a
  have h2 : z * (((a⁻¹ : Rˣ) : R) * F ⟨hopfCode, hopfCodeOrientation⟩) =
      z * ((a : R) * δ - z) := by
    linear_combination h1 - (a : R) * hδ + ha
  have h3 := h.2.2.2 h2
  linear_combination (a : R) * h3 - F ⟨hopfCode, hopfCodeOrientation⟩ * ha

/-- **The HOMFLY polynomial of the mirror image of the Hopf link.**  A function with
`Homfly.IsHomflyPolynomial a z` takes the value `a⁻¹ z + a⁻² δ` on the mirror image of the
standard Hopf link, whose linking number is `1`, when `z δ = a - a⁻¹`. -/
theorem hopfLink_mirror_value {a : Rˣ} {z δ : R} (hδ : z * δ = (a : R) - ((a⁻¹ : Rˣ) : R))
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R}
    (h : IsHomflyPolynomial a z P) :
    P 1 Knot.hopfLink.mirror.toSphere =
      ((a⁻¹ : Rˣ) : R) * z + ((a⁻¹ : Rˣ) : R) ^ 2 * δ := by
  obtain ⟨F, hF⟩ := LinkPoly.exists_isHomflyPT a z δ hδ
  obtain ⟨P', hP', hval⟩ := exists_isHomflyPolynomial_of_isHomflyPT h.2.2.2 hF
  have h0 : P' 1 Knot.hopfLink.mirror.toSphere = F ⟨hopf, hopfOrientation⟩ :=
    (hval 1 _ ⟨hopfCode.mirror, ⟨hopfCodeOrientation.out, hopfCodeOrientation.out_edge,
      hopfCodeOrientation.out_opp, hopfCodeOrientation.loopDir⟩⟩
      isDiagramOf_hopfCode_hopfLink.mirror.toSphere).trans (mirror_hopfCode_eq hF)
  rw [IsHomflyPolynomial.ext h hP', h0]
  have h1 := mul_hopfPos hF
  have ha : ((a⁻¹ : Rˣ) : R) * (a : R) = 1 := Units.inv_mul a
  have h2 : z * ((a : R) * F ⟨hopf, hopfOrientation⟩) = z * (z + ((a⁻¹ : Rˣ) : R) * δ) := by
    linear_combination h1 - ((a⁻¹ : Rˣ) : R) * hδ - ha
  have h3 := h.2.2.2 h2
  linear_combination ((a⁻¹ : Rˣ) : R) * h3 - F ⟨hopf, hopfOrientation⟩ * ha

section Laurent

open LaurentPolynomial

/-- The inverse of a unit of the Laurent polynomials in `a` and `z` that is the variable `a`. -/
private theorem inv_eq_of_eq_C_T (a : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ)
    (ha : (a : LaurentPolynomial (LaurentPolynomial ℤ)) = C (T 1)) :
    ((a⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
      LaurentPolynomial (LaurentPolynomial ℤ)) = C (T (-1)) := by
  have h2 : (a : LaurentPolynomial (LaurentPolynomial ℤ)) * C (T (-1)) = 1 := by
    rw [ha, ← map_mul, ← T_add]
    simp
  exact Units.inv_eq_of_mul_eq_one_right h2

/-- In the ring of Laurent polynomials in `a` and `z`, a function with
`Homfly.IsHomflyPolynomial` takes the value `(a³ - a) z⁻¹ - a z` on the standard Hopf link. -/
theorem hopfLink_value_laurent (a : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ)
    (ha : (a : LaurentPolynomial (LaurentPolynomial ℤ)) = C (T 1))
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) →
      LaurentPolynomial (LaurentPolynomial ℤ)}
    (h : IsHomflyPolynomial a (T 1) P) :
    P 1 Knot.hopfLink.toSphere = C (T 3 - T 1) * T (-1) - C (T 1) * T 1 := by
  have hz : (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) * T (-1) = 1 := by
    rw [← T_add, add_neg_cancel, T_zero]
  have h1 := hopfLink_value (δ := ((a : LaurentPolynomial (LaurentPolynomial ℤ)) -
      ((a⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
        LaurentPolynomial (LaurentPolynomial ℤ))) * T (-1))
    (by linear_combination ((a : LaurentPolynomial (LaurentPolynomial ℤ)) -
      ((a⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
        LaurentPolynomial (LaurentPolynomial ℤ))) * hz) h
  rw [h1, inv_eq_of_eq_C_T a ha, ha]
  simp only [map_sub, ← map_pow, T_pow]
  have e1 : (C (T 3) : LaurentPolynomial (LaurentPolynomial ℤ)) = C (T 2) * C (T 1) := by
    rw [← map_mul, ← T_add]
    norm_num
  have e2 : (C (T 2) * C (T (-1)) : LaurentPolynomial (LaurentPolynomial ℤ)) = C (T 1) := by
    rw [← map_mul, ← T_add]
    norm_num
  norm_num
  linear_combination (-(T (-1) : LaurentPolynomial (LaurentPolynomial ℤ))) * e1 -
    (T (-1) : LaurentPolynomial (LaurentPolynomial ℤ)) * e2

/-- In the ring of Laurent polynomials in `a` and `z`, a function with
`Homfly.IsHomflyPolynomial` takes the value `a⁻¹ z + (a⁻¹ - a⁻³) z⁻¹` on the mirror image of
the standard Hopf link. -/
theorem hopfLink_mirror_value_laurent (a : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ)
    (ha : (a : LaurentPolynomial (LaurentPolynomial ℤ)) = C (T 1))
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) →
      LaurentPolynomial (LaurentPolynomial ℤ)}
    (h : IsHomflyPolynomial a (T 1) P) :
    P 1 Knot.hopfLink.mirror.toSphere = C (T (-1)) * T 1 + C (T (-1) - T (-3)) * T (-1) := by
  have hz : (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) * T (-1) = 1 := by
    rw [← T_add, add_neg_cancel, T_zero]
  have h1 := hopfLink_mirror_value (δ := ((a : LaurentPolynomial (LaurentPolynomial ℤ)) -
      ((a⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
        LaurentPolynomial (LaurentPolynomial ℤ))) * T (-1))
    (by linear_combination ((a : LaurentPolynomial (LaurentPolynomial ℤ)) -
      ((a⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
        LaurentPolynomial (LaurentPolynomial ℤ))) * hz) h
  rw [h1, inv_eq_of_eq_C_T a ha, ha]
  simp only [map_sub, ← map_pow, T_pow]
  have e1 : (C (T (-3)) : LaurentPolynomial (LaurentPolynomial ℤ)) = C (T (-2)) * C (T (-1)) := by
    rw [← map_mul, ← T_add]
    norm_num
  have e2 : (C (T (-2)) * C (T 1) : LaurentPolynomial (LaurentPolynomial ℤ)) = C (T (-1)) := by
    rw [← map_mul, ← T_add]
    norm_num
  norm_num
  linear_combination (T (-1) : LaurentPolynomial (LaurentPolynomial ℤ)) * e1 +
    (T (-1) : LaurentPolynomial (LaurentPolynomial ℤ)) * e2

end Laurent

end Homfly
