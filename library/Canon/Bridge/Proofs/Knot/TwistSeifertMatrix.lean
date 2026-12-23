/-
The Seifert matrix of the twist knots and the invariants read off it.
-/
import Canon.Bridge.Proofs.Knot.TwistCode
import Canon.Knot.SphereSeifertMatrix
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.Knot.CassonGordon.TwistDiagram
import Canon.Lemmas.Knot.CassonGordon.TwistPolynomial
import Canon.Lemmas.Knot.CassonGordon.TwistSeifert
import Canon.Lemmas.Knot.DiagramUnique
import Canon.Lemmas.Knot.SeifertMatrixSurface
import Canon.Lemmas.Knot.SeifertMatrixSymmetry
import Canon.Lemmas.Knot.TwistKnotSmall

/-!
# The Seifert matrix of the twist knots

A knot `J(-2, 2 n)` is, up to its direction, the edge of two plumbed bands with `-1` and `n`
full twists.  Both directions give the matrix with rows `-1, 1` and `0, n`: the matrix of the
bands and its transpose are congruent to it.

## Main results

* `Knot.IsDoubleTwist.isSphereSeifertMatrix`: that matrix is a Seifert matrix of `J(-2, 2 n)`.
* `Knot.IsDoubleTwist.twistKnot_invariants`: the small twist knots, the Alexander polynomial, and
  the twist knots that are algebraically slice.
-/

open scoped Manifold
open Metric

namespace Knot

variable {n : ℤ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A congruent form of a Seifert matrix of a knot of `ℝ³` is one of the knots of the sphere
isotopic to its image. -/
theorem IsSeifertMatrix.isSphereSeifertMatrix_congr {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix k S) (hK : K.IsotopicB k.toSphere)
    {P : Matrix (Fin r) (Fin r) ℤ} (hP : IsUnit P.det) :
    IsSphereSeifertMatrix K (P.transpose * S * P) := by
  obtain ⟨F, ν, a, hF, hν, hunit, ho, hsm, hb, hS'⟩ := hS.exists_curves one_pos
  exact ⟨k, F, ν, hK, ⟨hF, hν, hunit, ho⟩, a, S, P, hsm, hb, hS', hP, rfl⟩

/-- **The Seifert matrix of the twist knots.** -/
theorem IsDoubleTwist.isSphereSeifertMatrix (hK : IsDoubleTwist (-2) (2 * n) K) :
    IsSphereSeifertMatrix K !![-1, 1; 0, n] := by
  obtain ⟨P, o, slot, hiso, hopp, hpartner, hover, hsign, hinj, hsurj, hedge, hloops, hcr⟩ :=
    exists_slots_doubleTwistDiagram n
  have hJ := (TwistModel.isDiagramOf_twistedKnot hopp hpartner hover hsign hinj hsurj hedge
    hloops hcr).toSphere
  obtain ⟨o₀, L, hKL, D, hD, hDL⟩ := hK
  obtain ⟨o', hD'⟩ := Diagram.PD.Presents.of_iso hD hiso
  have hK' : P.IsDiagramOfSphere o' K := ⟨L, hKL, D, hD', hDL⟩
  rcases hK'.isotopicB_or_reverse hJ with h | h
  · convert (TwistModel.isSeifertMatrix_twistedKnot n).isSphereSeifertMatrix_congr h
      (P := !![1, 0; 0, -1]) (by simp [Matrix.det_fin_two]) using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [← Link.toSphere_reverse] at h
    obtain ⟨F, ν, ⟨hF, hint, hedge, hν, h1, ho⟩, hon⟩ := TwistModel.isSeifertMatrix_twistedKnot n
    have hr : IsSeifertMatrix (TwistModel.twistedKnot n).reverse
        (!![-1, -1; 0, n] : Matrix (Fin 2) (Fin 2) ℤ).transpose :=
      ⟨F, fun p => -ν p, exists_seifertSurface_reverse hF hint hedge hν h1 ho hon⟩
    convert hr.isSphereSeifertMatrix_congr h (P := !![-1, 1; 0, -1])
      (by simp [Matrix.det_fin_two]) using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **The invariants of the twist knots.**  The small twist knots, the Alexander polynomial
`n t² - (2 n + 1) t + n`, and the twist knots that are algebraically slice. -/
theorem IsDoubleTwist.twistKnot_invariants (hK : IsDoubleTwist (-2) (2 * n) K) :
    IsSphereSeifertMatrix K !![-1, 1; 0, n] ∧
    ((n = 0 → K.IsotopicB unknot.toSphere) ∧ (n = 1 → K.IsotopicB figureEight.toSphere) ∧
      (n = -1 → K.IsotopicB rightTrefoil.toSphere ∨ K.IsotopicB leftTrefoil.toSphere) ∧
      (n = 2 → IsSixOne K)) ∧
    Alexander.IsAlexanderPolynomial ↥K.complement
      (LaurentPolynomial.C n * LaurentPolynomial.T 2 -
        LaurentPolynomial.C (2 * n + 1) * LaurentPolynomial.T 1 + LaurentPolynomial.C n) ∧
    (IsAlgebraicallySlice K ↔ IsSquare (4 * n + 1)) ∧
    (IsSquare (4 * n + 1) ↔ ∃ k : ℕ, n = (k : ℤ) * (k + 1)) := by
  have hS := hK.isSphereSeifertMatrix
  obtain ⟨h0, h1, h2, h3⟩ := hK.small_twist_knots
  exact ⟨hS, ⟨h0, h1, fun e => Or.inl (h2 e), h3⟩, hS.isAlexanderPolynomial_twist,
    ⟨fun h => h.isSquare_four_mul_add_one hS, isAlgebraicallySlice_of_isSquare_four_mul_add_one hS⟩,
    Int.isSquare_four_mul_add_one_iff n⟩

end Knot
