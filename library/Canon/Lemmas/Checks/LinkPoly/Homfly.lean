import Canon.Lemmas.LinkPoly.HomflyPolynomialLaws
import Canon.Lemmas.LinkPoly.HomflyUnique

/-!
# Kauffman's skein-template algorithm computes the HOMFLY-PT polynomial

The library defines the HOMFLY-PT polynomial of an oriented diagram by Kauffman's skein-template
algorithm with one numbering of the arcs.  This file proves the assertion with which the source
introduces the algorithm: whatever numbering of the arcs is used, the terms of the leaves of the
decision tree add up to the HOMFLY-PT polynomial, that is, to the invariant of oriented links that
the skein relation and the value on the unknot determine.

* `sum_leaves_eq`: the terms of the leaves, for any numbering, add up to the invariant with the
  skein relation `a P(L₊) - a⁻¹ P(L₋) = z P(L₀)`.
* `homflyPT_eq`: in particular the library's polynomial is this invariant.
* `sum_leaves_eq_homflyPT`: the sum does not depend on the numbering.
-/

open Diagram LaurentPolynomial LinkPoly

namespace Checks.LinkPoly

/-- **The algorithm computes the HOMFLY-PT polynomial.**  Let `P` be a function on oriented diagrams
with values in `ℤ[a, a⁻¹][z, z⁻¹]` that does not change under relabellings and oriented Reidemeister
moves, is `1` on the round circle and satisfies `a P(L₊) - a⁻¹ P(L₋) = z P(L₀)`.  For every diagram
with at least one component and every numbering of its arcs, `P` is the sum over the leaves of the
decision tree of the terms `(-1) ^ t₋ * z ^ t * a ^ (w - w₀) * δ ^ (c - 1)`, with
`δ = (a - a⁻¹) * z⁻¹`. -/
theorem sum_leaves_eq (P : (Σ D : PD, D.Orientation) → LaurentPolynomial (LaurentPolynomial ℤ))
    (hinv : ∀ D D' : Σ D : PD, D.Orientation,
      (PD.IsoCarrying D.1 D'.1 D.2.out D'.2.out ∨ ∃ τ, PD.IsOrientedReidemeisterMove τ D D') →
        P D = P D')
    (hone : ∀ D : Σ D : PD, D.Orientation, D.1.numCrossings = 0 → D.1.loops = 1 → P D = 1)
    (hskein : ∀ Dp Dm D0 : Σ D : PD, D.Orientation, PD.IsSkeinTriple Dp Dm D0 →
      C (T 1) * P Dp - C (T (-1)) * P Dm = T 1 * P D0)
    (D : PD) (o : D.Orientation) (ord : List D.Dart) (hD : 0 < D.numCrossings + D.loops) :
    ((skeinTemplateLeaves D o ord).map fun l =>
        (-1) ^ l.2.1 * T (l.1 : ℤ) * C (T l.2.2.1 : LaurentPolynomial ℤ) *
          (C (T 1 - T (-1) : LaurentPolynomial ℤ) * T (-1)) ^ (l.2.2.2 - 1)).sum = P ⟨D, o⟩ := by
  classical
  have hu : C (T 1 : LaurentPolynomial ℤ) * C (T (-1)) = 1 := by
    rw [← map_mul, ← T_add]
    simp
  have hu' : C (T (-1) : LaurentPolynomial ℤ) * C (T 1) = 1 := by
    rw [← map_mul, ← T_add]
    simp
  let a : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ := ⟨C (T 1), C (T (-1)), hu, hu'⟩
  have hP : IsHomflyPT a (T 1) P := ⟨fun X Y _ _ h => hinv X Y h, hone, fun Dp Dm D0 _ h =>
    hskein Dp Dm D0 h⟩
  have hz : IsLeftRegular (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) :=
    (isUnit_T 1).isRegular.left
  -- the sum for the numbering `ord` of `D`, and the library's polynomial on the other diagrams
  let Q : (Σ D : PD, D.Orientation) → LaurentPolynomial (LaurentPolynomial ℤ) := fun X =>
    if h : X = ⟨D, o⟩ then
      ((skeinTemplateLeaves D o ord).map fun l =>
        (-1) ^ l.2.1 * T (l.1 : ℤ) * C (T l.2.2.1 : LaurentPolynomial ℤ) *
          (C (T 1 - T (-1) : LaurentPolynomial ℤ) * T (-1)) ^ (l.2.2.2 - 1)).sum
    else homflyPT X.1 X.2
  have hQ : IsHomflyPT a (T 1) Q := by
    refine Template.isHomflyPT_of_eq_sum_leaves rfl fun X _ => ?_
    by_cases h : X = ⟨D, o⟩
    · subst h
      refine ⟨ord, ?_⟩
      simp only [Q, dite_true]
      rw [skeinTemplateLeaves_eq_leaves]
    · refine ⟨[], ?_⟩
      simp only [Q, dif_neg h]
      rw [homflyPT, skeinTemplateSum, skeinTemplateLeaves_eq_leaves]
  have h := IsHomflyPT.eq_of_isPlanar hz hQ hP D o D.isPlanar hD
  simpa only [Q, dite_true] using h

/-- The polynomial `LinkPoly.homflyPT` is the HOMFLY-PT polynomial: on every diagram with at least
one component it agrees with every function on oriented diagrams that does not change under
relabellings and oriented Reidemeister moves, is `1` on the round circle and satisfies
`a P(L₊) - a⁻¹ P(L₋) = z P(L₀)`. -/
theorem homflyPT_eq (P : (Σ D : PD, D.Orientation) → LaurentPolynomial (LaurentPolynomial ℤ))
    (hinv : ∀ D D' : Σ D : PD, D.Orientation,
      (PD.IsoCarrying D.1 D'.1 D.2.out D'.2.out ∨ ∃ τ, PD.IsOrientedReidemeisterMove τ D D') →
        P D = P D')
    (hone : ∀ D : Σ D : PD, D.Orientation, D.1.numCrossings = 0 → D.1.loops = 1 → P D = 1)
    (hskein : ∀ Dp Dm D0 : Σ D : PD, D.Orientation, PD.IsSkeinTriple Dp Dm D0 →
      C (T 1) * P Dp - C (T (-1)) * P Dm = T 1 * P D0)
    (D : PD) (o : D.Orientation) (hD : 0 < D.numCrossings + D.loops) :
    homflyPT D o = P ⟨D, o⟩ :=
  sum_leaves_eq P hinv hone hskein D o [] hD

/-- The terms of the leaves of the decision tree have the same sum for all numberings of the
arcs. -/
theorem sum_leaves_eq_homflyPT (D : PD) (o : D.Orientation) (ord : List D.Dart)
    (hD : 0 < D.numCrossings + D.loops) : skeinTemplateSum D o ord = homflyPT D o := by
  have hu : C (T 1 : LaurentPolynomial ℤ) * C (T (-1)) = 1 := by
    rw [← map_mul, ← T_add]
    simp
  have hu' : C (T (-1) : LaurentPolynomial ℤ) * C (T 1) = 1 := by
    rw [← map_mul, ← T_add]
    simp
  have h := isHomflyPT_homflyPT (a := ⟨C (T 1), C (T (-1)), hu, hu'⟩) rfl
  exact sum_leaves_eq (fun X => homflyPT X.1 X.2)
    (fun X Y hm => h.invariant X Y Fact.out Fact.out hm) h.unknot
    (fun Dp Dm D0 ht => h.skein Dp Dm D0 Fact.out ht) D o ord hD

end Checks.LinkPoly
