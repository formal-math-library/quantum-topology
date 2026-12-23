/-
Tests for A-adequate links.
-/
import Canon.Diagram.Adequate.Sanity
import Canon.Knot.AAdequate
import Canon.Lemmas.Diagram.Adequate
import Canon.Lemmas.Diagram.CableCircles
import Canon.Lemmas.Diagram.ExistsLink
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Diagram.PrimeAlternating
import Canon.Lemmas.Knot.AlternatingDiagrams
import Canon.Lemmas.Knot.InadequateBraid
import Canon.Lemmas.Knot.PositiveDiagrams

/-!
# Tests of `A`-adequate links

* The trivial links, both trefoils, the figure-eight knot and the Hopf link are `A`-adequate, as
  are the links with reduced alternating diagrams and those of parallels of `A`-adequate diagrams.
* A link with a positive diagram is `A`-adequate, so the `A`-smoothing is the one along the
  directions at a positive crossing; and a link is `A`-adequate exactly when in one of its
  diagrams every state with a single `B`-smoothing has one circle fewer than the all-`A` state.
* Not every link is, and the condition is not invariant under mirror images: the closure of the
  braid `σ₂ σ₁ σ₂⁻² σ₁ σ₂` on three strands has no `A`-adequate diagram, while its mirror image
  has one.
-/

namespace Knot

namespace AAdequateSanity

open scoped Manifold

open Diagram InadequateBraid

/-- The trivial link with any number of components is `A`-adequate. -/
theorem isAAdequate_unlink (n : ℕ) : (Knot.unlink n).IsAAdequate := by
  obtain ⟨D, hD, hc⟩ := Knot.exists_isDiagramOf_unlink_crossingNumber_eq_zero n
  obtain ⟨P, o, hP, hl⟩ := PD.exists_numCrossings_eq_zero n
  exact ⟨P, o, ⟨D, PD.presents_of_numCrossings_eq_zero P o D hP hl
    (D.crossingNumber_eq_zero_iff.1 hc), hD⟩, ⟨fun c => (Fin.cast hP c).elim0⟩⟩

/-- The left-handed trefoil is `A`-adequate. -/
theorem isAAdequate_leftTrefoil : Knot.leftTrefoil.IsAAdequate :=
  ⟨_, _, PD.isDiagramOf_trefoilCode_leftTrefoil, by decide⟩

/-- The right-handed trefoil is `A`-adequate. -/
theorem isAAdequate_rightTrefoil : Knot.rightTrefoil.IsAAdequate :=
  ⟨_, _, PD.isDiagramOf_trefoilCode_leftTrefoil.mirror, by decide⟩

/-- The Hopf link is `A`-adequate. -/
theorem isAAdequate_hopfLink : Knot.hopfLink.IsAAdequate :=
  ⟨_, _, PD.isDiagramOf_hopfCode_hopfLink, by decide⟩

/-- The figure-eight knot is `A`-adequate. -/
theorem isAAdequate_figureEight : Knot.figureEight.IsAAdequate :=
  ⟨_, _, Knot.isDiagramOf_twoBridge_figureEightCurve Knot.figureEight fun _ => rfl, by decide⟩

/-- No link with the closure of `σ₂ σ₁ σ₂⁻² σ₁ σ₂` as a diagram is `A`-adequate, although that
diagram is `B`-adequate. -/
theorem not_isAAdequate_closure {k : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (o' : (Braid.closureDiagram inadequateWord).Orientation)
    (hL : (Braid.closureDiagram inadequateWord).IsDiagramOf o' L) : ¬ L.IsAAdequate :=
  fun ⟨_, _, hP, hA⟩ => not_isAAdequate_of_isDiagramOf_inadequateWord hL hP hA

/-- A link with the mirror image of that diagram is `A`-adequate, so the condition is on the
all-`A` state alone. -/
theorem isAAdequate_closure_mirror {k : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (o' : (Braid.closureDiagram inadequateWord).mirror.Orientation)
    (hL : (Braid.closureDiagram inadequateWord).mirror.IsDiagramOf o' L) : L.IsAAdequate :=
  ⟨_, o', hL, (PD.isAAdequate_mirror _).2 isBAdequate_inadequateWord⟩

/-- The links of both kinds exist: a link that is not `A`-adequate has an `A`-adequate mirror
image. -/
theorem exists_isAAdequate_mirror_and_not :
    ∃ (k : ℕ) (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k),
      L.mirror.IsAAdequate ∧ ¬ L.IsAAdequate := by
  obtain ⟨k, L, hL⟩ :=
    (Braid.closureDiagram inadequateWord).exists_isDiagramOf
      (Braid.closureOrientation inadequateWord)
  exact ⟨k, L, isAAdequate_closure_mirror _ _ hL.mirror, not_isAAdequate_closure L _ hL⟩

/-- A link with a reduced alternating diagram is `A`-adequate. -/
theorem isAAdequate_of_isAlternating {k : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k) (P : PD)
    (o : P.Orientation) (hP : P.IsDiagramOf o L) (hr : P.IsReduced) (ha : P.IsAlternating) :
    L.IsAAdequate :=
  ⟨P, o, hP, (hr.isAdequate_of_isAlternating ha).1⟩

/-- A link with a blackboard parallel of an `A`-adequate diagram as a diagram is `A`-adequate. -/
theorem isAAdequate_of_cable {k n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k) (P : PD)
    (hP : P.IsAAdequate) (o : (P.cable fun _ => n).Orientation)
    (hL : (P.cable fun _ => n).IsDiagramOf o L) : L.IsAAdequate :=
  ⟨_, o, hL, (PD.isAAdequate_iff_dartCircle_ne _).2
    (P.dartCircle_cable_ne n ((PD.isAAdequate_iff_dartCircle_ne P).1 hP))⟩

/-- A link with a diagram all of whose crossings are positive is `A`-adequate, alternating or
not: the all-`A` state of such a diagram consists of its Seifert circles. -/
theorem isAAdequate_of_sign_eq_one {k : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k) (P : PD)
    (o : P.Orientation) (hP : P.IsDiagramOf o L) (h : ∀ c, P.sign o c = 1) : L.IsAAdequate :=
  ⟨P, o, hP, PD.AdequateSanity.isAAdequate_of_sign_eq_one hP.isPlanar o h⟩

/-- A link is `A`-adequate exactly when it has a diagram in which every state with a single
`B`-smoothing has one circle fewer than the all-`A` state. -/
theorem isAAdequate_iff_numCircles {k : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k) :
    L.IsAAdequate ↔ ∃ (P : PD) (o : P.Orientation), P.IsDiagramOf o L ∧ ∀ c : P.Crossing,
      P.numCircles (Function.update (fun _ => false) c true) + 1 = P.numCircles fun _ => false :=
  exists₂_congr fun P _ => and_congr_right fun _ => PD.AdequateSanity.isAAdequate_iff_numCircles P

end AAdequateSanity

end Knot
