/-
Tests for alternating knots and links.
-/
import Canon.Knot.Alternating
import Canon.Topology.Knot.ConnectedSum.Sanity
import Canon.Lemmas.Knot.AlternatingDiagrams

namespace Knot

namespace AlternatingSanity

open scoped Manifold

/-! ### Examples -/

/-- The unknot is alternating: its diagram without crossings is alternating. -/
theorem isAlternating_unknot : Knot.unknot.IsAlternating :=
  Diagram.PD.exists_isDiagramOf_unknot_isAlternating

/-- The left-handed trefoil is an alternating knot: its standard diagram with three crossings is
alternating. -/
theorem isAlternating_leftTrefoil : Knot.leftTrefoil.IsAlternating :=
  Diagram.PD.exists_isDiagramOf_leftTrefoil_isAlternating

/-- The right-handed trefoil is an alternating knot. -/
theorem isAlternating_rightTrefoil : Knot.rightTrefoil.IsAlternating :=
  Diagram.PD.exists_isDiagramOf_rightTrefoil_isAlternating

/-- The figure-eight knot is an alternating knot: its diagram with four crossings is
alternating. -/
theorem isAlternating_figureEight : Knot.figureEight.IsAlternating :=
  Diagram.PD.exists_isDiagramOf_figureEight_isAlternating

/-- The Hopf link is an alternating link. -/
theorem isAlternating_hopfLink : Knot.hopfLink.IsAlternating :=
  Diagram.PD.exists_isDiagramOf_hopfLink_isAlternating

/-- The trivial link with any number of components is alternating. -/
theorem isAlternating_unlink (n : ℕ) : (Knot.unlink n).IsAlternating :=
  Diagram.PD.exists_isDiagramOf_unlink_isAlternating n

/-- **The torus knot `T(5, 3)` is not alternating.**  No knot of `ℝ³` whose image in the 3-sphere
is isotopic to the torus knot `T(5, 3)` is alternating: two coefficients of the Jones polynomial
of an alternating knot whose exponents of `t` differ by an even number do not have opposite signs
(Thistlethwaite), while the Jones polynomial of this knot is `t ^ 4 + t ^ 6 - t ^ 10`. -/
theorem not_isAlternating_of_isotopicB_torusKnot_five_three
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : (Knot.torusKnot 5 3 (by decide)).IsotopicB K.toSphere) : ¬ K.IsAlternating := by
  rintro ⟨P, o, hd, ha⟩
  exact Diagram.PD.IsDiagramOfSphere.not_isAlternating_torusKnot_five_three ⟨K, hK, hd⟩ ha

/-- There is a knot of `ℝ³` whose image in the 3-sphere is isotopic to the torus knot `T(5, 3)`,
a closed braid of the word `(σ₁ σ₂) ^ 5` on three strands, and it is not alternating. -/
theorem exists_isotopicB_torusKnot_five_three_not_isAlternating :
    ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (Knot.torusKnot 5 3 (by decide)).IsotopicB K.toSphere ∧ ¬ K.IsAlternating := by
  obtain ⟨K, hK, -⟩ := Knot.isDiagramOfSphere_closureDiagram_torusKnot (p := 5) (q := 3)
    (by norm_num) (by norm_num) (by decide)
  exact ⟨K, hK, not_isAlternating_of_isotopicB_torusKnot_five_three K hK⟩

/-- An alternating knot also has diagrams which are not alternating: the unknot has a diagram
with two crossings along which the curve passes twice under in succession.  So being alternating
asks for one alternating diagram, not for all diagrams to be alternating. -/
theorem exists_not_isAlternating_diagram_unknot :
    Knot.unknot.IsAlternating ∧
      ∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOf o Knot.unknot ∧ ¬ P.IsAlternating :=
  ⟨isAlternating_unknot, Diagram.PD.exists_isDiagramOf_unknot_not_isAlternating⟩

/-! ### Properties -/

/-- A link with a diagram along whose arcs an overcrossing end is always joined to an
undercrossing end is alternating. -/
theorem isAlternating_of_isDiagramOf {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (P : Diagram.PD)
    (o : P.Orientation) (h : P.IsDiagramOf o L)
    (ha : ∀ d : P.Dart, P.isOver (P.edge d) = !P.isOver d) : L.IsAlternating :=
  ⟨P, o, h, ha⟩

/-- Being alternating is a property of the isotopy class of a link. -/
theorem isAlternating_of_isotopic {n : ℕ}
    (L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (h : L.IsotopicB L') : L.IsAlternating ↔ L'.IsAlternating := by
  constructor
  · rintro ⟨P, o, hd, ha⟩
    exact ⟨P, o, hd.of_isotopic h, ha⟩
  · rintro ⟨P, o, hd, ha⟩
    exact ⟨P, o, hd.of_isotopic h.symm, ha⟩

/-- Reversing all the components of a link does not change whether it is alternating.  For a
knot this says that being alternating does not depend on the direction of the knot. -/
theorem isAlternating_reverse {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    L.reverse.IsAlternating ↔ L.IsAlternating := by
  have key : ∀ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      K.IsAlternating → K.reverse.IsAlternating := by
    rintro K ⟨P, o, hd, ha⟩
    obtain ⟨o', ho'⟩ := o.exists_reverse
    exact ⟨P, o', hd.reverse ho', ha⟩
  constructor
  · intro h
    have h' := key _ h
    rwa [Link.reverse_reverse] at h'
  · exact key L

/-- The mirror image of an alternating link is alternating: the mirror image of an alternating
diagram is an alternating diagram of the mirror image. -/
theorem isAlternating_mirror {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (h : L.IsAlternating) : L.mirror.IsAlternating := by
  obtain ⟨P, o, hd, ha⟩ := h
  exact ⟨P.mirror, _, hd.mirror, ha.mirror⟩

/-- For a knot, the source's case: a knot is alternating exactly when some code which, with one
of its directions, is a diagram of the knot is alternating. -/
theorem isAlternating_knot_iff
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.IsAlternating ↔ ∃ P : Diagram.PD, (∃ o : P.Orientation, P.IsDiagramOf o K) ∧
      ∀ d : P.Dart, P.isOver (P.edge d) = !P.isOver d := by
  constructor
  · rintro ⟨P, o, hd, ha⟩
    exact ⟨P, ⟨o, hd⟩, ha⟩
  · rintro ⟨P, ⟨o, hd⟩, ha⟩
    exact ⟨P, o, hd, ha⟩

/-- **The signs of the Jones polynomial of an alternating knot** (Thistlethwaite).  Two
coefficients of the Jones polynomial of an alternating knot, computed from any diagram of the
knot, whose exponents in the variable `T = t ^ (1 / 2)` differ by a multiple of `4` do not have
opposite signs.  The diagram need not be alternating, the Jones polynomial being the same for all
diagrams of the knot. -/
theorem coeff_jones_mul_nonneg_of_isAlternating
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (hK : K.IsAlternating)
    (P : Diagram.PD) (o : P.Orientation) (h : P.IsDiagramOf o K) {a b : ℤ} (hab : 4 ∣ b - a) :
    0 ≤ (LinkPoly.jones P o).coeff a * (LinkPoly.jones P o).coeff b := by
  obtain ⟨P', o', h', ha⟩ := hK
  rw [LinkPoly.jones_eq_of_isDiagramOf h h']
  exact h'.toSphere.coeff_jones_mul_nonneg_of_isAlternating ha hab

end AlternatingSanity

end Knot
