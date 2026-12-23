/-
The bracket of a framed link threaded with Chebyshev polynomials, from a blackboard diagram.
-/
import Canon.Diagram.BlackboardDiagram
import Canon.Lemmas.Diagram.BlackboardLift
import Canon.Lemmas.Diagram.BlackboardWrithe
import Canon.Lemmas.Diagram.MarkingLinking
import Canon.Lemmas.LinkPoly.MultiBracket
import Canon.Lemmas.Skein.BlackboardCable
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Threaded brackets of blackboard framed links

A framed link of space which is isotopic, components kept, to a link with a horizontal
normal field has
as bracket, with Chebyshev polynomials threaded along bands of any admissible width, the value of
the coloured bracket of a code of the diagram of the second link.

## Main results

* `Export.bracket_thread_blackboard`: colours are arbitrary polynomials.
* `Export.bracket_thread_blackboard_chebyshev`: Chebyshev colours.
* `Export.bracket_thread_of_isBlackboardDiagramOf`: from a blackboard diagram of the link.
* `Export.linking_eq_of_isBlackboardDiagramOf`: the linking numbers read from such a diagram.
* `Export.linkingIntegral_pushoff_of_isBlackboardDiagramOf`: the framings read from it.
-/

open scoped Manifold ContDiff
open Diagram

noncomputable section

namespace Export

open Skein

variable {R : Type*} [CommRing R] {n : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram n}
  {comp : P.Dart → Fin n} {par : P.Dart → ℝ}
  {K L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n}

/-- The threaded bracket of a framed link isotopic to one with a horizontal normal field
is the
multi-bracket of a code of the diagram of the latter. -/
theorem bracket_thread_blackboard (A : Rˣ) (hK : ∀ i t, K.framing i t 2 = 0 ∧
    inner ℝ (K.framing i t) (deriv (K.toFun i) t) = 0)
    (hP : P.IsMarking o D comp par) {e : P.Component ≃ Fin n}
    (he : ∀ d, e (P.componentOf d) = comp d) (hD : D.IsProjectionOf K.toLink)
    (hKL : K.IsotopicB L) {w : ℝ} (hw : 0 < w)
    (hb : IsBandFamily (𝓡 3) (L.bandOfWidth w)) (q : Fin n → Polynomial R) :
    SkeinModule.bracket A (threadFamily (Manifold.Orientation.euclidean 3) A q
        (L.bandOfWidth w)) =
      LinkPoly.multiBracketAt A P fun c => q (e c) := by
  have h1 : L.IsotopicB (horizontalFramed K.toLink hD.deriv_horizontal) :=
    hKL.symm.trans (hD.isotopic_horizontalFramed hK)
  obtain ⟨ε, hε, hfam⟩ :=
    (horizontalFramed K.toLink hD.deriv_horizontal).exists_pos_isBandFamily
  rw [h1.thread_bandOfWidth_eq _ A hw hε hb (hfam ε hε le_rfl),
    bracket_thread_horizontalFramed A hP he hD q hε (hfam ε hε le_rfl)]

/-- With Chebyshev colours it is the value at `A` of the coloured bracket of the code. -/
theorem bracket_thread_blackboard_chebyshev (A : Rˣ)
    (hK : ∀ i t, K.framing i t 2 = 0 ∧ inner ℝ (K.framing i t) (deriv (K.toFun i) t) = 0)
    (hP : P.IsMarking o D comp par) {e : P.Component ≃ Fin n}
    (he : ∀ d, e (P.componentOf d) = comp d) (hD : D.IsProjectionOf K.toLink)
    (hKL : K.IsotopicB L) {w : ℝ} (hw : 0 < w)
    (hb : IsBandFamily (𝓡 3) (L.bandOfWidth w)) (c : Fin n → ℤ) :
    SkeinModule.bracket A (threadFamily (Manifold.Orientation.euclidean 3) A
        (fun i => Polynomial.Chebyshev.S R (c i)) (L.bandOfWidth w)) =
      LaurentPolynomial.eval₂ (Int.castRingHom R) A
        (LinkPoly.multiBracket P fun a => Polynomial.Chebyshev.S _ (c (e a))) := by
  rw [bracket_thread_blackboard A hK hP he hD hKL hw hb, LinkPoly.eval₂_multiBracket]
  simp only [Polynomial.Chebyshev.map_S]

/-- The threaded bracket of a framed link of which an oriented code is a blackboard diagram is,
with Chebyshev colours, the value of the coloured bracket of the code. -/
theorem bracket_thread_of_isBlackboardDiagramOf (A : Rˣ) {e : P.Component ≃ Fin n}
    (h : P.IsBlackboardDiagramOf o L e) {w : ℝ} (hw : 0 < w)
    (hb : IsBandFamily (𝓡 3) (L.bandOfWidth w)) (c : Fin n → ℤ) :
    SkeinModule.bracket A (threadFamily (Manifold.Orientation.euclidean 3) A
        (fun i => Polynomial.Chebyshev.S R (c i)) (L.bandOfWidth w)) =
      LaurentPolynomial.eval₂ (Int.castRingHom R) A
        (LinkPoly.multiBracket P fun a => Polynomial.Chebyshev.S _ (c (e a))) := by
  obtain ⟨K, D, comp, par, hLK, ⟨hD, hK⟩, hP, he⟩ := h
  exact bracket_thread_blackboard_chebyshev A hK hP he hD hLK.symm hw hb c

/-- The linking number of two components read from a blackboard diagram of a framed link is that
of the components of the link. -/
theorem linking_eq_of_isBlackboardDiagramOf {e : P.Component ≃ Fin n}
    (h : P.IsBlackboardDiagramOf o L e) {a b : P.Component} (hab : a ≠ b) :
    P.linking o a b = L.toLink.linkingNumber (e a) (e b) := by
  obtain ⟨K, D, comp, par, hLK, ⟨hD, -⟩, hP, he⟩ := h
  rw [hLK.toLink.linkingNumber_eq]
  exact hP.linking_eq hD e he hab

/-- The writhe of a component in a blackboard diagram of a framed link is the self-linking number
of the component of the link: the linking integral with its small push-off is `4π` times it. -/
theorem linkingIntegral_pushoff_of_isBlackboardDiagramOf {e : P.Component ≃ Fin n}
    (h : P.IsBlackboardDiagramOf o L e) (a : P.Component) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      Knot.linkingIntegral (L.toFun (e a)) (L.pushoff (e a) ε) =
        4 * Real.pi * ((P.linking o a a : ℤ) : ℝ) := by
  obtain ⟨K, D, comp, par, hLK, ⟨hD, hK⟩, hP, he⟩ := h
  obtain ⟨ε₁, hε₁, h1⟩ := hD.exists_pos_linkingIntegral_pushoff_eq hK (e a)
  obtain ⟨ε₂, hε₂, h2⟩ := hLK.exists_pos_forall_linkingIntegral_pushoff_eq
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hle => ?_⟩
  rw [h2 ε hε (hle.trans (min_le_right _ _)), h1 ε hε (hle.trans (min_le_left _ _)),
    ← hP.linking_symm_self e he (e a), e.symm_apply_apply]

end Export
