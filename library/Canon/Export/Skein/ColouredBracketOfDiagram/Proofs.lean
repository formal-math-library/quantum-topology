/-
Proof that the coloured bracket of a blackboard diagram is the bracket of the threaded link.
-/
import Canon.Export.Skein.ColouredBracketOfDiagram.Statements
import Canon.Lemmas.Export.Skein.BlackboardBracket
import Canon.Lemmas.Export.Skein.ColouredLink
import Canon.Lemmas.Knot.FramedSelfLinking
import Canon.Lemmas.Skein.Bracket.Free

/-!
# Coloured brackets of diagrams

The proof of `Export.RepresentsFramed.exists_evalAt_coloredBracket_eq`.
-/

open scoped Manifold ContDiff
open Polynomial

noncomputable section

namespace Export

/-- The coloured bracket of a blackboard diagram is the bracket of the framed link threaded with
Chebyshev polynomials, and the linking numbers and framings of the link are read off the diagram.

Route: with the matching of components of the diagram as `κ`.
Linking numbers: `Export.linking_eq_of_isBlackboardDiagramOf`. Framings: the linking integral of
push-offs, `Export.linkingIntegral_pushoff_of_isBlackboardDiagramOf`. Brackets:
`Export.bracket_thread_of_isBlackboardDiagramOf`, through the cables of the horizontally framed
projection, and `Skein.SkeinModule.bracketEquiv` for the line through the empty link. -/
theorem RepresentsFramed.exists_evalAt_coloredBracket_eq_proved {R : Type*} [CommRing R] (A : Rˣ)
    {D : Diagram.PD} {o : D.Orientation} {n : ℕ}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (hD : ∃ e, D.IsBlackboardDiagramOf o L e) :
    ∃ κ : D.Component ≃ Fin n,
      (∀ x y, x ≠ y → D.linking o x y + D.linking o y x =
        2 * L.toLink.linkingNumber (κ x) (κ y)) ∧
      (∀ (x : D.Component) (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1),
        K.toFun 0 = L.toFun (κ x) → K.framing 0 = L.framing (κ x) →
          K.IsSelfLinkingNumber (D.linking o x x)) ∧
      ∀ (c : Fin n → ℤ) (w : ℝ) (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
        (B : Skein.FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))),
        0 < w →
        (∀ i p, b i p = L.toFun i (2 * Real.pi * p.1) +
          (w * p.2) • L.framing i (2 * Real.pi * p.1)) →
        IsBandParametrisation B b →
          colouredLink (Manifold.Orientation.euclidean 3) A (fun i => Chebyshev.S R (c i)) b =
            LaurentPolynomial.eval₂ (Int.castRingHom R) A
                (LinkPoly.multiBracket D fun x => Chebyshev.S (LaurentPolynomial ℤ) (c (κ x))) •
              Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ := by
  obtain ⟨e, he⟩ := hD
  refine ⟨e, fun x y hxy => ?_, fun x K hf hv => ?_, fun c w b B hw hb hB => ?_⟩
  · rw [linking_eq_of_isBlackboardDiagramOf he hxy, linking_eq_of_isBlackboardDiagramOf he hxy.symm,
      L.toLink.linkingNumber_symm (e y) (e x), two_mul]
  · obtain ⟨ε₁, hε₁, h1⟩ := linkingIntegral_pushoff_of_isBlackboardDiagramOf he x
    obtain ⟨k, ε₂, hε₂, h2⟩ := L.exists_int_forall_linkingIntegral_pushoff
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hle => ?_⟩
    obtain ⟨-, P, hP0, hP1⟩ := h2 ε hε (hle.trans (min_le_right _ _)) (e x)
    refine ⟨P, hP0.trans hf.symm, ?_, P.linkingNumber_eq_of_linkingIntegral_eq (by decide) ?_⟩
    · rw [hP1, hf, hv]
      rfl
    · rw [hP0, hP1]
      exact h1 ε hε (hle.trans (min_le_left _ _))
  · have hbL : b = L.bandOfWidth w := funext fun i => funext fun p => hb i p
    subst hbL
    rw [colouredLink_eq_threadFamily _ A _ hB.1]
    refine (Skein.SkeinModule.bracketEquiv A).injective ?_
    rw [map_smul, Skein.SkeinModule.bracketEquiv_mk, Skein.FramedLink.bracket_empty, smul_eq_mul,
      mul_one]
    exact bracket_thread_of_isBlackboardDiagramOf A he hw hB.1 c

end Export
