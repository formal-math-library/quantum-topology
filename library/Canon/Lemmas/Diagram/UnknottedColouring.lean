/-
A polygonal knot whose diagram has a Fox colouring modulo an odd number with more than one colour
is knotted.
-/
import Canon.Diagram.FoxColouring
import Canon.Diagram.Unknotted
import Canon.Lemmas.Diagram.PolygonColouring
import Canon.Lemmas.Diagram.PolygonComponents
import Canon.Lemmas.Diagram.PolygonFamilies
import Canon.Lemmas.FundamentalGroup.Commute
import Canon.Lemmas.Knot.ColouredCurveComplement
import Canon.Lemmas.Knot.PlaneCircleComplement

/-!
# Fox colourings obstruct unknotting

A Fox colouring modulo `N` of a link diagram colours the arcs of the diagram by `ℤ/N` so that at
every crossing the colours of the two undercrossing arcs add up to twice the colour of the
overcrossing arc.  If `N` is odd and a polygonal knot has a diagram with such a colouring that
uses more than one colour, the colours define a covering of the complement of the knot with `N`
sheets on which two meridians act by different reflections
(`Knot.ColouredCurve.exists_not_commute`).  The fundamental group of the complement is then not
commutative, while that of the complement of a round circle is.

* `Knot.ColouredCurve.not_ambientIsotopic_planeCircle`: a set parametrised by a curve coloured
  modulo an odd number with two colours is not ambient isotopic to the unit circle of the
  horizontal plane.
* `Diagram.PD.IsDiagramOfPolygons.not_ambientIsotopic_of_foxColouring`: a polygonal link whose
  diagram has a Fox colouring modulo an odd number with two colours is not ambient isotopic to a
  polygonal knot with the trivial diagram.
* `Diagram.PD.not_isUnknotted_of_foxColouring`: a diagram with a Fox colouring modulo an odd
  number with two colours is not unknotted.
-/

namespace Knot

/-- A subset of space that a curve coloured modulo an odd number with two colours parametrises is
not ambient isotopic to the unit circle of the horizontal plane: the fundamental group of the
complement of the circle is commutative, that of the complement of the curve is not. -/
theorem ColouredCurve.not_ambientIsotopic_planeCircle {N : ℕ} (hN : Odd N) (C : ColouredCurve N)
    (hc : ∃ t t', C.colF t ≠ C.colF t') {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : Set.range C.curve = spaceComplexReal '' K) : ¬ AmbientIsotopic K planeCircle := by
  rintro ⟨h, -, -, h1⟩
  obtain ⟨x₀, a, b, hab⟩ := C.exists_not_commute hN hc
  have hΦ : ∀ z : ℂ × ℝ, z ∈ (Set.range C.curve)ᶜ ↔
      (spaceComplexReal.symm.trans (h 1)) z ∈ planeCircleᶜ := by
    intro z
    rw [Set.mem_compl_iff, Set.mem_compl_iff, hK, ← h1]
    apply not_congr
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, by simp⟩
    · rintro ⟨p, hp, e⟩
      refine ⟨p, hp, ?_⟩
      have e' : h 1 p = h 1 (spaceComplexReal.symm z) := e
      rw [(h 1).injective e', Homeomorph.apply_symm_apply]
  have hcomm := FundamentalGroup.mul_comm_of_homeomorph
    ((spaceComplexReal.symm.trans (h 1)).subtype hΦ) mul_comm_fundamentalGroup_compl_planeCircle x₀
  exact hab (FundamentalGroup.mul_comm_iff_homotopic.1 hcomm a b)

end Knot

namespace Diagram

variable {D D' : PD} {N k k' : ℕ} {m : Fin k → ℕ} {m' : Fin k' → ℕ}
  {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
  {v' : (j : Fin k') → Fin (m' j + 1) → EuclideanSpace ℝ (Fin 3)}

/-- A polygonal link whose diagram has a Fox colouring modulo an odd number with more than one
colour is not ambient isotopic to a polygonal knot with the trivial diagram. -/
theorem PD.IsDiagramOfPolygons.not_ambientIsotopic_of_foxColouring (hN : Odd N)
    (h : D.IsDiagramOfPolygons v)
    (c : D.FoxColouring N) (hc : ∃ d d', c.dart d ≠ c.dart d') (h' : D'.IsDiagramOfPolygons v')
    (h0 : D'.numCrossings = 0) (h1 : D'.loops = 1) :
    ¬ Knot.AmbientIsotopic (polygonCarrier v) (polygonCarrier v') := by
  intro hiso
  obtain rfl : k = 1 := h.eq_one_of_ambientIsotopic h' h0 h1 hiso
  obtain ⟨C, hC, hcol⟩ := h.exists_colouredCurve c hc
  exact C.not_ambientIsotopic_planeCircle hN hcol hC
    (hiso.trans (h'.ambientIsotopic_circle_of_trivial h0 h1))

/-- A link diagram with a Fox colouring modulo an odd number that uses more than one colour is
not unknotted. -/
theorem PD.not_isUnknotted_of_foxColouring (hN : Odd N) (c : D.FoxColouring N)
    (hc : ∃ d d', c.dart d ≠ c.dart d') : ¬ D.IsUnknotted := by
  rintro ⟨k, m, v, k', m', v', D', h, h0, h1, h', hiso⟩
  exact h.not_ambientIsotopic_of_foxColouring hN c hc h' h0 h1 hiso

end Diagram
