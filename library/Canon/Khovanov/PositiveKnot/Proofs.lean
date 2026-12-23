import Canon.Khovanov.PositiveKnot.Statements
import Canon.Khovanov.SliceGenus.Proofs
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Khovanov.DiagramIndependence
import Canon.Lemmas.Knot.SeifertAlgorithm.Positive
import Canon.Lemmas.Knot.SeifertExistence
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.SeifertSlice
import Canon.Lemmas.Lee.Positive

/-!
# Rasmussen's invariant of a positive knot

Rasmussen's invariant of a positive knot: proof.
-/

open scoped Manifold

namespace KhovanovB

/-- **Rasmussen's invariant is sharp for positive knots.**  For a positive knot of the 3-sphere,
Rasmussen's invariant, read off any oriented diagram of the knot, is twice the slice genus, and
the slice genus is the genus.

Route: the source (Section 5.2) takes a positive diagram with `n` crossings whose oriented
resolution has `k` circles.  The canonical generator of the orientation lies in the lowest
homological grading of the complex, so it is the only cycle of its class and
`s(K) = n - k + 1` (`KhovanovB.rasmussenS_of_isPositive`; the invariant does not depend on the
diagram, `KhovanovB.rasmussenS_eq_of_isDiagramOfSphere`).  Seifert's algorithm gives a Seifert
surface of Euler characteristic `k - n`, that is, of genus `g` with `2 g = n - k + 1`
(`Knot.exists_isSeifertSurface_of_isPositive`), so `2 g(K) ≤ n - k + 1 = s(K)`
(`Knot.genus_le`, with `Knot.genus_eq_of_isotopic_sphere` and `Knot.genus_toSphere` to pass from
the knot to its representative in `ℝ³`).  By the slice genus bound `s(K) ≤ 2 g*(K)`
(`KhovanovB.abs_rasmussenS_le_two_mul_sliceGenus_proved`), and `g*(K) ≤ g(K)`
(`Knot.sliceGenus_le_genus`, a Seifert surface pushed into the ball, with
`Knot.exists_isSeifertSurface_sphere`), so all the inequalities are equalities. -/
theorem rasmussenS_eq_two_mul_genus_of_isPositive_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Knot.IsPositive K) (D : Diagram.PD) (o : D.Orientation)
    (hD : D.IsDiagramOfSphere o K) :
    rasmussenS D o = 2 * (Knot.sliceGenus K : ℤ) ∧
      2 * (Knot.sliceGenus K : ℤ) = 2 * (Knot.genus K : ℤ) := by
  obtain ⟨P, oP, hP, hpos⟩ := hK
  -- the invariant of the positive diagram
  have hs : rasmussenS D o = (P.numCrossings : ℤ) - (P.numCircles fun _ => false : ℕ) + 1 := by
    rw [rasmussenS_eq_of_isDiagramOfSphere hD hP]
    exact rasmussenS_of_isPositive oP hP.isPlanar hP.numComponents_eq hpos
  -- the Seifert surface of the positive diagram
  obtain ⟨L, F, g, hiso, hF, hg, hcount⟩ :=
    Knot.exists_isSeifertSurface_of_isPositive K P oP hP hpos
  have hgen : Knot.genus K ≤ g := by
    rw [Knot.genus_eq_of_isotopic_sphere hiso, Knot.genus_toSphere]
    exact Knot.genus_le hF hg
  have hsl : Knot.sliceGenus K ≤ Knot.genus K :=
    Knot.sliceGenus_le_genus (Knot.exists_isSeifertSurface_sphere K)
  have hb := (le_abs_self _).trans (abs_rasmussenS_le_two_mul_sliceGenus_proved K D o hD)
  have hcount' : (2 * g : ℤ) + (P.numCircles fun _ => false : ℕ) = P.numCrossings + 1 := by
    exact_mod_cast hcount
  have h1 : (Knot.genus K : ℤ) ≤ g := by exact_mod_cast hgen
  have h2 : (Knot.sliceGenus K : ℤ) ≤ Knot.genus K := by exact_mod_cast hsl
  constructor <;> linarith

end KhovanovB
