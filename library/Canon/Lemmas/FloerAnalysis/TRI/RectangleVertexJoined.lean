/-
Chart families along a rectangle and a disc, joined at a vertex at one of the two infinite ends.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedPieces
import Canon.Lemmas.FloerAnalysis.TRI.GluedTriangleChart
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartData

/-!
# A rectangle and a disc joined at a vertex

A disc can break off a rectangle at the upper end of its strip, where it follows the rectangle, or
at the lower end, where it precedes it.  A Boolean says which of the two pieces is the rectangle.
Joined chart families have one radius and one time and are the same near the common vertex; the
glued functions are read in the frame of the rectangle, whose two punctures stay at the heights
`0` and `h`.

## Main definitions

* `FloerAnalysis.glueVertex`, `FloerAnalysis.glueVertexSet`: gluing in the frame of the rectangle.
* `FloerAnalysis.IsJoinedRectangleVertex`: the hypotheses on two joined chart families.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace FloerAnalysis

open GLUB (AgreeBeyond glueTime glueSet)

variable {Z Y : Type*}

/-- The two functions glued at the time `T`, read in the frame of the piece `j`. -/
def glueVertex (j : Bool) (T : ℝ) (f : Bool → (ℝ × ℝ) × Z → Y) (q : (ℝ × ℝ) × Z) : Y :=
  glueTime T (f false) (f true) (q.1 + (0, -GLUA.pieceShift T j), q.2)

/-- The two sets glued at the time `T`, read in the frame of the piece `j`. -/
def glueVertexSet (j : Bool) (T R : ℝ) (S : Bool → Set ((ℝ × ℝ) × Z)) : Set ((ℝ × ℝ) × Z) :=
  (fun q => (q.1 + (0, -GLUA.pieceShift T j), q.2)) ⁻¹' glueSet T R (S false) (S true)

/-- With the rectangle first this is gluing at the top. -/
theorem glueVertex_false (T : ℝ) (f : Bool → (ℝ × ℝ) × Z → Y) :
    glueVertex false T f = glueTop T (f false) (f true) := by
  funext q
  simp [glueVertex, glueTop, GLUA.pieceShift]

/-- With the rectangle first the glued set is that of gluing at the top. -/
theorem glueVertexSet_false (T R : ℝ) (S : Bool → Set ((ℝ × ℝ) × Z)) :
    glueVertexSet false T R S = glueTopSet T R (S false) (S true) := by
  simp [glueVertexSet, glueTopSet, GLUA.pieceShift]

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- A chart family along a rectangle, the piece `j`, and one along a disc are joined at the vertex
between them: `v` for `j = false`, when the disc runs from `v` to `w`, and `x` for `j = true`,
when it runs from `w` to `x`.  Both have radius `ρ` and time `R` and agree beyond that time. -/
structure IsJoinedRectangleVertex (j : Bool) (Ta Tb Tc Td : Set X) (h : ℝ) (x y z v w : X)
    (Φ : Bool → (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : Bool → (ℝ × ℝ) × X → Fin d → ℂ)
    (V : Bool → Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Bool → Set ((ℝ × ℝ) × X)) (ρ R : ℝ) :
    Prop where
  /-- The chart family along the rectangle. -/
  rectangle : IsRectangleChart Ta Tb Tc Td h x y z v (Φ j) (Ψ j) (V j) (W j) ρ R
  /-- The chart family along the disc. -/
  disc : TR.IsDiscChart Ta (bif j then Tb else Td) (bif j then w else v) (bif j then x else w)
    (Φ !j) (Ψ !j) (V !j) (W !j) ρ R
  /-- The families agree at the common vertex. -/
  agree : AgreeBeyond R (Φ false) (Φ true) (V false) (V true)

end FloerAnalysis
