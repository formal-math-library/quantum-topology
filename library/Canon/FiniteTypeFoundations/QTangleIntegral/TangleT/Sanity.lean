import Canon.FiniteTypeFoundations.QTangleIntegral.TangleT
import Canon.FiniteTypeFoundations.LMOFunctor.Normalization.Sanity
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Examples
import Canon.Lemmas.FiniteTypeFoundations.QTangle.LowDegree
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClaspGaussian
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.ClaspRow

/-!
# Tests for the clasp `T₁`

Its words, the ends of its two arcs with their directions, its two crossings, which join the two
arcs and are negative, the linking number `-1` of the two arcs, also as the term of degree one of
the Kontsevich integral, and the minimum on the top arc and maximum on the bottom arc.  The series
`χ⁻¹ Z(T₁^ν)` is Gaussian with strut coefficient `-1`, and minus the inverse of that linking matrix
has `+1`, the coefficient of the strut left after formal Gaussian integration.  The diagram
presents the tangle of one clasp, and rows of copies of it present the tangles `T_g`.
-/

namespace FiniteTypeFoundations.TangleTSanity

open QTangleDecomposition CompositeKernel

/-- The word on both lines is `(+-)`. -/
theorem tangleT_words :
    tangleT.top = .of false * .of true ∧ tangleT.bottom = .of false * .of true ∧
      tangleT.levels.length = 8 :=
  ⟨rfl, rfl, rfl⟩

/-- The top arc leads from the left point of the top line to the right one, the bottom arc from
the right point of the bottom line to the left one. -/
theorem tangleT_ends :
    (tangleT.walk 0).head? = some (0, 0) ∧ (tangleT.walk 0).getLast? = some (0, 1) ∧
      (tangleT.walk 1).head? = some (8, 1) ∧ (tangleT.walk 1).getLast? = some (8, 0) := by
  decide

/-- **The two crossings are between the two arcs and are negative**: the strand from the bottom
left to the top right is over and the two strands have opposite directions. -/
theorem tangleT_crossings :
    (QTangle.rows tangleT.levels).filter (fun r => Diagram.Elementary.crossPos ∈ r ∨
        Diagram.Elementary.crossNeg ∈ r) = [[.id, .crossPos, .id], [.id, .crossPos, .id]] ∧
      ((3, 1) ∈ tangleT.walk 0 ↔ (3, 2) ∈ tangleT.walk 1) ∧
      ((4, 1) ∈ tangleT.walk 0 ↔ (4, 2) ∈ tangleT.walk 1) ∧
      tangleT.isUp (3, 1) ≠ tangleT.isUp (3, 2) ∧ tangleT.isUp (4, 1) ≠ tangleT.isUp (4, 2) := by
  decide

/-- The sum of the signs of the crossings between the components `x` and `y`: a crossing at which
the strand from the bottom left is over has the sign `1` when the two strands point to the same
side and `-1` otherwise. -/
def mutualSigns {X : Type} [DecidableEq X] (D : QTangleDecomposition X) (x y : X) : ℤ :=
  ((List.finRange D.levels.length).map fun j : Fin D.levels.length =>
    match D.levels[j].shape with
    | .crossing pos _ i =>
      let a := ((j : ℕ), i)
      let b := ((j : ℕ), i + 1)
      if (a ∈ D.walk x ∧ b ∈ D.walk y) ∨ (a ∈ D.walk y ∧ b ∈ D.walk x) then
        (if D.isUp a = D.isUp b then 1 else -1) * (if pos then 1 else -1)
      else 0
    | _ => 0).sum

/-- The signs are the usual ones on one crossing. -/
theorem mutualSigns_crossing :
    mutualSigns (QTangleExamples.crossingDown true) 0 1 = 1 ∧
      mutualSigns (QTangleExamples.crossingDown false) 0 1 = -1 ∧
      mutualSigns QTangleExamples.crossingMixed 0 1 = -1 := by
  decide

/-- **The two arcs have linking number `-1`**, half the sum of the signs of their crossings. -/
theorem tangleT_linking : mutualSigns tangleT 0 1 = 2 * (-1) := by decide

/-- **The Kontsevich integral of `T₁` has, in degree one, minus the chord between the arcs**, as
their linking number is `-1`. -/
theorem tangleT_degree_one {R : Type*} [CommRing R] [Algebra ℚ R]
    (Φ : StrandChord.CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (StrandChord.ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (h1 : GradedCompletion.component (StrandChord.ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0) :
    GradedCompletion.component (StrandChord.ChordAlgebra.degreePart R (Fin 2)) 1
        (tangleT.compositeValue Φ) =
      -StrandChord.ChordAlgebra.of R (Fin 2) (StrandChord.Diagram.chord 0 1) :=
  component_one_tangleT Φ h0 h1

/-- The linking matrix of the two arcs, with `0` on the diagonal. -/
def linkingMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun x y => if x = y then 0 else mutualSigns tangleT x y / 2

/-- **The signs `-1` and `+1`**: the linking matrix has `-1` off the diagonal and minus its inverse
`+1`, so the Gaussian integral of the clasp leaves the strut with the coefficient `+1`. -/
theorem tangleT_linkingMatrix :
    linkingMatrix = !![0, -1; -1, 0] ∧
      linkingMatrix * -!![0, 1; 1, 0] = (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  have h : linkingMatrix = !![0, -1; -1, 0] := by decide
  exact ⟨h, by rw [h]; decide⟩

/-- **`χ⁻¹ Z(T₁^ν)` is Gaussian with the matrix of linking numbers**, so with minus the strut
between the arcs. -/
theorem tangleT_gaussian {Φ : StrandChord.CompletedChordAlgebra ℚ (Fin 3)}
    (hA : StrandChord.IsAssociator ℚ Φ) (hG : StrandChord.IsGroupLike Φ) :
    TKernel.claspMatrix = linkingMatrix.map (Int.cast : ℤ → ℚ) ∧
      IsGaussianAlong TKernel.claspMatrix (claspSeries Φ) := by
  refine ⟨?_, TKernel.isGaussianAlong_claspSeries hA hG⟩
  rw [tangleT_linkingMatrix.1]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [TKernel.claspMatrix]

/-- **The linking number `-1` gives the source's `T(x₊, x₋) = [x₋ — x₊] ⊔ ⋯`**: the clasp has
minus the strut between `y₋` and `y₊`, and the series `T_1` made from it has, after the formal
Gaussian integral, plus the strut between `1⁻` and `1⁺`, the identity of `1`. -/
theorem tangleT_strut_after_integration {Φ : StrandChord.CompletedChordAlgebra ℚ (Fin 3)}
    (hA : StrandChord.IsAssociator ℚ Φ) (hG : StrandChord.IsGroupLike Φ) :
    IsGaussianAlong (linkingMatrix.map (Int.cast : ℤ → ℚ)) (claspSeries Φ) ∧
      JacobiSeries.sPart ℚ _ (tGenus Φ 1) = (TsA.id ℚ 1).1 :=
  ⟨(tangleT_gaussian hA hG).1 ▸ (tangleT_gaussian hA hG).2,
    NormalizationSanity.sPart_tGenus hA hG 1⟩

/-- **The diagram presents the clasp, and rows of it present the rows of clasps**: the tangles
`T_g` with the words of bullets on both lines. -/
theorem tangleT_rows {g : ℕ} {D : QTangleDecomposition (ArcIndex g g)} {x : NonAssocWord Unit}
    (h : IsClaspRow D x) :
    (∃ S : FramedTangleB (g + g) 0, IsClaspTangle S ∧ D.Presents (claspComponents g) S) ∧
      IsClaspRow (g := 1)
        (tangleT.renamed ((Equiv.prodUnique (Fin 2) (Fin 1)).symm.trans (claspArc 1))) (.of ()) :=
  ⟨let ⟨S, _, hS⟩ := exists_isClaspTangle g; ⟨S, hS, h.presents.2.2 S hS⟩, .single⟩

/-- The top arc has the minimum and the bottom arc the maximum. -/
theorem tangleT_numMinima : tangleT.numMinima 0 = 1 ∧ tangleT.numMinima 1 = 0 := by decide

end FiniteTypeFoundations.TangleTSanity
