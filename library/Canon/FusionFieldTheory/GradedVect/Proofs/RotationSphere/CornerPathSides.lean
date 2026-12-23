/-
The squares lowering the corner of a cancelling pair have empty bottom and sides.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.CornerPath

/-!
# The sides of the squares lowering a corner

Over the two intervals of the first time the standard cubic lies above the square of the corner,
and everywhere over the square above its lower interval of the last time. So the squares of the
path which lowers the corner to a minimum have no point on their bottom and on their sides.

## Main results

* `CobordismLow.Sites.PairData.total_cornerPath_eq_empty`: the empty faces.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.Framed
open CobordismLow.Local (Index unitIndex vertexMap corep)

noncomputable section

namespace CobordismLow.Sites.PairData

variable {P : Type} [TopologicalSpace P] (A : PairData P 1) (p : P)

/-- **The bottom and the sides of the squares have no point.** -/
theorem total_cornerPath_eq_empty {d : Index 2} {l : SimplexCategoryᵒᵖ}
    (y : ((corep (Index.mk 1 unitIndex) ⋙ tensorRight (Δ[1] : SSet.{0})).obj d).obj l)
    (hy : (∀ j, vertexMap (d := d) (y.1 : Index.mk 1 unitIndex ⟶ d) 1 j = (0 : Fin 2)) ∨
      ∃ i : Fin 2, ∀ j, vertexMap (d := d) (y.1 : Index.mk 1 unitIndex ⟶ d) 0 j = i) :
    ((((A.cornerPath p).app d).app l y :
      StructuredFamily (fieldStructure labelType) _ _ _)).family.total = ∅ := by
  set z : Index.mk 1 unitIndex ⟶ d := y.1
  set g := intervalReading.read (L := l) y.2
  have hP := (A.isFoldModel_corner p z).isPatchOf (A.cornerLabelAt p).continuous.continuousOn g
    (a := l.unop)
  refine eq_empty_of_forall_notMem fun q hq ↦ ?_
  have hmem : q ∈ univ ∩ ((A.isFoldModel_corner p z).labelled
      (A.cornerLabelAt p).continuous.continuousOn g (a := l.unop)).family.total := ⟨mem_univ q, hq⟩
  rw [← hP.image_eq] at hmem
  obtain ⟨⟨u, s⟩, ⟨-, hu⟩, -⟩ := hmem
  have h0 : u 0 ∈ Ioo (cornerLo (g s) 0 (vertexMap z 0 0))
      (cornerHi (g s) 0 (vertexMap z 0 (Fin.last _))) := hu 0
  have h1 : pairProfile 0 (u 0) + 1 * u 1 ^ 2 ∈ Ioo (cornerLo (g s) 1 (vertexMap z 1 0))
      (cornerHi (g s) 1 (vertexMap z 1 (Fin.last _))) := hu 1
  have hsq := sq_nonneg (u 1)
  have := (g s).2.1
  rcases hy with hy | ⟨i, hy⟩
  · rw [hy 0, hy (Fin.last _)] at h1
    generalize vertexMap z 0 0 = a at h0
    generalize vertexMap z 0 (Fin.last _) = b at h0
    change Fin 2 at a b
    have hX : -5 / 8 < u 0 := by
      refine lt_of_le_of_lt ?_ h0.1
      fin_cases a <;> norm_num [cornerLo]
    have hlow : -1 ≤ pairProfile 0 (u 0) := by
      rw [pairProfile]
      nlinarith [mul_nonneg (sq_nonneg (u 0 - 1)) (show (0 : ℝ) ≤ u 0 + 2 by linarith)]
    have h1' : pairProfile 0 (u 0) + 1 * u 1 ^ 2 < -2 := h1.2
    linarith
  · rw [hy 0, hy (Fin.last _)] at h0
    generalize vertexMap z 1 (Fin.last _) = b at h1
    change Fin 2 at b
    fin_cases i
    · have := cornerHi_lt_pairProfile (X := u 0) (g s).2.1 b (le_of_lt h0.1) (le_of_lt h0.2)
      linarith [h1.2]
    · have h3 := pairProfile_right (t := 0) le_rfl (X := u 0) (le_of_lt h0.1)
      have h1' := h1.2
      fin_cases b <;> simp [cornerHi] at h1' <;> linarith

end CobordismLow.Sites.PairData
