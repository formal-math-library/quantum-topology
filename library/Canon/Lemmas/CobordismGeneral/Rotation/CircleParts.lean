import Canon.Lemmas.CobordismGeneral.Rotation.ArcOperations
import Canon.Lemmas.CobordismGeneral.Rotation.CircleFaces
import Canon.Lemmas.CobordismGeneral.Rotation.KinkHalves
import Canon.Lemmas.CobordismGeneral.Rotation.Levels
import Canon.Lemmas.CobordismGeneral.Rotation.TurnLoop

/-!
# The two halves of the cut circle

Over the two upper intervals the cut circle is one arc, the one of the parameters in
`(-π/2, 3π/2)`, and over the two lower ones that of the parameters in `(π/2, 5π/2)`. Two arcs of
the circle whose parameters differ by a whole turn have the same graph.

## Main results

* `CobordismGeneral.Rotation.cutCircle_upper`, `cutCircle_lower`: the two halves as tuples of
  one arc.
* `CobordismGeneral.Rotation.ArcFamily.graph_eq_of_circle`: periodicity of the arcs of the circle.
* `CobordismGeneral.Rotation.cutCircle_upperFold`, `cutCircle_lowerFold`, `band_outer_graph`: at the
  weight one the folds of the kink are the halves of the circle and its outer bands coincide.
-/

open CategoryTheory Bundle HigherBord

open scoped Topology

noncomputable section

namespace CobordismGeneral.Rotation

/-- The box over the two upper intervals lies above `-1/4`. -/
theorem cutIntervals_upper_pos (n l : ℕ) {t : Fin (n + 2) → ℝ} {s : ExtSimplex l}
    (h : (t, s) ∈ boxFamily fun i => (cutIntervals n l i).reindex (pairFace n 0 i)) :
    -(1 / 4) < t 0 :=
  lt_of_le_of_lt (show -(1 / 4 : ℝ) ≤ -1 / 16 by norm_num) (h 0).1

/-- The box over the two lower intervals lies below `1/4`. -/
theorem cutIntervals_lower_pos (n l : ℕ) {t : Fin (n + 2) → ℝ} {s : ExtSimplex l}
    (h : (t, s) ∈ boxFamily fun i => (cutIntervals n l i).reindex (pairFace n 2 i)) :
    t 0 < 1 / 4 :=
  lt_of_lt_of_le (h 0).2 (show (1 / 16 : ℝ) ≤ 1 / 4 by norm_num)

variable {n : ℕ}

/-- **The upper half of the cut circle is one arc**: the one of the parameters in
`(-π/2, 3π/2)`. -/
theorem cutCircle_upper
    (A : ArcFamily (fun i => (cutIntervals n 0 i).reindex (pairFace n 0 i)) 2)
    (hwin : A.window = Set.Ioo (-(Real.pi / 2)) (3 * Real.pi / 2))
    (hpos : ∀ a (s : ExtSimplex 0), A.pos (a, s.1) = ![-(Real.cos a / 4), 0])
    (hheight : ∀ a (s : ExtSimplex 0), A.height (a, s.1) = Real.sin a / 4)
    (hangle : ∀ a ∈ A.window, ∀ s, planeRotation n (A.angle (a, s)) = planeRotation n (-a)) :
    (cutCircle n).reindex (pairFace n 0) =
      ArcFamily.tuple (fun _ : Fin 1 => A) (ArcFamily.areDisjoint_of_subsingleton _) := by
  refine cutCircle_reindex_eq_tuple n _ A (A.graph_eq_circleGraph (θ := -(Real.pi / 2)) ?_
    hpos hheight hangle fun t s h he => ?_) _
  · rw [hwin]
    ring_nf
  · rw [Real.sin_neg, Real.sin_pi_div_two] at he
    linarith [cutIntervals_upper_pos n 0 h]

/-- **The lower half of the cut circle is one arc**: the one of the parameters in
`(π/2, 5π/2)`. -/
theorem cutCircle_lower
    (A : ArcFamily (fun i => (cutIntervals n 0 i).reindex (pairFace n 2 i)) 2)
    (hwin : A.window = Set.Ioo (Real.pi / 2) (5 * Real.pi / 2))
    (hpos : ∀ a (s : ExtSimplex 0), A.pos (a, s.1) = ![-(Real.cos a / 4), 0])
    (hheight : ∀ a (s : ExtSimplex 0), A.height (a, s.1) = Real.sin a / 4)
    (hangle : ∀ a ∈ A.window, ∀ s, planeRotation n (A.angle (a, s)) = planeRotation n (-a)) :
    (cutCircle n).reindex (pairFace n 2) =
      ArcFamily.tuple (fun _ : Fin 1 => A) (ArcFamily.areDisjoint_of_subsingleton _) := by
  refine cutCircle_reindex_eq_tuple n _ A (A.graph_eq_circleGraph (θ := Real.pi / 2) ?_
    hpos hheight hangle fun t s h he => ?_) _
  · rw [hwin]
    ring_nf
  · rw [Real.sin_pi_div_two] at he
    linarith [cutIntervals_lower_pos n 0 h]

/-- **Periodicity of the circle.** Arcs of the circle whose parameters differ by a whole turn have
the same graph. -/
theorem ArcFamily.graph_eq_of_circle {l : ℕ} {k : Fin (n + 2) → ℕ}
    {I : ∀ i, IntSimplex (k i) l} (A B : ArcFamily I 2)
    (hw : ∀ a, a ∈ A.window ↔ a + 2 * Real.pi ∈ B.window)
    (hAp : ∀ a (s : ExtSimplex l), A.pos (a, s.1) = ![-(Real.cos a / 4), 0])
    (hBp : ∀ a (s : ExtSimplex l), B.pos (a, s.1) = ![-(Real.cos a / 4), 0])
    (hAh : ∀ a (s : ExtSimplex l), A.height (a, s.1) = Real.sin a / 4)
    (hBh : ∀ a (s : ExtSimplex l), B.height (a, s.1) = Real.sin a / 4)
    (hAθ : ∀ a ∈ A.window, ∀ s, planeRotation n (A.angle (a, s)) = planeRotation n (-a))
    (hBθ : ∀ a ∈ B.window, ∀ s, planeRotation n (B.angle (a, s)) = planeRotation n (-a)) :
    A.graph = B.graph := by
  refine ArcFamily.graph_eq_of_translation (2 * Real.pi) (fun a _ _ => hw a)
    fun a ha hc s => ⟨Filter.Eventually.of_forall fun b => ?_,
      Filter.Eventually.of_forall fun b => ?_, ?_⟩
  · simp only [hAp, hBp, Real.cos_add_two_pi]
  · simp only [hAh, hBh, Real.sin_add_two_pi]
  · rw [hAθ a ha s, hBθ _ hc s, ← planeRotation_add_two_pi n (-(a + 2 * Real.pi))]
    ring_nf

/-- At the weight one the folding family runs round the circle with the frame turning at unit
speed. -/
theorem fold_eq_circle {l : ℕ} {w : FoldWeight l} (hw : ∀ s : ExtSimplex l, w.toFun s.1 = 1)
    (a : ℝ) (s : ExtSimplex l) :
    foldPos w (a, s.1) = ![-(Real.cos a / 4), 0] ∧ foldHeight w (a, s.1) = Real.sin a / 4 ∧
      foldAngle w (a, s) = -a := by
  simp [foldPos, arcPos, foldHeight, foldAngle, arcAngle, hw s, kinkMix]

/-- At the weight one the upper fold is the upper half of the cut circle. -/
theorem cutCircle_upperFold {w : FoldWeight 0} (hw : ∀ s : ExtSimplex 0, w.toFun s.1 = 1) :
    (cutCircle n).reindex (pairFace n 0) =
      ArcFamily.tuple (fun _ : Fin 1 => upperFold n w)
        (ArcFamily.areDisjoint_of_subsingleton _) :=
  cutCircle_upper (upperFold n w) rfl (fun a s => (fold_eq_circle hw a s).1)
    (fun a s => (fold_eq_circle hw a s).2.1)
    fun a _ s => congrArg (planeRotation n) (fold_eq_circle hw a s).2.2

/-- At the weight one the lower fold is the lower half of the cut circle. -/
theorem cutCircle_lowerFold {w : FoldWeight 0} (hw : ∀ s : ExtSimplex 0, w.toFun s.1 = 1) :
    (cutCircle n).reindex (pairFace n 2) =
      ArcFamily.tuple (fun _ : Fin 1 => lowerFold n w)
        (ArcFamily.areDisjoint_of_subsingleton _) :=
  cutCircle_lower (lowerFold n w) rfl (fun a s => (fold_eq_circle hw a s).1)
    (fun a s => (fold_eq_circle hw a s).2.1)
    fun a _ s => congrArg (planeRotation n) (fold_eq_circle hw a s).2.2

/-- At the weight one the two outer bands are the same band of the circle. -/
theorem band_outer_graph {l : ℕ} {w : FoldWeight l} (hw : ∀ s : ExtSimplex l, w.toFun s.1 = 1) :
    (band n w 0).graph = (band n w 2).graph :=
  ArcFamily.graph_eq_of_circle _ _
    (fun a => by
      show a ∈ Set.Ioo _ _ ↔ a + 2 * Real.pi ∈ Set.Ioo _ _
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith)
    (fun a s => (fold_eq_circle hw a s).1) (fun a s => (fold_eq_circle hw a s).1)
    (fun a s => (fold_eq_circle hw a s).2.1) (fun a s => (fold_eq_circle hw a s).2.1)
    (fun a _ s => congrArg (planeRotation n) (fold_eq_circle hw a s).2.2)
    fun a _ s => congrArg (planeRotation n) (fold_eq_circle hw a s).2.2

end CobordismGeneral.Rotation

end
