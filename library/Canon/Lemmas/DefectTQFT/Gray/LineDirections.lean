/-
The directions of a line at the two ends of its arch.
-/
import Canon.DefectTQFT.Gray.Presentation
import Canon.Lemmas.DefectTQFT.Gray.BottomLines
import Canon.Lemmas.FurtherTheory.Gray.EndSigns
import Canon.Lemmas.FurtherNotions.BulkLines.Duals

/-!
# Lines keep their direction along an arch

The ball of an evaluation is bounded by a sphere whose bottom shows a 2-morphism beside its dagger.
A line alone in a bulk rises at one end of its arch and falls at the other, so no such ball is
bounded by the sphere on whose bottom the line is seen twice with the same direction.

## Main results

* `DefectTQFT.not_isBall_evMark_comp_self`.
-/

noncomputable section

open Set Topology

namespace DefectTQFT

universe u

open StratifiedComplex

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a : A.data.D3}

/-- Two copies of a line alone in a bulk are drawn as bulk and as lines that point down. -/
theorem drawing_comp_self_line (v : LineVertex (SurfaceWord.id a) (SurfaceWord.id a)) (x y : ℝ) :
    let X : FoldedSequence (SurfaceWord.id a) (SurfaceWord.id a) :=
      StepSequence.ofList [.inl (.inl v)]
    (X.comp X).drawing FoldedLabel.glyph x y = Mark.bulk (L := D.Label) a ∨
      (X.comp X).drawing FoldedLabel.glyph x y = Mark.line (L := D.Label) v.label (-1) := by
  intro X
  have h1 : ∀ t x, X.drawingAt FoldedLabel.glyph t x = Mark.bulk (L := D.Label) a ∨
      X.drawingAt FoldedLabel.glyph t x = Mark.line (L := D.Label) v.label (-1) := fun t x => by
    have h := FurtherNotions.BulkLines.drawing_ofList_singleton (FoldedLabel.glyph (A := A))
      (.inl (.inl v)) x (1 - t)
    have h' : X.drawingAt FoldedLabel.glyph t x = X.drawing FoldedLabel.glyph x (1 - t) := by
      change _ = X.drawingAt FoldedLabel.glyph ((1 - (1 - t)) * ((1 : ℕ) : ℝ)) x
      rw [Nat.cast_one, mul_one, sub_sub_cancel]
    rw [h']
    by_cases hc : x = 1 / 2 ∧ 1 - t = 1 / 2
    exacts [.inr (h.trans (if_pos hc)), .inl (h.trans (if_neg hc))]
  have h := StepSequence.drawingAt_comp (FoldedLabel.glyph (A := A)) X X
    ((1 - y) * (X.comp X).gens.length) x
  by_cases hc : (1 - y) * (X.comp X).gens.length ≤ X.gens.length
  exacts [(h1 _ x).imp (h.trans (if_pos hc)).trans (h.trans (if_pos hc)).trans,
    (h1 _ x).imp (h.trans (if_neg hc)).trans (h.trans (if_neg hc)).trans]

/-- So on a sphere with these two copies on its bottom both ends have the positive sign. -/
theorem orient_of_comp_self_line {N : DefectObj D}
    (v : LineVertex (SurfaceWord.id a) (SurfaceWord.id a))
    (ψ : N.complex.PictureIso cubeBoundary (sphereMark FoldedLabel.glyph
      (StepSequence.comp (StepSequence.ofList [Sum.inl (Sum.inl v)] : FoldedSequence _ _)
        (StepSequence.ofList [Sum.inl (Sum.inl v)])) .nil) fun q => [cubeOutward q])
    (x : N.complex.Space) {w : ℕ} (hw : N.complex.support x.1 = {w})
    (hx : N.complex.labelAt x = some ⟨1, v.label⟩) : N.complex.orient {w} = 1 := by
  have h := ψ.orientValue_pos (.refl _) (v := w) ⟨⟨1, v.label⟩, by rw [← hw]; exact hx, rfl⟩ x hw
  change 0 < _ * Mark.orientValue (sphereMark _ _ _ (ψ.toHomeomorph x).1)
    [cubeOutward (ψ.toHomeomorph x).1] at h
  have hs := Option.some_inj.1 ((ψ.labelAt_eq x).symm.trans hx)
  set q := (ψ.toHomeomorph x).1
  have hb : (Mark.bulk (L := D.Label) a).stratum ≠ ⟨1, v.label⟩ := fun e => by
    simpa [Mark.stratum] using congrArg (fun s : Σ i, D.Label i => (s.1 : ℕ)) e
  unfold sphereMark at hs h
  by_cases h1 : q 2 = 1
  · exact absurd ((congrArg Mark.stratum (if_pos h1)).symm.trans hs) hb
  rw [if_neg h1] at hs h
  by_cases h0 : q 2 = 0
  · rw [if_pos h0] at hs h
    rcases drawing_comp_self_line v (q 0) (q 1) with e | e
    · exact absurd ((congrArg Mark.stratum e).symm.trans hs) hb
    · rw [e] at h
      rcases Int.units_eq_one_or (N.complex.orient {w}) with e' | e'
      · exact e'
      · simp [e', Mark.orientValue, cubeOutward, h0] at h
        linarith
  · rw [if_neg h0] at hs
    refine absurd (Eq.trans ?_ hs) hb
    split_ifs <;> rfl

/-- The arch over a line alone in a bulk is no ball bounded by a sphere on whose bottom the line is
seen twice with the same direction. -/
theorem not_isBall_evMark_comp_self {N : DefectObj D}
    (v : LineVertex (SurfaceWord.id a) (SurfaceWord.id a))
    (ψ : N.complex.PictureIso cubeBoundary (sphereMark FoldedLabel.glyph
      (StepSequence.comp (StepSequence.ofList [Sum.inl (Sum.inl v)] : FoldedSequence _ _)
        (StepSequence.ofList [Sum.inl (Sum.inl v)])) .nil) fun q => [cubeOutward q])
    (W : DefectBordism (DefectObj.empty D) N) :
    ¬ W.IsBall (evMark (StepSequence.ofList [.inl (.inl v)])) ![1, 1, 1] ψ := by
  rintro ⟨φ, ρ, -, -, hs⟩
  -- near the bottom the low leg of the arch is a rising line over `(1/2, 1/4)`
  have hev (p : Fin 3 → ℝ) (h1 : p 1 < 1 / 2) (h2 : p 2 < 1 / 4) :
      evMark (StepSequence.ofList [.inl (.inl v)]) p =
      if p 0 = 1 / 2 ∧ p 1 = 1 / 4 then Mark.line (L := D.Label) v.label 1
      else Mark.bulk (L := D.Label) a := by
    refine (FurtherNotions.BulkLines.evMark_singleton (.inl (.inl v)) p).trans ?_
    have hc : innerClamp p 2 = 0 := by
      simp only [innerClamp, innerCoord]
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    have ha : |2 * p 1 - 1| = 1 - 2 * p 1 := by rw [abs_of_neg] <;> linarith
    rw [hc, ha, if_neg (not_le.2 h1)]
    refine if_congr (and_congr_right fun _ => ?_) rfl rfl
    constructor <;> intro h <;> linarith
  let r : boxBoundary ![1, 1, 1] :=
    ⟨![1 / 2, 1 / 4, 0], fun i => by fin_cases i <;> norm_num, 2, Or.inl rfl⟩
  set x := ψ.toHomeomorph.symm (ρ.symm r)
  have hr : φ.SitsAt W.outMap x ![1 / 2, 1 / 4, 0] := by simpa [x, r] using hs x
  have hx : N.complex.labelAt x = some ⟨1, v.label⟩ := by
    rw [← BottomLines.labelAt_out φ hr, hev _ (by norm_num) (by simp), if_pos (by norm_num)]
    rfl
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 <| le_antisymm
    (by simpa using N.complex.card_le hx) (Finset.card_pos.2 (nonempty_of_mem_faces x.2.2.2.1))
  obtain ⟨y, hy, hyr⟩ := hr
  have h := FurtherTheory.orient_outgoing W φ (v := w) (l := v.label) (by rw [← hw]; exact hx)
    (eq_single_of_support_subset_singleton x hw.le) hy (σ := 1) (τ := -1)
    (U := {p | p 1 < 1 / 2 ∧ p 2 < 1 / 4}) ?_ ?_ ?_
  · exact absurd ((orient_of_comp_self_line v ψ x hw hx).symm.trans h) (by decide)
  · rw [hyr]
    exact IsOpen.mem_nhds ((isOpen_lt (continuous_apply 1) continuous_const).inter
      (isOpen_lt (continuous_apply 2) continuous_const)) ⟨by norm_num, by simp⟩
  · rintro p ⟨⟨h1, h2⟩, -⟩ hp
    rw [hev p h1 h2] at hp ⊢
    split_ifs at hp ⊢ with hc
    · rw [hyr]
      exact ⟨hc.1, hc.2, rfl⟩
    · simpa [Mark.stratum] using congrArg (fun s : Σ i, D.Label i => (s.1 : ℕ)) hp
  · rintro p ⟨-, hp⟩
    rw [hyr]
    simpa using (hp.1 2).1

end DefectTQFT

end
