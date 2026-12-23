import Canon.Lemmas.DefectTQFT.Gray.Cells.FrameHoles
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Tame
import Canon.Lemmas.DefectTQFT.Gray.Frame.HCompForm

/-!
# Cells side by side

The ball of horizontal composition is, along a grid, two cells of spheres side by side, so cells
in its holes make a cell.

## Main results

* `DefectTQFT.DualPresentation.isCell_hcomp`.
-/

open Set CategoryTheory MonoidalCategory

noncomputable section

universe u

namespace DefectTQFT

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}
  {f g h : SurfaceWord A.data a b}

/-- Cells side by side make a cell. -/
theorem DualPresentation.isCell_hcomp {P : DualPresentation A} {X X' : FoldedSequence f g}
    {Y Y' : FoldedSequence g h} {s : DefectObj.empty D ⟶ P.sphere X X'}
    {t : DefectObj.empty D ⟶ P.sphere Y Y'} (hs : P.IsCell s) (ht : P.IsCell t) :
    P.IsCell (P.dualGrayBordisms.hcompBalls s t) := by
  obtain ⟨η₁, h₁, h₁', hm₁⟩ := exists_hasMargin (glyph := FoldedLabel.glyph) [X, X']
  obtain ⟨η₂, h₂, -, hm₂⟩ := exists_hasMargin (glyph := FoldedLabel.glyph) [Y, Y']
  obtain ⟨τ, F, -, hF, -, -, hm⟩ := exists_isFrameNormal_hcomp FoldedLabel.glyph
    FoldedLabel.isLineOrTurn_glyph P.toPresentation (lt_min h₁ h₂) ((min_le_left _ _).trans h₁')
    (hm₁ _ (min_le_left _ _) X (by simp)) (hm₁ _ (min_le_left _ _) X' (by simp))
    (hm₂ _ (min_le_right η₁ η₂) Y (by simp)) (hm₂ _ (min_le_right η₁ η₂) Y' (by simp))
  set o : Fin 3 → ℝ := Pi.single 1 2 with ho
  set Γ := besideMark 1 0 (sphereCell FoldedLabel.glyph Y Y') (sphereCell FoldedLabel.glyph X X')
    with hΓ
  have hR : besidePart 1 0 offCube offCube =
      {r : Fin 3 → ℝ | r - o ∈ offCube ∧ r - 0 ∈ offCube} := by
    ext r
    simp only [besidePart, mem_ofPred_eq, sub_zero, Nat.cast_zero, mul_zero, zero_add, ho]
    constructor
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · exact ⟨h', 1, .inr (by linarith)⟩
      · exact ⟨⟨1, .inl (by simp; linarith)⟩, h'⟩
    · rintro ⟨h', h''⟩
      by_cases h : 3 / 2 ≤ r 1
      exacts [.inl ⟨h, h'⟩, .inr ⟨not_le.1 h, h''⟩]
  rw [hR] at hm
  have cell : ∀ r : Fin 3 → ℝ, (3 / 2 ≤ r 1 → Γ r = sphereCell FoldedLabel.glyph X X' (r - o)) ∧
      (r 1 < 3 / 2 → Γ r = sphereCell FoldedLabel.glyph Y Y' r) := fun r =>
    ⟨fun hr => by simp [hΓ, besideMark, ho, hr],
      fun hr => by simp [hΓ, besideMark, not_le.2 hr]⟩
  have flat : ∀ {p q : SurfaceWord A.data a b} (W W' : FoldedSequence p q) (r : Fin 3 → ℝ),
      (r 2 ≤ 0 → sphereCell FoldedLabel.glyph W W' r =
        sphereCell FoldedLabel.glyph W W' ![r 0, r 1, 0]) ∧
      (1 ≤ r 2 → sphereCell FoldedLabel.glyph W W' r =
        sphereCell FoldedLabel.glyph W W' ![r 0, r 1, 1]) ∧
      (¬(r 0 ∈ Ioo (0 : ℝ) 1 ∧ r 1 ∈ Ioo (0 : ℝ) 1) → sphereCell FoldedLabel.glyph W W' r =
        sphereCell FoldedLabel.glyph W W' ![r 0, r 1, 0]) := fun {p q} W W' r => by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact (sphereMark_below _ W W' h).trans
        (sphereMark_below _ W W' (q := ![r 0, r 1, 0]) le_rfl).symm
    · exact (sphereMark_above _ W W' h).trans
        (sphereMark_above _ W W' (q := ![r 0, r 1, 1]) le_rfl).symm
    · simp only [mem_Ioo, not_and_or, not_lt] at h
      rcases h with (h | h) | (h | h)
      · exact (sphereMark_behind _ W W' h).trans
          (sphereMark_behind _ W W' (q := ![r 0, r 1, 0]) h).symm
      · exact (sphereMark_front _ W W' h).trans
          (sphereMark_front _ W W' (q := ![r 0, r 1, 0]) h).symm
      · exact (sphereMark_low _ W W' h).trans (sphereMark_low _ W W' (q := ![r 0, r 1, 0]) h).symm
      · exact (sphereMark_high _ W W' h).trans (sphereMark_high _ W W' (q := ![r 0, r 1, 0]) h).symm
  have vec : ∀ (r : Fin 3 → ℝ) (w : ℝ), (![r 0, r 1, w] : Fin 3 → ℝ) - o =
      ![(r - o) 0, (r - o) 1, w] := fun r w => by
    funext i; fin_cases i <;> simp [ho]
  refine isCell_of_frameHoles (Z := X.comp Y) (Z' := X'.comp Y') hs ht
    (m := (P.hcomp X X' Y Y').toHom) (o₁ := o) (o₂ := 0) (by simpa using hm) ?_ ?_ rfl
    ⟨1, by decide, .inr (by simp [ho])⟩ (fun q _ => by simp [hF, gridPoint]) (fun r hr => ?_)
    (fun r hr => ?_) (fun r hr => ?_) (fun r hr hr' => ?_) (fun x y hx hy => ?_)
    (fun x y hx hy => ?_) (fun x y hx hy => ?_) fun x y hx hy => ?_
  · exact ⟨by simp [ho], fun i => by fin_cases i <;> norm_num [ho]⟩
  · exact ⟨rfl, fun i => by fin_cases i <;> simp⟩
  · have hr : r 0 ≤ 0 ∨ 1 ≤ r 0 := (le_or_gt (r 0) 0).imp_right fun h =>
      not_lt.1 fun h' => hr ⟨h, by simpa using h'⟩
    have side : ∀ s : Fin 3 → ℝ, s 0 = r 0 → Γ s = if r 0 ≤ 0 then .bulk b else .bulk a :=
      fun s hs => by
      by_cases h : 3 / 2 ≤ s 1
      · rw [(cell s).1 h]
        have e : (s - o) 0 = r 0 := by simp [ho, hs]
        split_ifs with h0
        · exact sphereMark_behind _ X X' (e.trans_le h0)
        · exact sphereMark_front _ X X' (e.symm ▸ hr.resolve_left h0)
      · rw [(cell s).2 (not_le.1 h)]
        split_ifs with h0
        · exact sphereMark_behind _ Y Y' (hs.trans_le h0)
        · exact sphereMark_front _ Y Y' (hs.symm ▸ hr.resolve_left h0)
    rw [side r rfl, side ![r 0, 0, 0] rfl]
    refine ⟨rfl, ?_⟩
    split_ifs <;> rfl
  · by_cases h : 3 / 2 ≤ r 1
    · rw [(cell r).1 h, (cell ![r 0, r 1, 0]).1 h, vec]
      exact (flat X X' _).1 (by simpa [ho] using hr)
    · rw [(cell r).2 (not_le.1 h), (cell ![r 0, r 1, 0]).2 (not_le.1 h)]
      exact (flat Y Y' r).1 hr
  · by_cases h : 3 / 2 ≤ r 1
    · rw [(cell r).1 h, (cell ![r 0, r 1, 1]).1 h, vec]
      exact (flat X X' _).2.1 (by simpa [ho] using hr)
    · rw [(cell r).2 (not_le.1 h), (cell ![r 0, r 1, 1]).2 (not_le.1 h)]
      exact (flat Y Y' r).2.1 hr
  · by_cases h : 3 / 2 ≤ r 1
    · rw [(cell r).1 h, (cell ![r 0, r 1, 0]).1 h, vec]
      exact (flat X X' _).2.2 hr
    · rw [(cell r).2 (not_le.1 h), (cell ![r 0, r 1, 0]).2 (not_le.1 h)]
      exact (flat Y Y' r).2.2 (by simpa using hr')
  · rw [(cell _).1 (by simp [ho]; linarith [hy.1])]
    exact (sphereMark_below _ X X' (by simp [ho])).trans (by simp [ho])
  · rw [(cell _).1 (by simp [ho]; linarith [hy.1])]
    exact (sphereMark_above _ X X' (by simp [ho])).trans (by simp [ho])
  · rw [(cell _).2 (by simp; linarith [hy.2])]
    exact (sphereMark_below _ Y Y' (by simp)).trans (by simp)
  · rw [(cell _).2 (by simp; linarith [hy.2])]
    exact (sphereMark_above _ Y Y' (by simp)).trans (by simp)

end DefectTQFT

end
