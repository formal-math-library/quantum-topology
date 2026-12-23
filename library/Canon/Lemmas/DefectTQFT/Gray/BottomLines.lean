/-
The bottom of the cube of a triangulator is not a straight picture.
-/
import Canon.DefectTQFT.Gray.BendPictures
import Canon.DefectTQFT.Gray.Presentation
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Sequence
import Canon.Lemmas.DefectTQFT.Gray.SingleWall
import Mathlib.Tactic.NormNum

/-!
# The Z of a wall and straight surfaces

A line across the bottom of the cube meets the Z of a wall more than once and a straight wall
once. So no attaching of that sphere to the straight cube keeps such a line.

## Main statements

* `DefectTQFT.BottomLines.not_keeps_bottom_line`: no boundary map to the straight cube keeps the
  lines across the bottom.
-/

noncomputable section

namespace DefectTQFT.BottomLines

universe u

open StratifiedComplex

/-- The support in a bordism of a point of its outgoing end. -/
theorem support_out {D : DefectData.{u} 3} {M N : DefectObj D} {W : DefectBordism M N}
    {x : N.complex.Space} {y : W.complex.Space}
    (hy : y.1 = markPoint W.outMap (N.complex.support x.1) x.1) :
    W.complex.support y.1 = (N.complex.support x.1).image W.outMap := by
  have hs : ∀ v ∈ N.complex.support x.1, y.1 (W.outMap v) = x.1 v := fun v hv => by
    rw [hy, markPoint, Finset.sum_filter,
      Finset.sum_eq_single_of_mem v hv fun w hw hwv => if_neg fun h => hwv (W.injOn_out
        (mem_vertexFinset.1 (Finset.mem_filter.1 hw).1)
        (mem_vertexFinset.1 (Finset.mem_filter.1 hv).1) h), if_pos rfl]
  ext p
  rw [StratifiedComplex.support, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨-, hne⟩
    rw [hy, markPoint] at hne
    obtain ⟨v, hv, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact ⟨v, (Finset.mem_filter.1 hv).1, (Finset.mem_filter.1 hv).2⟩
  · rintro ⟨v, hv, rfl⟩
    have hne : y.1 (W.outMap v) ≠ 0 := by rw [hs v hv]; exact (Finset.mem_filter.1 hv).2
    exact ⟨by by_contra h; exact hne (y.2.2.1 _ h), hne⟩

/-- A point of the outgoing end carries the same label in the bordism. -/
theorem labelAt_out {D : DefectData.{u} 3} {M N : DefectObj D} {W : DefectBordism M N}
    {X : Set (Fin 3 → ℝ)} {μ : (Fin 3 → ℝ) → Mark D.Label}
    {n : (Fin 3 → ℝ) → List (Fin 3 → ℝ)} (φ : W.complex.PictureIso X μ n)
    {x : N.complex.Space} {r : Fin 3 → ℝ} (h : φ.SitsAt W.outMap x r) :
    some (μ r).stratum = N.complex.labelAt x := by
  obtain ⟨y, hy, rfl⟩ := h
  refine (φ.labelAt_eq y).symm.trans ?_
  rw [labelAt, support_out hy, W.label_out _ x.2.2.2.1, labelAt]

/-- Two points of the outgoing end attached at one place are equal. -/
theorem eq_of_sitsAt {D : DefectData.{u} 3} {M N : DefectObj D} {W : DefectBordism M N}
    {X : Set (Fin 3 → ℝ)} {μ : (Fin 3 → ℝ) → Mark D.Label}
    {n : (Fin 3 → ℝ) → List (Fin 3 → ℝ)} (φ : W.complex.PictureIso X μ n)
    {x x' : N.complex.Space} {r : Fin 3 → ℝ} (h : φ.SitsAt W.outMap x r)
    (h' : φ.SitsAt W.outMap x' r) : x = x' := by
  obtain ⟨y, hy, hr⟩ := h
  obtain ⟨y', hy', hr'⟩ := h'
  obtain rfl : y = y' := φ.toHomeomorph.injective (Subtype.ext (hr.trans hr'.symm))
  have hV : ∀ {z : N.complex.Space} {v : ℕ}, v ∈ N.complex.support z.1 →
      v ∈ N.complex.vertices := fun hv => mem_vertexFinset.1 (Finset.mem_filter.1 hv).1
  have hs : N.complex.support x.1 = N.complex.support x'.1 := by
    have e := (support_out hy).symm.trans (support_out hy')
    refine Finset.Subset.antisymm (fun v hv => ?_) fun v hv => ?_
    · obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1
        (e ▸ Finset.mem_image_of_mem W.outMap hv)
      rwa [← W.injOn_out (hV hw) (hV hv) hwv]
    · obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1
        (e.symm ▸ Finset.mem_image_of_mem W.outMap hv)
      rwa [← W.injOn_out (hV hw) (hV hv) hwv]
  have hval : ∀ {z : N.complex.Space}, y.1 = markPoint W.outMap (N.complex.support z.1) z.1 →
      ∀ v ∈ N.complex.support z.1, y.1 (W.outMap v) = z.1 v := fun {z} hz v hv => by
    rw [hz, markPoint, Finset.sum_filter, Finset.sum_eq_single_of_mem v hv fun w hw hwv =>
      if_neg fun h => hwv (W.injOn_out (hV hw) (hV hv) h), if_pos rfl]
  refine Subtype.ext (funext fun v => ?_)
  by_cases hv : v ∈ N.complex.support x.1
  · rw [← hval hy v hv, hval hy' v (hs ▸ hv)]
  · have hz : ∀ {z : N.complex.Space}, v ∉ N.complex.support z.1 → z.1 v = 0 := fun {z} hz => by
      by_contra h0
      exact h0 (z.2.2.1 v fun hmem => hz (Finset.mem_filter.2 ⟨hmem, h0⟩))
    rw [hz hv, hz (hs ▸ hv)]

/-- On the middle line of the Z of a wall there is a surface at a quarter and at a half. -/
theorem zorro_middle (A : AdjacencyReading SingleWall.wall) (c : ℝ)
    (hc : c = 1 / 4 ∨ c = 1 / 2) :
    ((FoldedSequence.zorro (SurfaceWord.single (D := A.data) ((), 1))).drawing FoldedLabel.glyph c
      (1 / 2)).stratum.1 = 2 := by
  let f := SurfaceWord.single (D := A.data) ((), 1)
  have hX : ((FoldedSequence.coev f).whiskerLeft f).gens.length = 1 := rfl
  have hz : (FoldedSequence.zorro f).gens.length = 2 := rfl
  have hτ : (1 - 1 / 2 : ℝ) * ((FoldedSequence.zorro f).gens.length : ℕ) =
      (((FoldedSequence.coev f).whiskerLeft f).gens.length : ℕ) := by
    rw [hX, hz]; norm_num
  have d : ∃ x, (FoldedSequence.zorro f).drawing FoldedLabel.glyph c (1 / 2) = .surface x := by
    unfold StepSequence.drawing
    refine ⟨if c = 1 / 4 then ((), 1) else ((), -1),
      (congrArg (fun τ : ℝ => (FoldedSequence.zorro f).drawingAt FoldedLabel.glyph τ c) hτ).trans
        ?_⟩
    refine (StepSequence.drawingAt_comp _ _ _ _ _).trans ((if_pos le_rfl).trans ?_)
    refine (StepSequence.drawingAt_of_quarter_le _ _ (sub_le_self _ (by norm_num)) _).trans ?_
    change stackMark A.source A.target _ (evenlySpaced [(((), 1) : SingleWall.wall.Label 2 × ℤˣ),
      ((), -1), ((), 1)]) c = _
    rcases hc with rfl | rfl <;>
      norm_num [stackMark, evenlySpaced, slot, bulkAfter, List.zipIdx]
  obtain ⟨x, hx⟩ := d
  exact congrArg (fun m : Mark SingleWall.wall.Label => m.stratum.1) hx

/-- No bordism with the straight picture of a wall is attached to the sphere of the Z of the wall
so that faces go to faces and the lines across the bottom are kept. -/
theorem not_keeps_bottom_line (A : AdjacencyReading SingleWall.wall)
    {N : DefectObj SingleWall.wall} {W : DefectBordism (DefectObj.empty SingleWall.wall) N}
    (φ : W.complex.PictureIso (boxWithHoles ![1, 1, 1] [])
      (productMark FoldedLabel.glyph (FoldedSequence.straight
        (SurfaceWord.single (D := A.data) ((), 1)))) (fun _ => []))
    (ψ : N.complex.PictureIso cubeBoundary
      (sphereMark FoldedLabel.glyph (FoldedSequence.zorro (SurfaceWord.single (D := A.data) ((), 1)))
        (FoldedSequence.straight (SurfaceWord.single (D := A.data) ((), 1))))
      fun q => [cubeOutward q])
    (hf : ∀ x, ∃ r, φ.SitsAt W.outMap x r ∧ ∀ i, ((ψ.toHomeomorph x).1 i = 0 → r i = 0) ∧
      ((ψ.toHomeomorph x).1 i = 1 → r i = 1))
    (hl : ∀ x x' r r', φ.SitsAt W.outMap x r → φ.SitsAt W.outMap x' r' →
      (ψ.toHomeomorph x).1 0 = 1 → (ψ.toHomeomorph x).1 2 = 0 →
        (∀ j, j ≠ 0 → (ψ.toHomeomorph x').1 j = (ψ.toHomeomorph x).1 j) →
          ∀ j, j ≠ 0 → r' j = r j) : False := by
  let f := SurfaceWord.single (D := A.data) ((), 1)
  let p : Set.Icc (0 : ℝ) 1 → cubeBoundary := fun c =>
    ⟨![c.1, 1 / 2, 0], fun i => by fin_cases i <;> first | exact c.2 | norm_num, 2, Or.inl rfl⟩
  let z : Set.Icc (0 : ℝ) 1 → N.complex.Space := fun c => ψ.toHomeomorph.symm (p c)
  have hp : ∀ c, (ψ.toHomeomorph (z c)).1 = (p c).1 := fun c =>
    congrArg Subtype.val (ψ.toHomeomorph.apply_symm_apply _)
  obtain ⟨e, he, -⟩ := hf (z ⟨1, by norm_num⟩)
  have key : ∀ c : Set.Icc (0 : ℝ) 1, (c.1 = 1 / 4 ∨ c.1 = 1 / 2) →
      ∃ r, φ.SitsAt W.outMap (z c) r ∧ r = ![1 / 2, e 1, e 2] := by
    intro c hc
    obtain ⟨r, hr, -⟩ := hf (z c)
    have hline := hl _ _ e r he hr (by rw [hp]; rfl) (by rw [hp]; rfl) fun j hj => by
      rw [hp, hp]
      fin_cases j
      · exact absurd rfl hj
      · rfl
      · rfl
    refine ⟨r, hr, funext fun i => ?_⟩
    fin_cases i
    · have h := (labelAt_out φ hr).trans (ψ.labelAt_eq (z c))
      rw [hp] at h
      have h2 := congrArg (fun q => (Option.map Sigma.fst q)) h
      simp only [Option.map_some, Option.some.injEq, productMark, sphereMark, p,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, zero_ne_one, if_false, if_true] at h2
      by_contra hne
      have hs : ((FoldedSequence.straight f).drawing FoldedLabel.glyph (r 0) (r 1)).stratum.1 =
          3 := by
        change (stackMark A.source A.target _
          (evenlySpaced [(((), 1) : SingleWall.wall.Label 2 × ℤˣ)]) (r 0)).stratum.1 = 3
        simp only [stackMark, evenlySpaced, slot, List.zipIdx, List.map, List.length]
        split <;> norm_num [Mark.stratum] at *
        exact absurd (by linarith) hne
      exact absurd (hs.symm.trans (h2.trans (zorro_middle A c.1 hc))) (by decide)
    · exact hline 1 (by decide)
    · exact hline 2 (by decide)
  obtain ⟨r, hr, rfl⟩ := key ⟨1 / 4, by norm_num⟩ (Or.inl rfl)
  obtain ⟨r', hr', rfl⟩ := key ⟨1 / 2, by norm_num⟩ (Or.inr rfl)
  have := congrArg (fun q : cubeBoundary => q.1 0)
    (ψ.toHomeomorph.symm.injective (eq_of_sitsAt φ hr hr'))
  norm_num [p] at this

end DefectTQFT.BottomLines
