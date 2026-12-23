import Canon.HigherFusion.Ribbon.Proofs.StackClasses

/-!
# Frames with given sides in both horizontal directions

A frame of a level `2` that is split at the middle interval of one direction may have any side in
the other: its configurations are still juxtaposed or stacked, and the comparisons at vertices are
still read in it.  So they are read in the quadrants of a vertex of two by two intervals.

## Main definitions

* `HigherFusion.Ribbon.spansFrame`: frames given in both horizontal directions.

## Main results

* `HigherFusion.Ribbon.IsSplitAt.hasFrameConfig_spans`,
  `HigherFusion.Ribbon.IsSplitAt.hasFrameConfig_stackSpans`.
* `HigherFusion.Ribbon.columnTensor_at_spans`, `HigherFusion.Ribbon.columnStack_at_spans`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Function HigherBord
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

open TangleB

variable {k : Fin 3 → ℕ} {n : SimplexCategory} {l : ℕ}

/-- The frame with given sides in both horizontal directions. -/
def spansFrame {I : ∀ i, IntSimplex (k i) l} {L R L' R' : ExtSimplex l → ℝ}
    (h₀ : IsSpan (I 0) L R) (h₁ : IsSpan (I 1) L' R') : BoxFrame I where
  left := ![L, L']
  width := ![R - L, R' - L']
  smooth_left := Fin.forall_fin_two.2 ⟨h₀.smooth_left, h₁.smooth_left⟩
  smooth_width := Fin.forall_fin_two.2
    ⟨h₀.smooth_right.sub h₀.smooth_left, h₁.smooth_right.sub h₁.smooth_left⟩
  width_pos := Fin.forall_fin_two.2 ⟨fun p => sub_pos.2 (h₀.lt p), fun p => sub_pos.2 (h₁.lt p)⟩
  contains := Fin.forall_fin_two.2
    ⟨fun p => ⟨h₀.le p, by simpa using h₀.ge p⟩, fun p => ⟨h₁.le p, by simpa using h₁.ge p⟩⟩

/-- Being split depends on the first direction alone. -/
theorem IsSplit.congr {k₁ k₂ : Fin 3 → ℕ} {σ : OrientedTangSimplex k l}
    {g₁ : ∀ i : Fin 3, Fin (k₁ i + 1) →o Fin (k i + 1)}
    {g₂ : ∀ i : Fin 3, Fin (k₂ i + 1) →o Fin (k i + 1)} {D D' : PathChart l}
    (h : IsSplit σ g₁ g₂ D) (hp : D'.point = D.point) (hl : D'.left 0 = D.left 0)
    (hw : D'.width 0 = D.width 0) : IsSplit σ g₁ g₂ D' where
  left := { h.left with
    contains := by rw [hp, hl, hw]; exact h.left.contains
    lower := by rw [hp, hl, hw]; exact h.left.lower
    upper := by rw [hp, hl, hw]; exact h.left.upper }
  right := { h.right with
    contains := by rw [hp, hl, hw]; exact h.right.contains
    lower := by rw [hp, hl, hw]; exact h.right.lower
    upper := by rw [hp, hl, hw]; exact h.right.upper }
  cut := by rw [hp, hl, hw]; exact h.cut

/-- Being cut depends on the second direction alone. -/
theorem IsStackSplit.congr {k₁ k₂ : Fin 3 → ℕ} {σ : OrientedTangSimplex k l}
    {g₁ : ∀ i : Fin 3, Fin (k₁ i + 1) →o Fin (k i + 1)}
    {g₂ : ∀ i : Fin 3, Fin (k₂ i + 1) →o Fin (k i + 1)} {D D' : PathChart l}
    {j : Fin (k 1 + 1)} (h : IsStackSplit σ g₁ g₂ D j) (hp : D'.point = D.point)
    (hl : D'.left 1 = D.left 1) (hw : D'.width 1 = D.width 1) :
    IsStackSplit σ g₁ g₂ D' j :=
  { h with cut := by rw [hp, hl, hw]; exact h.cut }

namespace IsSplitAt

section First

variable {τ : OrientedTangSimplex (columnLevel ⦋2⦌ ⦋1⦌ n) l} {c V c' V' : ExtSimplex l → ℝ}
  {L R : ExtSimplex l → ℝ} (h : IsSplitAt (τ.I 0) c V) (s : IsSpan (τ.I 1) L R)

/-- The split frame with another side in the second direction. -/
abbrev wholeSpans : BoxFrame τ.I :=
  spansFrame h.span s

/-- Its frame of the long face. -/
abbrev longSpans : BoxFrame (levelFace 1 τ).I :=
  (h.wholeSpans s).reindex keepsFrame_longFace

/-- Its left half. -/
abbrev leftSpans : BoxFrame (levelFace 2 τ).I :=
  spansFrame h.spanLeft (show IsSpan ((levelFace 2 τ).I 1) L R from s)

/-- Its right half. -/
abbrev rightSpans : BoxFrame (levelFace 0 τ).I :=
  spansFrame h.spanRight (show IsSpan ((levelFace 0 τ).I 1) L R from s)

variable {i : Fin (n.len + 1)} {p : ExtSimplex l} {a b a' b' : ℕ} {P : PointConfig a}
  {Q : PointConfig b} {P' : PointConfig a'} {Q' : PointConfig b'} {S : Straightening P}
  {T : Straightening Q} {S' : Straightening P'} {T' : Straightening Q'}

/-- **Configurations in such a frame** are juxtapositions, with half the speeds. -/
theorem hasFrameConfig_spans (hP : HasFrameConfig (levelFace 2 τ) (h.leftSpans s) p i P)
    (hQ : HasFrameConfig (levelFace 0 τ) (h.rightSpans s) p i Q) :
    HasFrameConfig (levelFace 1 τ) (h.longSpans s) p i
      ((P.juxtapose Q).rescale one_half_pos) := by
  refine (hasFrameConfig_reindex_iff keepsFrame_longFace).2 ?_
  have hD : IsReading τ.I (restFramed (h.wholeSpans s) p i) := isReading_restFramed _ _ _
  have hsplit : IsSplit τ (firstSelect (SimplexCategory.δ (2 : Fin 3)) ⦋1⦌ n)
      (firstSelect (SimplexCategory.δ (0 : Fin 3)) ⦋1⦌ n) (restFramed (h.wholeSpans s) p i) :=
    (h.isSplit_framedSweep h (e := fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) (fun _ => i)
      (fun _ => p) fun _ _ => 0).congr rfl
      (funext fun z => by simp [restFramed, framedSweep, spansFrame, spanFrame])
      (funext fun z => by simp [restFramed, framedSweep, spansFrame, spanFrame])
  have e₁ : (restFramed (h.wholeSpans s) p i).part 0 (1 / 2) =
      restFramed (h.leftSpans s) p i := by
    simp only [PathChart.part, restFramed, PathChart.mk.injEq]
    refine ⟨rfl, trivial, trivial, ?_, ?_⟩ <;> funext j z <;> fin_cases j <;> simp [spansFrame]
    all_goals ring
  have e₂ : (restFramed (h.wholeSpans s) p i).part (1 / 2) (1 / 2) =
      restFramed (h.rightSpans s) p i := by
    simp only [PathChart.part, restFramed, PathChart.mk.injEq]
    refine ⟨rfl, trivial, trivial, ?_, ?_⟩ <;> funext j z <;> fin_cases j <;> simp [spansFrame]
    all_goals ring
  exact hsplit.isEndOf hD (q := (0, 0)) ⟨i, (middle_mem (τ.I 2) i p).1⟩ (e₁.symm ▸ hP)
    (e₂.symm ▸ hQ)

/-- **Slides into such a frame** are tensor products. -/
theorem heq_tensor_slide_spans
    {f : FramedHom ((S.juxtapose T).rescale (c := 1 / 2) one_half_pos).word
      ((S'.juxtapose T').rescale (c := 1 / 2) one_half_pos).word}
    (hf : SlidesFrame (levelFace 1 τ) h.long (h.longSpans s) p i
      ((S.juxtapose T).rescale one_half_pos) ((S'.juxtapose T').rescale one_half_pos) f)
    {f₂ : FramedHom S.word S'.word}
    (h₂ : SlidesFrame (levelFace 2 τ) h.leftHalf (h.leftSpans s) p i S S' f₂)
    {f₀ : FramedHom T.word T'.word}
    (h₀ : SlidesFrame (levelFace 0 τ) h.rightHalf (h.rightSpans s) p i T T' f₀) :
    HEq f (FramedHom.tensor f₂ f₀) := by
  have hσ : ReadsAs τ (frameSlide h.whole (h.wholeSpans s) p i)
      ((S.juxtapose T).rescale one_half_pos) ((S'.juxtapose T').rescale one_half_pos) 0 f :=
    hf.of_reindex keepsFrame_longFace
  have hsplit : IsSplit τ (firstSelect (SimplexCategory.δ (2 : Fin 3)) ⦋1⦌ n)
      (firstSelect (SimplexCategory.δ (0 : Fin 3)) ⦋1⦌ n)
      (frameSlide h.whole (h.wholeSpans s) p i) :=
    (h.isSplit_framedSweep h (step_mem (fun _ => (8 : ℝ)) fun _ => 5 / 2) (fun _ => i) (fun _ => p)
      fun _ _ => 0).congr rfl
      (funext fun z => by simp [frameSlide, framedSweep, spansFrame, spanFrame])
      (funext fun z => by simp [frameSlide, framedSweep, spansFrame, spanFrame])
  have e₂ : (frameSlide h.whole (h.wholeSpans s) p i).part 0 (1 / 2) =
      frameSlide h.leftHalf (h.leftSpans s) p i := by
    simp only [PathChart.part, frameSlide, framedSweep, PathChart.mk.injEq]
    refine ⟨rfl, rfl, trivial, ?_, ?_⟩ <;> funext j z <;> fin_cases j <;>
      simp [spansFrame, spanFrame]
    all_goals first | rfl | (left; rfl) | ring
  have e₀ : (frameSlide h.whole (h.wholeSpans s) p i).part (1 / 2) (1 / 2) =
      frameSlide h.rightHalf (h.rightSpans s) p i := by
    simp only [PathChart.part, frameSlide, framedSweep, PathChart.mk.injEq]
    refine ⟨rfl, rfl, trivial, ?_, ?_⟩ <;> funext j z <;> fin_cases j <;>
      simp [spansFrame, spanFrame]
    all_goals first | rfl | (left; rfl) | ring
  exact hsplit.heq_tensor (by simp) hσ (e₂.symm ▸ h₂) (e₀.symm ▸ h₀)

end First

section Second

variable {τ : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋2⦌ n) l} {c V : ExtSimplex l → ℝ}
  {L R : ExtSimplex l → ℝ} (h : IsSplitAt (τ.I 1) c V) (s : IsSpan (τ.I 0) L R)

/-- The cut frame with another side in the first direction. -/
abbrev wholeRowSpans : BoxFrame τ.I :=
  spansFrame s h.spanRow

/-- Its frame of the long face. -/
abbrev longRowSpans : BoxFrame (rowFace 1 τ).I :=
  (h.wholeRowSpans s).reindex keepsFrame_longRow

/-- Its lower half. -/
abbrev lowerSpans : BoxFrame (rowFace 2 τ).I :=
  spansFrame (show IsSpan ((rowFace 2 τ).I 0) L R from s) h.spanLower

/-- Its upper half. -/
abbrev upperSpans : BoxFrame (rowFace 0 τ).I :=
  spansFrame (show IsSpan ((rowFace 0 τ).I 0) L R from s) h.spanUpper

variable {i : Fin (n.len + 1)} {p : ExtSimplex l} {a b a' b' : ℕ} {P : PointConfig a}
  {Q : PointConfig b} {P' : PointConfig a'} {Q' : PointConfig b'} {S : Straightening P}
  {T : Straightening Q} {S' : Straightening P'} {T' : Straightening Q'}

/-- **Configurations in such a frame** are stacks. -/
theorem hasFrameConfig_stackSpans
    (hP : HasFrameConfig (rowFace 2 τ) (h.lowerSpans s) p i P)
    (hQ : HasFrameConfig (rowFace 0 τ) (h.upperSpans s) p i Q) :
    HasFrameConfig (rowFace 1 τ) (h.longRowSpans s) p i (P.stack Q) := by
  refine (hasFrameConfig_reindex_iff keepsFrame_longRow).2 ?_
  have hD : IsReading τ.I (restFramed (h.wholeRowSpans s) p i) := isReading_restFramed _ _ _
  have hsplit : IsStackSplit τ (secondSelect (SimplexCategory.δ (2 : Fin 3)) ⦋1⦌ n)
      (secondSelect (SimplexCategory.δ (0 : Fin 3)) ⦋1⦌ n) (restFramed (h.wholeRowSpans s) p i)
      (1 : Fin 3) :=
    (h.isStackSplit_framedSweep h (e := fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) (fun _ => i)
      (fun _ => p) fun _ _ => 0).congr rfl
      (funext fun z => by simp [restFramed, framedSweep, spansFrame, rowFrame])
      (funext fun z => by simp [restFramed, framedSweep, spansFrame, rowFrame])
  have e₁ : (restFramed (h.wholeRowSpans s) p i).half 0 = restFramed (h.lowerSpans s) p i := by
    simp only [PathChart.half, restFramed, PathChart.mk.injEq]
    refine ⟨rfl, trivial, trivial, ?_, ?_⟩ <;> funext j z <;> fin_cases j <;> simp [spansFrame]
  have e₂ : (restFramed (h.wholeRowSpans s) p i).half (1 / 2) =
      restFramed (h.upperSpans s) p i := by
    simp only [PathChart.half, restFramed, PathChart.mk.injEq]
    refine ⟨rfl, trivial, trivial, ?_, ?_⟩ <;> funext j z <;> fin_cases j <;> simp [spansFrame]
    all_goals ring
  exact hsplit.isEndOf hD (q := (0, 0)) ⟨i, (middle_mem (τ.I 2) i p).1⟩ (e₁.symm ▸ hP)
    (e₂.symm ▸ hQ)

/-- **Slides into such a frame** are tensor products. -/
theorem heq_tensor_stackSlide_spans {f : FramedHom (S.stack T).word (S'.stack T').word}
    (hf : SlidesFrame (rowFace 1 τ) h.longRow (h.longRowSpans s) p i (S.stack T) (S'.stack T') f)
    {f₂ : FramedHom S.word S'.word}
    (h₂ : SlidesFrame (rowFace 2 τ) h.lowerHalf (h.lowerSpans s) p i S S' f₂)
    {f₀ : FramedHom T.word T'.word}
    (h₀ : SlidesFrame (rowFace 0 τ) h.upperHalf (h.upperSpans s) p i T T' f₀) :
    HEq f (FramedHom.tensor f₂ f₀) := by
  have hσ : ReadsAs τ (frameSlide h.wholeRow (h.wholeRowSpans s) p i) (S.stack T) (S'.stack T')
      0 f := hf.of_reindex keepsFrame_longRow
  have hsplit : IsStackSplit τ (secondSelect (SimplexCategory.δ (2 : Fin 3)) ⦋1⦌ n)
      (secondSelect (SimplexCategory.δ (0 : Fin 3)) ⦋1⦌ n)
      (frameSlide h.wholeRow (h.wholeRowSpans s) p i) (1 : Fin 3) :=
    (h.isStackSplit_framedSweep h (step_mem (fun _ => (8 : ℝ)) fun _ => 5 / 2) (fun _ => i)
      (fun _ => p) fun _ _ => 0).congr rfl
      (funext fun z => by simp [frameSlide, framedSweep, spansFrame, rowFrame])
      (funext fun z => by simp [frameSlide, framedSweep, spansFrame, rowFrame])
  have e₂ : (frameSlide h.wholeRow (h.wholeRowSpans s) p i).half 0 =
      frameSlide h.lowerHalf (h.lowerSpans s) p i := by
    simp only [PathChart.half, frameSlide, framedSweep, PathChart.mk.injEq]
    refine ⟨rfl, rfl, trivial, ?_, ?_⟩ <;> funext j z <;> fin_cases j <;>
      simp [spansFrame, rowFrame]
    all_goals first | rfl | (left; rfl) | ring
  have e₀ : (frameSlide h.wholeRow (h.wholeRowSpans s) p i).half (1 / 2) =
      frameSlide h.upperHalf (h.upperSpans s) p i := by
    simp only [PathChart.half, frameSlide, framedSweep, PathChart.mk.injEq]
    refine ⟨rfl, rfl, trivial, ?_, ?_⟩ <;> funext j z <;> fin_cases j <;>
      simp [spansFrame, rowFrame]
    all_goals first | rfl | (left; rfl) | ring
  exact hsplit.heq_tensor (by simp) hσ (e₂.symm ▸ h₂) (e₀.symm ▸ h₀)

end Second

end IsSplitAt

/-- The comparison between named vertices, in split frames of any breadth. -/
theorem columnTensor_at_spans (x : OrientedTangSimplex (columnLevel ⦋2⦌ ⦋1⦌ ⦋0⦌) 0)
    {xa xb xc : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋1⦌ ⦋0⦌) 0}
    (ha : vertexMap (P := tensorLevels ⦋1⦌) (faceOp 2) x = xa)
    (hb : vertexMap (P := tensorLevels ⦋1⦌) (faceOp 0) x = xb)
    (hc : vertexMap (P := tensorLevels ⦋1⦌) (faceOp 1) x = xc) {c V L R : ExtSimplex 0 → ℝ}
    (h : IsSplitAt (x.I 0) c V) (s : IsSpan (x.I 1) L R)
    {A : BoxFrame xa.I} {B : BoxFrame xb.I} {C : BoxFrame xc.I}
    (hA : A.left = (h.leftSpans s).left ∧ A.width = (h.leftSpans s).width)
    (hB : B.left = (h.rightSpans s).left ∧ B.width = (h.rightSpans s).width)
    (hC : C.left = (h.longSpans s).left ∧ C.width = (h.longSpans s).width)
    {a b : ℕ} {P : PointConfig a} {Q : PointConfig b} {S : Straightening P} {T : Straightening Q}
    {f₂ : endWord xa ⟶ wordObj S} {f₀ : endWord xb ⟶ wordObj T}
    {f₁ : endWord xc ⟶ wordObj ((S.juxtapose T).rescale (c := 1 / 2) one_half_pos)}
    (hf₂ : StandardSlide xa A S f₂) (hf₀ : StandardSlide xb B T f₀)
    (hf₁ : StandardSlide xc C ((S.juxtapose T).rescale one_half_pos) f₁) :
    f₂ ⊗ₘ f₀ = (columnTensor.at x ha hb hc).hom ≫ f₁ ≫ eqToHom (wordObj_split S T) := by
  subst ha hb hc
  obtain rfl : A = h.leftSpans s := BoxFrame.ext_sides hA.1 hA.2
  obtain rfl : B = h.rightSpans s := BoxFrame.ext_sides hB.1 hB.2
  obtain rfl : C = h.longSpans s := BoxFrame.ext_sides hC.1 hC.2
  obtain ⟨a', P', S', hP'⟩ := exists_straightened (tensorFace 2 x) h.leftHalf
  obtain ⟨b', Q', T', hQ'⟩ := exists_straightened (tensorFace 0 x) h.rightHalf
  have hR' := h.hasFrameConfig hP' hQ'
  obtain ⟨φ₂, hφ₂⟩ := exists_standardSlide _ hP' S'
  obtain ⟨φ₀, hφ₀⟩ := exists_standardSlide _ hQ' T'
  obtain ⟨φ₁, hφ₁⟩ := exists_standardSlide _ hR' ((S'.juxtapose T').rescale one_half_pos)
  have hat := columnTensor_at x rfl rfl rfl h ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hφ₂ hφ₀ hφ₁
  obtain ⟨d₂, hd₂⟩ := hP'.exists_wordSlide (SlidesFrame.hasConfig hf₂).2 S' S
  obtain ⟨d₀, hd₀⟩ := hQ'.exists_wordSlide (SlidesFrame.hasConfig hf₀).2 T' T
  obtain ⟨d₁, hd₁⟩ := hR'.exists_wordSlide (SlidesFrame.hasConfig hf₁).2
    ((S'.juxtapose T').rescale one_half_pos) ((S.juxtapose T).rescale one_half_pos)
  obtain rfl : φ₂.hom ≫ d₂ = f₂ := (SlidesFrame.comp hφ₂ hd₂).unique hf₂
  obtain rfl : φ₀.hom ≫ d₀ = f₀ := (SlidesFrame.comp hφ₀ hd₀).unique hf₀
  obtain rfl : φ₁.hom ≫ d₁ = f₁ := (SlidesFrame.comp hφ₁ hd₁).unique hf₁
  have ht := comp_eqToHom_of_heq_tensor (X := wordObj _) (X' := wordObj _)
    (h.heq_tensor_slide_spans s hd₁ hd₂ hd₀) (wordObj_split S' T') (wordObj_split S T)
  refine (tensorHom_comp_tensorHom _ _ _ _).symm.trans
    ((congrArg (· ≫ (d₂ ⊗ₘ d₀)) hat).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg _ ?_)
  exact (Category.assoc _ _ _).trans
    ((congrArg (φ₁.hom ≫ ·) ht.symm).trans (Category.assoc _ _ _).symm)

/-- The comparison between named vertices, in cut frames of any breadth. -/
theorem columnStack_at_spans (x : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋2⦌ ⦋0⦌) 0)
    {xa xb xc : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋1⦌ ⦋0⦌) 0}
    (ha : vertexMap (P := stackLevels ⦋1⦌) (faceOp 2) x = xa)
    (hb : vertexMap (P := stackLevels ⦋1⦌) (faceOp 0) x = xb)
    (hc : vertexMap (P := stackLevels ⦋1⦌) (faceOp 1) x = xc) {c V L R : ExtSimplex 0 → ℝ}
    (s : IsSpan (x.I 0) L R) (h : IsSplitAt (x.I 1) c V)
    {A : BoxFrame xa.I} {B : BoxFrame xb.I} {C : BoxFrame xc.I}
    (hA : A.left = (h.lowerSpans s).left ∧ A.width = (h.lowerSpans s).width)
    (hB : B.left = (h.upperSpans s).left ∧ B.width = (h.upperSpans s).width)
    (hC : C.left = (h.longRowSpans s).left ∧ C.width = (h.longRowSpans s).width)
    {a b : ℕ} {P : PointConfig a} {Q : PointConfig b} {S : Straightening P} {T : Straightening Q}
    {f₂ : endWord xa ⟶ wordObj S} {f₀ : endWord xb ⟶ wordObj T}
    {f₁ : endWord xc ⟶ wordObj (S.stack T)}
    (hf₂ : StandardSlide xa A S f₂) (hf₀ : StandardSlide xb B T f₀)
    (hf₁ : StandardSlide xc C (S.stack T) f₁) :
    f₂ ⊗ₘ f₀ = (columnStack.at x ha hb hc).hom ≫ f₁ ≫ eqToHom (wordObj_stack S T) := by
  subst ha hb hc
  obtain rfl : A = h.lowerSpans s := BoxFrame.ext_sides hA.1 hA.2
  obtain rfl : B = h.upperSpans s := BoxFrame.ext_sides hB.1 hB.2
  obtain rfl : C = h.longRowSpans s := BoxFrame.ext_sides hC.1 hC.2
  obtain ⟨a', P', S', hP'⟩ := exists_straightened (stackFace 2 x) h.lowerHalf
  obtain ⟨b', Q', T', hQ'⟩ := exists_straightened (stackFace 0 x) h.upperHalf
  have hR' := h.hasFrameConfig_stack hP' hQ'
  obtain ⟨φ₂, hφ₂⟩ := exists_standardSlide _ hP' S'
  obtain ⟨φ₀, hφ₀⟩ := exists_standardSlide _ hQ' T'
  obtain ⟨φ₁, hφ₁⟩ := exists_standardSlide _ hR' (S'.stack T')
  have hat := columnStack_at x rfl rfl rfl h ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hφ₂ hφ₀ hφ₁
  obtain ⟨d₂, hd₂⟩ := hP'.exists_wordSlide (SlidesFrame.hasConfig hf₂).2 S' S
  obtain ⟨d₀, hd₀⟩ := hQ'.exists_wordSlide (SlidesFrame.hasConfig hf₀).2 T' T
  obtain ⟨d₁, hd₁⟩ := hR'.exists_wordSlide (SlidesFrame.hasConfig hf₁).2 (S'.stack T') (S.stack T)
  obtain rfl : φ₂.hom ≫ d₂ = f₂ := (SlidesFrame.comp hφ₂ hd₂).unique hf₂
  obtain rfl : φ₀.hom ≫ d₀ = f₀ := (SlidesFrame.comp hφ₀ hd₀).unique hf₀
  obtain rfl : φ₁.hom ≫ d₁ = f₁ := (SlidesFrame.comp hφ₁ hd₁).unique hf₁
  have ht := comp_eqToHom_of_heq_tensor (X := wordObj _) (X' := wordObj _)
    (h.heq_tensor_stackSlide_spans s hd₁ hd₂ hd₀) (wordObj_stack S' T') (wordObj_stack S T)
  refine (tensorHom_comp_tensorHom _ _ _ _).symm.trans
    ((congrArg (· ≫ (d₂ ⊗ₘ d₀)) hat).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg _ ?_)
  exact (Category.assoc _ _ _).trans
    ((congrArg (φ₁.hom ≫ ·) ht.symm).trans (Category.assoc _ _ _).symm)

end HigherFusion.Ribbon

end
