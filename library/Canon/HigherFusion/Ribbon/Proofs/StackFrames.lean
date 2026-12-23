import Canon.HigherFusion.Ribbon.Proofs.SplitFrames
import Canon.HigherFusion.Ribbon.Proofs.StackReadings

/-!
# Frames cut at the middle interval of the second direction

On a level `2` of the second direction a frame symmetric about a point of the middle interval has
halves that are frames of the two short faces, and is a frame of the long one.  Its configurations
are the stacked ones and its slides and classes between places the tensor products.

## Main definitions

* `HigherFusion.Ribbon.rowFrame`: frames given in the second direction.

## Main results

* `HigherFusion.Ribbon.IsSplitAt.hasFrameConfig_stack`.
* `HigherFusion.Ribbon.IsSplitAt.heq_tensor_stackPlace`,
  `HigherFusion.Ribbon.IsSplitAt.heq_tensor_stackSlide`.
-/

open CategoryTheory Simplicial Opposite Set Function HigherBord
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

open TangleB

variable {k : Fin 3 → ℕ} {n : SimplexCategory} {l : ℕ}

/-- The frame from `L` to `R` in the second direction, standard in the first. -/
def rowFrame {I : ∀ i, IntSimplex (k i) l} {L R : ExtSimplex l → ℝ} (h : IsSpan (I 1) L R) :
    BoxFrame I where
  left j p := if j = 1 then L p else frameLeft (I j.castSucc) p
  width j p := if j = 1 then R p - L p else frameWidth (I j.castSucc) p
  smooth_left j := by
    split_ifs
    exacts [h.smooth_left, (isSmooth_frame _).1]
  smooth_width j := by
    split_ifs
    exacts [h.smooth_right.sub h.smooth_left, (isSmooth_frame _).2.1]
  width_pos j p := by
    split_ifs
    exacts [sub_pos.2 (h.lt p), frameWidth_pos _ p]
  contains j p := by
    split_ifs with hj
    · subst hj
      exact ⟨h.le p, by simpa using h.ge p⟩
    · exact frame_contains _ p

/-- The selection of a face in the second direction keeps all but that direction. -/
theorem keeps_rowSelect (d : Fin 3) (i : Fin 3) (hi : i ≠ 1) :
    secondSelect (SimplexCategory.δ d) ⦋1⦌ n i 0 = 0 ∧
      secondSelect (SimplexCategory.δ d) ⦋1⦌ n i (Fin.last _) = Fin.last _ := by
  obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
  exacts [⟨rfl, rfl⟩, absurd rfl hi, ⟨rfl, rfl⟩]

/-- The long face in the second direction keeps the frames. -/
theorem keepsFrame_longRow :
    KeepsFrame (secondSelect (SimplexCategory.δ (1 : Fin 3)) ⦋1⦌ n) := fun j => by
  fin_cases j <;> exact ⟨rfl, rfl⟩

variable {τ : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋2⦌ n) l}

/-- A face of a simplex of the level `2` in the second direction. -/
abbrev rowFace (d : Fin 3) (τ : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋2⦌ n) l) :
    OrientedTangSimplex (columnLevel ⦋1⦌ ⦋1⦌ n) l :=
  τ.reindex (secondSelect (SimplexCategory.δ d) ⦋1⦌ n)

namespace IsSplitAt

variable {c V c' V' : ExtSimplex l → ℝ} (h : IsSplitAt (τ.I 1) c V)
  (h' : IsSplitAt (τ.I 1) c' V')

/-- The span of the whole frame in the second direction. -/
theorem spanRow (h : IsSplitAt (τ.I 1) c V) : IsSpan (τ.I 1) (c - V) (c + V) :=
  ⟨h.smooth.sub h.smooth_width, h.smooth.add h.smooth_width,
    fun p => by simp only [Pi.sub_apply, Pi.add_apply]; linarith [h.pos p], h.le, h.ge⟩

/-- The span of the lower half. -/
theorem spanLower (h : IsSplitAt (τ.I 1) c V) : IsSpan ((rowFace 2 τ).I 1) (c - V) c :=
  ⟨h.smooth.sub h.smooth_width, h.smooth, fun p => by simp only [Pi.sub_apply]; linarith [h.pos p],
    h.le, fun p => (h.mem p).1⟩

/-- The span of the upper half. -/
theorem spanUpper (h : IsSplitAt (τ.I 1) c V) : IsSpan ((rowFace 0 τ).I 1) c (c + V) :=
  ⟨h.smooth, h.smooth.add h.smooth_width, fun p => by simp only [Pi.add_apply]; linarith [h.pos p],
    fun p => (h.mem p).2, h.ge⟩

/-- The frame of the simplex. -/
abbrev wholeRow (h : IsSplitAt (τ.I 1) c V) : BoxFrame τ.I :=
  rowFrame h.spanRow

/-- The frame of the long face. -/
abbrev longRow (h : IsSplitAt (τ.I 1) c V) : BoxFrame (rowFace 1 τ).I :=
  h.wholeRow.reindex keepsFrame_longRow

/-- The frame of the lower face. -/
abbrev lowerHalf (h : IsSplitAt (τ.I 1) c V) : BoxFrame (rowFace 2 τ).I :=
  rowFrame h.spanLower

/-- The frame of the upper face. -/
abbrev upperHalf (h : IsSplitAt (τ.I 1) c V) : BoxFrame (rowFace 0 τ).I :=
  rowFrame h.spanUpper

include h h'

/-- Sweeps between such frames are cut at the middle interval. -/
theorem isStackSplit_framedSweep {e : ℝ × ℝ → ℝ} (he : ∀ z, e z ∈ Icc (0 : ℝ) 1)
    (i : Fin 3 → Fin (n.len + 1)) (ρ : ℝ × ℝ → ExtSimplex l) (d : Fin 2 → ℝ × ℝ → ℝ) :
    IsStackSplit τ (secondSelect (SimplexCategory.δ (2 : Fin 3)) ⦋1⦌ n)
      (secondSelect (SimplexCategory.δ (0 : Fin 3)) ⦋1⦌ n)
      (framedSweep τ.I h.wholeRow h'.wholeRow e i ρ d) (1 : Fin 3) where
  lower := ⟨rfl, rfl⟩
  upper := ⟨rfl, rfl⟩
  keeps₁ := keeps_rowSelect 2
  keeps₂ := keeps_rowSelect 0
  onto₁ := fun m => ⟨m, rfl⟩
  onto₂ := fun m => ⟨m, rfl⟩
  cut := fun z => by
    obtain ⟨e0, e1⟩ := he z
    have hmix : ∀ {A B : ℝ}, c (ρ z) ∈ Icc A B → c' (ρ z) ∈ Icc A B →
        (1 - e z) * c (ρ z) + e z * c' (ρ z) ∈ Icc A B := fun {A B} hA hB =>
      convex_Icc A B hA hB (sub_nonneg.2 e1) e0 (sub_add_cancel 1 (e z))
    refine mem_of_eq_of_mem ?_ (hmix (h.mem (ρ z)) (h'.mem (ρ z)))
    show (1 - e z) * (c (ρ z) - V (ρ z)) + e z * (c' (ρ z) - V' (ρ z)) +
      ((1 - e z) * (c (ρ z) + V (ρ z) - (c (ρ z) - V (ρ z))) +
        e z * (c' (ρ z) + V' (ρ z) - (c' (ρ z) - V' (ρ z)))) / 2 = _
    ring

/-- The halves of such sweeps are the sweeps in the halves of the frames. -/
theorem half_framedSweep (e : ℝ × ℝ → ℝ) (i : Fin 3 → Fin (n.len + 1))
    (ρ : ℝ × ℝ → ExtSimplex l) (d : Fin 2 → ℝ × ℝ → ℝ) :
    (framedSweep τ.I h.wholeRow h'.wholeRow e i ρ d).half 0 =
        framedSweep (rowFace 2 τ).I h.lowerHalf h'.lowerHalf e i ρ d ∧
      (framedSweep τ.I h.wholeRow h'.wholeRow e i ρ d).half (1 / 2) =
        framedSweep (rowFace 0 τ).I h.upperHalf h'.upperHalf e i ρ d := by
  constructor <;>
  · simp only [PathChart.half, framedSweep, PathChart.mk.injEq]
    refine ⟨rfl, rfl, trivial, funext fun j => funext fun z => ?_,
      funext fun j => funext fun z => ?_⟩ <;>
    · fin_cases j <;> simp [rowFrame]
      all_goals first | rfl | ring

omit h' in
/-- **Configurations in a frame cut at the middle interval** are stacks. -/
theorem hasFrameConfig_stack {p : ExtSimplex l} {i : Fin (n.len + 1)} {a b : ℕ}
    {P : PointConfig a} {Q : PointConfig b}
    (hP : HasFrameConfig (rowFace 2 τ) h.lowerHalf p i P)
    (hQ : HasFrameConfig (rowFace 0 τ) h.upperHalf p i Q) :
    HasFrameConfig (rowFace 1 τ) h.longRow p i (P.stack Q) := by
  refine (hasFrameConfig_reindex_iff keepsFrame_longRow).2 ?_
  have transfer : ∀ {k : Fin 3 → ℕ} {m : ℕ} {σ : OrientedTangSimplex k l} {D D' : PathChart l}
      {R : PointConfig m}, D.rest (0, 0) = D'.rest (0, 0) → IsEndOf σ D' (0, 0) R →
      IsEndOf σ D (0, 0) R := fun e hR => by
    unfold IsEndOf
    rw [e]
    exact hR
  have hD : IsReading τ.I (frameSlide h.wholeRow h.wholeRow p i) := isReading_frameSlide
  obtain ⟨e₁, e₂⟩ := h.half_framedSweep h (step (fun _ => 8) fun _ => 5 / 2) (fun _ => i)
    (fun _ => p) fun _ _ => 0
  exact transfer (D' := frameSlide h.wholeRow h.wholeRow p i) (D := restFramed h.wholeRow p i)
    (frameSlide_rest (F := h.wholeRow) (G := h.wholeRow) (p := p) (i := i)).1.symm
    ((h.isStackSplit_framedSweep h (step_mem _ _) (fun _ => i) (fun _ => p) fun _ _ => 0).isEndOf
      hD (q := (0, 0)) (hD.waits 0 0 (by norm_num) (by simp))
      (transfer (D' := restFramed h.lowerHalf p i) ((congrArg (fun E : PathChart l => E.rest (0, 0))
        e₁).trans (frameSlide_rest (F := h.lowerHalf) (G := h.lowerHalf) (p := p) (i := i)).1) hP)
      (transfer (D' := restFramed h.upperHalf p i) ((congrArg (fun E : PathChart l => E.rest (0, 0))
        e₂).trans (frameSlide_rest (F := h.upperHalf) (G := h.upperHalf) (p := p) (i := i)).1)
        hQ))

variable {a b a' b' : ℕ} {P : PointConfig a} {Q : PointConfig b} {P' : PointConfig a'}
  {Q' : PointConfig b'} {S : Straightening P} {T : Straightening Q} {S' : Straightening P'}
  {T' : Straightening Q'}

omit h' in
/-- **Classes between places in such a frame** are tensor products. -/
theorem heq_tensor_stackPlace {p q : ExtSimplex l} {i j : Fin (n.len + 1)} (hij : i ≤ j)
    {f : FramedHom (S.stack T).word (S'.stack T').word}
    (hf : JoinsFramed (rowFace 1 τ) h.longRow p q i j (S.stack T) (S'.stack T') f)
    {f₂ : FramedHom S.word S'.word}
    (h₂ : JoinsFramed (rowFace 2 τ) h.lowerHalf p q i j S S' f₂)
    {f₀ : FramedHom T.word T'.word}
    (h₀ : JoinsFramed (rowFace 0 τ) h.upperHalf p q i j T T' f₀) :
    HEq f (FramedHom.tensor f₂ f₀) := by
  have hσ : ReadsAs τ (framedPlace h.wholeRow p q i j) (S.stack T) (S'.stack T') 0 f :=
    hf.of_reindex keepsFrame_longRow hij
  obtain ⟨e₂, e₀⟩ := h.half_framedSweep h (fun _ => 0) ![i, j, j]
    (fun z => wayPoint p q q (step (fun _ => 8) (fun _ => 5 / 2) z) 0)
    fun _ => step (fun _ => 8) fun _ => 9 / 2
  exact (h.isStackSplit_framedSweep h (fun _ => ⟨le_rfl, zero_le_one⟩) _ _ _).heq_tensor (by simp)
    hσ (e₂.symm ▸ h₂) (e₀.symm ▸ h₀)

/-- **Slides between such frames** are tensor products. -/
theorem heq_tensor_stackSlide {p : ExtSimplex l} {i : Fin (n.len + 1)}
    {f : FramedHom (S.stack T).word (S'.stack T').word}
    (hf : SlidesFrame (rowFace 1 τ) h.longRow h'.longRow p i (S.stack T) (S'.stack T') f)
    {f₂ : FramedHom S.word S'.word}
    (h₂ : SlidesFrame (rowFace 2 τ) h.lowerHalf h'.lowerHalf p i S S' f₂)
    {f₀ : FramedHom T.word T'.word}
    (h₀ : SlidesFrame (rowFace 0 τ) h.upperHalf h'.upperHalf p i T T' f₀) :
    HEq f (FramedHom.tensor f₂ f₀) := by
  have hσ : ReadsAs τ (frameSlide h.wholeRow h'.wholeRow p i) (S.stack T) (S'.stack T') 0 f :=
    hf.of_reindex keepsFrame_longRow
  obtain ⟨e₂, e₀⟩ := h.half_framedSweep h' (step (fun _ => 8) fun _ => 5 / 2) (fun _ => i)
    (fun _ => p) fun _ _ => 0
  exact (h.isStackSplit_framedSweep h' (step_mem _ _) _ _ _).heq_tensor (by simp) hσ
    (e₂.symm ▸ h₂) (e₀.symm ▸ h₀)

end IsSplitAt

end HigherFusion.Ribbon

end
