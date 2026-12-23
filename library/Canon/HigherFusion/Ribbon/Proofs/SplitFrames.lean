import Canon.HigherFusion.Ribbon.Proofs.ColumnLevels
import Canon.HigherFusion.Ribbon.Proofs.SpanFrames
import Canon.HigherFusion.Ribbon.Proofs.SplitReadings

/-!
# Frames split at the middle interval

On a level `2` of the first direction a frame symmetric about a point of the middle interval has
halves that are frames of the two short faces, and is a frame of the long one.  Its configurations
are the juxtaposed ones and its slides and classes between places the tensor products.

## Main definitions

* `HigherFusion.Ribbon.IsSplitAt`: the centre and half-width of such a frame.

## Main results

* `HigherFusion.Ribbon.IsSplitAt.hasFrameConfig`.
* `HigherFusion.Ribbon.IsSplitAt.heq_tensor_place`,
  `HigherFusion.Ribbon.IsSplitAt.heq_tensor_slide`.
-/

open CategoryTheory Simplicial Opposite Set Function HigherBord
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

open TangleB

variable {n : SimplexCategory} {l : ℕ}

/-- The centre `c` and half the width `V` of a frame split at the middle interval. -/
structure IsSplitAt (J : IntSimplex 2 l) (c V : ExtSimplex l → ℝ) : Prop where
  smooth : ExtSimplex.IsSmooth c
  smooth_width : ExtSimplex.IsSmooth V
  pos : ∀ p, 0 < V p
  mem : ∀ p, c p ∈ Icc (J.a 1 p) (J.b 1 p)
  le : ∀ p, c p - V p ≤ J.b 0 p
  ge : ∀ p, J.a 2 p ≤ c p + V p

/-- The selection of a face in the first direction keeps all but that direction. -/
theorem keeps_faceSelect (d : Fin 3) (i : Fin 3) (hi : i ≠ 0) :
    firstSelect (SimplexCategory.δ d) ⦋1⦌ n i 0 = 0 ∧
      firstSelect (SimplexCategory.δ d) ⦋1⦌ n i (Fin.last _) = Fin.last _ := by
  obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
  exacts [absurd rfl hi, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩]

/-- The long face keeps the frames. -/
theorem keepsFrame_longFace :
    KeepsFrame (firstSelect (SimplexCategory.δ (1 : Fin 3)) ⦋1⦌ n) := fun j => by
  fin_cases j <;> exact ⟨rfl, rfl⟩

variable {τ : OrientedTangSimplex (columnLevel ⦋2⦌ ⦋1⦌ n) l}

/-- A face of a simplex of the level `2`. -/
abbrev levelFace (d : Fin 3) (τ : OrientedTangSimplex (columnLevel ⦋2⦌ ⦋1⦌ n) l) :
    OrientedTangSimplex (columnLevel ⦋1⦌ ⦋1⦌ n) l :=
  τ.reindex (firstSelect (SimplexCategory.δ d) ⦋1⦌ n)

namespace IsSplitAt

variable {c V c' V' : ExtSimplex l → ℝ} (h : IsSplitAt (τ.I 0) c V)
  (h' : IsSplitAt (τ.I 0) c' V')

/-- The span of the whole frame. -/
theorem span (h : IsSplitAt (τ.I 0) c V) : IsSpan (τ.I 0) (c - V) (c + V) :=
  ⟨h.smooth.sub h.smooth_width, h.smooth.add h.smooth_width,
    fun p => by simp only [Pi.sub_apply, Pi.add_apply]; linarith [h.pos p], h.le, h.ge⟩

/-- The span of the left half. -/
theorem spanLeft (h : IsSplitAt (τ.I 0) c V) : IsSpan ((levelFace 2 τ).I 0) (c - V) c :=
  ⟨h.smooth.sub h.smooth_width, h.smooth, fun p => by simp only [Pi.sub_apply]; linarith [h.pos p],
    h.le, fun p => (h.mem p).1⟩

/-- The span of the right half. -/
theorem spanRight (h : IsSplitAt (τ.I 0) c V) : IsSpan ((levelFace 0 τ).I 0) c (c + V) :=
  ⟨h.smooth, h.smooth.add h.smooth_width, fun p => by simp only [Pi.add_apply]; linarith [h.pos p],
    fun p => (h.mem p).2, h.ge⟩

/-- The frame of the simplex. -/
abbrev whole (h : IsSplitAt (τ.I 0) c V) : BoxFrame τ.I :=
  spanFrame h.span

/-- The frame of the long face. -/
abbrev long (h : IsSplitAt (τ.I 0) c V) : BoxFrame (levelFace 1 τ).I :=
  h.whole.reindex keepsFrame_longFace

/-- The frame of the left face. -/
abbrev leftHalf (h : IsSplitAt (τ.I 0) c V) : BoxFrame (levelFace 2 τ).I :=
  spanFrame h.spanLeft

/-- The frame of the right face. -/
abbrev rightHalf (h : IsSplitAt (τ.I 0) c V) : BoxFrame (levelFace 0 τ).I :=
  spanFrame h.spanRight

include h h'

/-- Sweeps between split frames are split. -/
theorem isSplit_framedSweep {e : ℝ × ℝ → ℝ} (he : ∀ z, e z ∈ Icc (0 : ℝ) 1)
    (i : Fin 3 → Fin (n.len + 1)) (ρ : ℝ × ℝ → ExtSimplex l) (d : Fin 2 → ℝ × ℝ → ℝ) :
    IsSplit τ (firstSelect (SimplexCategory.δ (2 : Fin 3)) ⦋1⦌ n)
      (firstSelect (SimplexCategory.δ (0 : Fin 3)) ⦋1⦌ n)
      (framedSweep τ.I h.whole h'.whole e i ρ d) := by
  have mix : ∀ z {x y : ℝ} (u v : ℝ), x ≤ u → y ≤ v →
      (1 - e z) * x + e z * y ≤ (1 - e z) * u + e z * v := fun z x y u v hx hy =>
    add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.2 (he z).2))
      (mul_le_mul_of_nonneg_left hy (he z).1)
  have self : ∀ z (x : ℝ), (1 - e z) * x + e z * x = x := fun z x => by ring
  have mid : ∀ z, (τ.I 0).a 1 (ρ z) ≤ (1 - e z) * c (ρ z) + e z * c' (ρ z) ∧
      (1 - e z) * c (ρ z) + e z * c' (ρ z) ≤ (τ.I 0).b 1 (ρ z) := fun z =>
    ⟨(self z _).ge.trans (mix z _ _ (h.mem _).1 (h'.mem _).1),
      (mix z _ _ (h.mem _).2 (h'.mem _).2).trans (self z _).le⟩
  have low : ∀ z, (1 - e z) * (c - V) (ρ z) + e z * (c' - V') (ρ z) ≤ (τ.I 0).b 0 (ρ z) :=
    fun z => (mix z _ _ (h.le _) (h'.le _)).trans (self z _).le
  have high : ∀ z, (τ.I 0).a 2 (ρ z) ≤ (1 - e z) * (c + V) (ρ z) + e z * (c' + V') (ρ z) :=
    fun z => (self z _).ge.trans (mix z _ _ (h.ge _) (h'.ge _))
  refine ⟨⟨one_half_pos, le_rfl, by norm_num, keeps_faceSelect 2, fun m => ⟨m, rfl⟩,
      fun z => ?_, .inl rfl, .inr fun z => ?_⟩,
    ⟨one_half_pos, one_half_pos.le, by norm_num, keeps_faceSelect 0, fun m => ⟨m, rfl⟩,
      fun z => ?_, .inr fun z => ?_, .inl rfl⟩, fun z => ⟨1, ?_⟩⟩
  all_goals
    obtain ⟨m1, m2⟩ := mid z
    have l0 := low z
    have h0 := high z
    simp only [framedSweep, spanFrame, if_true, Pi.sub_apply, Pi.add_apply] at l0 h0 ⊢
  · refine ⟨?_, ?_⟩
    · show _ ≤ (τ.I 0).b 0 (ρ z)
      linarith
    · show (τ.I 0).a 1 (ρ z) ≤ _
      linarith
  · show _ ≤ (τ.I 0).b 1 (ρ z)
    linarith
  · refine ⟨?_, ?_⟩
    · show _ ≤ (τ.I 0).b 1 (ρ z)
      linarith
    · show (τ.I 0).a 2 (ρ z) ≤ _
      linarith
  · show (τ.I 0).a 1 (ρ z) ≤ _
    linarith
  · exact ⟨by linarith, by linarith⟩

/-- The halves of such sweeps are the sweeps in the halves of the frames. -/
theorem part_framedSweep (e : ℝ × ℝ → ℝ) (i : Fin 3 → Fin (n.len + 1))
    (ρ : ℝ × ℝ → ExtSimplex l) (d : Fin 2 → ℝ × ℝ → ℝ) :
    (framedSweep τ.I h.whole h'.whole e i ρ d).part 0 (1 / 2) =
        framedSweep (levelFace 2 τ).I h.leftHalf h'.leftHalf e i ρ d ∧
      (framedSweep τ.I h.whole h'.whole e i ρ d).part (1 / 2) (1 / 2) =
        framedSweep (levelFace 0 τ).I h.rightHalf h'.rightHalf e i ρ d := by
  constructor <;>
  · simp only [PathChart.part, framedSweep, PathChart.mk.injEq]
    refine ⟨rfl, rfl, trivial, funext fun j => funext fun z => ?_,
      funext fun j => funext fun z => ?_⟩ <;>
    · fin_cases j <;> simp [spanFrame]
      all_goals first | rfl | ring

omit h' in
/-- **Configurations in a split frame** are juxtapositions, with half the speeds. -/
theorem hasFrameConfig {p : ExtSimplex l} {i : Fin (n.len + 1)} {a b : ℕ} {P : PointConfig a}
    {Q : PointConfig b} (hP : HasFrameConfig (levelFace 2 τ) h.leftHalf p i P)
    (hQ : HasFrameConfig (levelFace 0 τ) h.rightHalf p i Q) :
    HasFrameConfig (levelFace 1 τ) h.long p i ((P.juxtapose Q).rescale one_half_pos) := by
  refine (hasFrameConfig_reindex_iff keepsFrame_longFace).2 ?_
  have transfer : ∀ {k : Fin 3 → ℕ} {m : ℕ} {σ : OrientedTangSimplex k l} {D D' : PathChart l}
      {R : PointConfig m}, D.rest (0, 0) = D'.rest (0, 0) → IsEndOf σ D' (0, 0) R →
      IsEndOf σ D (0, 0) R := fun e hR => by
    unfold IsEndOf
    rw [e]
    exact hR
  have hD : IsReading τ.I (frameSlide h.whole h.whole p i) := isReading_frameSlide
  obtain ⟨e₁, e₂⟩ := h.part_framedSweep h (step (fun _ => 8) fun _ => 5 / 2) (fun _ => i)
    (fun _ => p) fun _ _ => 0
  exact transfer (D' := frameSlide h.whole h.whole p i) (D := restFramed h.whole p i)
    (frameSlide_rest (F := h.whole) (G := h.whole) (p := p) (i := i)).1.symm
    ((h.isSplit_framedSweep h (step_mem _ _) (fun _ => i) (fun _ => p) fun _ _ => 0).isEndOf hD
      (q := (0, 0)) (hD.waits 0 0 (by norm_num) (by simp))
      (transfer (D' := restFramed h.leftHalf p i) ((congrArg (fun E : PathChart l => E.rest (0, 0))
        e₁).trans (frameSlide_rest (F := h.leftHalf) (G := h.leftHalf) (p := p) (i := i)).1) hP)
      (transfer (D' := restFramed h.rightHalf p i) ((congrArg (fun E : PathChart l => E.rest (0, 0))
        e₂).trans (frameSlide_rest (F := h.rightHalf) (G := h.rightHalf) (p := p) (i := i)).1) hQ))

variable {a b a' b' : ℕ} {P : PointConfig a} {Q : PointConfig b} {P' : PointConfig a'}
  {Q' : PointConfig b'} {S : Straightening P} {T : Straightening Q} {S' : Straightening P'}
  {T' : Straightening Q'}

omit h' in
/-- **Classes between places in a split frame** are tensor products. -/
theorem heq_tensor_place {p q : ExtSimplex l} {i j : Fin (n.len + 1)} (hij : i ≤ j)
    {f : FramedHom ((S.juxtapose T).rescale (c := 1 / 2) one_half_pos).word
      ((S'.juxtapose T').rescale (c := 1 / 2) one_half_pos).word}
    (hf : JoinsFramed (levelFace 1 τ) h.long p q i j ((S.juxtapose T).rescale one_half_pos)
      ((S'.juxtapose T').rescale one_half_pos) f)
    {f₂ : FramedHom S.word S'.word}
    (h₂ : JoinsFramed (levelFace 2 τ) h.leftHalf p q i j S S' f₂)
    {f₀ : FramedHom T.word T'.word}
    (h₀ : JoinsFramed (levelFace 0 τ) h.rightHalf p q i j T T' f₀) :
    HEq f (FramedHom.tensor f₂ f₀) := by
  have hσ : ReadsAs τ (framedPlace h.whole p q i j) ((S.juxtapose T).rescale one_half_pos)
      ((S'.juxtapose T').rescale one_half_pos) 0 f := hf.of_reindex keepsFrame_longFace hij
  obtain ⟨e₂, e₀⟩ := h.part_framedSweep h (fun _ => 0) ![i, j, j]
    (fun z => wayPoint p q q (step (fun _ => 8) (fun _ => 5 / 2) z) 0)
    fun _ => step (fun _ => 8) fun _ => 9 / 2
  exact (h.isSplit_framedSweep h (fun _ => ⟨le_rfl, zero_le_one⟩) _ _ _).heq_tensor (by simp) hσ
    (e₂.symm ▸ h₂) (e₀.symm ▸ h₀)

/-- **Slides between split frames** are tensor products. -/
theorem heq_tensor_slide {p : ExtSimplex l} {i : Fin (n.len + 1)}
    {f : FramedHom ((S.juxtapose T).rescale (c := 1 / 2) one_half_pos).word
      ((S'.juxtapose T').rescale (c := 1 / 2) one_half_pos).word}
    (hf : SlidesFrame (levelFace 1 τ) h.long h'.long p i ((S.juxtapose T).rescale one_half_pos)
      ((S'.juxtapose T').rescale one_half_pos) f)
    {f₂ : FramedHom S.word S'.word}
    (h₂ : SlidesFrame (levelFace 2 τ) h.leftHalf h'.leftHalf p i S S' f₂)
    {f₀ : FramedHom T.word T'.word}
    (h₀ : SlidesFrame (levelFace 0 τ) h.rightHalf h'.rightHalf p i T T' f₀) :
    HEq f (FramedHom.tensor f₂ f₀) := by
  have hσ : ReadsAs τ (frameSlide h.whole h'.whole p i) ((S.juxtapose T).rescale one_half_pos)
      ((S'.juxtapose T').rescale one_half_pos) 0 f := hf.of_reindex keepsFrame_longFace
  obtain ⟨e₂, e₀⟩ := h.part_framedSweep h' (step (fun _ => 8) fun _ => 5 / 2) (fun _ => i)
    (fun _ => p) fun _ _ => 0
  exact (h.isSplit_framedSweep h' (step_mem _ _) _ _ _).heq_tensor (by simp) hσ
    (e₂.symm ▸ h₂) (e₀.symm ▸ h₀)

end IsSplitAt

end HigherFusion.Ribbon

end
