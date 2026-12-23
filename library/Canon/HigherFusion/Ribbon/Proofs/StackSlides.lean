import Canon.HigherFusion.Ribbon.Proofs.EndsStack
import Canon.HigherFusion.Ribbon.Proofs.SpanFrames
import Canon.HigherFusion.Ribbon.Proofs.MovedSlides

/-!
# Slides from a half to a frame

A frame in the second direction and its lower or upper half differ by an affine change of the
second coordinate.  Next to no points the slide from the half to the frame carries a straightening
into a stack with the identity as class: along the slide each line follows the change, and the
motion to the juxtaposition grows with it.

## Main definitions

* `HigherFusion.Ribbon.blockPlace`, `HigherFusion.Ribbon.EndMoves.squeezed`: points squeezed into
  a block.
* `HigherFusion.Ribbon.Straightening.IsSqueezedBy`: a straightening preceded by a squeeze.

## Main results

* `HigherFusion.Ribbon.Straightening.IsSqueezedBy.exists_slidesFrame`.
* `HigherFusion.Ribbon.Straightening.exists_slidesFrame_stack_right`,
  `HigherFusion.Ribbon.Straightening.exists_slidesFrame_stack_left`.
-/

open Set Filter Topology Function
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.Ribbon

open HigherBord TangleB

variable {m n : ℕ}

/-- A point in the block that has slid by the share `σ` towards the side `α` and has shrunk by
the share `ρ` towards the side `β`. -/
def blockPlace (α β σ ρ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (α * σ / 2 + (1 - σ / 2) * p.1, β * ρ / 2 + (1 - ρ / 2) * p.2)

/-- A framing vector in that block. -/
def blockFrame (σ ρ : ℝ) (f : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - σ / 2) * f.1, (1 - ρ / 2) * f.2)

/-- How much a half has shrunk at the share `w` of the slide to the frame. -/
def squeezeShare (w : ℝ) : ℝ :=
  2 * w / (1 + w)

/-- Shares lie between zero and one. -/
theorem squeezeShare_mem {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) : squeezeShare w ∈ Icc (0 : ℝ) 1 := by
  have h : 0 < 1 + w := by linarith [hw.1]
  simp only [squeezeShare, mem_Icc, le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> linarith [hw.1, hw.2]

/-- Moving points at reparametrised times in a moving block. -/
def EndMoves.squeezed (Γ : EndMoves m) {α β : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (-1 : ℝ) 1) {τ σ ρ : ℝ × ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hσ : ContDiff ℝ ∞ σ)
    (hρ : ContDiff ℝ ∞ ρ) (hσ' : ∀ q, σ q ∈ Icc (0 : ℝ) 1) (hρ' : ∀ q, ρ q ∈ Icc (0 : ℝ) 1) :
    EndMoves m where
  point i q := blockPlace α β (σ q) (ρ q) (Γ.point i (τ q, 0))
  frame i q := blockFrame (σ q) (ρ q) (Γ.frame i (τ q, 0))
  speed := Γ.speed
  point_contDiff i := by
    have h := (Γ.point_contDiff i).comp (hτ.prodMk (contDiff_const (c := (0 : ℝ))))
    exact (((contDiff_const.mul hσ).div_const _).add
      ((contDiff_const.sub (hσ.div_const _)).mul h.fst)).prodMk
        (((contDiff_const.mul hρ).div_const _).add
          ((contDiff_const.sub (hρ.div_const _)).mul h.snd))
  frame_continuous i := by
    have h := (Γ.frame_continuous i).comp (hτ.continuous.prodMk (continuous_const (y := (0 : ℝ))))
    exact ((continuous_const.sub (hσ.continuous.div_const _)).mul
      (continuous_fst.comp h)).prodMk
        ((continuous_const.sub (hρ.continuous.div_const _)).mul (continuous_snd.comp h))
  speed_continuous := Γ.speed_continuous
  frame_ne i q h := by
    have h1 : 0 < 1 - σ q / 2 := by linarith [(hσ' q).2]
    have h2 : 0 < 1 - ρ q / 2 := by linarith [(hρ' q).2]
    exact Γ.frame_ne i _ (Prod.ext ((mul_eq_zero.1 (congrArg Prod.fst h :)).resolve_left h1.ne')
      ((mul_eq_zero.1 (congrArg Prod.snd h :)).resolve_left h2.ne'))
  speed_ne := Γ.speed_ne
  point_injective q i j h := by
    obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ h
    refine Γ.point_injective (τ q, 0) (Prod.ext ?_ ?_)
    · exact mul_left_cancel₀ (show (1 - σ q / 2) ≠ 0 by linarith [(hσ' q).2]) (by linarith)
    · exact mul_left_cancel₀ (show (1 - ρ q / 2) ≠ 0 by linarith [(hρ' q).2]) (by linarith)
  point_mem i q := by
    obtain ⟨⟨a0, a1⟩, b0, b1⟩ := Γ.point_mem i (τ q, 0)
    obtain ⟨s0, s1⟩ := hσ' q
    obtain ⟨r0, r1⟩ := hρ' q
    have hs : 0 < 1 - σ q / 2 := by linarith
    have hr : 0 < 1 - ρ q / 2 := by linarith
    have u1 := mul_pos hs a0
    have u2 := mul_pos hs (sub_pos.2 a1)
    have v1 := mul_pos hr (show 0 < (Γ.point i (τ q, 0)).2 + 1 by linarith)
    have v2 := mul_pos hr (sub_pos.2 b1)
    have w1 := mul_nonneg s0 hα.1
    have w2 := mul_nonneg s0 (sub_nonneg.2 hα.2)
    have w3 := mul_nonneg r0 (show 0 ≤ β + 1 by linarith [hβ.1])
    have w4 := mul_nonneg r0 (sub_nonneg.2 hβ.2)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [blockPlace] <;> linarith

namespace Straightening

variable {P : PointConfig m} {Q : PointConfig n}

/-- `T` is `S` preceded by the squeeze into the block at the sides `α` and `β`, with half the
speeds. -/
structure IsSqueezedBy (S : Straightening P) (T : Straightening Q) (α β : ℝ) : Prop where
  left_mem : α ∈ Icc (0 : ℝ) 1
  right_mem : β ∈ Icc (-1 : ℝ) 1
  card_eq : m = n
  moves : ∀ i s, T.moves.point (Fin.cast card_eq i) (s, 0) =
      blockPlace α β (slideAmount (precedeTime s 0).2) (1 - stretchAmount (precedeTime s 0).2)
        (S.moves.point i ((precedeTime s 0).1, 0)) ∧
    T.moves.frame (Fin.cast card_eq i) (s, 0) =
      blockFrame (slideAmount (precedeTime s 0).2) (1 - stretchAmount (precedeTime s 0).2)
        (S.moves.frame i ((precedeTime s 0).1, 0))
  speed : ∀ i, Q.speed (Fin.cast card_eq i) = P.speed i / 2

end Straightening

/-- The amounts at the ends of the slide of blocks. -/
theorem slide_stretch_ends : (slideAmount 0 = 0 ∧ stretchAmount 0 = 0) ∧
    slideAmount 1 = 1 ∧ stretchAmount 1 = 1 :=
  ⟨⟨Real.smoothTransition.zero_of_nonpos (by norm_num),
    Real.smoothTransition.zero_of_nonpos (by norm_num)⟩,
    Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.one_of_one_le (by norm_num)⟩

/-- A straightening preceded by stack moves is squeezed into the block of its half. -/
theorem Straightening.isSqueezedBy_stack_right {P : PointConfig m} {Q : PointConfig n} (hm : m = 0)
    (S : Straightening P) (T : Straightening Q) : T.IsSqueezedBy (S.stack T) 1 1 := by
  subst hm
  have hc : ∀ i, Fin.cast (Nat.zero_add n).symm i = Fin.natAdd 0 i := fun i => Fin.ext (by simp)
  obtain ⟨⟨z0, z1⟩, o0, o1⟩ := slide_stretch_ends
  refine ⟨⟨zero_le_one, le_rfl⟩, ⟨by norm_num, le_rfl⟩, (Nat.zero_add n).symm,
    fun i s => ?_, fun i => ?_⟩
  · rw [hc]
    simp only [Straightening.stack, Straightening.precede, precedeMoves, precedePoint, id]
    split_ifs with h
    · have e : (precedeTime s 0).2 = 1 := by
        simp only [precedeTime] at h ⊢
        simp [Real.smoothTransition.zero_of_nonpos (show 4 * s - 3 ≤ 0 by linarith)]
      rw [e, o0, o1]
      simp only [Straightening.juxtapose, EndMoves.juxtapose, halfPoint, blockPlace, blockFrame,
        Fin.addCases_right, Prod.mk.injEq]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring
    · obtain ⟨e1, e2⟩ := T.fixed i (precedeTime s 0).1 0 (by linarith [not_le.1 h])
      rw [e1, e2]
      simp only [stackMoves, BlockMove.apply, upperBlock, stackScale, blockPlace, blockFrame,
        Fin.addCases_right, Prod.mk.injEq, id]
      refine ⟨⟨?_, ?_⟩, trivial, ?_⟩ <;> ring
  · rw [hc]
    simp only [PointConfig.stack, stackMoves, stackScale, z1, Fin.addCases_right]
    ring

/-- The same below. -/
theorem Straightening.isSqueezedBy_stack_left {P : PointConfig m} {Q : PointConfig n} (hn : n = 0)
    (S : Straightening P) (T : Straightening Q) : S.IsSqueezedBy (S.stack T) 0 (-1) := by
  subst hn
  have hc : ∀ i, Fin.cast (Nat.add_zero m).symm i = Fin.castAdd 0 i := fun i => Fin.ext (by simp)
  obtain ⟨⟨z0, z1⟩, o0, o1⟩ := slide_stretch_ends
  refine ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by norm_num⟩, (Nat.add_zero m).symm,
    fun i s => ?_, fun i => ?_⟩
  · rw [hc]
    simp only [Straightening.stack, Straightening.precede, precedeMoves, precedePoint, id]
    split_ifs with h
    · have e : (precedeTime s 0).2 = 1 := by
        simp only [precedeTime] at h ⊢
        simp [Real.smoothTransition.zero_of_nonpos (show 4 * s - 3 ≤ 0 by linarith)]
      rw [e, o0, o1]
      simp only [Straightening.juxtapose, EndMoves.juxtapose, halfPoint, blockPlace, blockFrame,
        Fin.addCases_left, Prod.mk.injEq]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring
    · obtain ⟨e1, e2⟩ := S.fixed i (precedeTime s 0).1 0 (by linarith [not_le.1 h])
      rw [e1, e2]
      simp only [stackMoves, BlockMove.apply, lowerBlock, stackScale, blockPlace, blockFrame,
        Fin.addCases_left, Prod.mk.injEq, id]
      refine ⟨⟨?_, ?_⟩, trivial, ?_⟩ <;> ring
  · rw [hc]
    simp only [PointConfig.stack, stackMoves, stackScale, z1, Fin.addCases_left]
    ring

section Slide

variable {k : Fin 3 → ℕ} {l : ℕ} {σ : OrientedTangSimplex k l} {F G : BoxFrame σ.I}
  {p : ExtSimplex l} {i : Fin (k 2 + 1)} {P : PointConfig m}

/-- **Reading at a waiting place in a rectangle of another height.**  Where a path waits at a
place in a rectangle that differs from a frame in the second direction alone, its curves are the
lines over the changed points, and the speeds and framings are changed. -/
theorem HasFrameConfig.reading_row (hP : HasFrameConfig σ F p i P) {D : PathChart l}
    (hD : IsPathChart σ.I D) {x : EuclideanThree} {u : ℝ} (hx : height x ∈ Ioo (-1 : ℝ) 2)
    (hl : D.level (u, height x) = middle (σ.I 2) i p) (hp : D.point (u, height x) = p)
    (hs : D.speed (u, height x) = 0)
    (h0 : D.left 0 (u, height x) = F.left 0 p ∧ D.width 0 (u, height x) = F.width 0 p) :
    ((x, u) ∈ chartFamily D σ.M ↔ ∃ j, (toBox x).1 = (P.point j).1 ∧
      2 * ((D.left 1 (u, height x) + D.width 1 (u, height x) * (((toBox x).2.1 + 1) / 2) -
        F.left 1 p) / F.width 1 p) - 1 = (P.point j).2) ∧
    ∀ j, (toBox x).1 = (P.point j).1 →
      2 * ((D.left 1 (u, height x) + D.width 1 (u, height x) * (((toBox x).2.1 + 1) / 2) -
        F.left 1 p) / F.width 1 p) - 1 = (P.point j).2 →
      (∀ e : EuclideanThree, HigherBord.IsTangent (chartFamily D σ.M) (x, u) (e, 0) →
        height e = 1 → readTangent σ D (x, u) =
          (F.width 1 p / D.width 1 (u, height x) * P.speed j) • e) ∧
      readFraming σ D (x, u) = toBox.symm
        ((P.frame j).1, F.width 1 p / D.width 1 (u, height x) * (P.frame j).2, 0) := by
  set W := D.width 1 (u, height x)
  set W' := F.width 1 p
  have hW : 0 < W := hD.width_pos 1 _
  have hW' : 0 < W' := F.width_pos 1 p
  set z : EuclideanThree × ℝ :=
    (toBox.symm ((toBox x).1, 2 * ((D.left 1 (u, height x) + W * (((toBox x).2.1 + 1) / 2) -
      F.left 1 p) / W') - 1, height x), u)
  have hzh : height z.1 = height x := by simp [z, ← toBox_snd_snd]
  have hzc : z.1 0 = (toBox x).1 ∧ z.1 1 = 2 * ((D.left 1 (u, height x) +
      W * (((toBox x).2.1 + 1) / 2) - F.left 1 p) / W') - 1 := ⟨rfl, rfl⟩
  have hx' : paramHeight (x, u) = (u, height x) := rfl
  have htot : boxTotal D (x, u) = boxTotal (restFramed F p i) z := by
    refine Prod.ext rfl (Prod.ext (funext fun j => ?_) (by simp [boxTotal, restFramed, hx', hp]))
    obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) j
    · simp [boxTotal, boxCoord, restFramed, hx', h0.1, h0.2, hzc.1,
        show x 0 = (toBox x).1 from rfl]
    · simp only [boxTotal, boxCoord, restFramed, hx', hzc.2, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [show ∀ c : ℝ, (2 * c - 1 + 1) / 2 = c from fun c => by ring,
        mul_div_cancel₀ _ hW'.ne']
      simp [W, show x 1 = (toBox x).2.1 from rfl]
    · simp [boxTotal, boxCoord, restFramed, hx', hl]
  have hiff : (x, u) ∈ chartFamily D σ.M ↔ z ∈ chartFamily (restFramed F p i) σ.M := by
    simp only [chartFamily, mem_ofPred_eq, htot, hzh]
  have habove : ∀ j, z.1 = P.above j (height z.1) ↔ (toBox x).1 = (P.point j).1 ∧
      2 * ((D.left 1 (u, height x) + W * (((toBox x).2.1 + 1) / 2) - F.left 1 p) / W') - 1 =
        (P.point j).2 := fun j => by
    simp [z, PointConfig.above, Prod.ext_iff, ← toBox_snd_snd]
  refine ⟨(hiff.trans (hP.1 z (hzh ▸ hx))).trans (exists_congr habove), fun j hj hj' => ?_⟩
  have hj'' := (habove j).2 ⟨hj, hj'⟩
  have hz : z ∈ chartFamily (restFramed F p i) σ.M := (hP.1 z (hzh ▸ hx)).2 ⟨j, hj''⟩
  have hy := hiff.2 hz
  obtain ⟨ev, eν⟩ : readTangent σ (restFramed F p i) z = P.speed j • toBox.symm (0, 0, 1) ∧
      readFraming σ (restFramed F p i) z = toBox.symm ((P.frame j).1, (P.frame j).2, 0) :=
    hP.2 z hz (hzh ▸ hx) j hj''
  have hrest : IsPathChart σ.I (restFramed F p i) := (isReading_restFramed F p i).toIsPathChart
  have hr := isNormalRows_tangleRows σ
  have hrow : ∀ a, chartRow D (tangleRows σ) (x, u) a = fun b =>
      (![1, W / W', 1] : Fin 3 → ℝ) b *
        chartRow (restFramed F p i) (tangleRows σ) z a b := fun a => funext fun b => by
    obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) b <;>
      simp [chartRow, htot, pathFactor, restFramed, hx', hs, h0.2]
    field_simp
    rfl
  have hz2 : ∀ a, chartRow (restFramed F p i) (tangleRows σ) z a 2 = 0 := fun a => by
    simp [chartRow, pathFactor, restFramed]
  refine ⟨fun e he he1 => ?_, ?_⟩
  · have h := ((hrest.isCurveFamily rfl).unitTangent_spec (hr.orientsFibres hrest rfl) hz).2
    change rowCovector (restFramed F p i) (tangleRows σ) z
      (readTangent σ (restFramed F p i) z) = 1 at h
    rw [ev] at h
    refine ((hD.isCurveFamily rfl).eq_unitTangent (hr.orientsFibres hD rfl) hy
      (fun c' H hH => ?_) ?_).symm
    · rw [show (((W' / W * P.speed j) • e, 0) : EuclideanThree × ℝ) =
        (W' / W * P.speed j) • (e, 0) by simp, map_smul, he c' H hH, smul_zero]
    · have e2 : e 2 = 1 := he1
      simp only [rowCovector, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_three, cross_apply, hrow, map_smul, smul_eq_mul] at h ⊢
      simp [hz2, e2, toBox] at h ⊢
      field_simp
      linear_combination h
  · refine Eq.trans ?_ (congrArg (scaleCoords ![1, W' / W, 1]) eν) |>.trans
      (PiLp.ext fun b => ?_)
    · refine PiLp.ext fun b => ?_
      simp only [readFraming, rowFraming, hrow]
      obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) b <;>
        simp [scaleCoords_apply, cross_apply, dotProduct, Fin.sum_univ_three, hz2]
      all_goals field_simp
    · obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) b <;>
        simp [scaleCoords_apply, toBox]

variable {Q : PointConfig n} {S : Straightening P} {T : Straightening Q}

/-- **Slides that carry a straightening into a block.**  If `T` is `S` preceded by the squeeze
into a block and the frame `F` is the part of `G` that the block gives, the slide from `F` to `G`
is read between them with the class of the identity. -/
theorem Straightening.IsSqueezedBy.exists_slidesFrame {α β : ℝ} (h : S.IsSqueezedBy T α β)
    (hP : HasFrameConfig σ F p i P) (hleft : F.left 1 p = G.left 1 p + (1 + β) / 4 * G.width 1 p)
    (hwidth : F.width 1 p = G.width 1 p / 2)
    (hzero : F.left 0 p = G.left 0 p ∧ F.width 0 p = G.width 0 p) :
    ∃ f : FramedHom S.word T.word, SlidesFrame σ F G p i S T f ∧
      HEq f (FramedHom.strands S.word) := by
  obtain rfl := h.card_eq
  have hα := h.left_mem
  have hβ := h.right_mem
  set st := Real.smoothTransition
  set stop : ℝ → ℝ := fun s => (precedeTime s 0).2
  have hTp : ∀ j s, T.moves.point j (s, 0) = blockPlace α β (slideAmount (stop s))
        (1 - stretchAmount (stop s)) (S.moves.point j (4 * s - 1, 0)) ∧
      T.moves.frame j (s, 0) = blockFrame (slideAmount (stop s)) (1 - stretchAmount (stop s))
        (S.moves.frame j (4 * s - 1, 0)) := fun j s => by
    simpa [stop, precedeTime] using h.moves j s
  have hst0 : st 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hst1 : st 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hstop₀ : ∀ s ≤ (0 : ℝ), stop s = 1 := fun s hs => by
    simp [stop, precedeTime, Real.smoothTransition.zero_of_nonpos (show 4 * s - 3 ≤ 0 by linarith)]
  have hstop₁ : ∀ s, (1 : ℝ) ≤ s → stop s = 0 := fun s hs => by
    simp [stop, precedeTime,
      Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * s - 3 by linarith)]
  obtain ⟨⟨z0, z1⟩, o0, o1⟩ := slide_stretch_ends
  have hQ : ∀ j, Q.point j = blockPlace α β 0 1 (P.point j) ∧
      Q.frame j = blockFrame 0 1 (P.frame j) ∧ Q.speed j = P.speed j / 2 := fun j => by
    obtain ⟨e1, e2⟩ := hTp j 1
    rw [(T.fixed j 1 0 le_rfl).1, hstop₁ 1 le_rfl, z0, z1,
      (S.fixed j (4 * 1 - 1) 0 (by norm_num)).1, sub_zero] at e1
    rw [(T.fixed j 1 0 le_rfl).2, hstop₁ 1 le_rfl, z0, z1,
      (S.fixed j (4 * 1 - 1) 0 (by norm_num)).2, sub_zero] at e2
    exact ⟨e1, e2, by simpa using h.speed j⟩
  set e : ℝ → ℝ := fun t => step (fun _ => 8) (fun _ => 5 / 2) (0, t)
  have he : ContDiff ℝ ∞ e :=
    isWindow_move.smooth_step.1.comp (contDiff_const.prodMk contDiff_id)
  have he₀ : ∀ t < 1 / 4, e t = 0 := fun t ht => (isWindow_move.step_before ht.le).2
  have he₁ : ∀ t, 3 / 4 < t → e t = 1 := fun t ht => (isWindow_move.step_after ht.le).2
  have hst : ∀ t, st t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hsq : ∀ {w : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ w → (∀ q, w q ∈ Icc (0 : ℝ) 1) →
      ContDiff ℝ ∞ fun q => squeezeShare (w q) := fun {w} hw hw' =>
    (contDiff_const.mul hw).div (contDiff_const.add hw) fun q => by linarith [(hw' q).1]
  have hsnd : ContDiff ℝ ∞ fun q : ℝ × ℝ => st q.2 :=
    Real.smoothTransition.contDiff.comp contDiff_snd
  have hfst : ContDiff ℝ ∞ fun q : ℝ × ℝ => st (e q.1) :=
    (Real.smoothTransition.contDiff.comp he).comp contDiff_fst
  have hzero' : ContDiff ℝ ∞ fun _ : ℝ × ℝ => (0 : ℝ) := contDiff_const
  have hzero_mem : ∀ _ : ℝ × ℝ, (0 : ℝ) ∈ Icc (0 : ℝ) 1 := fun _ => ⟨le_rfl, zero_le_one⟩
  have hstop : ContDiff ℝ ∞ stop :=
    contDiff_const.sub ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
        (contDiff_const.sub contDiff_const))
  obtain ⟨⟨hslc, hstc⟩, hamount⟩ := slide_stretch_spec
  set Φ := P.still.squeezed hα hβ hzero' hzero' (hsq hsnd fun q => hst q.2) hzero_mem
    fun q => squeezeShare_mem (hst q.2)
  set Θ := S.moves.squeezed hα hβ
    (τ := fun q : ℝ × ℝ => (1 - st q.2) * q.1 + st q.2 * (4 * q.1 - 1))
    (σ := fun q : ℝ × ℝ => st q.2 * slideAmount (stop q.1))
    (ρ := fun q : ℝ × ℝ => squeezeShare (st q.2) * (1 - stretchAmount (stop q.1)))
    (((contDiff_const.sub hsnd).mul contDiff_fst).add
      (hsnd.mul ((contDiff_const.mul contDiff_fst).sub contDiff_const)))
    (hsnd.mul (hslc.comp hstop.fst'))
    ((hsq hsnd fun q => hst q.2).mul (contDiff_const.sub (hstc.comp hstop.fst')))
    (fun q => unitInterval.mul_mem (hst q.2) (hamount _).1)
    fun q => unitInterval.mul_mem (squeezeShare_mem (hst q.2))
      (Icc.mem_iff_one_sub_mem.1 (hamount _).2.1)
  set K := P.still.squeezed hα hβ hzero' hzero' (hsq hfst fun q => hst (e q.1)) hzero_mem
    fun q => squeezeShare_mem (hst (e q.1))
  have hsq0 : squeezeShare 0 = 0 := by simp [squeezeShare]
  have hsq1 : squeezeShare 1 = 1 := by norm_num [squeezeShare]
  -- the configuration at the end with the speeds at the start
  let P' : PointConfig m := { Q with speed := P.speed, speed_ne := P.speed_ne }
  let T' : Straightening P' :=
    { moves := { T.moves with
        speed := fun j _ => P.speed j
        speed_continuous := fun _ => continuous_const
        speed_ne := fun j _ => P.speed_ne j }
      base := T.base
      speed_eq := fun _ _ => rfl
      still := T.still
      fixed := T.fixed
      standard := T.standard }
  have hΦ : IsMotion Φ P P' :=
    ⟨fun _ _ _ _ => ⟨rfl, rfl⟩,
      fun j t => by
        simp [Φ, EndMoves.squeezed, PointConfig.still, hst0, hsq0, blockPlace, blockFrame],
      fun j t => by
        simp [Φ, EndMoves.squeezed, PointConfig.still, P', hst1, hsq1, (hQ j).1, (hQ j).2.1],
      fun _ => rfl, fun _ => rfl⟩
  -- the lines of the motion
  have hK : ∀ j t u, (t < 1 / 4 → K.point j (t, u) = P.point j ∧ K.frame j (t, u) = P.frame j) ∧
      (3 / 4 < t → K.point j (t, u) = P'.point j ∧ K.frame j (t, u) = P'.frame j) := by
    refine fun j t u => ⟨fun ht => ?_, fun ht => ?_⟩
    · simp [K, EndMoves.squeezed, PointConfig.still, he₀ t ht, hst0, hsq0, blockPlace, blockFrame]
    · simp [K, EndMoves.squeezed, PointConfig.still, P', he₁ t ht, hst1, hsq1, (hQ j).1,
        (hQ j).2.1]
  set N := K.graphSet (Ioo (-1) 2)
  have hmemN : ∀ y : EuclideanThree × ℝ, height y.1 ∈ Ioo (-1 : ℝ) 2 →
      (y ∈ N ↔ ∃ j, y = K.lift j (height y.1, y.2)) := fun y hy => and_iff_right hy
  have along : ∀ {J : Set ℝ} (R : PointConfig m), IsOpen J → J ⊆ Ioo (-1) 2 →
      (∀ j, ∀ t ∈ J, ∀ u, K.point j (t, u) = R.point j ∧ K.frame j (t, u) = R.frame j) →
      R.speed = P.speed → R.IsAlong J N (K.field K.velocity) (K.field K.normalVector) := by
    intro J R hJ hJ' hR hs
    have hl : ∀ j t u, t ∈ J → K.lift j (t, u) = (R.above j t, u) := fun j t u ht => by
      simp only [EndMoves.lift, PointConfig.above, (hR j t ht u).1]
    refine ⟨fun y hy => (hmemN y (hJ' hy)).trans (exists_congr fun j => by
      rw [hl j _ _ hy]
      exact ⟨congrArg Prod.fst, fun e => Prod.ext e rfl⟩), fun y _ hh j hj => ?_⟩
    have hy' : y = K.lift j (height y.1, y.2) := by rw [hl j _ _ hh]; exact Prod.ext hj rfl
    constructor <;> conv_lhs => rw [hy', EndMoves.field_lift]
    · have hd := (K.hasDerivAt_point j (height y.1) y.2).congr_of_eventuallyEq
        (eventually_of_mem (hJ.mem_nhds hh) fun t ht => (hR j t ht y.2).1.symm)
      simp only [EndMoves.velocity, hd.unique (hasDerivAt_const _ (R.point j)), Prod.fst_zero,
        Prod.snd_zero, hs]
      rfl
    · simp only [EndMoves.normalVector, (hR j _ hh y.2).2]
  have hN : IsEnded N (K.field K.velocity) (K.field K.normalVector) P P' :=
    ⟨K.isRawFamily,
      along P isOpen_Ioo (Ioo_subset_Ioo le_rfl (by norm_num))
        (fun j t ht u => (hK j t u).1 ht.2) rfl,
      along P' isOpen_Ioo (Ioo_subset_Ioo (by norm_num) le_rfl)
        (fun j t ht u => (hK j t u).2 ht.1) rfl⟩
  obtain ⟨f₀, hf₀⟩ := hN.exists_isEndsClass S T' (u := 0) (by simp)
  have hgraph := EndMoves.congr_slice (Γ := K) (Γ' := Φ.along e he) (u := 0) (u' := 1)
    (fun j t => by simp [K, Φ, EndMoves.along, EndMoves.squeezed, PointConfig.still])
    fun _ => rfl
  have h₀ : HEq f₀ (FramedHom.strands S.word) := by
    refine hf₀.eq_strands_of_motion (Θ := Θ) hΦ (fun _ _ => rfl) (fun j s w hs => ?_)
      (fun j s w hs => ?_) (fun j w => S.speed_eq j w) (fun j s => ?_) (fun j s => ?_) he he₀ he₁
      (fun x _ => (EndMoves.graph_congr hgraph x).1) fun x hx _ => ?_
    · have ht : (1 : ℝ) ≤ (1 - st w) * s + st w * (4 * s - 1) := by nlinarith [(hst w).1]
      simp [Θ, Φ, EndMoves.squeezed, PointConfig.still, hstop₁ s hs, z0, z1,
        (S.fixed j _ 0 ht).1, (S.fixed j _ 0 ht).2]
    · have ht : (1 - st w) * s + st w * (4 * s - 1) ≤ 0 := by nlinarith [(hst w).1]
      simp [Θ, EndMoves.squeezed, hstop₀ s hs, o0, o1, blockPlace, blockFrame,
        (S.standard j _ 0 ht).1, (S.standard j _ 0 ht).2]
    · simp [Θ, EndMoves.squeezed, hst0, hsq0, blockPlace, blockFrame]
    · simp [Θ, T', EndMoves.squeezed, hst1, hsq1, (hTp j s).1, (hTp j s).2]
    · obtain ⟨e1, e2⟩ := (EndMoves.graph_congr hgraph x).2 hx
      exact ⟨⟨1, one_pos, by rw [one_smul]; exact e1.symm⟩,
        0, by rw [zero_smul, add_zero]; exact e2.symm⟩
  -- the true speeds
  set g : ℝ → ℝ := fun t => 1 / (1 + st (e t))
  have hgd : ∀ t, 0 < 1 + st (e t) := fun t => by linarith [(hst (e t)).1]
  have hgc : Continuous g := continuous_const.div (continuous_const.add
    (Real.smoothTransition.continuous.comp he.continuous)) fun t => (hgd t).ne'
  have hg₀ : ∀ t ≤ 1 / 4, g t = 1 := fun t ht => by
    simp [g, e, (isWindow_move.step_before ht).2, hst0]
  have hg₁ : ∀ t, 3 / 4 ≤ t → g t = 1 / 2 := fun t ht => by
    simp [g, e, (isWindow_move.step_after ht).2, hst1]; norm_num
  obtain ⟨f₁, hf₁⟩ : ∃ f₁ : FramedHom (S.rescale (c := 1) one_pos).word
      (T'.rescale (c := 1 / 2) one_half_pos).word, HEq f₁ f₀ :=
    ⟨cast (by rw [Straightening.word_rescale, Straightening.word_rescale]) f₀, cast_heq _ _⟩
  have eP : P.rescale (c := 1) one_pos = P := by cases P; simp [PointConfig.rescale]
  have eQ : P'.rescale (c := 1 / 2) one_half_pos = Q := by
    have hQs : Q.speed = fun j => 1 / 2 * P.speed j := funext fun j => by
      rw [(hQ j).2.2]; ring
    cases Q
    simp only at hQs
    simp only [PointConfig.rescale, P', hQs]
  obtain ⟨f₂, hf₂, hN₂⟩ := (hf₀.rescale hgc (fun t => div_pos one_pos (hgd t)) one_pos
    one_half_pos hg₀ hg₁ hf₁).congr_moves (S₀' := S) (S₁' := T) eP eQ
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)
  -- the slide
  have hD : IsReading σ.I (framedSweep σ.I F G (fun z => st (step (fun _ => 8) (fun _ => 5 / 2) z))
      (fun _ => i) (fun _ => p) fun _ _ => 0) := by
    refine (isSweep_const p i).isReading_framed F G
      (Real.smoothTransition.contDiff.comp isWindow_move.smooth_step.1) (fun z => hst _)
      (fun j z h => absurd (by simp) h) (fun u t ht => ?_) fun u t ht => ?_
    · rw [(isWindow_move.step_before ht.le).2,
        (isWindow_move.step_before (u := 0) (t := 0) (by norm_num)).2]
    · rw [(isWindow_move.step_after ht.le).2,
        (isWindow_move.step_after (u := 0) (t := 1) (by norm_num)).2]
  set D := framedSweep σ.I F G (fun z => st (step (fun _ => 8) (fun _ => 5 / 2) z))
      (fun _ => i) (fun _ => p) fun _ _ => 0
  have he' : ∀ u t, step (fun _ => 8) (fun _ => 5 / 2) (u, t) = e t := fun _ _ => rfl
  have hgW : ∀ u t, D.width 1 (u, t) = G.width 1 p * (1 + st (e t)) / 2 ∧
      D.left 1 (u, t) = F.left 1 p - st (e t) * ((1 + β) / 4 * G.width 1 p) := fun u t => by
    simp only [D, framedSweep, he', hleft, hwidth]
    constructor <;> ring
  have hlift : ∀ (x : EuclideanThree) (u : ℝ) (j : Fin m),
      (x, u) = K.lift j (height x, u) ↔ (toBox x).1 = (P.point j).1 ∧
        2 * ((D.left 1 (u, height x) + D.width 1 (u, height x) * (((toBox x).2.1 + 1) / 2) -
          F.left 1 p) / F.width 1 p) - 1 = (P.point j).2 := by
    intro x u j
    obtain ⟨eW, eL⟩ := hgW u (height x)
    have hG := G.width_pos 1 p
    have hd := hgd (height x)
    set w := st (e (height x))
    have hlhs : 2 * ((F.left 1 p - w * ((1 + β) / 4 * G.width 1 p) +
        G.width 1 p * (1 + w) / 2 * (((toBox x).2.1 + 1) / 2) - F.left 1 p) /
          (G.width 1 p / 2)) - 1 = (1 + w) * (toBox x).2.1 - w * β := by
      field_simp
      ring
    rw [eW, eL, hwidth, hlhs]
    have hy : (toBox x).2.1 =
          β * squeezeShare w / 2 + (1 - squeezeShare w / 2) * (P.point j).2 ↔
        (1 + w) * (toBox x).2.1 - w * β = (P.point j).2 := by
      have e2 : β * squeezeShare w / 2 + (1 - squeezeShare w / 2) * (P.point j).2 =
          ((P.point j).2 + w * β) / (1 + w) := by
        simp only [squeezeShare]
        field_simp
        ring
      rw [e2, eq_div_iff hd.ne']
      constructor <;> intro h' <;> linarith
    simp [K, EndMoves.lift, EndMoves.squeezed, PointConfig.still, blockPlace,
      ← toBox.injective.eq_iff, Prod.ext_iff, toBox_snd_snd, ← hy, w]
  have hmem : ∀ (x : EuclideanThree) (u : ℝ), height x ∈ Ioo (-1 : ℝ) 2 →
      ((x, u) ∈ chartFamily D σ.M ↔ (x, u) ∈ N) := fun x u hx =>
    (((hP.reading_row hD.toIsPathChart (x := x) (u := u) hx (by simp [D, framedSweep, sweep]) rfl
        (by simp [D, framedSweep, sweep])
        (by simp only [D, framedSweep, hzero.1, hzero.2]; constructor <;> ring)).1).trans
      (exists_congr fun j => (hlift x u j).symm)).trans (hmemN (x, u) hx).symm
  have hM : chartFamily D σ.M = N := Set.ext fun y =>
    ⟨fun hy => (hmem y.1 y.2 hy.2).1 hy, fun hy => (hmem y.1 y.2 hy.1).2 hy⟩
  have hfields : ∀ y ∈ N, readTangent σ D y = g (height y.1) • K.field K.velocity y ∧
      readFraming σ D y = K.field K.normalVector y := by
    rintro ⟨x, u⟩ hy
    obtain ⟨j, hj⟩ := hy.2
    obtain ⟨h1, h2⟩ := (hlift x u j).1 hj
    obtain ⟨hv, hν⟩ := (hP.reading_row hD.toIsPathChart (x := x) (u := u) hy.1
      (by simp [D, framedSweep, sweep]) rfl (by simp [D, framedSweep, sweep])
      (by simp only [D, framedSweep, hzero.1, hzero.2]; constructor <;> ring)).2 j h1 h2
    have hspeed : F.width 1 p / D.width 1 (u, height x) = g (height x) := by
      have := G.width_pos 1 p
      rw [(hgW u (height x)).1, hwidth]
      simp only [g]
      field_simp
    rw [hspeed] at hv hν
    simp only at hj ⊢
    constructor
    · have hvel : height ((P.speed j)⁻¹ • K.field K.velocity (x, u)) = 1 := by
        rw [hj, EndMoves.field_lift, map_smul, ← toBox_snd_snd]
        simp [EndMoves.velocity, K, EndMoves.squeezed, PointConfig.still, P.speed_ne j]
      have ht : HigherBord.IsTangent (chartFamily D σ.M) (x, u)
          ((P.speed j)⁻¹ • K.field K.velocity (x, u), 0) := by
        intro c' H hH
        have e0 : (((P.speed j)⁻¹ • K.field K.velocity (x, u), 0) : EuclideanThree × ℝ) =
            (P.speed j)⁻¹ • (K.field K.velocity (x, u), 0) := by simp
        rw [e0, map_smul, (K.isRawFamily.tangent.2 (x, u) hy).2 c' H
          (show IsLocalEquation N _ H from hM ▸ hH), smul_zero]
      rw [hv _ ht hvel, smul_smul, mul_assoc, mul_inv_cancel₀ (P.speed_ne j), mul_one]
    · rw [hν, hj, EndMoves.field_lift]
      have hd := hgd (height x)
      have hg' : g (height x) = 1 - squeezeShare (st (e (height x))) / 2 := by
        simp only [g, squeezeShare]
        field_simp
        ring
      simp [EndMoves.normalVector, K, EndMoves.squeezed, PointConfig.still, blockFrame, hg']
  have transfer : ∀ {j : ℕ} {R : PointConfig j} {J : Set ℝ},
      R.IsAlong J N (fun y => g (height y.1) • K.field K.velocity y) (K.field K.normalVector) →
      R.IsAlong J (chartFamily D σ.M) (readTangent σ D) (readFraming σ D) := by
    intro j R J hR
    rw [hM]
    refine ⟨hR.1, fun y hy hh b hb => ?_⟩
    rw [(hfields y hy).1, (hfields y hy).2]
    exact hR.2 y hy hh b hb
  have hE : IsEnded (chartFamily D σ.M) (readTangent σ D) (readFraming σ D) P Q :=
    ⟨(isNormalRows_tangleRows σ).isRawFamily hD.toIsPathChart rfl, transfer hN₂.1.along₀,
      transfer hN₂.1.along₁⟩
  have hslide : ReadsAs σ D S T 0 f₂ :=
    ⟨hD, hN₂.congr_mod hE (fun x _ => by rw [hM])
      (fun x hx _ => ⟨1, one_pos, by rw [one_smul]; exact (hfields _ hx).1⟩)
      fun x hx _ => ⟨0, by rw [zero_smul, add_zero]; exact (hfields _ hx).2⟩⟩
  exact ⟨f₂, slidesFrame_of_transitionSlide hslide, hf₂.trans (hf₁.trans h₀)⟩

/-- Next to no points below, the slide from the upper half to the frame carries a straightening
into the stack. -/
theorem Straightening.exists_slidesFrame_stack_right {a b : ℕ} {P : PointConfig a}
    {Q : PointConfig b} (hm : a = 0) (S : Straightening P) (T : Straightening Q)
    (hQ : HasFrameConfig σ F p i Q) (hleft : F.left 1 p = G.left 1 p + G.width 1 p / 2)
    (hwidth : F.width 1 p = G.width 1 p / 2)
    (hzero : F.left 0 p = G.left 0 p ∧ F.width 0 p = G.width 0 p) :
    ∃ f : FramedHom T.word (S.stack T).word, SlidesFrame σ F G p i T (S.stack T) f ∧
      HEq f (FramedHom.strands T.word) :=
  (Straightening.isSqueezedBy_stack_right hm S T).exists_slidesFrame
    hQ (hleft.trans (by ring)) hwidth hzero

/-- Next to no points above, the slide from the lower half to the frame carries a straightening
into the stack. -/
theorem Straightening.exists_slidesFrame_stack_left {a b : ℕ} {P : PointConfig a}
    {Q : PointConfig b} (hn : b = 0) (S : Straightening P) (T : Straightening Q)
    (hP : HasFrameConfig σ F p i P) (hleft : F.left 1 p = G.left 1 p)
    (hwidth : F.width 1 p = G.width 1 p / 2)
    (hzero : F.left 0 p = G.left 0 p ∧ F.width 0 p = G.width 0 p) :
    ∃ f : FramedHom S.word (S.stack T).word, SlidesFrame σ F G p i S (S.stack T) f ∧
      HEq f (FramedHom.strands S.word) :=
  (Straightening.isSqueezedBy_stack_left hn S T).exists_slidesFrame
    hP (hleft.trans (by ring)) hwidth hzero

end Slide

end HigherFusion.Ribbon

end
