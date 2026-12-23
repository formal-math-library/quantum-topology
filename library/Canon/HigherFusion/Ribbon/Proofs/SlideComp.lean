import Canon.HigherFusion.Ribbon.Proofs.FrameSlide

/-!
# Slides compose

The slide from a frame to a second and then to a third deforms through convex combinations of the
three frames to the slide from the first to the third.

## Main results

* `HigherFusion.Ribbon.SlidesFrame.comp`.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

open HigherBord TangleB

variable {k : Fin 3 → ℕ} {l : ℕ}

/-- Waiting at a place while the frame moves among the combinations of three frames that the
shares `b ≤ a` determine. -/
def slideThrough {I : ∀ i, IntSimplex (k i) l} (F G H : BoxFrame I) (p : ExtSimplex l)
    (i : Fin (k 2 + 1)) (a b : ℝ × ℝ → ℝ) : PathChart l where
  level _ := middle (I 2) i p
  speed _ := 0
  point _ := p
  left j z := F.left j p + a z * (G.left j p - F.left j p) + b z * (H.left j p - G.left j p)
  width j z := F.width j p + a z * (G.width j p - F.width j p) + b z * (H.width j p - G.width j p)

/-- Waiting in moving combinations of three frames is a reading. -/
theorem isReading_slideThrough {I : ∀ i, IntSimplex (k i) l} {F G H : BoxFrame I}
    {p : ExtSimplex l} {i : Fin (k 2 + 1)} {a b : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hab : ∀ z, 0 ≤ b z ∧ b z ≤ a z ∧ a z ≤ 1)
    (hbottom : ∀ u, ∀ t < (1 / 4 : ℝ), a (u, t) = a (0, 0) ∧ b (u, t) = b (0, 0))
    (htop : ∀ u, ∀ t, (3 / 4 : ℝ) < t → a (u, t) = a (0, 1) ∧ b (u, t) = b (0, 1)) :
    IsReading I (slideThrough F G H p i a b) := by
  have key : ∀ z (x y w : ℝ), x + a z * (y - x) + b z * (w - y) =
      (1 - a z) * x + (a z - b z) * y + b z * w := fun z x y w => by ring
  have hle : ∀ z (x y w c : ℝ), x ≤ c → y ≤ c → w ≤ c →
      x + a z * (y - x) + b z * (w - y) ≤ c := fun z x y w c hx hy hw => by
    obtain ⟨h0, h1, h2⟩ := hab z
    rw [key]
    nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 h2),
      mul_le_mul_of_nonneg_left hy (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left hw h0]
  have hmid := middle_mem (I 2) i p
  exact
    { smooth := contDiff_const
      smooth_point := contDiff_const (c := p.1)
      smooth_left := fun j => (contDiff_const.add (ha.mul contDiff_const)).add
        (hb.mul contDiff_const)
      smooth_width := fun j => (contDiff_const.add (ha.mul contDiff_const)).add
        (hb.mul contDiff_const)
      continuous_speed := continuous_const
      width_pos := fun j z => by
        obtain ⟨h0, h1, h2⟩ := hab z
        have f := F.width_pos j p
        have g := G.width_pos j p
        have h := H.width_pos j p
        show 0 < F.width j p + _ + _
        rw [key]
        rcases h2.lt_or_eq with hlt | heq
        · nlinarith [mul_pos (sub_pos.2 hlt) f, mul_nonneg (sub_nonneg.2 h1) g.le,
            mul_nonneg h0 h.le]
        · rcases h1.lt_or_eq with hlt' | heq'
          · nlinarith [mul_pos (sub_pos.2 hlt') g, mul_nonneg h0 h.le]
          · rw [heq', heq]
            linarith
      contains := fun u t _ j => by
        refine ⟨hle _ _ _ _ _ (F.contains j p).1 (G.contains j p).1 (H.contains j p).1, ?_⟩
        show (I j.castSucc).a _ p ≤ F.left j p + _ + _ + (F.width j p + _ + _)
        have := hle (u, t) _ _ _ _ (neg_le_neg (F.contains j p).2) (neg_le_neg (G.contains j p).2)
          (neg_le_neg (H.contains j p).2)
        linarith
      climb_or_wait := fun _ _ _ => .inr ⟨rfl, i, hmid.1⟩
      between := fun _ _ _ => hmid.2
      waits := fun _ _ _ _ => ⟨i, hmid.1⟩
      bottom := fun u t ht => ⟨rfl, rfl, rfl, fun j => by
        simp only [slideThrough, (hbottom u t ht).1, (hbottom u t ht).2, and_self]⟩
      top := fun u t ht => ⟨rfl, rfl, rfl, fun j => by
        simp only [slideThrough, (htop u t ht).1, (htop u t ht).2, and_self]⟩ }

variable {σ : OrientedTangSimplex k l} {F G H : BoxFrame σ.I} {p : ExtSimplex l}
  {i : Fin (k 2 + 1)} {m₀ m₁ m₂ : ℕ} {P₀ : PointConfig m₀} {P₁ : PointConfig m₁}
  {P₂ : PointConfig m₂} {S₀ : Straightening P₀} {S₁ : Straightening P₁} {S₂ : Straightening P₂}

/-- **Slides compose.** -/
theorem SlidesFrame.comp {f : FramedHom S₀.word S₁.word} (hf : SlidesFrame σ F G p i S₀ S₁ f)
    {g : FramedHom S₁.word S₂.word} (hg : SlidesFrame σ G H p i S₁ S₂ g) :
    SlidesFrame σ F H p i S₀ S₂ (FramedHom.comp f g) := by
  set st := Real.smoothTransition
  have hst0 : st 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hst1 : st 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hst : ∀ u, 0 ≤ st u ∧ st u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hcomp := ReadsAs.concat hf hg (frameSlide_rest.2.trans frameSlide_rest.1.symm)
  have v₀ : IsWindow (fun _ => 64) fun _ => 37 / 2 :=
    ⟨contDiff_const, contDiff_const, fun _ => by norm_num, fun _ => by norm_num,
      fun _ => by norm_num⟩
  have v₁ : IsWindow (fun _ => 64) fun _ => 85 / 2 :=
    ⟨contDiff_const, contDiff_const, fun _ => by norm_num, fun _ => by norm_num,
      fun _ => by norm_num⟩
  set e := step (fun _ => (8 : ℝ)) fun _ => 5 / 2 with he
  set eA := step (fun _ => (64 : ℝ)) fun _ => 37 / 2 with heA
  set eB := step (fun _ => (64 : ℝ)) fun _ => 85 / 2 with heB
  let a : ℝ × ℝ → ℝ := fun z => (1 - st z.1) * eA z + st z.1 * e z
  let b : ℝ × ℝ → ℝ := fun z => (1 - st z.1) * eB z + st z.1 * e z
  have hsm : ContDiff ℝ ∞ fun z : ℝ × ℝ => st z.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hD : IsReading σ.I (slideThrough F G H p i a b) := by
    refine isReading_slideThrough
      (((contDiff_const.sub hsm).mul v₀.smooth_step.1).add
        (hsm.mul isWindow_move.smooth_step.1))
      (((contDiff_const.sub hsm).mul v₁.smooth_step.1).add
        (hsm.mul isWindow_move.smooth_step.1)) (fun z => ?_) (fun u t ht => ?_) fun u t ht => ?_
    · obtain ⟨w0, w1⟩ := hst z.1
      obtain ⟨a0, a1⟩ := step_mem (fun _ => (64 : ℝ)) (fun _ => 37 / 2) z
      obtain ⟨b0, -⟩ := step_mem (fun _ => (64 : ℝ)) (fun _ => 85 / 2) z
      obtain ⟨e0, e1⟩ := step_mem (fun _ => (8 : ℝ)) (fun _ => 5 / 2) z
      have hle : eB z ≤ eA z :=
        Real.smoothTransition.monotone (by simp only [lineTime]; linarith)
      simp only [a, b, eA, eB, e] at hle ⊢
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · simp only [a, b, eA, eB, e, (v₀.step_before ht.le).2, (v₁.step_before ht.le).2,
        (isWindow_move.step_before ht.le).2, (v₀.step_before (u := 0) (t := 0) (by norm_num)).2,
        (v₁.step_before (u := 0) (t := 0) (by norm_num)).2,
        (isWindow_move.step_before (u := 0) (t := 0) (by norm_num)).2]
      simp
    · simp only [a, b, eA, eB, e, (v₀.step_after ht.le).2, (v₁.step_after ht.le).2,
        (isWindow_move.step_after ht.le).2, (v₀.step_after (u := 0) (t := 1) (by norm_num)).2,
        (v₁.step_after (u := 0) (t := 1) (by norm_num)).2,
        (isWindow_move.step_after (u := 0) (t := 1) (by norm_num)).2]
      simp
  have hstart := hcomp.congr_slice (u' := 0) hD fun t => by
    have eA' : 8 * (8 * t - 2) - 5 / 2 = 64 * t - (37 / 2 : ℝ) := by ring
    have eB' : 8 * (8 * t - 5) - 5 / 2 = 64 * t - (85 / 2 : ℝ) := by ring
    simp only [PathChart.concat, frameSlide, framedSweep, sweep, slideThrough, a, b, eA, eB, step,
      lineTime, hst0]
    split_ifs with ht
    · have z₁ : (64 : ℝ) * t - 85 / 2 ≤ 0 := by linarith
      simp [eA', Real.smoothTransition.zero_of_nonpos z₁]
      exact ⟨⟨by ring, by ring⟩, by ring, by ring⟩
    · have z₁ : (1 : ℝ) ≤ 64 * t - 37 / 2 := by linarith [not_le.1 ht]
      simp [eB', Real.smoothTransition.one_of_one_le z₁]
      exact ⟨⟨by ring, by ring⟩, by ring, by ring⟩
  refine hstart.of_family.congr_slice (u' := 0) isReading_frameSlide fun t => ?_
  simp only [frameSlide, framedSweep, sweep, slideThrough, a, b, e, step, lineTime, hst1]
  simp
  exact ⟨⟨by ring, by ring⟩, by ring, by ring⟩

end HigherFusion.Ribbon

end
