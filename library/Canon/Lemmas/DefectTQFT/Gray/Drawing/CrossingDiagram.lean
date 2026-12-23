import Canon.Lemmas.DefectTQFT.Gray.Drawing.Refine
import Canon.Lemmas.DefectTQFT.Gray.Drawing.StepShare

/-!
# The diagrams at the two ends of a crossing

A crossing leads from the steps of the first factor followed by those of the second to the steps
of the second followed by those of the first. Either diagram is two lanes read in two windows of
one middle coordinate, with a height that is straight before and after the windows; in each window
the lane has done the share of its steps that the sequence has done.

## Main results

* `DefectTQFT.exists_windowsHeight`: heights of two windows glued into one.
* `DefectTQFT.StepSequence.exists_crossingDiagram`: the two diagrams of a crossing as lanes.
-/

noncomputable section

open Set

namespace DefectTQFT

universe u

/-- Two heights, read in the windows `[1/4, 3/4]` and `[5/4, 7/4]`, are glued into one. -/
theorem exists_windowsHeight {F H : ℝ × ℝ → ℝ} {J₀ J₁ J₂ : ℝ → ℝ} {lo hi m n : ℝ} (hm : 0 ≤ m)
    (hn : 0 ≤ n) (hF : IsPiecewiseAffine F) (hF' : ∀ t, StrictMono fun x => F (x, t))
    (hFlo : ∀ t, ∀ x ≤ 0, F (x, t) = x + lo) (hFhi : ∀ t x, 1 ≤ x → F (x, t) = x - 1 + hi)
    (hF₀ : ∀ t ≤ 0, ∀ x, F (x, t) = J₂ x) (hF₁ : ∀ t, m ≤ t → ∀ x, F (x, t) = J₁ x)
    (hH : IsPiecewiseAffine H) (hH' : ∀ t, StrictMono fun x => H (x, t))
    (hHlo : ∀ t, ∀ x ≤ 0, H (x, t) = x + lo) (hHhi : ∀ t x, 1 ≤ x → H (x, t) = x - 1 + hi)
    (hH₀ : ∀ t ≤ 0, ∀ x, H (x, t) = J₁ x) (hH₁ : ∀ t, n ≤ t → ∀ x, H (x, t) = J₀ x) :
    ∃ S : ℝ × ℝ → ℝ, IsPiecewiseAffine S ∧ (∀ v, StrictMono fun x => S (x, v)) ∧
      (∀ v, ∀ x ≤ 0, S (x, v) = x + lo) ∧ (∀ v x, 1 ≤ x → S (x, v) = x - 1 + hi) ∧
      (∀ v ≤ 1 / 4, ∀ x, S (x, v) = J₀ x) ∧ (∀ v, 7 / 4 ≤ v → ∀ x, S (x, v) = J₂ x) ∧
      (∀ v, 1 ≤ v → ∀ x, S (x, v) = F (x, (1 - innerCoord (v - 1)) * m)) ∧
      ∀ v ≤ 1, ∀ x, S (x, v) = H (x, (1 - innerCoord v) * n) := by
  have pa : ∀ r N : ℝ, IsPiecewiseAffine fun z : ℝ × ℝ => (1 - innerCoord (z.2 - r)) * N :=
    fun r N => ((IsPiecewiseAffine.const 1).sub (((IsPiecewiseAffine.snd.sub
      (IsPiecewiseAffine.const r)).const_mul 2).sub (IsPiecewiseAffine.const (1 / 2)))).mul_const N
  set S : ℝ × ℝ → ℝ := fun z => if z.2 ≤ 1 then H (z.1, (1 - innerCoord (z.2 - 0)) * n)
    else F (z.1, (1 - innerCoord (z.2 - 1)) * m) with hS
  have lower : ∀ v ≤ 1, ∀ x, S (x, v) = H (x, (1 - innerCoord v) * n) := fun v hv x => by
    simp [hS, hv]
  have upper : ∀ v, 1 ≤ v → ∀ x, S (x, v) = F (x, (1 - innerCoord (v - 1)) * m) := fun v hv x => by
    simp only [hS]
    split_ifs with h
    · obtain rfl : v = 1 := le_antisymm h hv
      rw [hH₀ _ (mul_nonpos_of_nonpos_of_nonneg (by norm_num [innerCoord]) hn),
        hF₁ _ (le_mul_of_one_le_left hm (by norm_num [innerCoord]))]
    · rfl
  refine ⟨S, ?_, fun v => ?_, fun v x hx => ?_, fun v x hx => ?_, fun v hv x => ?_,
    fun v hv x => ?_, upper, lower⟩
  · refine IsPiecewiseAffine.if_le (hH.comp (IsPiecewiseAffine.fst.prodMk (pa 0 n)))
      (hF.comp (IsPiecewiseAffine.fst.prodMk (pa 1 m))) continuous_snd continuous_const
      fun z hz => ?_
    have h := upper 1 le_rfl z.1
    rw [lower 1 le_rfl] at h
    simpa [hz] using h
  · by_cases hv : v ≤ 1
    · simpa only [lower v hv] using hH' _
    · simpa only [upper v (not_le.1 hv).le] using hF' _
  · rcases le_total v 1 with hv | hv
    · rw [lower v hv, hHlo _ x hx]
    · rw [upper v hv, hFlo _ x hx]
  · rcases le_total v 1 with hv | hv
    · rw [lower v hv, hHhi _ x hx]
    · rw [upper v hv, hFhi _ x hx]
  · rw [lower v (by linarith),
      hH₁ _ (le_mul_of_one_le_left hn (by simp only [innerCoord]; linarith))]
  · rw [upper v (by linarith),
      hF₀ _ (mul_nonpos_of_nonpos_of_nonneg (by simp only [innerCoord]; linarith) hm)]

namespace StepSequence

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {B : Bands} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}

/-- At either end of a crossing the diagram is two lanes in two windows: at the end `e = 0` the
front lane moves first, at `e = 1` the back one. -/
theorem exists_crossingDiagram (hlo : B.lo = -1 / 2) (hhi : B.hi = 7 / 2) (hc₁ : B.c₁ = 2)
    (hw₁ : B.w₁ = 1) (hc₂ : B.c₂ = 0) (hw₂ : B.w₂ = 1) (hmid : B.mid = 3 / 2)
    (X : StepSequence G f f') (Y : StepSequence G g g') (e : Bool) :
    ∃ (V : ℝ → ℝ) (S : ℝ × ℝ → ℝ), IsPiecewiseAffine V ∧ StrictMono V ∧ (∀ y ≤ 0, V y = y) ∧
      (∀ y, 1 ≤ y → V y = y + 1) ∧ IsPiecewiseAffine S ∧ (∀ v, StrictMono fun x => S (x, v)) ∧
      (∀ v, ∀ x ≤ 0, S (x, v) = x - 1 / 2) ∧ (∀ v x, 1 ≤ x → S (x, v) = x + 5 / 2) ∧
      (∀ v ≤ 1 / 4, ∀ x, S (x, v) = B.split f'.letters.length g'.letters.length x) ∧
      (∀ v, 7 / 4 ≤ v → ∀ x, S (x, v) = B.split f.letters.length g.letters.length x) ∧
      (∀ y, stepShare X.gens.length ((1 - innerCoord (V y - if e then 0 else 1)) * X.gens.length) =
          stepShare X.gens.length ((1 - y) * (X.gens.length + Y.gens.length) -
            if e then (Y.gens.length : ℝ) else 0) ∧
        stepShare Y.gens.length ((1 - innerCoord (V y - if e then 1 else 0)) * Y.gens.length) =
          stepShare Y.gens.length ((1 - y) * (X.gens.length + Y.gens.length) -
            if e then 0 else (X.gens.length : ℝ))) ∧
      ∀ x y w, (if e then (StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := g')))
          else (X.box (.nil (f := g))).comp
            (StepSequence.box (.nil (f := f')) Y)).drawing glyph x y =
        laneMark 1 (fun l => if l = 0 then diagramCell glyph Y else diagramCell glyph X)
          (S (x, V y))
          (fun l => innerCoord
            (V y - if l = 0 then (if e then 1 else 0) else if e then 0 else 1)) w := by
  have hr : ∀ k : SurfaceWord A.data b c, X.box (.nil (f := k)) = X.whiskerRight k := fun _ => rfl
  have hl : ∀ k : SurfaceWord A.data a b,
      StepSequence.box (.nil (f := k)) Y = Y.whiskerLeft k := fun _ => nil_comp _
  simp only [hr, hl]
  cases e
  · obtain ⟨F, F1, F2, F3, F4, F5, F6, Fn, hF⟩ := exists_whiskerRight_straightening glyph B.lo_le
      B.le_mid B.mid_le B.le_hi B.pos₁ B.pos₂ g (fun n => B.isSplit n _) X
    obtain ⟨H, H1, H2, H3, H4, H5, H6, Hn, hH⟩ := exists_whiskerLeft_straightening glyph B.lo_le
      B.le_mid B.mid_le B.le_hi B.pos₁ B.pos₂ f' (fun n => B.isSplit _ n) Y
    obtain ⟨V, V1, V2, V3, V4, hV, hs⟩ :=
      exists_drawing_shareColumns glyph (X.whiskerRight g) (Y.whiskerLeft f')
    obtain ⟨S, S1, S2, S3, S4, S5, S6, S7, S8⟩ := exists_windowsHeight (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) F1 F2 F3 F4 F5 F6 H1 H2 H3 H4 H5 H6
    refine ⟨V, S, V1, V2, V3, V4, S1, S2, fun v x hx => by rw [S3 v x hx, hlo]; ring,
      fun v x hx => by rw [S4 v x hx, hhi]; ring, S5, S6,
      fun y => by simpa [Fn, Hn] using hs y, fun x y w => ?_⟩
    simp only [Bool.false_eq_true, if_false, hV]
    rw [laneMark_succ, laneMark_zero]
    simp only [Nat.cast_zero, mul_zero, zero_add, one_ne_zero, if_true, if_false,
      diagramCell, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    by_cases hv : 1 ≤ V y
    · rw [if_pos hv, S7 _ hv, StepSequence.drawing, Fn, hF]
      simp only [hmid, hc₁, hw₁, hc₂, hw₂, sub_zero, div_one, StepSequence.drawing]
      split_ifs
      · rfl
      · exact (Y.drawing_of_one_le glyph (by simp only [innerCoord]; linarith) _).symm
    · rw [if_neg hv, S8 _ (not_le.1 hv).le, StepSequence.drawing, Hn, hH]
      simp only [hmid, hc₁, hw₁, hc₂, hw₂, sub_zero, div_one, StepSequence.drawing]
      split_ifs
      · exact (X.drawing_of_nonpos glyph (by simp only [innerCoord]; linarith) _).symm
      · rfl
  · obtain ⟨F, F1, F2, F3, F4, F5, F6, Fn, hF⟩ := exists_whiskerLeft_straightening glyph B.lo_le
      B.le_mid B.mid_le B.le_hi B.pos₁ B.pos₂ f (fun n => B.isSplit _ n) Y
    obtain ⟨H, H1, H2, H3, H4, H5, H6, Hn, hH⟩ := exists_whiskerRight_straightening glyph B.lo_le
      B.le_mid B.mid_le B.le_hi B.pos₁ B.pos₂ g' (fun n => B.isSplit n _) X
    obtain ⟨V, V1, V2, V3, V4, hV, hs⟩ :=
      exists_drawing_shareColumns glyph (Y.whiskerLeft f) (X.whiskerRight g')
    obtain ⟨S, S1, S2, S3, S4, S5, S6, S7, S8⟩ := exists_windowsHeight (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) F1 F2 F3 F4 F5 F6 H1 H2 H3 H4 H5 H6
    refine ⟨V, S, V1, V2, V3, V4, S1, S2, fun v x hx => by rw [S3 v x hx, hlo]; ring,
      fun v x hx => by rw [S4 v x hx, hhi]; ring, S5, S6,
      fun y => by simpa [Fn, Hn, add_comm (Y.gens.length : ℝ)] using (hs y).symm, fun x y w => ?_⟩
    simp only [if_true, hV]
    rw [laneMark_succ, laneMark_zero]
    simp only [Nat.cast_zero, mul_zero, zero_add, one_ne_zero, if_true, if_false,
      diagramCell, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    by_cases hv : 1 ≤ V y
    · rw [if_pos hv, S7 _ hv, StepSequence.drawing, Fn, hF]
      simp only [hmid, hc₁, hw₁, hc₂, hw₂, sub_zero, div_one, StepSequence.drawing]
      split_ifs
      · exact (X.drawing_of_one_le glyph (by simp only [innerCoord]; linarith) _).symm
      · rfl
    · rw [if_neg hv, S8 _ (not_le.1 hv).le, StepSequence.drawing, Hn, hH]
      simp only [hmid, hc₁, hw₁, hc₂, hw₂, sub_zero, div_one, StepSequence.drawing]
      split_ifs
      · rfl
      · exact (Y.drawing_of_nonpos glyph (by simp only [innerCoord]; linarith) _).symm

end StepSequence

end DefectTQFT

end
