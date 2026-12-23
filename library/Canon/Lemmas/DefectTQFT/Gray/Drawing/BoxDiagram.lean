import Canon.Lemmas.DefectTQFT.Gray.Drawing.Refine
import Canon.Lemmas.DefectTQFT.Gray.Drawing.StepShare

/-!
# The diagram of a Gray product in two lanes

The Gray product performs the steps of the first factor beside the unchanged source of the second
and then those of the second, so its diagram is two lanes read at one middle coordinate: after an
increasing map of this coordinate, the upper half is the front lane's and the lower half the back
lane's.

## Main results

* `DefectTQFT.StepSequence.exists_boxDiagram`.
-/

noncomputable section

open Set

namespace DefectTQFT.StepSequence

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {B : Bands} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}

/-- The diagram of a Gray product is two lanes, each at its half of one middle coordinate. -/
theorem exists_boxDiagram (hlo : B.lo = -1 / 2) (hhi : B.hi = 7 / 2) (hc₁ : B.c₁ = 2)
    (hw₁ : B.w₁ = 1) (hc₂ : B.c₂ = 0) (hw₂ : B.w₂ = 1) (hmid : B.mid = 3 / 2)
    (X : StepSequence G f f') (Y : StepSequence G g g') :
    ∃ (V : ℝ → ℝ) (S : ℝ × ℝ → ℝ), IsPiecewiseAffine V ∧ StrictMono V ∧ (∀ y ≤ 0, V y = y) ∧
      (∀ y, 1 ≤ y → V y = y + 1) ∧ IsPiecewiseAffine S ∧ (∀ v, StrictMono fun x => S (x, v)) ∧
      (∀ v, ∀ x ≤ 0, S (x, v) = x - 1 / 2) ∧ (∀ v x, 1 ≤ x → S (x, v) = x + 5 / 2) ∧
      (∀ v ≤ 0, ∀ x, S (x, v) = B.split f'.letters.length g'.letters.length x) ∧
      (∀ v, 2 ≤ v → ∀ x, S (x, v) = B.split f.letters.length g.letters.length x) ∧
      (∀ x y w, (X.box Y).drawing glyph x y = laneMark 1
        (fun l => if l = 0 then diagramCell glyph Y else diagramCell glyph X)
        (S (x, V y)) (fun l => innerCoord (V y - l)) w) ∧
      ∀ y, stepShare X.gens.length ((1 - innerCoord (V y - 1)) * X.gens.length) =
          stepShare X.gens.length ((1 - y) * (X.gens.length + Y.gens.length)) ∧
        stepShare Y.gens.length ((1 - innerCoord (V y)) * Y.gens.length) =
          stepShare Y.gens.length
            ((1 - y) * (X.gens.length + Y.gens.length) - X.gens.length) := by
  obtain ⟨V, V1, V2, V3, V4, hV, hVs⟩ :=
    exists_drawing_shareColumns glyph (X.whiskerRight g) (Y.whiskerLeft f')
  obtain ⟨F, F1, F2, F3, F4, F5, F6, Fn, hF⟩ := exists_whiskerRight_straightening glyph B.lo_le
    B.le_mid B.mid_le B.le_hi B.pos₁ B.pos₂ g (fun n => B.isSplit n _) X
  obtain ⟨H, H1, H2, H3, H4, H5, H6, Hn, hH⟩ := exists_whiskerLeft_straightening glyph B.lo_le
    B.le_mid B.mid_le B.le_hi B.pos₁ B.pos₂ f' (fun n => B.isSplit _ n) Y
  rw [hlo] at F3 H3
  rw [hhi] at F4 H4
  set m : ℝ := (X.gens.length : ℝ)
  set n : ℝ := (Y.gens.length : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have pa : ∀ (r N : ℝ), IsPiecewiseAffine fun z : ℝ × ℝ => (1 - innerCoord (z.2 - r)) * N :=
    fun r N => ((IsPiecewiseAffine.const 1).sub (((IsPiecewiseAffine.snd.sub
      (IsPiecewiseAffine.const r)).const_mul 2).sub (IsPiecewiseAffine.const (1 / 2)))).mul_const N
  set S : ℝ × ℝ → ℝ := fun z => if z.2 ≤ 1 then H (z.1, (1 - innerCoord (z.2 - 0)) * n)
    else F (z.1, (1 - innerCoord (z.2 - 1)) * m) with hS
  have hupper : ∀ v, 1 ≤ v → ∀ x, S (x, v) = F (x, (1 - innerCoord (v - 1)) * m) :=
    fun v hv x => by
      simp only [hS]
      split_ifs with h
      · obtain rfl : v = 1 := le_antisymm h hv
        rw [H5 _ (mul_nonpos_of_nonpos_of_nonneg (by norm_num [innerCoord]) hn),
          F6 _ (le_mul_of_one_le_left hm (by norm_num [innerCoord]))]
      · rfl
  refine ⟨V, S, V1, V2, V3, V4, ?_, fun v => ?_, fun v x hx => ?_, fun v x hx => ?_,
    fun v hv x => ?_, fun v hv x => ?_, fun x y w => ?_,
    fun y => by simpa only [Fn, Hn] using hVs y⟩
  · refine IsPiecewiseAffine.if_le (H1.comp (IsPiecewiseAffine.fst.prodMk (pa 0 n)))
      (F1.comp (IsPiecewiseAffine.fst.prodMk (pa 1 m))) continuous_snd continuous_const
      fun z hz => ?_
    have h := hupper 1 le_rfl z.1
    simp only [hS, le_refl, if_true] at h
    simpa [hz] using h
  · by_cases hv : v ≤ 1 <;> simp only [hS, hv, if_true, if_false]
    exacts [H2 _, F2 _]
  · simp only [hS]
    split_ifs
    · rw [H3 _ x hx]; ring
    · rw [F3 _ x hx]; ring
  · simp only [hS]
    split_ifs
    · rw [H4 _ x hx]; ring
    · rw [F4 _ x hx]; ring
  · simp only [hS, show v ≤ 1 by linarith, if_true]
    exact H6 _ (le_mul_of_one_le_left hn (by simp only [innerCoord]; linarith)) x
  · rw [hupper v (by linarith)]
    exact F5 _ (mul_nonpos_of_nonpos_of_nonneg (by simp only [innerCoord]; linarith) hm) x
  · show ((X.whiskerRight g).comp (Y.whiskerLeft f')).drawing glyph x y = _
    rw [hV, laneMark_succ, laneMark_zero]
    simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_add, one_ne_zero, if_true, if_false,
      diagramCell, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    by_cases hv : 1 ≤ V y
    · rw [if_pos hv, hupper _ hv, StepSequence.drawing, Fn, hF]
      simp only [hmid, hc₁, hw₁, hc₂, hw₂, sub_zero, div_one, StepSequence.drawing]
      split_ifs
      · rfl
      · exact (Y.drawing_of_one_le glyph (by simp only [innerCoord]; linarith) _).symm
    · rw [if_neg hv, StepSequence.drawing, Hn, hH]
      simp only [hS, show V y ≤ 1 from (not_le.1 hv).le, if_true, hmid, hc₁, hw₁, hc₂, hw₂,
        sub_zero, div_one, StepSequence.drawing]
      split_ifs
      · exact (X.drawing_of_nonpos glyph (by simp only [innerCoord]; linarith) _).symm
      · rfl

end DefectTQFT.StepSequence

end
