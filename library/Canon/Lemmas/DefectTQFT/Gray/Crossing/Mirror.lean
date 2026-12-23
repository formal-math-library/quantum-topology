import Canon.Lemmas.DefectTQFT.Gray.Crossing.LaneBall

/-!
# Lane movies read downwards

A movie of a lane ball read downwards is a movie of two lanes with the sphere read downwards on
the boundary and the shares of the two ends exchanged.

## Main results

* `DefectTQFT.IsLaneFrame.mirror`, `DefectTQFT.Presentation.IsLaneBall.exists_mirror`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
  {X : StepSequence G f f'} {Y : StepSequence G g g'}

/-- A frame of a movie of two lanes read downwards is a frame. -/
theorem IsLaneFrame.mirror {h : ℝ × ℝ × ℝ → ℝ} {σ : ℕ → ℝ × ℝ → ℝ} (F : IsLaneFrame X Y h σ) :
    IsLaneFrame X Y (fun p => h (p.1, p.2.1, 1 - p.2.2)) (fun l w => σ l (w.1, 1 - w.2)) where
  height := F.height.comp (IsPiecewiseAffine.fst.prodMk
    ((IsPiecewiseAffine.fst.comp IsPiecewiseAffine.snd).prodMk
      ((IsPiecewiseAffine.const 1).sub (IsPiecewiseAffine.snd.comp IsPiecewiseAffine.snd))))
  height_mono y z := F.height_mono y (1 - z)
  height_le y z := F.height_le y (1 - z)
  height_ge y z := F.height_ge y (1 - z)
  time l hl := (F.time l hl).comp (IsPiecewiseAffine.fst.prodMk
    ((IsPiecewiseAffine.const 1).sub IsPiecewiseAffine.snd))
  time_anti l hl z := F.time_anti l hl (1 - z)
  time_zero l hl z := F.time_zero l hl (1 - z)
  time_one l hl z := F.time_one l hl (1 - z)
  steady := by
    obtain ⟨ε, hε, hε2, hs⟩ := F.steady
    refine ⟨ε, hε, hε2, fun y z => ?_⟩
    have e : 1 - max ε (min (1 - ε) z) = max ε (min (1 - ε) (1 - z)) := by grind
    exact ⟨fun x => by rw [e]; exact (hs y (1 - z)).1 x,
      fun l hl => by rw [e]; exact (hs y (1 - z)).2 l hl⟩

/-- The sphere of two sequences read downwards is the sphere of the exchanged sequences. -/
theorem sphereMark_mirror {e d : D.Label 3} {F F' : SurfaceWord A.data d e}
    (U W : StepSequence G F F') (q : Fin 3 → ℝ) :
    sphereMark glyph U W ![q 0, q 1, 1 - q 2] = sphereMark glyph W U q := by
  simp only [sphereMark, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_eq_self, sub_eq_zero]
  by_cases h₁ : q 2 = 1
  · simp [h₁]
  · simp only [h₁, eq_comm (a := (1 : ℝ)), if_false]
    split_ifs <;> simp_all

namespace Presentation

variable {P : Presentation glyph} {d e : D.Label 3} {F F' : SurfaceWord A.data d e}
  {U W : StepSequence G F F'} {s : 𝟙_ (DefectObj D) ⟶ P.sphere U W} {p q : ℕ → ℝ → ℝ}

/-- The movie of a lane ball read downwards. -/
theorem IsLaneBall.exists_mirror (hs : P.IsLaneBall X Y s p q) :
    ∃ (δ : ℝ) (h : ℝ × ℝ × ℝ → ℝ) (σ : ℕ → ℝ × ℝ → ℝ), 0 < δ ∧ δ ≤ 1 / 4 ∧
      IsLaneFrame X Y h σ ∧ IsFlat δ (laneMovie glyph X Y h σ) ∧
      EqOn (laneMovie glyph X Y h σ) (sphereMark glyph W U) cubeBoundary ∧
      ∀ l ≤ 1, ∀ y, stepShare (laneLength X Y l) (σ l (y, 0)) = q l ((1 - y) * W.gens.length) ∧
        stepShare (laneLength X Y l) (σ l (y, 1)) = p l ((1 - y) * U.gens.length) := by
  obtain ⟨δ, h, σ, hh, hn, hb, hsh⟩ := hs.exists_movie
  have hN := hn fun _ => 0
  have em : ∀ r : Fin 3 → ℝ,
      laneMovie glyph X Y (fun p => h (p.1, p.2.1, 1 - p.2.2)) (fun l w => σ l (w.1, 1 - w.2)) r =
        laneMovie glyph X Y h σ ![r 0, r 1, 1 - r 2] := fun r => by
    simp only [laneMovie_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    split_ifs with h' <;> simp [h']
  refine ⟨δ, _, _, hN.margin_pos, hN.margin_le, hh.mirror, fun r hr => ?_, fun r hr => ?_,
    fun l hl y => ⟨?_, ?_⟩⟩
  · rw [em, em]
    refine (hN.isDiagram.flat _ fun i => ?_).trans (congrArg _ (funext fun i => ?_))
    · have := hr i
      fin_cases i <;> simp only [Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        [exact this; exact this; exact ⟨sub_nonneg.2 this.2, sub_le_self _ this.1⟩]
    · have := hN.margin_le
      fin_cases i <;> simp [flatPoint] <;> grind
  · have hr' : ![r 0, r 1, 1 - r 2] ∈ cubeBoundary := by
      obtain ⟨h01, i, hi⟩ := hr
      refine ⟨fun j => ?_, i, ?_⟩
      · have := h01 j
        fin_cases j <;> simp only [Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
          [exact this; exact this; exact ⟨sub_nonneg.2 this.2, sub_le_self _ this.1⟩]
      · fin_cases i <;> simp at hi ⊢ <;> grind
    rw [em, hb hr', sphereMark_mirror]
  · simp only [sub_zero]
    exact (hsh l hl y).2
  · simp only [sub_self]
    exact (hsh l hl y).1

end Presentation

end DefectTQFT

end
