/-
Two strips side by side in the order of the product.
-/
import Canon.Lemmas.DefectTQFT.Gray.Crossing.Atoms
import Canon.Lemmas.DefectTQFT.Gray.Crossing.StripBands
import Canon.Lemmas.DefectTQFT.Gray.Frame.Cast
import Canon.Lemmas.DefectTQFT.Gray.Lanes.Split

/-!
# A strip on the right next to one on the left

Product strips of two spheres composed in the order of the Gray product are the ball of the
product, so in normal form in two lanes of cells; near the two ends the lanes have done the
shares of the front sequence and then of the back one.

## Main results

* `DefectTQFT.Presentation.exists_isFrameNormal_straightStrips`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

open Presentation

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}

/-- The shares of two lanes at an end of a strip read through a stretch. -/
theorem crossingShare_stretched {X : StepSequence G f f'} {Y : StepSequence G g g'} {V : ℝ → ℝ}
    (hV : ∀ y, stepShare X.gens.length ((1 - innerCoord (V y - 1)) * X.gens.length) =
          stepShare X.gens.length ((1 - y) * (X.gens.length + Y.gens.length)) ∧
        stepShare Y.gens.length ((1 - innerCoord (V y)) * Y.gens.length) =
          stepShare Y.gens.length
            ((1 - y) * (X.gens.length + Y.gens.length) - X.gens.length)) {t : ℝ}
    (ht : t ≤ 1 / 4)
    (hn : 2 * t * ((X.gens.length + Y.gens.length : ℕ) : ℝ) ≤ 1 / 4) (y : ℝ) :
    stepShare X.gens.length ((1 - innerCoord (V (stretchCoord t y) - 1)) * X.gens.length) =
        crossingShare X Y false 1 ((1 - y) * (X.gens.length + Y.gens.length)) ∧
      stepShare Y.gens.length ((1 - innerCoord (V (stretchCoord t y))) * Y.gens.length) =
        crossingShare X Y false 0 ((1 - y) * (X.gens.length + Y.gens.length)) := by
  have h := stepShare_eq_of_eqOn_middle hn (by linarith)
    (strictMono_stretchCoord t).monotone
    (fun y hy => stretchCoord_of_mem hy) y
  push_cast at h
  obtain ⟨e₁, e₂⟩ := stepShare_eq_of_add h
  simp only [crossingShare, one_ne_zero, if_true, if_false, Bool.false_eq_true, sub_zero]
  exact ⟨(hV _).1.trans e₁, (hV _).2.trans e₂⟩

/-- Two strips in the order of the Gray product are in normal form in two lanes of cells, along a
frame which near the two ends shows the shares of the product. -/
theorem Presentation.exists_isFrameNormal_straightStrips (P : Presentation glyph)
    (hglyph : glyph.IsLineOrTurn) (X X' : StepSequence G f f') (Y Y' : StepSequence G g g') :
    ∃ F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ),
      IsFrameNormal
        ((((ρ_ _).inv ≫ (P.sphere X X' ◁ (P.idBall (.nil (f := g))).toHom) ≫
              (P.box X X' (.nil (f := g)) (.nil (f := g))).toHom) ⊗ₘ
            ((λ_ _).inv ≫ ((P.idBall (.nil (f := f'))).toHom ▷ P.sphere Y Y') ≫
              (P.box (.nil (f := f')) (.nil (f := f')) Y Y').toHom)) ≫
          (P.hcomp (X.box (.nil (f := g))) (X'.box (.nil (f := g)))
            (StepSequence.box (.nil (f := f')) Y) (StepSequence.box (.nil (f := f')) Y')).toHom)
        (fun x => ((P.sphereChart
          ((X.box (.nil (f := g))).comp (StepSequence.box (.nil (f := f')) Y))
          ((X'.box (.nil (f := g))).comp
            (StepSequence.box (.nil (f := f')) Y'))).toHomeomorph x).1)
        (sphereMark glyph ((X.box (.nil (f := g))).comp (StepSequence.box (.nil (f := f')) Y))
          ((X'.box (.nil (f := g))).comp (StepSequence.box (.nil (f := f')) Y')))
        F 0 ![3, 3, 1] (laneCells (sphereCell glyph Y Y') (sphereCell glyph X X'))
        (lanePart offCube offCube)
        (tensorPlace (fun x => ((P.sphereChart X X').toHomeomorph x).1 + laneCorner)
          fun x => ((P.sphereChart Y Y').toHomeomorph x).1) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ q : Fin 3 → ℝ,
        (q 2 ≤ ε →
          stepShare X.gens.length ((1 - (F q 1 - 2)) * X.gens.length) =
              crossingShare X Y false 1 ((1 - q 1) * (X.gens.length + Y.gens.length)) ∧
            stepShare Y.gens.length ((1 - F q 1) * Y.gens.length) =
              crossingShare X Y false 0 ((1 - q 1) * (X.gens.length + Y.gens.length))) ∧
        (1 - ε ≤ q 2 →
          stepShare X'.gens.length ((1 - (F q 1 - 2)) * X'.gens.length) =
              crossingShare X' Y' false 1 ((1 - q 1) * (X'.gens.length + Y'.gens.length)) ∧
            stepShare Y'.gens.length ((1 - F q 1) * Y'.gens.length) =
              crossingShare X' Y' false 0 ((1 - q 1) * (X'.gens.length + Y'.gens.length))) := by
  obtain ⟨B, hB⟩ := exists_isBlockBands
  obtain ⟨V, S, h, hV⟩ := exists_isBoxChart_shares glyph hB X Y
  obtain ⟨V', S', h', hV'⟩ := exists_isBoxChart_shares glyph hB X' Y'
  obtain ⟨c₀, hc₀, hc₈, H⟩ := h.exists_isFrameNormal_cells glyph hglyph hB h'
  set m : ℕ := X.gens.length + Y.gens.length
  set m' : ℕ := X'.gens.length + Y'.gens.length
  set t : ℝ := min c₀ (1 / (8 * ((m : ℝ) + m' + 1)))
  have ht0 : 0 < t := lt_min hc₀ (by positivity)
  have ht8 : t ≤ 1 / 8 := (min_le_left _ _).trans hc₈
  have htm : t * (8 * ((m : ℝ) + m' + 1)) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  have hm : 2 * t * (m : ℝ) ≤ 1 / 4 := by nlinarith [(m'.cast_nonneg : (0 : ℝ) ≤ m')]
  have hm' : 2 * t * (m' : ℝ) ≤ 1 / 4 := by nlinarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  obtain ⟨σ, hσA, hσ⟩ := exists_stretch (c := t) (by linarith)
  obtain ⟨F, -, f1, -, -, hW⟩ := H t ht0 (min_le_left _ _) σ hσA hσ
  have e : P.sphere (X.box Y) (X'.box Y') =
      P.sphere ((X.box (.nil (f := g))).comp (StepSequence.box (.nil (f := f')) Y))
        ((X'.box (.nil (f := g))).comp (StepSequence.box (.nil (f := f')) Y')) :=
    congrArg₂ P.sphere (StepSequence.box_eq X Y) (StepSequence.box_eq X' Y')
  have hn := (hW _ _ _ _ (P.box_isBall X X' Y Y')).comp_eqToHom P rfl rfl
    (heq_of_eq (StepSequence.box_eq X Y)) (heq_of_eq (StepSequence.box_eq X' Y')) e
  rw [P.box_eq hglyph X X' Y Y' e] at hn
  have hgap : ∀ y, |V y - V' y| ≤ 2 := fun y => by
    simpa using abs_sub_le_of_bounds (lo := 0) (hi := 2) zero_le_two h.mono_middle.monotone
      h'.mono_middle.monotone
      (fun y hy => by rw [h.middle_of_le y hy, add_zero])
      (fun y hy => by rw [h'.middle_of_le y hy, add_zero])
      (fun y hy => by rw [h.middle_of_ge y hy]; ring)
      (fun y hy => by rw [h'.middle_of_ge y hy]; ring) y
  have sub : ∀ v : ℝ, innerCoord v - 2 = innerCoord (v - 1) := fun v => by
    simp only [innerCoord]; ring
  refine ⟨F, hn, t, ht0, fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩
  · have e₁ : F q 1 = innerCoord (V (stretchCoord t (q 1))) := by
      rw [f1, hσ, hσ, blend_eq_left]
      refine (hgap _).trans ?_
      nlinarith [stretchCoord_of_le (c := t) hq]
    rw [e₁, sub]
    exact crossingShare_stretched hV (by linarith) hm (q 1)
  · have e₁ : F q 1 = innerCoord (V' (stretchCoord t (q 1))) := by
      rw [f1, hσ, hσ]
      congr 1
      simp only [blend]
      rw [max_eq_right (a := 2 * (1 - stretchCoord t (q 2)))
        (by nlinarith [le_stretchCoord (c := t) (by linarith) hq])]
      simp
    rw [e₁, sub]
    exact crossingShare_stretched hV' (by linarith) hm' (q 1)

end DefectTQFT

end
