/-
Horizontal composition of identity balls.
-/
import Canon.Lemmas.DefectTQFT.Gray.Frame.GridAtoms
import Canon.Lemmas.DefectTQFT.Gray.Frame.Renaming

/-!
# Horizontal composition of identity balls

Two identity balls put into the ball of horizontal composition are in normal form in the cells of
their diagrams side by side, and so is the identity ball of the composite read along the time of
its columns; so they are equal.

## Main results

* `DefectTQFT.isCellData_diagramCell`, `DefectTQFT.Presentation.hcomp_idBall`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f g h : SurfaceWord A.data a b}

/-- A cell of a diagram with no incoming end is cell data of a single column. -/
theorem isCellData_diagramCell (X : StepSequence G f g)
    (π : (DefectObj.empty D).complex.Space → Fin 3 → ℝ) :
    IsCellData ![1, 2 * ((0 : ℕ) : ℝ) + 1, 1] (diagramCell glyph X) univ π := by
  have e : (![1, 2 * ((0 : ℕ) : ℝ) + 1, 1] : Fin 3 → ℝ) = 1 := by
    funext i; fin_cases i <;> simp
  rw [e]
  refine ⟨fun r => diagramCell_clamp glyph X r, fun r hr => absurd (mem_univ r) hr, fun x => ?_⟩
  have := x.2.2.2.1
  simp [DefectObj.empty, StratifiedComplex.empty, StratifiedComplex.faces] at this

variable (P : Presentation glyph) (hglyph : glyph.IsLineOrTurn)

include hglyph in
/-- Horizontal composition of identity balls is the identity ball of the composite. -/
theorem Presentation.hcomp_idBall (X : StepSequence G f g) (Y : StepSequence G g h) :
    (λ_ _).inv ≫ ((P.idBall X).toHom ⊗ₘ (P.idBall Y).toHom) ≫ (P.hcomp X X Y Y).toHom =
      (P.idBall (X.comp Y)).toHom := by
  obtain ⟨η₁, hη₁, hη₄, hm⟩ := exists_hasMargin (glyph := glyph) [X]
  obtain ⟨η₂, hη₂, -, hm₂⟩ := exists_hasMargin (glyph := glyph) [Y]
  obtain ⟨η₃, hη₃, -, hm₃⟩ := exists_hasMargin (glyph := glyph) [X.comp Y]
  set η := min η₁ (min η₂ η₃)
  have hη₀ : 0 < η := lt_min hη₁ (lt_min hη₂ hη₃)
  have hη : η ≤ 1 / 4 := (min_le_left _ _).trans hη₄
  have hX := hm η (min_le_left _ _) X (by simp)
  have hY := hm₂ η ((min_le_right _ _).trans (min_le_left _ _)) Y (by simp)
  have hXY := hm₃ η ((min_le_right _ _).trans (min_le_right _ _)) (X.comp Y) (by simp)
  have ha := isLineCoord_cellCoord hη₀ hη
  have ha' : cellCoord η (-1 / 2) < 0 :=
    (strictMono_cellCoord η (by norm_num : (-1 / 2 : ℝ) < 0)).trans ha.zero_lt
  obtain ⟨τ, F, hτ, -, bottom, -, hg⟩ :=
    exists_isFrameNormal_hcomp glyph hglyph P hη₀ hη hX hX hY hY
  obtain ⟨F₀, -, hF₀⟩ := exists_gridFrame one_pos one_pos ha (isColumnTime_cellCoord hη₀ hη) ha
  let p : (DefectObj.empty D).complex.Space → Fin 3 → ℝ := fun _ => 0
  have hL := IsFrameNormal.fill_columns
    (isTame_sphereMark glyph hglyph X X) (isRegularPicture_sphereMark glyph hglyph X X).steady
    (isTame_sphereMark glyph hglyph Y Y) (isRegularPicture_sphereMark glyph hglyph Y Y).steady
    one_pos one_pos ha ha ha' ha' (isColumnTime_cellCoord hη₀ hη) (isColumnTime_cellCoord hη₀ hη)
    hF₀ hF₀ hg (fun r _ => rfl)
    (isFrameNormal_idBall_grid hglyph hη₀ hη hX (P.idBall_isBall X) hF₀ p)
    (isCellData_diagramCell X p)
    (isFrameNormal_idBall_grid hglyph hη₀ hη hY (P.idBall_isBall Y) hF₀ p)
    (isCellData_diagramCell Y p)
  have hL' := hL.leftUnitor_inv
  -- the identity ball of the composite, read in two columns
  obtain ⟨Ψ, Ψ₁, Ψ₂, hΨ⟩ := exists_axisMap
    (g := ![id, fun y => τ (y, 0), id])
    (fun i => by
      fin_cases i
      exacts [IsPiecewiseAffine.id,
        hτ.pa.comp (IsPiecewiseAffine.id.prodMk (IsPiecewiseAffine.const 0)), IsPiecewiseAffine.id])
    (fun i => by fin_cases i; exacts [strictMono_id, hτ.mono 0, strictMono_id])
    (fun i => by
      fin_cases i
      exacts [Function.surjective_id, hτ.surjective 0, Function.surjective_id])
  have hΨA : IsAxisBox Ψ :=
    ⟨Ψ₁, Ψ₂, _, fun i => by fin_cases i; exacts [strictMono_id, hτ.mono 0, strictMono_id], hΨ⟩
  have hlow : τ (-1 / 2, 0) = -1 / 2 := hτ.low _ _ (by norm_num)
  have hhigh : τ (3 / 2, 0) = 7 / 2 := (hτ.high _ _ (by norm_num)).trans (by norm_num)
  have hR := IsFramedNormal.transport
    ⟨F₀, isFrameNormal_idBall_grid hglyph hη₀ hη hXY (P.idBall_isBall _) hF₀ p⟩
    (G' := besideMark 1 0 (diagramCell glyph Y) (diagramCell glyph X))
    (R' := besidePart 1 0 univ univ) (.of_axisBox hΨA) (lo' := 0)
    (hi' := ![1, 2 * (((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) + 1) + 1, 1])
    (L := fun _ => -1 / 2) (U := fun _ => 3 / 2)
    (fun i => by fin_cases i <;> simp; positivity) (fun i => by norm_num)
    (fun i => by fin_cases i <;> norm_num)
    (fun r i e => by simp only [hΨ, e]) (fun r i e => by simp only [hΨ, e])
    (fun i => by fin_cases i <;> simp [hΨ, hlow] <;> norm_num)
    (fun i => by fin_cases i <;> simp [hΨ, hhigh] <;> norm_num)
    (isCellData_diagramCell _ p).cell (isCellData_diagramCell (glyph := glyph) (X.comp Y) p).part
    (isCellData_diagramCell (glyph := glyph) (X.comp Y) p).place (fun r => ?_) (fun r => ?_)
  · have d := (isCellData_diagramCell (glyph := glyph) X p).beside
      (isCellData_diagramCell (glyph := glyph) Y p)
      (i := 1) (n := 0) (m := 0) (hi := ![1, 2 * (((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) + 1) + 1, 1])
      (by simp) (by simp) (by simp) (fun j hj => by fin_cases j <;> simp at hj ⊢)
      (fun j hj => by fin_cases j <;> simp at hj ⊢)
    refine hL'.unique ?_ d.cell d.part fun x => ?_
    · convert hR using 1
      funext x
      have := x.2.2.2.1
      simp [DefectObj.empty, StratifiedComplex.empty, StratifiedComplex.faces] at this
    · have := x.2.2.2.1
      simp [DefectObj.empty, StratifiedComplex.empty, StratifiedComplex.faces] at this
  · show _ = (X.comp Y).drawing glyph (r 0) (r 1)
    rw [bottom (r 0) (r 1) 0 (by norm_num), StepSequence.columns]
    by_cases h : 3 / 2 ≤ τ (r 1, 0)
    · rw [if_pos h]
      simp [besideMark, hΨ, h, diagramCell]
    · rw [if_neg h]
      simp [besideMark, hΨ, h, diagramCell]
  · simp only [besidePart, mem_univ, and_true, iff_true, mem_ofPred_eq]
    exact le_or_gt _ _

end DefectTQFT

end
