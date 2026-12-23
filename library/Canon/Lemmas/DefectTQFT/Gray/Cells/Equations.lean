import Canon.Lemmas.DefectTQFT.Gray.Cells.Cell
import Canon.Lemmas.DefectTQFT.Gray.ClosedBallLaws
import Canon.Lemmas.DefectTQFT.Gray.DualSequenceLaws
import Canon.Lemmas.DefectTQFT.Gray.Presented

/-!
# The equations of the triangulators from cells

Both sides of each equation of the triangulators are cells over a Z or over a fold with the same
ends, so the closure rules of cells and their rigidity over those two diagrams give the equations.

## Main definitions and results

* `DefectTQFT.DualPresentation.HasCellRules`.
* `DefectTQFT.DualPresentation.HasCellRules.hasTriangulatorEquations`.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe u

namespace DefectTQFT.DualPresentation

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {P : DualPresentation A}

/-- The closure rules of cells from which the equations of the triangulators follow. -/
structure HasCellRules (P : DualPresentation A) : Prop where
  /-- The identity ball is a cell. -/
  isCell_idBall : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g),
    P.IsCell (P.dualGrayBordisms.idBall X)
  /-- Stacked cells make a cell. -/
  isCell_vcomp : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} {X Y W : FoldedSequence f g}
    {s : DefectObj.empty D ⟶ P.sphere X Y} {t : DefectObj.empty D ⟶ P.sphere Y W},
    P.IsCell s → P.IsCell t → P.IsCell (P.dualGrayBordisms.vcompBalls s t)
  /-- Cells side by side make a cell. -/
  isCell_hcomp : ∀ {a b : A.data.D3} {f g h : SurfaceWord A.data a b}
    {X X' : FoldedSequence f g} {Y Y' : FoldedSequence g h}
    {s : DefectObj.empty D ⟶ P.sphere X X'} {t : DefectObj.empty D ⟶ P.sphere Y Y'},
    P.IsCell s → P.IsCell t → P.IsCell (P.dualGrayBordisms.hcompBalls s t)
  /-- A strip on the left of a cell makes a cell. -/
  isCell_leftStrip : ∀ {a b c : A.data.D3} (f : SurfaceWord A.data a b)
    {g g' : SurfaceWord A.data b c} {Y Y' : FoldedSequence g g'}
    {s : DefectObj.empty D ⟶ P.sphere Y Y'}, P.IsCell s →
      P.IsCell (s ≫ P.dualGrayBordisms.leftStrip f)
  /-- A strip on the right of a cell makes a cell. -/
  isCell_rightStrip : ∀ {a b c : A.data.D3} {f f' : SurfaceWord A.data a b}
    {X X' : FoldedSequence f f'} (g : SurfaceWord A.data b c)
    {s : DefectObj.empty D ⟶ P.sphere X X'}, P.IsCell s →
      P.IsCell (s ≫ P.dualGrayBordisms.rightStrip g)
  /-- A crossing is a cell. -/
  isCell_crossing : ∀ {a b c : A.data.D3} {f f' : SurfaceWord A.data a b}
    {g g' : SurfaceWord A.data b c} (X : FoldedSequence f f') (Y : FoldedSequence g g'),
    P.IsCell (P.dualGrayBordisms.crossing X Y)
  /-- A triangulator is a cell. -/
  isCell_triangulator : ∀ {a b : A.data.D3} (f : SurfaceWord A.data a b),
    P.IsCell (P.dualGrayBordisms.triangulatorBall f)
  /-- A cell has an inverse cell. -/
  exists_inverse : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b}
    {X X' : FoldedSequence f g} {s : DefectObj.empty D ⟶ P.sphere X X'}, P.IsCell s →
      ∃ t, P.IsCell t ∧ P.dualGrayBordisms.vcompBalls s t = P.dualGrayBordisms.idBall X ∧
        P.dualGrayBordisms.vcompBalls t s = P.dualGrayBordisms.idBall X'
  /-- Cells over a Z are determined by their ends. -/
  eq_zorro : ∀ {a b : A.data.D3} (f : SurfaceWord A.data a b)
    {X' : FoldedSequence (f.comp (.id b)) ((SurfaceWord.id a).comp f)}
    {s t : DefectObj.empty D ⟶ P.sphere (FoldedSequence.zorro f) X'},
    P.IsCell s → P.IsCell t → s = t
  /-- Cells over a fold are determined by their ends. -/
  eq_fold : ∀ {a b : A.data.D3} (f : SurfaceWord A.data a b)
    {X' : FoldedSequence (SurfaceWord.id b) (f.reverse.comp f)}
    {s t : DefectObj.empty D ⟶ P.sphere (FoldedSequence.coev f) X'},
    P.IsCell s → P.IsCell t → s = t
  /-- The mate of a cell is a cell. -/
  isCell_mate : P.dualGrayBordisms.toGrayBordisms.IsCoherent →
    P.dualGrayBordisms.IsDualCoherent → ∀ {a b : A.data.D3}
      {f g : SurfaceWord A.data a b} (X Y : FoldedSequence f g)
      {s : DefectObj.empty D ⟶ P.sphere X Y}
      {r : DefectObj.empty D ⟶ P.sphere (FoldedSequence.dagger Y) (FoldedSequence.dagger X)},
      P.IsCell s →
      s ≫ P.dualGrayBordisms.hcompStripLeft (P.dualGrayBordisms.dagger X) ≫
          P.dualGrayBordisms.before (P.dualGrayBordisms.coevBall X) =
        r ≫ P.dualGrayBordisms.hcompStripRight Y ≫
          P.dualGrayBordisms.before (P.dualGrayBordisms.coevBall Y) → P.IsCell r

/-- A cell with its ends rewritten is a cell. -/
theorem IsCell.castBall {a b : P.dualGrayBordisms.Obj} {f g : P.dualGrayBordisms.Hom₁ a b}
    {X Y X' Y' : P.dualGrayBordisms.Hom₂ f g}
    {s : 𝟙_ (DefectObj D) ⟶ P.dualGrayBordisms.sphere X Y} (h : P.IsCell s) (hX : X = X')
    (hY : Y = Y') : P.IsCell (P.dualGrayBordisms.castBall hX hY s) := by
  subst hX hY
  rwa [GrayBordisms.castBall, eqToHom_refl, Category.comp_id]

/-- The rules of cells give the equations of the triangulators. -/
theorem HasCellRules.hasTriangulatorEquations (hC : P.HasCellRules)
    (hB : P.dualGrayBordisms.toGrayBordisms.IsCoherent) (h : P.dualGrayBordisms.IsDualCoherent) :
    P.dualGrayBordisms.HasTriangulatorEquations hB h := by
  have inv_unique : ∀ {a b : P.dualGrayBordisms.Obj} {f g : P.dualGrayBordisms.Hom₁ a b}
      {X X' : P.dualGrayBordisms.Hom₂ f g} {s : 𝟙_ (DefectObj D) ⟶ P.dualGrayBordisms.sphere X X'}
      {t : 𝟙_ (DefectObj D) ⟶ P.dualGrayBordisms.sphere X' X}, P.IsCell s →
      P.dualGrayBordisms.vcompBalls t s = P.dualGrayBordisms.idBall X' → P.IsCell t := by
    intro a b f g X X' s t hs ht
    obtain ⟨t', ht', h₁, -⟩ := hC.exists_inverse hs
    suffices t = t' from this ▸ ht'
    refine (hB.vcompBalls_idBall t).symm.trans ((congrArg _ h₁.symm).trans ?_)
    refine (hB.vcompBalls_assoc t s t').symm.trans ?_
    exact (congrArg (fun u => P.dualGrayBordisms.vcompBalls u t') ht).trans
      (hB.idBall_vcompBalls t')
  refine
    { zorro_eq := fun f => ?_
      straight_eq := fun f => rfl
      triangulator_invertible := fun f => ?_
      triangulator_id := fun a e => ?_
      triangulator_comp := ?_
      untwist := ?_ }
  · exact FoldedSequence.zorro_eq f (f.comp_assoc f.reverse f).symm
      (congrArg (SurfaceWord.comp · f.reverse) f.reverse_reverse.symm)
  · obtain ⟨t, -, h₁, h₂⟩ := hC.exists_inverse (hC.isCell_triangulator f)
    exact ⟨t, h₁, h₂⟩
  · exact ((congrArg (_ ≫ ·) (eqToHom_refl _ e)).trans (Category.comp_id _)).trans
      (hC.eq_zorro (P.dualGrayBordisms.id₁ a) (hC.isCell_triangulator _) (hC.isCell_idBall _))
  · intro a b c f g pA p₁ p₂ p₃ p₄ E A M N Q₁ Q Zf Sf Zg Sg hE hA hM hN hP hQ zf sf zg sg t ht
      e₀ e₁ e₂ e₃
    refine hC.eq_zorro (f.comp g) (.castBall (hC.isCell_vcomp ?_ (.castBall (hC.isCell_vcomp ?_
      (.castBall ?_ _ _)) _ _)) _ _) (hC.isCell_triangulator _)
    · exact hC.isCell_hcomp (hC.isCell_idBall _) (hC.isCell_hcomp
        (inv_unique (hC.isCell_crossing _ _) ht) (hC.isCell_idBall _))
    · exact hC.isCell_hcomp (hC.isCell_idBall _) (hC.isCell_hcomp
        (hC.isCell_leftStrip _ (.castBall (hC.isCell_triangulator g) zg sg)) (hC.isCell_idBall _))
    · exact hC.isCell_hcomp (hC.isCell_idBall _) (hC.isCell_hcomp (hC.isCell_idBall _)
        (hC.isCell_hcomp (hC.isCell_idBall _) (hC.isCell_hcomp (hC.isCell_rightStrip _
          (.castBall (hC.isCell_triangulator f) zf sf)) (hC.isCell_idBall _))))
  · intro a b f q₁ q₂ q₃ q₄ q₅ q₆ P₁ R₁ P₂ Q₂ P₃ R₃ Zf Sf Zs Ss _ _ _ _ _ _ zf sf zs ss tf htf
      tg htg r hr e₀ e₁ e₂ e₃
    refine hC.eq_fold f (.castBall (hC.isCell_vcomp ?_ (.castBall (hC.isCell_vcomp ?_
      (.castBall ?_ _ _)) _ _)) _ _) (hC.isCell_idBall _)
    · exact hC.isCell_hcomp (hC.isCell_idBall _) (hC.isCell_hcomp (hC.isCell_idBall _)
        (hC.isCell_hcomp (hC.isCell_leftStrip _
          (inv_unique (.castBall (hC.isCell_triangulator f) zf sf) htf)) (hC.isCell_idBall _)))
    · exact hC.isCell_hcomp (hC.isCell_idBall _) (hC.isCell_hcomp
        (hC.isCell_crossing _ _) (hC.isCell_idBall _))
    · exact hC.isCell_hcomp (hC.isCell_idBall _) (hC.isCell_hcomp (hC.isCell_idBall _)
        (hC.isCell_hcomp (hC.isCell_rightStrip _ (hC.isCell_mate hB h _ _
          (inv_unique (.castBall (hC.isCell_triangulator _) zs ss) htg) hr)) (hC.isCell_idBall _)))

end DefectTQFT.DualPresentation

end
