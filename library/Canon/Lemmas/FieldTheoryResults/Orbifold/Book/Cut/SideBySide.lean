/-
The value of two diagrams side by side in strips of any widths.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.JuxtaposeValue
import Canon.Lemmas.RibbonGraph.EvalLaws.TensorSlide
import Canon.Lemmas.RibbonGraph.StructureDiagrams

/-!
# Diagrams in two strips

A diagram that is one diagram in the strip `y < c` of the cube and another one in the strip
`y > c` has as value the tensor product of the values of the two, whatever the two diagrams are:
it slides to their juxtaposition, and slides have identities as values.

## Main results

* `FieldTheoryResults.Orbifold.presentedVal_comp_eqToHom_of_tubes`: sliding does not change the value.
* `FieldTheoryResults.Orbifold.presentedVal_sideBySide`: the value of two strips.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram
open scoped ContDiff

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ)

include hθ in
/-- The value of a family of diagrams inside the blocks of the start of a path is the value of
the family inside the blocks of its end, also with annular ribbons. -/
theorem presentedVal_comp_eqToHom_of_tubes {κ : Type} [Fintype κ] {A B : κ → Boundary V}
    (D : ∀ j, Diagram (A j) (B j)) {P : ℝ → κ → Block} (hP : Block.IsPath P)
    (hx : ∀ t j p, ((P t j).app p).1 = p.1)
    (hA : ∀ j, (A j).IsCentred) (hB : ∀ j, (B j).IsCentred)
    {X₀ X₁ Y₀ Y₁ : Boundary V} (hX₀c : X₀.IsCentred) (hX₁c : X₁.IsCentred)
    (hY₀c : Y₀.IsCentred) (hY₁c : Y₁.IsCentred)
    (hX₀ : X₀.pts = ⋃ j, Boundary.movePt (P 0 j) '' (A j).pts)
    (hX₁ : X₁.pts = ⋃ j, Boundary.movePt (P 1 j) '' (A j).pts)
    (hY₀ : Y₀.pts = ⋃ j, Boundary.movePt (P 0 j) '' (B j).pts)
    (hY₁ : Y₁.pts = ⋃ j, Boundary.movePt (P 1 j) '' (B j).pts)
    {T : Diagram X₀ Y₀} {T' : Diagram X₁ Y₁}
    (hT : T.figure = ⨆ j, (D j).figure.map (Block.tube fun _ => P 0 j))
    (hT' : T'.figure = ⨆ j, (D j).figure.map (Block.tube fun _ => P 1 j))
    (hwX : X₀.pointList.map Boundary.ptObj = X₁.pointList.map Boundary.ptObj)
    (hwY : Y₀.pointList.map Boundary.ptObj = Y₁.pointList.map Boundary.ptObj) :
    T.presentedVal hθ hX₀c hY₀c ≫ eqToHom (congrArg tensorList hwY) =
      eqToHom (congrArg tensorList hwX) ≫ T'.presentedVal hθ hX₁c hY₁c := by
  have hPj : ∀ j, ContDiff ℝ ∞ fun t => P t j := fun j => contDiff_pi.1 hP.contDiff j
  obtain ⟨M, hM⟩ := exists_diagram_tubeFigure B hP Y₀ Y₁ hY₀ hY₁
  obtain ⟨M', hM'⟩ := exists_diagram_tubeFigure A hP X₀ X₁ hX₀ hX₁
  obtain ⟨L, hL⟩ := T.exists_isStack M
  obtain ⟨R, hR⟩ := M'.exists_isStack T'
  have hiso : L.Isomorphic R := isomorphic_stack_tubes_comm D hP hX₀ hY₁ hT hM hM' hT' hL hR
  have hMup : ∀ z ∈ M.figure.1, z.1.1 = 1 / 2 ∧ z.2.1.2.2 ≠ 0 ∧ 0 < z.2.2.1.1 := by
    intro z hz
    rw [hM, Prod.fst_iSup, iSup_eq_iUnion] at hz
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    exact (hB j).upright_tubeFigure (hPj j) (fun t p => hx t j p) z hj
  have hM'up : ∀ z ∈ M'.figure.1, z.1.1 = 1 / 2 ∧ z.2.1.2.2 ≠ 0 ∧ 0 < z.2.2.1.1 := by
    intro z hz
    rw [hM', Prod.fst_iSup, iSup_eq_iUnion] at hz
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    exact (hA j).upright_tubeFigure (hPj j) (fun t p => hx t j p) z hj
  have hM0 : M.figure.2 = ∅ := by
    rw [hM, Prod.snd_iSup]
    simp [Boundary.tubeFigure_snd]
  have hM'0 : M'.figure.2 = ∅ := by
    rw [hM', Prod.snd_iSup]
    simp [Boundary.tubeFigure_snd]
  have hev := isCentredEvaluation_presentedVal hθ (V := V)
  have eM : M.presentedVal hθ hY₀c hY₁c = eqToHom (congrArg tensorList hwY) :=
    hev.upright hY₀c hY₁c M _ hwY hM0 hMup
  have eM' : M'.presentedVal hθ hX₀c hX₁c = eqToHom (congrArg tensorList hwX) :=
    hev.upright hX₀c hX₁c M' _ hwX hM'0 hM'up
  have e : L.presentedVal hθ hX₀c hY₁c = R.presentedVal hθ hX₀c hY₁c := by
    refine Relation.EqvGen.rec (fun _ _ h => h.presentedVal_eq hθ hX₀c hY₁c) (fun _ => rfl)
      (fun _ _ _ h => h.symm) (fun _ _ _ _ _ h h' => h.trans h') hiso
  rw [← eM, ← eM', ← hL.presentedVal_eq hθ hX₀c hY₀c hY₁c, e,
    hR.presentedVal_eq hθ hX₀c hX₁c hY₁c]

include hθ in
/-- **The value of two strips.**  A diagram that is `F` in the strip `y < c` and `G` in the strip
`y > c` has the tensor product of their values as value, between the comparisons of the rows. -/
theorem presentedVal_sideBySide {A B A' B' X Y : Boundary V} (hA : A.IsCentred)
    (hB : B.IsCentred) (hA' : A'.IsCentred) (hB' : B'.IsCentred) (hX : X.IsCentred)
    (hY : Y.IsCentred) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (F : Diagram A B) (G : Diagram A' B')
    {H : Diagram X Y}
    (hXp : X.pts = Boundary.movePt (Block.rect 0 1 0 c) '' A.pts ∪
      Boundary.movePt (Block.rect 0 1 c (1 - c)) '' A'.pts)
    (hYp : Y.pts = Boundary.movePt (Block.rect 0 1 0 c) '' B.pts ∪
      Boundary.movePt (Block.rect 0 1 c (1 - c)) '' B'.pts)
    (hH : H.figure = F.figure.map (Block.tube fun _ => Block.rect 0 1 0 c) ⊔
      G.figure.map (Block.tube fun _ => Block.rect 0 1 c (1 - c)))
    (hwX : X.pointList.map Boundary.ptObj = (A.tensor A').pointList.map Boundary.ptObj)
    (hwY : Y.pointList.map Boundary.ptObj = (B.tensor B').pointList.map Boundary.ptObj) :
    H.presentedVal hθ hX hY = eqToHom (congrArg tensorList hwX) ≫
      (Boundary.evalObjTensor A A').inv ≫
        (F.presentedVal hθ hA hB ⊗ₘ G.presentedVal hθ hA' hB') ≫
          (Boundary.evalObjTensor B B').hom ≫ eqToHom (congrArg tensorList hwY).symm := by
  have : MonoidalLinear ℤ V :=
    ⟨fun X _ _ r f => map_zsmul ((tensorLeft X).mapAddHom) r f,
      fun r _ _ f Y => map_zsmul ((tensorRight Y).mapAddHom) r f⟩
  obtain ⟨T, hT⟩ := F.exists_isTensor G
  have hc₀ : Block.IsStrip ![Block.rect 0 1 0 c, Block.rect 0 1 c (1 - c)] := by
    refine ⟨fun j => ?_, fun i j hij => ?_⟩
    · fin_cases j
      · exact Block.isRect_rect one_pos hc0 le_rfl (by norm_num) le_rfl (by linarith)
      · exact Block.isRect_rect one_pos (by linarith) le_rfl (by norm_num) hc0.le (by linarith)
    · fin_cases i <;> fin_cases j
      · exact absurd hij (lt_irrefl _)
      · simp [Block.YBelow, Block.rect]
      · exact absurd hij (by decide)
      · exact absurd hij (lt_irrefl _)
  have hc₁ : Block.IsStrip ![Block.lHalf, Block.rHalf] := by
    refine ⟨fun j => ?_, fun i j hij => ?_⟩
    · fin_cases j
      · exact Block.isRect_lHalf
      · exact Block.isRect_rHalf
    · fin_cases i <;> fin_cases j
      · exact absurd hij (lt_irrefl _)
      · norm_num [Block.YBelow, Block.lHalf, Block.rHalf, Block.rect]
      · exact absurd hij (by decide)
      · exact absurd hij (lt_irrefl _)
  have hsl0 : ∀ n n' : Block, Block.slide n n' 0 = n := fun _ _ =>
    Block.slide_of_le (by norm_num)
  have hsl1 : ∀ n n' : Block, Block.slide n n' 1 = n' := fun _ _ =>
    Block.slide_of_ge (by norm_num)
  have h := presentedVal_comp_eqToHom_of_tubes hθ (Diagram.pair F G)
    (Block.isPath_slide_of_isStrip hc₀ hc₁)
    (fun t j p => Block.app_fst_slide
      (by fin_cases j <;> intro q <;> simp [Block.app_rect])
      (by fin_cases j <;> intro q <;> simp [Block.lHalf, Block.rHalf, Block.app_rect]) t p)
    (by intro j; fin_cases j <;> assumption) (by intro j; fin_cases j <;> assumption)
    hX (hA.tensor hA') hY (hB.tensor hB') (T := H) (T' := T)
    (by
      simp only [hsl0, hXp]
      ext a
      simp only [mem_iUnion, Fin.exists_fin_two, mem_union]
      rfl)
    (by simp only [hsl1]; exact Boundary.tensor_pts_eq_iUnion A A')
    (by
      simp only [hsl0, hYp]
      ext a
      simp only [mem_iUnion, Fin.exists_fin_two, mem_union]
      rfl)
    (by simp only [hsl1]; exact Boundary.tensor_pts_eq_iUnion B B')
    (by simp only [hsl0]; rw [iSup_fin_two, hH]; rfl)
    (by simp only [hsl1]; exact Diagram.isTensor_iff.1 hT)
    hwX hwY
  rw [← cancel_mono (eqToHom (congrArg tensorList hwY)), h,
    hT.presentedVal_eq ℤ hθ hA hB hA' hB']
  simp

end FieldTheoryResults.Orbifold

end
