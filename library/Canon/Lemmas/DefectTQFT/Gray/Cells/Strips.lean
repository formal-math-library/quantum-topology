import Canon.Lemmas.DefectTQFT.Gray.Cells.FrameHoles
import Canon.Lemmas.DefectTQFT.Gray.Cells.IdBall
import Canon.Lemmas.DefectTQFT.Gray.Lanes.Cells

/-!
# Gray products of cells

Two cells in the two lanes of the ball of a Gray product make a cell: beside the lanes and in
them off the two holes the ball stands still. A product strip puts the cell of an identity in one
of the lanes.

## Main results

* `DefectTQFT.DualPresentation.isCell_boxBalls`.
* `DefectTQFT.DualPresentation.isCell_leftStrip`,
  `DefectTQFT.DualPresentation.isCell_rightStrip`.
-/

open Set CategoryTheory MonoidalCategory

noncomputable section

universe u

namespace DefectTQFT

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : A.data.D3}

/-- A point with one of its first two coordinates off the open interval sees the sphere at any
height. -/
theorem sphereCell_height {G : ∀ {c d : A.data.D3},
      SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
    (glyph : Glyph A G) {f g : SurfaceWord A.data a b} (X X' : StepSequence G f g)
    (r : Fin 3 → ℝ) (h : r 0 ∉ Ioo (0 : ℝ) 1 ∨ r 1 ∉ Ioo (0 : ℝ) 1) :
    sphereCell glyph X X' r = sphereCell glyph X X' ![r 0, r 1, 0] := by
  simp only [sphereCell]
  simp only [mem_Ioo, not_and_or, not_lt] at h
  rcases h with (h | h) | (h | h)
  · rw [sphereMark_behind glyph X X' h, sphereMark_behind glyph X X' (q := ![r 0, r 1, 0]) h]
  · rw [sphereMark_front glyph X X' h, sphereMark_front glyph X X' (q := ![r 0, r 1, 0]) h]
  · rw [sphereMark_low glyph X X' h, sphereMark_low glyph X X' (q := ![r 0, r 1, 0]) h]
    rfl
  · rw [sphereMark_high glyph X X' h, sphereMark_high glyph X X' (q := ![r 0, r 1, 0]) h]
    rfl

/-- A morphism before a strip on the left. -/
theorem comp_leftUnitor_inv_whiskerRight {C : Type*} [Category C] [MonoidalCategory C]
    {T S N : C} (i : 𝟙_ C ⟶ T) (s : 𝟙_ C ⟶ S) (m : T ⊗ S ⟶ N) :
    s ≫ (λ_ S).inv ≫ (i ▷ S) ≫ m = (λ_ (𝟙_ C)).inv ≫ (i ⊗ₘ s) ≫ m := by
  rw [leftUnitor_inv_naturality_assoc, tensorHom_def', Category.assoc]

/-- A morphism before a strip on the right. -/
theorem comp_rightUnitor_inv_whiskerLeft {C : Type*} [Category C] [MonoidalCategory C]
    {T S N : C} (i : 𝟙_ C ⟶ T) (s : 𝟙_ C ⟶ S) (m : S ⊗ T ⟶ N) :
    s ≫ (ρ_ S).inv ≫ (S ◁ i) ≫ m = (λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ i) ≫ m := by
  rw [rightUnitor_inv_naturality_assoc, tensorHom_def, Category.assoc, unitors_inv_equal]

namespace DualPresentation

variable {P : DualPresentation A}

/-- The Gray product of two cells is a cell. -/
theorem isCell_boxBalls {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
    {X X' : FoldedSequence f f'} {Y Y' : FoldedSequence g g'}
    {s : DefectObj.empty D ⟶ P.sphere X X'} {t : DefectObj.empty D ⟶ P.sphere Y Y'}
    (hs : P.IsCell s) (ht : P.IsCell t) :
    P.IsCell ((λ_ (𝟙_ (DefectObj D))).inv ≫ (s ⊗ₘ t) ≫ (P.box X X' Y Y').toHom) := by
  obtain ⟨B, hB⟩ := exists_isBlockBands
  obtain ⟨V, S, hc⟩ := exists_isBoxChart FoldedLabel.glyph hB X Y
  obtain ⟨V', S', hc'⟩ := exists_isBoxChart FoldedLabel.glyph hB X' Y'
  obtain ⟨k, hk, hk8, H⟩ :=
    hc.exists_isFrameNormal_cells FoldedLabel.glyph FoldedLabel.isLineOrTurn_glyph hB hc'
  obtain ⟨σ, hσA, hσ⟩ := exists_stretch (c := k) (by linarith)
  obtain ⟨F, -, -, f0, -, hW⟩ := H k hk le_rfl σ hσA hσ
  set Γ := laneCells (sphereCell FoldedLabel.glyph Y Y') (sphereCell FoldedLabel.glyph X X') with hΓ
  have hm := hW _ _ _ _ (P.box_isBall X X' Y Y')
  rw [show lanePart offCube offCube = {r | r - laneCorner ∈ offCube ∧ r - 0 ∈ offCube} from
    Set.ext fun r => by
      simp only [lanePart, offCube, mem_ofPred_eq, Pi.sub_apply, sub_zero]
      constructor
      · rintro (⟨h, hr⟩ | ⟨h, hr⟩)
        · exact ⟨hr, 0, .inr (by linarith)⟩
        · exact ⟨⟨0, .inl (by simp [laneCorner]; linarith)⟩, hr⟩
      · rintro ⟨hr, hr'⟩
        rcases le_or_gt (3 / 2) (r 0) with h | h
        exacts [.inl ⟨h, hr⟩, .inr ⟨h, hr'⟩]] at hm
  have front : ∀ r : Fin 3 → ℝ, 3 / 2 ≤ r 0 →
      Γ r = sphereCell FoldedLabel.glyph X X' (r - laneCorner) := fun r h => if_pos h
  have back : ∀ r : Fin 3 → ℝ, r 0 < 3 / 2 → Γ r = sphereCell FoldedLabel.glyph Y Y' r :=
    fun r h => if_neg (not_le.2 h)
  -- on the walls of the middle axis the height stands still
  have wall : ∀ q : Fin 3 → ℝ, q 1 = 0 ∨ q 1 = 1 → F q 0 = F ![q 0, q 1, 0] 0 := fun q hq => by
    simp only [f0, hσ, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases hq with h | h <;> rw [h]
    · have hy : stretchCoord k 0 ≤ 0 := stretchCoord_nonpos hk.le le_rfl
      simp only [hc.middle_of_le _ hy, hc'.middle_of_le _ hy, blend_self,
        hc.height_last _ hy, hc'.height_last _ hy]
    · have hy : 1 ≤ stretchCoord k 1 := le_stretchCoord (by linarith) (by linarith)
      have hv : 2 ≤ stretchCoord k 1 + 1 := by linarith
      simp only [hc.middle_of_ge _ hy, hc'.middle_of_ge _ hy, blend_self,
        hc.height_first _ hv, hc'.height_first _ hv]
  have beside : ∀ r : Fin 3 → ℝ, r 0 ∉ Ioo (0 : ℝ) ((![3, 3, 1] : Fin 3 → ℝ) 0) →
      Γ r = Γ ![r 0, 0, 0] ∧ (Γ r).stratum.1 = 3 := fun r hr => by
    simp only [Matrix.cons_val_zero, mem_Ioo, not_and_or, not_lt] at hr
    rcases hr with h | h
    · have h' : r 0 < 3 / 2 := by linarith
      rw [back r h', back ![r 0, 0, 0] h']
      have e := sphereMark_behind FoldedLabel.glyph Y Y' h
      exact ⟨e.trans (sphereMark_behind FoldedLabel.glyph Y Y' (q := ![r 0, 0, 0]) h).symm,
        (congrArg (fun m : Mark D.Label => m.stratum.1) e).trans rfl⟩
    · have h' : 3 / 2 ≤ r 0 := by linarith
      rw [front r h', front ![r 0, 0, 0] h']
      have e : 1 ≤ (r - laneCorner) 0 := by simp [laneCorner]; linarith
      have e' : 1 ≤ (![r 0, 0, 0] - laneCorner) 0 := by simp [laneCorner]; linarith
      have e₀ := sphereMark_front FoldedLabel.glyph X X' e
      exact ⟨e₀.trans (sphereMark_front FoldedLabel.glyph X X' e').symm,
        (congrArg (fun m : Mark D.Label => m.stratum.1) e₀).trans rfl⟩
  have below : ∀ r : Fin 3 → ℝ, r 2 ≤ 0 → Γ r = Γ ![r 0, r 1, 0] := fun r hr => by
    rcases le_or_gt (3 / 2) (r 0) with h | h
    · rw [front r h, front ![r 0, r 1, 0] h]
      refine (sphereMark_below _ _ _ (q := r - laneCorner) ?_).trans
        (sphereMark_below _ _ _ (q := ![r 0, r 1, 0] - laneCorner) (by simp [laneCorner])).symm
      simpa [laneCorner] using hr
    · rw [back r h, back ![r 0, r 1, 0] h]
      exact (sphereMark_below _ _ _ hr).trans
        (sphereMark_below _ _ _ (q := ![r 0, r 1, 0]) (le_refl (0 : ℝ))).symm
  have above : ∀ r : Fin 3 → ℝ, 1 ≤ r 2 → Γ r = Γ ![r 0, r 1, 1] := fun r hr => by
    rcases le_or_gt (3 / 2) (r 0) with h | h
    · rw [front r h, front ![r 0, r 1, 1] h]
      refine (sphereMark_above _ _ _ (q := r - laneCorner) ?_).trans
        (sphereMark_above _ _ _ (q := ![r 0, r 1, 1] - laneCorner) (by simp [laneCorner])).symm
      simpa [laneCorner] using hr
    · rw [back r h, back ![r 0, r 1, 1] h]
      exact (sphereMark_above _ _ _ hr).trans
        (sphereMark_above _ _ _ (q := ![r 0, r 1, 1]) (le_refl (1 : ℝ))).symm
  have off : ∀ r : Fin 3 → ℝ,
      ¬((r - laneCorner) 0 ∈ Ioo (0 : ℝ) 1 ∧ (r - laneCorner) 1 ∈ Ioo (0 : ℝ) 1) →
      ¬((r - 0) 0 ∈ Ioo (0 : ℝ) 1 ∧ (r - 0) 1 ∈ Ioo (0 : ℝ) 1) →
      Γ r = Γ ![r 0, r 1, 0] := fun r h₁ h₀ => by
    rw [sub_zero] at h₀
    rcases le_or_gt (3 / 2) (r 0) with h | h
    · rw [front r h, front ![r 0, r 1, 0] h, sphereCell_height _ X X' _ (not_and_or.1 h₁),
        show ![r 0, r 1, 0] - laneCorner = ![(r - laneCorner) 0, (r - laneCorner) 1, 0] from
          funext fun i => by fin_cases i <;> simp [laneCorner]]
    · rw [back r h, back ![r 0, r 1, 0] h, sphereCell_height _ Y Y' _ (not_and_or.1 h₀)]
  have ends₁ : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      Γ ![x + laneCorner 0, y + laneCorner 1, 0] = X.drawing FoldedLabel.glyph x y ∧
        Γ ![x + laneCorner 0, y + laneCorner 1, 1] = X'.drawing FoldedLabel.glyph x y :=
    fun x y hx hy => by
      have e : ∀ z : ℝ, ![x + laneCorner 0, y + laneCorner 1, z] - laneCorner = ![x, y, z] :=
        fun z => funext fun i => by fin_cases i <;> simp [laneCorner]
      constructor <;> rw [front _ (by simp [laneCorner]; linarith [hx.1]), e]
      · exact sphereMark_below _ _ _ (q := ![x, y, 0]) le_rfl
      · exact sphereMark_above _ _ _ (q := ![x, y, 1]) le_rfl
  have ends₂ : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      Γ ![x + (0 : Fin 3 → ℝ) 0, y + (0 : Fin 3 → ℝ) 1, 0] = Y.drawing FoldedLabel.glyph x y ∧
        Γ ![x + (0 : Fin 3 → ℝ) 0, y + (0 : Fin 3 → ℝ) 1, 1] =
          Y'.drawing FoldedLabel.glyph x y := fun x y hx hy => by
    simp only [Pi.zero_apply, add_zero]
    constructor <;> rw [back _ (show x < 3 / 2 by linarith [hx.2])]
    · exact sphereMark_below _ _ _ (q := ![x, y, 0]) le_rfl
    · exact sphereMark_above _ _ _ (q := ![x, y, 1]) le_rfl
  rw [show (fun x => ((P.sphereChart Y Y').toHomeomorph x).1) =
    fun x => ((P.sphereChart Y Y').toHomeomorph x).1 + (0 : Fin 3 → ℝ) from
      funext fun x => (add_zero _).symm] at hm
  exact isCell_of_frameHoles hs ht hm
    ⟨rfl, fun i => by fin_cases i <;> simp [laneCorner] <;> norm_num⟩
    ⟨rfl, fun i => by fin_cases i <;> simp⟩ rfl ⟨0, by decide, .inr (by simp [laneCorner])⟩
    wall beside below above off (fun x y hx hy => (ends₁ x y hx hy).1)
    (fun x y hx hy => (ends₁ x y hx hy).2) (fun x y hx hy => (ends₂ x y hx hy).1)
    fun x y hx hy => (ends₂ x y hx hy).2

/-- A product strip on the left of a cell makes a cell. -/
theorem isCell_leftStrip (f : SurfaceWord A.data a b) {g g' : SurfaceWord A.data b c}
    {Y Y' : FoldedSequence g g'} {s : DefectObj.empty D ⟶ P.sphere Y Y'} (hs : P.IsCell s) :
    P.IsCell (s ≫ P.dualGrayBordisms.leftStrip f) := by
  have h := isCell_boxBalls (P.isCell_idBall (.nil : FoldedSequence f f)) hs
  exact (congrArg P.IsCell (comp_leftUnitor_inv_whiskerRight
    (P.dualGrayBordisms.idBall (.nil : FoldedSequence f f)) s _)).mpr h

/-- A product strip on the right of a cell makes a cell. -/
theorem isCell_rightStrip {f f' : SurfaceWord A.data a b} {X X' : FoldedSequence f f'}
    (g : SurfaceWord A.data b c) {s : DefectObj.empty D ⟶ P.sphere X X'} (hs : P.IsCell s) :
    P.IsCell (s ≫ P.dualGrayBordisms.rightStrip g) := by
  have h := isCell_boxBalls hs (P.isCell_idBall (.nil : FoldedSequence g g))
  exact (congrArg P.IsCell (comp_rightUnitor_inv_whiskerLeft
    (P.dualGrayBordisms.idBall (.nil : FoldedSequence g g)) s _)).mpr h

end DualPresentation

end DefectTQFT

end
