/-
Product strips as lanes of cells.
-/
import Canon.Lemmas.DefectTQFT.Gray.Lanes.IdBall

/-!
# Product strips in normal form

A product strip is in normal form in two lanes: a sphere in one, read as its own cell with the
hole at the whole cell, and straight surfaces in the other. Outside the cube its frame shows the
sphere of the products.

## Main results

* `DefectTQFT.IsBoxChart.exists_rightStrip`, `DefectTQFT.IsBoxChart.exists_leftStrip`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G)

/-- The part without the open cube of one lane of the ball of a Gray product is that of the
frame. -/
theorem mem_lanePart_offCube {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
    (hF : IsCellFrame F 0 ![3, 3, 1]) {p : Fin 3 → ℝ} (hp : p ∈ offCube) :
    F p ∈ lanePart offCube offCube := by
  by_contra hn
  exact notMem_offCube.2 (hF.mem_Ioo (mem_Icc_of_notMem_lanePart
    (fun q hq => ⟨fun i => (notMem_offCube.1 hq i).1.le, fun i => (notMem_offCube.1 hq i).2.le⟩)
    (fun q hq => ⟨fun i => (notMem_offCube.1 hq i).1.le, fun i => (notMem_offCube.1 hq i).2.le⟩)
    hn)) hp

variable {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c} {B : Bands}
  {X X' : StepSequence G f f'} {Y Y' : StepSequence G g g'} {V V' : ℝ → ℝ}
  {S S' : ℝ × ℝ → ℝ}

/-- For small stretches the switch between two diagrams seen through them is the cell of the
sphere outside the cube. -/
theorem heightSwitch_stretch_eq {Z Z' : StepSequence G f f'} {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ 1 / 8)
    (hm : ∀ p : Fin 3 → ℝ, (∃ i, p i ≤ 0 ∨ 1 ≤ p i) →
      sphereCell glyph Z Z' (fun i => stretchCoord t (p i)) = sphereCell glyph Z Z' p)
    {σ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hσ : ∀ q i, σ q i = stretchCoord t (q i))
    {p : Fin 3 → ℝ} (hp : p ∈ offCube) :
    heightSwitch (1 / 2) (diagramCell glyph Z) (diagramCell glyph Z') (σ p) =
      sphereCell glyph Z Z' p := by
  obtain ⟨i, hi⟩ := hp
  rw [show σ p = fun i => stretchCoord t (p i) from funext (hσ p),
    heightSwitch_diagramCell_outside glyph Z Z' ⟨i, hi.imp (stretchCoord_nonpos h0)
      fun h => le_stretchCoord (by linarith) (by linarith)⟩]
  exact hm p ⟨i, hi⟩

/-- A product strip on the right is a sphere in the first lane of cells and straight surfaces in
the second, and its frame shows the sphere of the products outside the cube. -/
theorem IsBoxChart.exists_rightStrip (hglyph : glyph.IsLineOrTurn) (P : Presentation glyph)
    (g : SurfaceWord A.data b c) (hB : IsBlockBands B)
    (h : IsBoxChart glyph B X (.nil : StepSequence G g g) V S)
    (h' : IsBoxChart glyph B X' (.nil : StepSequence G g g) V' S') :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 8 ∧ ∀ t, 0 < t → t ≤ c₀ →
      ∀ σ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsAxisBox σ → (∀ q i, σ q i = stretchCoord t (q i)) →
      ∀ L : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsAxisBox L →
        (∀ r, L r = ![laneStretch t (r 0), laneStretch t (r 1), stretchCoord t (r 2)]) →
        ∃ F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ),
          (∀ r, F r 2 = σ r 2) ∧
          (∀ r, F r 1 = innerCoord (blend 2 (σ r 2) (V (σ r 1)) (V' (σ r 1)))) ∧
          (∀ r, F r 0 = blend 4 (σ r 2)
            (S (σ r 0, blend 2 (σ r 2) (V (σ r 1)) (V' (σ r 1))))
            (S' (σ r 0, blend 2 (σ r 2) (V (σ r 1)) (V' (σ r 1))))) ∧
          (∀ p ∈ offCube,
            laneCells (diagramCell glyph (.nil : StepSequence G g g))
              (heightSwitch (1 / 2) (diagramCell glyph X) (diagramCell glyph X'))
              ((F.trans L) p) =
                sphereCell glyph (X.box (.nil (f := g))) (X'.box (.nil (f := g))) p) ∧
          IsFrameNormal
            ((ρ_ _).inv ≫ (P.sphere X X' ◁ (P.idBall (.nil : StepSequence G g g)).toHom) ≫
              (P.box X X' (.nil (f := g)) (.nil (f := g))).toHom)
            (fun x => ((P.sphereChart (X.box (.nil (f := g)))
              (X'.box (.nil (f := g)))).toHomeomorph x).1)
            (sphereMark glyph (X.box (.nil (f := g))) (X'.box (.nil (f := g))))
              (F.trans L) 0 ![3, 3, 1]
            (laneCells (diagramCell glyph (.nil : StepSequence G g g))
              (heightSwitch (1 / 2) (diagramCell glyph X) (diagramCell glyph X')))
            (lanePart univ offCube)
            (fun x => ((P.sphereChart X X').toHomeomorph x).1 + laneCorner) := by
  set Z : StepSequence G g g := .nil
  obtain ⟨k₁, hk₁, hk₁', H₁⟩ := exists_isFrameNormal_id glyph hglyph X X'
  obtain ⟨k₂, hk₂, -, H₂⟩ := exists_isFrameNormal_idBall glyph hglyph Z
  obtain ⟨k₃, hk₃, -, H₃⟩ := h.exists_isFrameNormal_cells glyph hglyph hB h'
  obtain ⟨k₄, hk₄, -, H₄⟩ := exists_stretch_margin glyph X X'
  obtain ⟨k₅, hk₅, -, H₅⟩ := exists_diagramCell_stretch glyph Z
  refine ⟨min k₁ (min k₂ (min k₃ (min k₄ k₅))), by simp [hk₁, hk₂, hk₃, hk₄, hk₅],
    (min_le_left _ _).trans hk₁', fun t ht0 ht σ hσA hσ L hLA hL => ?_⟩
  simp only [le_min_iff] at ht
  obtain ⟨t₁, t₂, t₃, t₄, t₅⟩ := ht
  have ht8 : t ≤ 1 / 8 := t₁.trans hk₁'
  obtain ⟨F, f2, f1, f0, hext, hW⟩ := H₃ t ht0 t₃ σ hσA hσ
  have hbox := hW _ _ _ _ (P.box_isBall X X' Z Z)
  obtain ⟨hfill, hsame⟩ := hbox.fill_atoms (isTame_sphereMark glyph hglyph X X')
    (isRegularPicture_sphereMark glyph hglyph X X').steady
    (isTame_sphereMark glyph hglyph Z Z) (isRegularPicture_sphereMark glyph hglyph Z Z).steady
    ht0 ht8 hσ hLA hL (H₁ t ht0 t₁ σ hσA hσ (P.sphereChart X X'))
    (fun p hp => heightSwitch_stretch_eq glyph ht0.le ht8 (H₄ t ht0.le t₄) hσ hp)
    (heightSwitch_diagramCell_clamp glyph X X')
    (fun p hp => ⟨fun i => (notMem_offCube.1 hp i).1.le, fun i => (notMem_offCube.1 hp i).2.le⟩)
    (fun x => ⟨fun i => (((P.sphereChart X X').toHomeomorph x).2.1 i).1,
      fun i => (((P.sphereChart X X').toHomeomorph x).2.1 i).2⟩)
    (H₂ t ht0 t₂ σ hσA hσ (P.idBall_isBall Z) fun _ => 0)
    (fun p hp => diagramCell_stretch_eq glyph (H₅ t ht0.le t₅) hσ hp)
    (diagramCell_clamp glyph Z) (fun p hp => absurd (mem_univ p) hp)
    fun _ => ⟨le_rfl, zero_le_one⟩
  refine ⟨F, f2, f1, f0, fun p hp => ?_, ?_⟩
  · exact (hsame p (mem_lanePart_offCube hbox.frame hp)).trans (hext p hp)
  · rw [← id_tensorHom]
    exact hfill.rightUnitor_inv

/-- A product strip on the left is straight surfaces in the first lane of cells and a sphere in
the second, and its frame shows the sphere of the products outside the cube. -/
theorem IsBoxChart.exists_leftStrip (hglyph : glyph.IsLineOrTurn) (P : Presentation glyph)
    (f : SurfaceWord A.data a b) (hB : IsBlockBands B)
    (h : IsBoxChart glyph B (.nil : StepSequence G f f) Y V S)
    (h' : IsBoxChart glyph B (.nil : StepSequence G f f) Y' V' S') :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 8 ∧ ∀ t, 0 < t → t ≤ c₀ →
      ∀ σ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsAxisBox σ → (∀ q i, σ q i = stretchCoord t (q i)) →
      ∀ L : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsAxisBox L →
        (∀ r, L r = ![laneStretch t (r 0), laneStretch t (r 1), stretchCoord t (r 2)]) →
        ∃ F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ),
          (∀ r, F r 2 = σ r 2) ∧
          (∀ r, F r 1 = innerCoord (blend 2 (σ r 2) (V (σ r 1)) (V' (σ r 1)))) ∧
          (∀ r, F r 0 = blend 4 (σ r 2)
            (S (σ r 0, blend 2 (σ r 2) (V (σ r 1)) (V' (σ r 1))))
            (S' (σ r 0, blend 2 (σ r 2) (V (σ r 1)) (V' (σ r 1))))) ∧
          (∀ p ∈ offCube,
            laneCells (heightSwitch (1 / 2) (diagramCell glyph Y) (diagramCell glyph Y'))
              (diagramCell glyph (.nil : StepSequence G f f))
              ((F.trans L) p) =
                sphereCell glyph (StepSequence.box (.nil (f := f)) Y)
                  (StepSequence.box (.nil (f := f)) Y') p) ∧
          IsFrameNormal
            ((λ_ _).inv ≫ ((P.idBall (.nil : StepSequence G f f)).toHom ▷ P.sphere Y Y') ≫
              (P.box (.nil (f := f)) (.nil (f := f)) Y Y').toHom)
            (fun x => ((P.sphereChart (StepSequence.box (.nil (f := f)) Y)
              (StepSequence.box (.nil (f := f)) Y')).toHomeomorph x).1)
            (sphereMark glyph (StepSequence.box (.nil (f := f)) Y)
              (StepSequence.box (.nil (f := f)) Y')) (F.trans L) 0 ![3, 3, 1]
            (laneCells (heightSwitch (1 / 2) (diagramCell glyph Y) (diagramCell glyph Y'))
              (diagramCell glyph (.nil : StepSequence G f f)))
            (lanePart offCube univ)
            (fun x => ((P.sphereChart Y Y').toHomeomorph x).1) := by
  set Z : StepSequence G f f := .nil
  obtain ⟨k₁, hk₁, hk₁', H₁⟩ := exists_isFrameNormal_id glyph hglyph Y Y'
  obtain ⟨k₂, hk₂, -, H₂⟩ := exists_isFrameNormal_idBall glyph hglyph Z
  obtain ⟨k₃, hk₃, -, H₃⟩ := h.exists_isFrameNormal_cells glyph hglyph hB h'
  obtain ⟨k₄, hk₄, -, H₄⟩ := exists_stretch_margin glyph Y Y'
  obtain ⟨k₅, hk₅, -, H₅⟩ := exists_diagramCell_stretch glyph Z
  refine ⟨min k₁ (min k₂ (min k₃ (min k₄ k₅))), by simp [hk₁, hk₂, hk₃, hk₄, hk₅],
    (min_le_left _ _).trans hk₁', fun t ht0 ht σ hσA hσ L hLA hL => ?_⟩
  simp only [le_min_iff] at ht
  obtain ⟨t₁, t₂, t₃, t₄, t₅⟩ := ht
  have ht8 : t ≤ 1 / 8 := t₁.trans hk₁'
  obtain ⟨F, f2, f1, f0, hext, hW⟩ := H₃ t ht0 t₃ σ hσA hσ
  have hbox := hW _ _ _ _ (P.box_isBall Z Z Y Y')
  obtain ⟨hfill, hsame⟩ := hbox.fill_atoms (isTame_sphereMark glyph hglyph Z Z)
    (isRegularPicture_sphereMark glyph hglyph Z Z).steady (isTame_sphereMark glyph hglyph Y Y')
    (isRegularPicture_sphereMark glyph hglyph Y Y').steady ht0 ht8 hσ hLA hL
    (H₂ t ht0 t₂ σ hσA hσ (P.idBall_isBall Z) fun _ => 0)
    (fun p hp => diagramCell_stretch_eq glyph (H₅ t ht0.le t₅) hσ hp)
    (diagramCell_clamp glyph Z) (fun p hp => absurd (mem_univ p) hp)
    (fun _ => ⟨le_rfl, zero_le_one⟩)
    (H₁ t ht0 t₁ σ hσA hσ (P.sphereChart Y Y'))
    (fun p hp => heightSwitch_stretch_eq glyph ht0.le ht8 (H₄ t ht0.le t₄) hσ hp)
    (heightSwitch_diagramCell_clamp glyph Y Y')
    (fun p hp => ⟨fun i => (notMem_offCube.1 hp i).1.le, fun i => (notMem_offCube.1 hp i).2.le⟩)
    fun x => ⟨fun i => (((P.sphereChart Y Y').toHomeomorph x).2.1 i).1,
      fun i => (((P.sphereChart Y Y').toHomeomorph x).2.1 i).2⟩
  refine ⟨F, f2, f1, f0, fun p hp => ?_, ?_⟩
  · exact (hsame p (mem_lanePart_offCube hbox.frame hp)).trans (hext p hp)
  · rw [← tensorHom_id]
    exact hfill.leftUnitor_inv

end DefectTQFT

end
