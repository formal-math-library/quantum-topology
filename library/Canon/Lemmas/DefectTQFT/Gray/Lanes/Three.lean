/-
The Gray product is associative.
-/
import Canon.Lemmas.DefectTQFT.Gray.Lanes.ThreeGlue
import Canon.Lemmas.DefectTQFT.Gray.Frame.Reframe
import Canon.Lemmas.DefectTQFT.Gray.Frame.Renaming
import Canon.Lemmas.DefectTQFT.Gray.SequenceLaws

/-!
# The Gray product is associative

Either side, filled, is in normal form in three lanes of cells, with the same marks on their
common part, so both are equal.

## Main results

* `DefectTQFT.IsFramedNormal.unique_of_eqOn`.
* `DefectTQFT.laneCells_three_boxClamp`.
* `DefectTQFT.Presentation.box_assoc`.
-/

noncomputable section

open Function Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

/-- Framed normal forms with the same places in pictures with the same marks on their part are
equal. -/
theorem IsFramedNormal.unique_of_eqOn {D : DefectData.{u} 3} {M N : DefectObj D} {f g : M ⟶ N}
    {ψ : N.complex.Space → Fin 3 → ℝ} {ν G G' : (Fin 3 → ℝ) → Mark D.Label}
    {lo hi : Fin 3 → ℝ} {R : Set (Fin 3 → ℝ)} {π : M.complex.Space → Fin 3 → ℝ}
    (hf : IsFramedNormal f ψ ν lo hi G R π) (hg : IsFramedNormal g ψ ν lo hi G' R π)
    (hG : ∀ r, G (boxClamp lo hi r) = G r) (hG' : ∀ r, G' (boxClamp lo hi r) = G' r)
    (hR : ∀ r ∉ R, r ∈ Icc lo hi) (hπ : ∀ x, π x ∈ Icc lo hi) (e : EqOn G' G R) : f = g := by
  obtain ⟨F, hF, ⟨δ, hN⟩, hbd⟩ := id hg
  exact IsFramedNormal.unique
    ⟨F, hf.reframe hF hG hR hπ e hN.margin_pos hN.margin_le hN.isDiagram hbd⟩ hg hG' hR hπ

/-- Three lanes of cells that only see the nearest points of their cubes only see the nearest
point of their box. -/
theorem laneCells_three_boxClamp {α : Type*} {P₀ P₁ P₂ : (Fin 3 → ℝ) → α}
    (h₀ : ∀ p, P₀ (cubeClamp p) = P₀ p) (h₁ : ∀ p, P₁ (cubeClamp p) = P₁ p)
    (h₂ : ∀ p, P₂ (cubeClamp p) = P₂ p) (r : Fin 3 → ℝ) :
    laneCells P₀ (laneCells P₁ P₂) (boxClamp 0 ![5, 5, 1] r) =
      laneCells P₀ (laneCells P₁ P₂) r := by
  have hiff : 3 / 2 ≤ boxClamp 0 ![5, 5, 1] r 0 ↔ 3 / 2 ≤ r 0 := by
    simp only [boxClamp, Pi.zero_apply, Matrix.cons_val_zero]
    grind
  have inner : boxClamp 0 ![3, 3, 1] (boxClamp 0 ![5, 5, 1] r - laneCorner) =
      boxClamp 0 ![3, 3, 1] (r - laneCorner) := funext fun i => by
    fin_cases i <;> simp [boxClamp, laneCorner] <;> grind
  have back : cubeClamp (boxClamp 0 ![5, 5, 1] r) = cubeClamp r := funext fun i => by
    fin_cases i <;> simp [boxClamp, cubeClamp] <;> grind
  show (if _ then _ else _) = (if _ then _ else _)
  simp only [hiff]
  rw [← laneCells_boxClamp h₁ h₂, inner, laneCells_boxClamp h₁ h₂,
    ← h₀ (boxClamp 0 ![5, 5, 1] r), back, h₀]

/-- The nearest point of the cube is outside the open cube exactly for the points outside. -/
theorem cubeClamp_mem_offCube (p : Fin 3 → ℝ) : (cubeClamp p ∈ offCube) = (p ∈ offCube) :=
  propext (exists_congr fun i => by simp only [cubeClamp]; grind)

/-- A part of two lanes, as a picture of truth values. -/
theorem laneCells_mem (Q₀ Q₁ : Set (Fin 3 → ℝ)) :
    laneCells (fun p => p ∈ Q₀) (fun p => p ∈ Q₁) = fun r => r ∈ lanePart Q₀ Q₁ :=
  funext fun r => propext (by
    by_cases h : 3 / 2 ≤ r 0 <;> simp [laneCells, lanePart, h, not_le.1, not_lt.2])

section Three

variable {α : Type*} {σ F T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {P₀ P₁ P₂ : (Fin 3 → ℝ) → α}

/-- Nested lanes in front are, after the map to three lanes, three lanes. -/
theorem laneCells_threeLeft (h₀ : ∀ p, P₀ (cubeClamp p) = P₀ p)
    (h₁ : ∀ p, P₁ (cubeClamp p) = P₁ p) (h₂ : ∀ p, P₂ (cubeClamp p) = P₂ p)
    (side : ∀ r, 3 / 2 ≤ T r 0 ↔ 3 / 2 ≤ r 0) (back : ∀ r, cubeClamp (T r) = cubeClamp (σ r))
    (front : ∀ r, boxClamp 0 ![3, 3, 1] (T r - laneCorner) =
      boxClamp 0 ![3, 3, 1] (F (r - laneCorner))) (r : Fin 3 → ℝ) :
    laneCells P₀ (laneCells P₁ P₂) (T r) =
      laneCells (fun p => P₀ (σ p)) (fun p => laneCells P₁ P₂ (F p)) r := by
  show (if _ then _ else _) = (if _ then _ else _)
  simp only [side]
  rw [← laneCells_boxClamp h₁ h₂, front, laneCells_boxClamp h₁ h₂, ← h₀ (T r), back, h₀]

/-- Nested lanes at the back are, after the map to three lanes, three lanes. -/
theorem laneCells_threeRight (h₀ : ∀ p, P₀ (cubeClamp p) = P₀ p)
    (h₁ : ∀ p, P₁ (cubeClamp p) = P₁ p) (h₂ : ∀ p, P₂ (cubeClamp p) = P₂ p)
    (side : ∀ r, 7 / 2 ≤ T r 0 ↔ 3 / 2 ≤ r 0)
    (front : ∀ r, cubeClamp (T r - laneCorner - laneCorner) = cubeClamp (σ (r - laneCorner)))
    (back : ∀ r, boxClamp 0 ![3, 3, 1] (T r) = boxClamp 0 ![3, 3, 1] (F r)) (r : Fin 3 → ℝ) :
    laneCells P₀ (laneCells P₁ P₂) (T r) =
      laneCells (fun p => laneCells P₀ P₁ (F p)) (fun p => P₂ (σ p)) r := by
  have e : 3 / 2 ≤ (T r - laneCorner) 0 ↔ 7 / 2 ≤ T r 0 := by
    simp [laneCorner]
    constructor <;> intro <;> linarith
  by_cases h : 3 / 2 ≤ r 0
  · have h' := (side r).2 h
    simp only [laneCells, h, e, h', if_true, show 3 / 2 ≤ T r 0 by linarith]
    rw [← h₂, front, h₂]
  · have h' := mt (side r).1 h
    have hsame : laneCells P₀ (laneCells P₁ P₂) (T r) = laneCells P₀ P₁ (T r) := by
      simp only [laneCells, e, h', if_false]
    rw [hsame, ← laneCells_boxClamp h₀ h₁, back, laneCells_boxClamp h₀ h₁]
    simp only [laneCells, h, if_false]

end Three

/-- Parts that miss only points of the cube make a part of three lanes that misses only points of
their box. -/
theorem mem_Icc_of_notMem_threeLanes {r : Fin 3 → ℝ}
    (hr : r ∉ lanePart offCube (lanePart offCube offCube)) :
    r ∈ Icc (0 : Fin 3 → ℝ) ![5, 5, 1] := by
  simp only [lanePart, mem_ofPred_eq, not_or, not_and] at hr
  rcases le_or_gt (3 / 2) (r 0) with k | k
  · rcases le_or_gt (3 / 2) ((r - laneCorner) 0) with l | l
    · have hp := notMem_offCube.1 ((hr.1 k).1 l)
      refine ⟨fun i => ?_, fun i => ?_⟩ <;>
        (obtain ⟨p₀, p₁⟩ := hp i; fin_cases i <;>
          simp [laneCorner, Matrix.vecHead, Matrix.vecTail] at p₀ p₁ ⊢ <;> linarith)
    · have hp := notMem_offCube.1 ((hr.1 k).2 l)
      refine ⟨fun i => ?_, fun i => ?_⟩ <;>
        (obtain ⟨p₀, p₁⟩ := hp i; fin_cases i <;> simp [laneCorner] at p₀ p₁ ⊢ <;> linarith)
  · have hp := notMem_offCube.1 (hr.2 k)
    refine ⟨fun i => (hp i).1.le, fun i => ?_⟩
    have := (hp i).2
    fin_cases i <;> simp at this ⊢ <;> linarith

section Assoc

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c d : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
  {h h' : SurfaceWord A.data c d} (P : Presentation glyph) (hglyph : glyph.IsLineOrTurn)

/-- The points of the sphere of a pair of sequences lie in the cube, and with the corner of a
lane in two lanes. -/
theorem Presentation.sphereChart_mem (U U' : StepSequence G f f') (x) :
    ((P.sphereChart U U').toHomeomorph x).1 ∈ Icc (0 : Fin 3 → ℝ) 1 ∧
      ((P.sphereChart U U').toHomeomorph x).1 ∈ Icc (0 : Fin 3 → ℝ) ![3, 3, 1] ∧
      ((P.sphereChart U U').toHomeomorph x).1 + laneCorner ∈ Icc (0 : Fin 3 → ℝ) ![3, 3, 1] := by
  have hp := ((P.sphereChart U U').toHomeomorph x).2.1
  refine ⟨⟨fun i => (hp i).1, fun i => (hp i).2⟩, ⟨fun i => (hp i).1, fun i => ?_⟩,
    ⟨fun i => ?_, fun i => ?_⟩⟩ <;>
    (have := hp i; fin_cases i <;> simp [laneCorner] at this ⊢ <;> linarith)

include hglyph in
/-- A product put into the front lane of a product is in normal form in three lanes. -/
theorem Presentation.isFramedNormal_box_left (X X' : StepSequence G f f')
    (Y Y' : StepSequence G g g') (W W' : StepSequence G h h')
    (e : P.sphere ((X.box Y).box W) ((X'.box Y').box W') =
      P.sphere (X.box (Y.box W)) (X'.box (Y'.box W'))) :
    IsFramedNormal
      (((P.box X X' Y Y').toHom ▷ P.sphere W W') ≫ (P.box (X.box Y) (X'.box Y') W W').toHom ≫
        eqToHom e)
      (fun x => ((P.sphereChart (X.box (Y.box W)) (X'.box (Y'.box W'))).toHomeomorph x).1)
      (sphereMark glyph (X.box (Y.box W)) (X'.box (Y'.box W'))) 0 ![5, 5, 1]
      (laneCells (heightSwitch (1 / 2) (diagramCell glyph W) (diagramCell glyph W'))
        (laneCells (sphereCell glyph Y Y') (sphereCell glyph X X')))
      (lanePart offCube (lanePart offCube offCube))
      (tensorPlace
        (tensorPlace (fun x => ((P.sphereChart X X').toHomeomorph x).1 + laneCorner + laneCorner)
          fun x => ((P.sphereChart Y Y').toHomeomorph x).1 + laneCorner)
        fun x => ((P.sphereChart W W').toHomeomorph x).1) := by
  obtain ⟨B, hB⟩ := exists_isBlockBands
  obtain ⟨V, S, c₁⟩ := exists_isBoxChart glyph hB X Y
  obtain ⟨V', S', c₁'⟩ := exists_isBoxChart glyph hB X' Y'
  obtain ⟨U, R, c₃⟩ := exists_isBoxChart glyph hB (X.box Y) W
  obtain ⟨U', R', c₃'⟩ := exists_isBoxChart glyph hB (X'.box Y') W'
  obtain ⟨k₁, hk₁, hk₁', H₁⟩ := c₁.exists_isFrameNormal_cells glyph hglyph hB c₁'
  obtain ⟨k₂, hk₂, -, H₂⟩ := c₃.exists_isFrameNormal_cells glyph hglyph hB c₃'
  obtain ⟨k₃, hk₃, -, H₃⟩ := exists_isFrameNormal_id glyph hglyph W W'
  obtain ⟨k₄, hk₄, -, H₄⟩ := exists_stretch_margin glyph W W'
  set t := min k₁ (min k₂ (min k₃ k₄)) with ht
  have ht0 : 0 < t := by simp [ht, hk₁, hk₂, hk₃, hk₄]
  obtain ⟨t₁, t₂, t₃, t₄⟩ : t ≤ k₁ ∧ t ≤ k₂ ∧ t ≤ k₃ ∧ t ≤ k₄ := by simp [ht]
  have ht8 : t ≤ 1 / 8 := t₁.trans hk₁'
  obtain ⟨σ, hσA, hσ⟩ := exists_stretch (c := t) (by linarith)
  obtain ⟨L, hLA, hL⟩ := exists_laneMap ht0.le ht8
  have off : ∀ p ∉ offCube, p ∈ Icc (0 : Fin 3 → ℝ) 1 := fun p hp =>
    ⟨fun i => (notMem_offCube.1 hp i).1.le, fun i => (notMem_offCube.1 hp i).2.le⟩
  obtain ⟨F, a2, a1, a0, ext, hW₁⟩ := H₁ t ht0 t₁ σ hσA hσ
  obtain ⟨F₃, -, -, -, -, hW₃⟩ := H₂ t ht0 t₂ σ hσA hσ
  have n := hW₁ _ _ _ _ (P.box_isBall X X' Y Y')
  have hfill := (hW₃ _ _ _ _ (P.box_isBall (X.box Y) (X'.box Y') W W')).fill_lanes
    (isTame_sphereMark glyph hglyph _ _) (isRegularPicture_sphereMark glyph hglyph _ _).steady
    (isTame_sphereMark glyph hglyph W W') (isRegularPicture_sphereMark glyph hglyph W W').steady
    n ext (fun r hr => mem_Icc_of_notMem_lanePart off off hr)
    (H₃ t ht0 t₃ σ hσA hσ (P.sphereChart W W'))
    (fun p hp => heightSwitch_stretch_eq glyph ht0.le ht8 (H₄ t ht0.le t₄) hσ hp) off
  obtain ⟨T, hT, side, back, front, atBack, atFront, below, above⟩ :=
    c₁.exists_threeLeft c₁' ht0 ht8 hσ hLA hL n.frame.toIsTriangular a2 a1 a0
  have hmap := hfill.map (hfill.frame.trans_planes hT below above
      fun i => by fin_cases i <;> norm_num)
    (laneCells_threeLeft (heightSwitch_diagramCell_clamp glyph W W') (sphereCell_clamp glyph Y Y')
      (sphereCell_clamp glyph X X') side back front)
    (R' := lanePart offCube (lanePart offCube offCube)) fun r => by
      have k := laneCells_threeLeft (P₀ := fun p => p ∈ offCube) (P₁ := fun p => p ∈ offCube)
        (P₂ := fun p => p ∈ offCube) cubeClamp_mem_offCube cubeClamp_mem_offCube
        cubeClamp_mem_offCube side back front r
      simp only [laneCells_mem] at k
      exact k.trans (congrFun (laneCells_mem (σ ⁻¹' offCube) (F ⁻¹' lanePart offCube offCube)) r)
        |>.to_iff
  have nested : ∀ p ∈ Icc (0 : Fin 3 → ℝ) ![3, 3, 1],
      T (F.symm p + laneCorner) = p + laneCorner := fun p hp => by
    obtain ⟨u, rfl⟩ := F.surjective p
    rw [F.symm_apply_apply]
    exact atFront u fun i => ⟨(n.frame.mem_Ioo hp i).1.le, hp.1 i⟩
  have eπ : (fun z => T (tensorPlace
      (fun x => F.symm (tensorPlace
        (fun x => ((P.sphereChart X X').toHomeomorph x).1 + laneCorner)
        (fun x => ((P.sphereChart Y Y').toHomeomorph x).1) x) + laneCorner)
      (fun x => σ.symm ((P.sphereChart W W').toHomeomorph x).1) z)) =
      tensorPlace
        (tensorPlace (fun x => ((P.sphereChart X X').toHomeomorph x).1 + laneCorner + laneCorner)
          fun x => ((P.sphereChart Y Y').toHomeomorph x).1 + laneCorner)
        fun x => ((P.sphereChart W W').toHomeomorph x).1 := by
    funext z
    rcases exists_tensor_point _ _ z with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [tensorPlace_left x z hx, tensorPlace_left x z hx]
      rcases exists_tensor_point _ _ x with ⟨y, hy⟩ | ⟨y, hy⟩
      · rw [tensorPlace_left y x hy, tensorPlace_left y x hy]
        exact nested _ (P.sphereChart_mem X X' y).2.2
      · rw [tensorPlace_right y x hy, tensorPlace_right y x hy]
        exact nested _ (P.sphereChart_mem Y Y' y).2.1
    · rw [tensorPlace_right x z hx, tensorPlace_right x z hx]
      obtain ⟨u, hu⟩ := σ.surjective ((P.sphereChart W W').toHomeomorph x).1
      rw [← hu, σ.symm_apply_apply]
      have hm : σ u ∈ Icc (0 : Fin 3 → ℝ) 1 := hu ▸ (P.sphereChart_mem W W' x).1
      have hi := (isCellFrame_stretch_cube ht0 (by linarith) hσA hσ).mem_Ioo hm
      exact atBack u fun i => ⟨by linarith [(hi i).2], hm.1 i, hm.2 i⟩
  replace hmap := (congrArg (IsFrameNormal _ _ _ _ _ _ _ _) eπ).mp hmap
  have hres := hmap.comp_eqToHom P (SurfaceWord.comp_assoc f g h)
    (SurfaceWord.comp_assoc f' g' h') (StepSequence.box_assoc X Y W)
    (StepSequence.box_assoc X' Y' W') e
  rw [tensorHom_id, Category.assoc] at hres
  exact ⟨_, hres⟩

include hglyph in
/-- A product put into the back lane of a product is in normal form in three lanes. -/
theorem Presentation.isFramedNormal_box_right (X X' : StepSequence G f f')
    (Y Y' : StepSequence G g g') (W W' : StepSequence G h h') :
    IsFramedNormal
      ((P.sphere X X' ◁ (P.box Y Y' W W').toHom) ≫ (P.box X X' (Y.box W) (Y'.box W')).toHom)
      (fun x => ((P.sphereChart (X.box (Y.box W)) (X'.box (Y'.box W'))).toHomeomorph x).1)
      (sphereMark glyph (X.box (Y.box W)) (X'.box (Y'.box W'))) 0 ![5, 5, 1]
      (laneCells (sphereCell glyph W W') (laneCells (sphereCell glyph Y Y')
        (heightSwitch (1 / 2) (diagramCell glyph X) (diagramCell glyph X'))))
      (lanePart offCube (lanePart offCube offCube))
      (tensorPlace (fun x => ((P.sphereChart X X').toHomeomorph x).1 + laneCorner + laneCorner)
        (tensorPlace (fun x => ((P.sphereChart Y Y').toHomeomorph x).1 + laneCorner)
          fun x => ((P.sphereChart W W').toHomeomorph x).1)) := by
  obtain ⟨B, hB⟩ := exists_isBlockBands
  obtain ⟨V, S, c₂⟩ := exists_isBoxChart glyph hB Y W
  obtain ⟨V', S', c₂'⟩ := exists_isBoxChart glyph hB Y' W'
  obtain ⟨U, R, c₄⟩ := exists_isBoxChart glyph hB X (Y.box W)
  obtain ⟨U', R', c₄'⟩ := exists_isBoxChart glyph hB X' (Y'.box W')
  obtain ⟨k₁, hk₁, hk₁', H₁⟩ := c₂.exists_isFrameNormal_cells glyph hglyph hB c₂'
  obtain ⟨k₂, hk₂, -, H₂⟩ := c₄.exists_isFrameNormal_cells glyph hglyph hB c₄'
  obtain ⟨k₃, hk₃, -, H₃⟩ := exists_isFrameNormal_id glyph hglyph X X'
  obtain ⟨k₄, hk₄, -, H₄⟩ := exists_stretch_margin glyph X X'
  set t := min k₁ (min k₂ (min k₃ k₄)) with ht
  have ht0 : 0 < t := by simp [ht, hk₁, hk₂, hk₃, hk₄]
  obtain ⟨t₁, t₂, t₃, t₄⟩ : t ≤ k₁ ∧ t ≤ k₂ ∧ t ≤ k₃ ∧ t ≤ k₄ := by simp [ht]
  have ht8 : t ≤ 1 / 8 := t₁.trans hk₁'
  obtain ⟨σ, hσA, hσ⟩ := exists_stretch (c := t) (by linarith)
  obtain ⟨L, hLA, hL⟩ := exists_laneMap ht0.le ht8
  have off : ∀ p ∉ offCube, p ∈ Icc (0 : Fin 3 → ℝ) 1 := fun p hp =>
    ⟨fun i => (notMem_offCube.1 hp i).1.le, fun i => (notMem_offCube.1 hp i).2.le⟩
  obtain ⟨F, b2, b1, b0, ext, hW₂⟩ := H₁ t ht0 t₁ σ hσA hσ
  obtain ⟨F₄, -, -, -, -, hW₄⟩ := H₂ t ht0 t₂ σ hσA hσ
  have n := hW₂ _ _ _ _ (P.box_isBall Y Y' W W')
  have hfill := (hW₄ _ _ _ _ (P.box_isBall X X' (Y.box W) (Y'.box W'))).fill_lanes
    (isTame_sphereMark glyph hglyph X X') (isRegularPicture_sphereMark glyph hglyph X X').steady
    (isTame_sphereMark glyph hglyph _ _) (isRegularPicture_sphereMark glyph hglyph _ _).steady
    (H₃ t ht0 t₃ σ hσA hσ (P.sphereChart X X'))
    (fun p hp => heightSwitch_stretch_eq glyph ht0.le ht8 (H₄ t ht0.le t₄) hσ hp) off
    n ext fun r hr => mem_Icc_of_notMem_lanePart off off hr
  obtain ⟨T, hT, side, front, back, atBack, atFront, below, above⟩ :=
    c₂.exists_threeRight c₂' ht0 ht8 hσ hLA hL n.frame.toIsTriangular b2 b1 b0
  have hmap := hfill.map (hfill.frame.trans_planes hT below above
      fun i => by fin_cases i <;> norm_num)
    (laneCells_threeRight (sphereCell_clamp glyph W W') (sphereCell_clamp glyph Y Y')
      (heightSwitch_diagramCell_clamp glyph X X') side front back)
    (R' := lanePart offCube (lanePart offCube offCube)) fun r => by
      have k := laneCells_threeRight (P₀ := fun p => p ∈ offCube) (P₁ := fun p => p ∈ offCube)
        (P₂ := fun p => p ∈ offCube) cubeClamp_mem_offCube cubeClamp_mem_offCube
        cubeClamp_mem_offCube side front back r
      simp only [laneCells_mem] at k
      exact k.trans (congrFun (laneCells_mem (F ⁻¹' lanePart offCube offCube) (σ ⁻¹' offCube)) r)
        |>.to_iff
  have nested : ∀ p ∈ Icc (0 : Fin 3 → ℝ) ![3, 3, 1], T (F.symm p) = p := fun p hp => by
    obtain ⟨u, rfl⟩ := F.surjective p
    rw [F.symm_apply_apply]
    refine atBack u fun i => ⟨(n.frame.mem_Ioo hp i).2.le, (hp.2 i).trans ?_⟩
    fin_cases i <;> norm_num
  have eπ : (fun z => T (tensorPlace
      (fun x => σ.symm ((P.sphereChart X X').toHomeomorph x).1 + laneCorner)
      (fun x => F.symm (tensorPlace
        (fun x => ((P.sphereChart Y Y').toHomeomorph x).1 + laneCorner)
        (fun x => ((P.sphereChart W W').toHomeomorph x).1) x)) z)) =
      tensorPlace (fun x => ((P.sphereChart X X').toHomeomorph x).1 + laneCorner + laneCorner)
        (tensorPlace (fun x => ((P.sphereChart Y Y').toHomeomorph x).1 + laneCorner)
          fun x => ((P.sphereChart W W').toHomeomorph x).1) := by
    funext z
    rcases exists_tensor_point _ _ z with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [tensorPlace_left x z hx, tensorPlace_left x z hx]
      obtain ⟨u, hu⟩ := σ.surjective ((P.sphereChart X X').toHomeomorph x).1
      rw [← hu, σ.symm_apply_apply]
      have hm : σ u ∈ Icc (0 : Fin 3 → ℝ) 1 := hu ▸ (P.sphereChart_mem X X' x).1
      have hi := (isCellFrame_stretch_cube ht0 (by linarith) hσA hσ).mem_Ioo hm
      exact atFront u fun i => ⟨(hi i).1.le, hm.1 i, hm.2 i⟩
    · rw [tensorPlace_right x z hx, tensorPlace_right x z hx]
      rcases exists_tensor_point _ _ x with ⟨y, hy⟩ | ⟨y, hy⟩
      · rw [tensorPlace_left y x hy]
        exact nested _ (P.sphereChart_mem Y Y' y).2.2
      · rw [tensorPlace_right y x hy]
        exact nested _ (P.sphereChart_mem W W' y).2.1
  replace hmap := (congrArg (IsFrameNormal _ _ _ _ _ _ _ _) eπ).mp hmap
  rw [id_tensorHom] at hmap
  exact ⟨_, hmap⟩

include hglyph in
/-- The Gray product is associative. -/
theorem Presentation.box_assoc (X X' : StepSequence G f f') (Y Y' : StepSequence G g g')
    (W W' : StepSequence G h h')
    (e : P.sphere ((X.box Y).box W) ((X'.box Y').box W') =
      P.sphere (X.box (Y.box W)) (X'.box (Y'.box W'))) :
    ((P.box X X' Y Y').toHom ▷ P.sphere W W') ≫ (P.box (X.box Y) (X'.box Y') W W').toHom ≫
        eqToHom e =
      (α_ _ _ _).hom ≫ (P.sphere X X' ◁ (P.box Y Y' W W').toHom) ≫
        (P.box X X' (Y.box W) (Y'.box W')).toHom := by
  refine (P.isFramedNormal_box_left hglyph X X' Y Y' W W' e).unique_of_eqOn
    (P.isFramedNormal_box_right hglyph X X' Y Y' W W').associator
    (laneCells_three_boxClamp (heightSwitch_diagramCell_clamp glyph W W')
      (sphereCell_clamp glyph Y Y') (sphereCell_clamp glyph X X'))
    (laneCells_three_boxClamp (sphereCell_clamp glyph W W') (sphereCell_clamp glyph Y Y')
      (heightSwitch_diagramCell_clamp glyph X X'))
    (fun r hr => mem_Icc_of_notMem_threeLanes hr) (fun z => ?_) fun r hr => ?_
  · rcases exists_tensor_point _ _ z with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [tensorPlace_left x z hx]
      rcases exists_tensor_point _ _ x with ⟨y, hy⟩ | ⟨y, hy⟩
      · rw [tensorPlace_left y x hy]
        refine ⟨fun i => ?_, fun i => ?_⟩ <;>
          (have := ((P.sphereChart X X').toHomeomorph y).2.1 i
           fin_cases i <;> simp [laneCorner, Matrix.vecHead, Matrix.vecTail] at this ⊢ <;> linarith)
      · rw [tensorPlace_right y x hy]
        refine ⟨fun i => ?_, fun i => ?_⟩ <;>
          (have := ((P.sphereChart Y Y').toHomeomorph y).2.1 i
           fin_cases i <;> simp [laneCorner] at this ⊢ <;> linarith)
    · rw [tensorPlace_right x z hx]
      refine ⟨fun i => ?_, fun i => ?_⟩ <;>
        (have := ((P.sphereChart W W').toHomeomorph x).2.1 i
         fin_cases i <;> simp at this ⊢ <;> linarith)
  · rcases hr with ⟨k, ⟨l, hp⟩ | ⟨l, hp⟩⟩ | ⟨k, hp⟩
    · simp only [laneCells, if_pos k, if_pos l, heightSwitch_diagramCell_outside glyph X X' hp]
    · simp only [laneCells, if_pos k, if_neg (not_le.2 l)]
    · simp only [laneCells, if_neg (not_le.2 k), heightSwitch_diagramCell_outside glyph W W' hp]

end Assoc

end DefectTQFT

end
