/-
Product strips on the right respect horizontal composition.
-/
import Canon.Lemmas.DefectTQFT.Gray.Lanes.StripColumns
import Canon.Lemmas.DefectTQFT.Gray.Lanes.StripStack

/-!
# Product strips on the right respect horizontal composition

A horizontal composite put into a product strip and two strips put side by side are both in
normal form in a lane of two columns beside a lane of straight surfaces, with the same marks on
their common part, so both are equal.

## Main results

* `DefectTQFT.laneCells_stackFront`, `DefectTQFT.laneCells_stackBack`.
* `DefectTQFT.Presentation.hcomp_rightStrip`.
-/

noncomputable section

open Function Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

section Stack

variable {α : Type*} {S P₀ P₁ : (Fin 3 → ℝ) → α} {T K₁ K₂ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}

/-- Two strips with their cells in front, stacked, are straight surfaces and two columns. -/
theorem laneCells_stackFront (hS : ∀ p q : Fin 3 → ℝ, p 0 = q 0 → S p = S q)
    (h₀ : ∀ p, P₀ (cubeClamp p) = P₀ p) (h₁ : ∀ p, P₁ (cubeClamp p) = P₁ p)
    (side : ∀ r, 7 / 2 ≤ T r 1 ↔ 3 / 2 ≤ r 1) (z₁ : ∀ r, T r 2 = K₁ (r - Pi.single 1 2) 2)
    (z₂ : ∀ r, T r 2 = K₂ r 2)
    (up : ∀ r : Fin 3 → ℝ, 3 / 2 ≤ r 1 → T r 0 = K₁ (r - Pi.single 1 2) 0 ∧
      max 4 (T r 1) = max 4 (K₁ (r - Pi.single 1 2) 1 + 2))
    (down : ∀ r : Fin 3 → ℝ, r 1 ≤ 3 / 2 → T r 0 = K₂ r 0 ∧ min 3 (T r 1) = min 3 (K₂ r 1))
    (r : Fin 3 → ℝ) :
    laneCells S (besideMark 1 0 P₀ P₁) (T r) = if 3 / 2 ≤ r 1 then
      laneCells S P₁ (K₁ (r - Pi.single 1 2)) else laneCells S P₀ (K₂ r) := by
  have e : 3 / 2 ≤ (T r - laneCorner) 1 ↔ 3 / 2 ≤ r 1 := by
    rw [← side r]
    simp [laneCorner]
    constructor <;> intro <;> linarith
  by_cases h : 3 / 2 ≤ r 1
  · obtain ⟨u0, u1⟩ := up r h
    have k : cubeClamp (T r - laneCorner - Pi.single 1 2) =
        cubeClamp (K₁ (r - Pi.single 1 2) - laneCorner) := funext fun i => by
      fin_cases i <;> simp [cubeClamp, laneCorner, Matrix.vecHead, Matrix.vecTail, u0, z₁]
      grind
    simp only [laneCells, besideMark, Nat.cast_zero, mul_zero, zero_add, u0, if_pos h, e.2 h,
      if_true]
    split_ifs
    · rw [← h₁, k, h₁]
    · exact hS _ _ u0
  · obtain ⟨u0, u1⟩ := down r (not_le.1 h).le
    have k : cubeClamp (T r - laneCorner) = cubeClamp (K₂ r - laneCorner) := funext fun i => by
      fin_cases i <;> simp [cubeClamp, laneCorner, u0, z₂]
      grind
    simp only [laneCells, besideMark, Nat.cast_zero, mul_zero, zero_add, u0, if_neg h, mt e.1 h,
      if_false]
    split_ifs
    · rw [← h₀, k, h₀]
    · exact hS _ _ u0

/-- Two strips with their cells at the back, stacked, are two columns and straight surfaces. -/
theorem laneCells_stackBack (hS : ∀ p q : Fin 3 → ℝ, p 0 = q 0 → S p = S q)
    (h₀ : ∀ p, P₀ (cubeClamp p) = P₀ p) (h₁ : ∀ p, P₁ (cubeClamp p) = P₁ p)
    (side : ∀ r, 3 / 2 ≤ T r 1 ↔ 3 / 2 ≤ r 1) (z₁ : ∀ r, T r 2 = K₁ (r - Pi.single 1 2) 2)
    (z₂ : ∀ r, T r 2 = K₂ r 2)
    (up : ∀ r : Fin 3 → ℝ, 3 / 2 ≤ r 1 → T r 0 = K₁ (r - Pi.single 1 2) 0 ∧
      max 2 (T r 1) = max 2 (K₁ (r - Pi.single 1 2) 1 + 2))
    (down : ∀ r : Fin 3 → ℝ, r 1 ≤ 3 / 2 → T r 0 = K₂ r 0 ∧ min 1 (T r 1) = min 1 (K₂ r 1))
    (r : Fin 3 → ℝ) :
    laneCells (besideMark 1 0 P₀ P₁) S (T r) = if 3 / 2 ≤ r 1 then
      laneCells P₁ S (K₁ (r - Pi.single 1 2)) else laneCells P₀ S (K₂ r) := by
  have front : ∀ p q : Fin 3 → ℝ, p 0 = q 0 → S (p - laneCorner) = S (q - laneCorner) :=
    fun p q e => hS _ _ (by simp [e])
  by_cases h : 3 / 2 ≤ r 1
  · obtain ⟨u0, u1⟩ := up r h
    have k : cubeClamp (T r - Pi.single 1 2) = cubeClamp (K₁ (r - Pi.single 1 2)) :=
      funext fun i => by
        fin_cases i <;> simp [cubeClamp, u0, z₁]
        grind
    simp only [laneCells, besideMark, Nat.cast_zero, mul_zero, zero_add, u0, if_pos h,
      (side r).2 h, if_true]
    split_ifs
    · exact front _ _ u0
    · rw [← h₁, k, h₁]
  · obtain ⟨u0, u1⟩ := down r (not_le.1 h).le
    have k : cubeClamp (T r) = cubeClamp (K₂ r) := funext fun i => by
      fin_cases i <;> simp [cubeClamp, u0, z₂]
      grind
    simp only [laneCells, besideMark, Nat.cast_zero, mul_zero, zero_add, u0, if_neg h,
      mt (side r).1 h, if_false]
    split_ifs
    · exact front _ _ u0
    · rw [← h₀, k, h₀]

end Stack

section Laws

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} (P : Presentation glyph) (hglyph : glyph.IsLineOrTurn)

include hglyph in
/-- A horizontal composite put into a strip on the right is in normal form in two columns and a
lane of straight surfaces. -/
theorem Presentation.isFramedNormal_hcomp_rightStrip {f f' f'' : SurfaceWord A.data a b}
    (X X' : StepSequence G f f') (V V' : StepSequence G f' f'') (g : SurfaceWord A.data b c)
    (e : P.sphere ((X.comp V).box (.nil (f := g))) ((X'.comp V').box (.nil (f := g))) =
      P.sphere ((X.box (.nil (f := g))).comp (V.box (.nil (f := g))))
        ((X'.box (.nil (f := g))).comp (V'.box (.nil (f := g))))) :
    IsFramedNormal
      ((P.hcomp X X' V V').toHom ≫ ((ρ_ _).inv ≫
        (P.sphere (X.comp V) (X'.comp V') ◁ (P.idBall (.nil : StepSequence G g g)).toHom) ≫
          (P.box (X.comp V) (X'.comp V') (.nil (f := g)) (.nil (f := g))).toHom) ≫ eqToHom e)
      (fun x => ((P.sphereChart ((X.box (.nil (f := g))).comp (V.box (.nil (f := g))))
        ((X'.box (.nil (f := g))).comp (V'.box (.nil (f := g))))).toHomeomorph x).1)
      (sphereMark glyph ((X.box (.nil (f := g))).comp (V.box (.nil (f := g))))
        ((X'.box (.nil (f := g))).comp (V'.box (.nil (f := g))))) 0 ![3, 5, 1]
      (laneCells (diagramCell glyph (.nil : StepSequence G g g))
        (besideMark 1 0 (sphereCell glyph V V') (sphereCell glyph X X')))
      (lanePart univ (besidePart 1 0 offCube offCube))
      (tensorPlace
        (fun x => ((P.sphereChart X X').toHomeomorph x).1 + Pi.single 1 2 + laneCorner)
        fun x => ((P.sphereChart V V').toHomeomorph x).1 + laneCorner) := by
  set Z : StepSequence G g g := .nil
  obtain ⟨B, hB⟩ := exists_isBlockBands
  obtain ⟨U, R, h⟩ := exists_isBoxChart glyph hB (X.comp V) Z
  obtain ⟨U', R', h'⟩ := exists_isBoxChart glyph hB (X'.comp V') Z
  obtain ⟨k₁, hk₁, hk₁', H₁⟩ := h.exists_isFrameNormal_cells glyph hglyph hB h'
  obtain ⟨k₂, hk₂, -, H₂⟩ := exists_isFrameNormal_idBall glyph hglyph Z
  obtain ⟨k₃, hk₃, -, H₃⟩ := exists_diagramCell_stretch glyph Z
  set t := min k₁ (min k₂ k₃) with ht
  have ht0 : 0 < t := by simp [ht, hk₁, hk₂, hk₃]
  obtain ⟨t₁, t₂, t₃⟩ : t ≤ k₁ ∧ t ≤ k₂ ∧ t ≤ k₃ := by simp [ht]
  have ht8 : t ≤ 1 / 8 := t₁.trans hk₁'
  obtain ⟨σ, hσA, hσ⟩ := exists_stretch (c := t) (by linarith)
  obtain ⟨F, -, -, -, -, hW⟩ := H₁ t ht0 t₁ σ hσA hσ
  obtain ⟨η₁, hη₁, hη₄, hm₁⟩ := exists_hasMargin (glyph := glyph) [X, X']
  obtain ⟨η₂, hη₂, -, hm₂⟩ := exists_hasMargin (glyph := glyph) [V, V']
  obtain ⟨η₃, hη₃, -, hm₃⟩ := exists_hasMargin (glyph := glyph) [Z]
  set η := min η₁ (min η₂ η₃)
  have hη₀ : 0 < η := lt_min hη₁ (lt_min hη₂ hη₃)
  have hη : η ≤ 1 / 4 := (min_le_left _ _).trans hη₄
  obtain ⟨τ, Fh, hτ, hFh, -, -, hH⟩ := exists_isFrameNormal_hcomp glyph hglyph P hη₀ hη
    (hm₁ η (by grind) X (by simp)) (hm₁ η (by grind) X' (by simp))
    (hm₂ η (by grind) V (by simp)) (hm₂ η (by grind) V' (by simp))
  have hfill := (hW _ _ _ _ (P.box_isBall (X.comp V) (X'.comp V') Z Z)).fill_lanes
    (isTame_sphereMark glyph hglyph _ _) (isRegularPicture_sphereMark glyph hglyph _ _).steady
    (isTame_sphereMark glyph hglyph Z Z) (isRegularPicture_sphereMark glyph hglyph Z Z).steady
    hH (fun p hp => hcompCells_eq_off glyph X X' V V' hη₀ hη hτ hFh hH.boundary hp)
    (fun r hr => mem_Icc_of_notMem_columns hr) (H₂ t ht0 t₂ σ hσA hσ (P.idBall_isBall Z) fun _ => 0)
    (fun p hp => diagramCell_stretch_eq glyph (H₃ t ht0.le t₃) hσ hp)
    fun p hp => absurd (mem_univ p) hp
  obtain ⟨T, hT, side, back, front, exact₁, below, above⟩ :=
    exists_pushFront hη₀ hη hτ hH.frame.toIsTriangular hFh
  have hmap := hfill.rightUnitor_inv.map (hfill.frame.trans_planes hT below above
      fun i => by fin_cases i <;> norm_num)
    (G' := laneCells (diagramCell glyph Z)
      (besideMark 1 0 (sphereCell glyph V V') (sphereCell glyph X X')))
    (R' := lanePart univ (besidePart 1 0 offCube offCube)) ?marks ?part
  case marks =>
    intro r
    show (if _ then _ else _) = (if _ then _ else _)
    simp only [side]
    split_ifs with hr
    · rw [← besideMark_hcomp_boxClamp glyph X X' V V', front, besideMark_hcomp_boxClamp]
    · rw [show σ r = fun i => stretchCoord t (r i) from funext (hσ r), H₃ t ht0.le t₃]
      show Z.drawing glyph (T r 0) (T r 1) = Z.drawing glyph (r 0) (r 1)
      rw [back r (not_le.1 hr).le]
      exact (hm₃ η (by grind) Z (by simp)).drawing_cellCoord hη₀.le hη _ _
  case part =>
    intro r
    have k := besideMark_columns_boxClamp (P₀ := fun p => p ∈ offCube)
      (P₁ := fun p => p ∈ offCube) cubeClamp_mem_offCube cubeClamp_mem_offCube
    simp only [besideMark_mem] at k
    have : (T r - laneCorner ∈ besidePart 1 0 offCube offCube) =
        (Fh (r - laneCorner) ∈ besidePart 1 0 offCube offCube) := by
      rw [← k (T r - laneCorner), front, k]
    simp only [lanePart, mem_ofPred_eq, mem_univ, and_true, mem_preimage, ← not_le, side, this]
  have place : ∀ p ∈ Icc (0 : Fin 3 → ℝ) ![1, 3, 1],
      T (Fh.symm p + laneCorner) = p + laneCorner := fun p hp => by
    obtain ⟨u, rfl⟩ := Fh.surjective p
    rw [Fh.symm_apply_apply]
    exact exact₁ u fun i => (hH.frame.mem_Ioo hp i).1.le
  have eπ : (fun x => T (Fh.symm (tensorPlace
      (fun x => ((P.sphereChart X X').toHomeomorph x).1 + Pi.single 1 2)
      (fun x => ((P.sphereChart V V').toHomeomorph x).1) x) + laneCorner)) =
      tensorPlace
        (fun x => ((P.sphereChart X X').toHomeomorph x).1 + Pi.single 1 2 + laneCorner)
        fun x => ((P.sphereChart V V').toHomeomorph x).1 + laneCorner := by
    funext z
    rcases exists_tensor_point _ _ z with ⟨y, hy⟩ | ⟨y, hy⟩
    · rw [tensorPlace_left y z hy, tensorPlace_left y z hy]
      refine place _ ⟨fun i => ?_, fun i => ?_⟩ <;>
        (have := ((P.sphereChart X X').toHomeomorph y).2.1 i
         fin_cases i <;> simp at this ⊢ <;> linarith)
    · rw [tensorPlace_right y z hy, tensorPlace_right y z hy]
      refine place _ ⟨fun i => ?_, fun i => ?_⟩ <;>
        (have := ((P.sphereChart V V').toHomeomorph y).2.1 i
         fin_cases i <;> simp at this ⊢ <;> linarith)
  replace hmap := (congrArg (IsFrameNormal _ _ _ _ _ _ _ _) eπ).mp hmap
  have hres := hmap.comp_eqToHom P rfl rfl (heq_of_eq (StepSequence.box_comp_nil X V g))
    (heq_of_eq (StepSequence.box_comp_nil X' V' g)) e
  refine ⟨F.trans T, ?_⟩
  convert hres using 1
  simp only [Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, tensorHom_def, Category.assoc]
  rfl

include hglyph in
/-- Two strips on the right side by side are in normal form in two columns and a lane of straight
surfaces. -/
theorem Presentation.isFramedNormal_rightStrips {f f' f'' : SurfaceWord A.data a b}
    (X X' : StepSequence G f f') (V V' : StepSequence G f' f'') (g : SurfaceWord A.data b c) :
    IsFramedNormal
      ((((ρ_ _).inv ≫ (P.sphere X X' ◁ (P.idBall (.nil : StepSequence G g g)).toHom) ≫
            (P.box X X' (.nil (f := g)) (.nil (f := g))).toHom) ⊗ₘ
          ((ρ_ _).inv ≫ (P.sphere V V' ◁ (P.idBall (.nil : StepSequence G g g)).toHom) ≫
            (P.box V V' (.nil (f := g)) (.nil (f := g))).toHom)) ≫
        (P.hcomp (X.box (.nil (f := g))) (X'.box (.nil (f := g))) (V.box (.nil (f := g)))
          (V'.box (.nil (f := g)))).toHom)
      (fun x => ((P.sphereChart ((X.box (.nil (f := g))).comp (V.box (.nil (f := g))))
        ((X'.box (.nil (f := g))).comp (V'.box (.nil (f := g))))).toHomeomorph x).1)
      (sphereMark glyph ((X.box (.nil (f := g))).comp (V.box (.nil (f := g))))
        ((X'.box (.nil (f := g))).comp (V'.box (.nil (f := g))))) 0 ![3, 5, 1]
      (laneCells (diagramCell glyph (.nil : StepSequence G g g))
        (besideMark 1 0 (heightSwitch (1 / 2) (diagramCell glyph V) (diagramCell glyph V'))
          (heightSwitch (1 / 2) (diagramCell glyph X) (diagramCell glyph X'))))
      (lanePart univ (besidePart 1 0 offCube offCube))
      (tensorPlace
        (fun x => ((P.sphereChart X X').toHomeomorph x).1 + Pi.single 1 2 + laneCorner)
        fun x => ((P.sphereChart V V').toHomeomorph x).1 + laneCorner) := by
  set Z : StepSequence G g g := .nil
  obtain ⟨B, hB⟩ := exists_isBlockBands
  obtain ⟨V₁, S₁, h₁⟩ := exists_isBoxChart glyph hB X Z
  obtain ⟨V₁', S₁', h₁'⟩ := exists_isBoxChart glyph hB X' Z
  obtain ⟨V₂, S₂, h₂⟩ := exists_isBoxChart glyph hB V Z
  obtain ⟨V₂', S₂', h₂'⟩ := exists_isBoxChart glyph hB V' Z
  obtain ⟨k₁, hk₁, hk₁', H₁⟩ := h₁.exists_rightStrip glyph hglyph P g hB h₁'
  obtain ⟨k₂, hk₂, -, H₂⟩ := h₂.exists_rightStrip glyph hglyph P g hB h₂'
  set t := min k₁ k₂
  have ht0 : 0 < t := lt_min hk₁ hk₂
  have ht8 : t ≤ 1 / 8 := (min_le_left _ _).trans hk₁'
  obtain ⟨σ, hσA, hσ⟩ := exists_stretch (c := t) (by linarith)
  obtain ⟨L, hLA, hL⟩ := exists_laneMap ht0.le ht8
  obtain ⟨F₁, a2, a1, a0, ext₁, hn₁⟩ := H₁ t ht0 (min_le_left _ _) σ hσA hσ L hLA hL
  obtain ⟨F₂, b2, b1, b0, ext₂, hn₂⟩ := H₂ t ht0 (min_le_right _ _) σ hσA hσ L hLA hL
  obtain ⟨η₁, hη₁, hη₄, hm₁⟩ := exists_hasMargin (glyph := glyph) [X.box Z, X'.box Z]
  obtain ⟨η₂, hη₂, -, hm₂⟩ := exists_hasMargin (glyph := glyph) [V.box Z, V'.box Z]
  obtain ⟨τ, Fh, -, -, -, -, hH⟩ := exists_isFrameNormal_hcomp glyph hglyph P (lt_min hη₁ hη₂)
    ((min_le_left _ _).trans hη₄) (hm₁ _ (min_le_left _ η₂) (X.box Z) (by simp))
    (hm₁ _ (min_le_left _ η₂) (X'.box Z) (by simp)) (hm₂ _ (min_le_right η₁ _) (V.box Z) (by simp))
    (hm₂ _ (min_le_right η₁ _) (V'.box Z) (by simp))
  have off : ∀ p ∉ offCube, p ∈ Icc (0 : Fin 3 → ℝ) 1 := fun p hp =>
    ⟨fun i => (notMem_offCube.1 hp i).1.le, fun i => (notMem_offCube.1 hp i).2.le⟩
  have hsum : besideMark 1 0 (sphereCell glyph (V.box Z) (V'.box Z))
      (sphereCell glyph (X.box Z) (X'.box Z)) = fun r => if 3 / 2 ≤ r 1 then
        sphereCell glyph (X.box Z) (X'.box Z) (r - Pi.single 1 2)
        else sphereCell glyph (V.box Z) (V'.box Z) r := by
    funext r; simp [besideMark]
  have hpart : besidePart 1 0 offCube offCube = {r : Fin 3 → ℝ |
      (3 / 2 ≤ r 1 ∧ r - Pi.single 1 2 ∈ offCube) ∨ (r 1 < 3 / 2 ∧ r ∈ offCube)} := by
    simp [besidePart]
  rw [hsum, hpart] at hH
  have hQ : ∀ r ∉ lanePart (univ : Set (Fin 3 → ℝ)) offCube, r ∈ Icc (0 : Fin 3 → ℝ) ![3, 3, 1] :=
    fun r hr => mem_Icc_of_notMem_lanePart (fun p hp => absurd (mem_univ p) hp) off hr
  have hfill := hH.fill_halves (isTame_sphereMark glyph hglyph _ _)
    (isRegularPicture_sphereMark glyph hglyph _ _).steady (isTame_sphereMark glyph hglyph _ _)
    (isRegularPicture_sphereMark glyph hglyph _ _).steady (k := 1)
    (o := Pi.single 1 2) (by simp) (fun i => by fin_cases i <;> simp)
    (fun i => by fin_cases i <;> norm_num [Pi.single_apply]) hn₁ ext₁ hQ hn₂ ext₂ hQ
  obtain ⟨T, hT, T2, side, up, down, below, above⟩ := exists_stripsStack h₁ h₁' h₂ h₂' ht0 ht8
    (s := 7 / 2) (by norm_num) le_rfl hσ hL hn₁.frame.toIsTriangular hn₂.frame.toIsTriangular
    a2 a1 a0 b2 b1 b0
  have z₁ : ∀ r, T r 2 = (F₁.trans L) (r - Pi.single 1 2) 2 := fun r => by simp [T2, hL, a2, hσ]
  have z₂ : ∀ r, T r 2 = (F₂.trans L) r 2 := fun r => by simp [T2, hL, b2]
  have up' : ∀ r : Fin 3 → ℝ, 3 / 2 ≤ r 1 → T r 0 = (F₁.trans L) (r - Pi.single 1 2) 0 ∧
      max 4 (T r 1) = max 4 ((F₁.trans L) (r - Pi.single 1 2) 1 + 2) := fun r hr =>
    ⟨(up r hr).1, by simpa only [show (7 / 2 + 1 / 2 : ℝ) = 4 by norm_num] using (up r hr).2.1⟩
  have down' : ∀ r : Fin 3 → ℝ, r 1 ≤ 3 / 2 → T r 0 = (F₂.trans L) r 0 ∧
      min 3 (T r 1) = min 3 ((F₂.trans L) r 1) := fun r hr =>
    ⟨(down r hr).1, by simpa only [show (7 / 2 - 1 / 2 : ℝ) = 3 by norm_num] using (down r hr).2.1⟩
  have hmap := hfill.map (hH.frame.trans_planes hT below above
      fun i => by fin_cases i <;> norm_num)
    (laneCells_stackFront (fun p q e => show g.drawing (p 0) = g.drawing (q 0) by rw [e])
      (heightSwitch_diagramCell_clamp glyph V V') (heightSwitch_diagramCell_clamp glyph X X')
      side z₁ z₂ up' down')
    (R' := lanePart univ (besidePart 1 0 offCube offCube)) fun r => by
      have k := laneCells_stackFront (S := fun p => p ∈ (univ : Set (Fin 3 → ℝ)))
        (P₀ := fun p => p ∈ offCube) (P₁ := fun p => p ∈ offCube) (fun _ _ _ => rfl)
        cubeClamp_mem_offCube cubeClamp_mem_offCube side z₁ z₂ up' down' r
      simp only [besideMark_mem, laneCells_mem] at k
      refine k.to_iff.trans ?_
      by_cases hr : 3 / 2 ≤ r 1 <;> simp [hr, not_lt.2, not_le.1]
  have eπ : (fun z => T (tensorPlace
      (fun x => (F₁.trans L).symm (((P.sphereChart X X').toHomeomorph x).1 + laneCorner) +
        Pi.single 1 2)
      (fun x => (F₂.trans L).symm (((P.sphereChart V V').toHomeomorph x).1 + laneCorner)) z)) =
      tensorPlace
        (fun x => ((P.sphereChart X X').toHomeomorph x).1 + Pi.single 1 2 + laneCorner)
        fun x => ((P.sphereChart V V').toHomeomorph x).1 + laneCorner := by
    funext z
    rcases exists_tensor_point _ _ z with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [tensorPlace_left x z hx, tensorPlace_left x z hx, add_right_comm]
      obtain ⟨q, hq⟩ := (F₁.trans L).surjective
        (((P.sphereChart X X').toHomeomorph x).1 + laneCorner)
      rw [← hq, (F₁.trans L).symm_apply_apply]
      have hm : (F₁.trans L) q ∈ Icc (0 : Fin 3 → ℝ) ![3, 3, 1] :=
        hq ▸ (P.sphereChart_mem X X' x).2.2
      have hq1 : 2 ≤ (F₁.trans L) q 1 := by
        rw [hq]; simp [laneCorner]; linarith [(((P.sphereChart X X').toHomeomorph x).2.1 1).1]
      have hr : 3 / 2 ≤ (q + Pi.single 1 2 : Fin 3 → ℝ) 1 := by
        simp; linarith [(hn₁.frame.mem_Ioo hm 1).1]
      funext i
      fin_cases i
      · simpa using (up _ hr).1
      · have := (up _ hr).2.2 (by rw [add_sub_cancel_right]; linarith)
        simpa using this
      · have := z₁ (q + Pi.single 1 2)
        rw [add_sub_cancel_right] at this
        simpa using this
    · rw [tensorPlace_right x z hx, tensorPlace_right x z hx]
      obtain ⟨q, hq⟩ := (F₂.trans L).surjective
        (((P.sphereChart V V').toHomeomorph x).1 + laneCorner)
      rw [← hq, (F₂.trans L).symm_apply_apply]
      have hm : (F₂.trans L) q ∈ Icc (0 : Fin 3 → ℝ) ![3, 3, 1] :=
        hq ▸ (P.sphereChart_mem V V' x).2.2
      have hr : q 1 ≤ 3 / 2 := by linarith [(hn₂.frame.mem_Ioo hm 1).2]
      funext i
      fin_cases i
      · exact (down q hr).1
      · refine (down q hr).2.2 (le_trans (hm.2 1) ?_)
        norm_num
      · exact z₂ q
  exact ⟨_, (congrArg (IsFrameNormal _ _ _ _ _ _ _ _) eπ).mp hmap⟩

include hglyph in
/-- A strip on the right respects horizontal composition. -/
theorem Presentation.hcomp_rightStrip {f f' f'' : SurfaceWord A.data a b}
    (X X' : StepSequence G f f') (V V' : StepSequence G f' f'') (g : SurfaceWord A.data b c)
    (e : P.sphere ((X.comp V).box (.nil (f := g))) ((X'.comp V').box (.nil (f := g))) =
      P.sphere ((X.box (.nil (f := g))).comp (V.box (.nil (f := g))))
        ((X'.box (.nil (f := g))).comp (V'.box (.nil (f := g))))) :
    (P.hcomp X X' V V').toHom ≫ ((ρ_ _).inv ≫
        (P.sphere (X.comp V) (X'.comp V') ◁ (P.idBall (.nil : StepSequence G g g)).toHom) ≫
          (P.box (X.comp V) (X'.comp V') (.nil (f := g)) (.nil (f := g))).toHom) ≫ eqToHom e =
      (((ρ_ _).inv ≫ (P.sphere X X' ◁ (P.idBall (.nil : StepSequence G g g)).toHom) ≫
            (P.box X X' (.nil (f := g)) (.nil (f := g))).toHom) ⊗ₘ
          ((ρ_ _).inv ≫ (P.sphere V V' ◁ (P.idBall (.nil : StepSequence G g g)).toHom) ≫
            (P.box V V' (.nil (f := g)) (.nil (f := g))).toHom)) ≫
        (P.hcomp (X.box (.nil (f := g))) (X'.box (.nil (f := g))) (V.box (.nil (f := g)))
          (V'.box (.nil (f := g)))).toHom := by
  refine (P.isFramedNormal_hcomp_rightStrip hglyph X X' V V' g e).unique_of_eqOn
    (P.isFramedNormal_rightStrips hglyph X X' V V' g)
    (laneCells_columns_boxClamp (diagramCell_clamp glyph _) (sphereCell_clamp glyph V V')
      (sphereCell_clamp glyph X X'))
    (laneCells_columns_boxClamp (diagramCell_clamp glyph _)
      (heightSwitch_diagramCell_clamp glyph V V') (heightSwitch_diagramCell_clamp glyph X X'))
    (fun r hr => ?_) (fun z => ?_) fun r hr => ?_
  · simp only [lanePart, mem_ofPred_eq, mem_univ, and_true, not_or, not_and] at hr
    have k : 3 / 2 ≤ r 0 := not_lt.1 hr.2
    obtain ⟨p₀, p₁⟩ := mem_Icc_of_notMem_columns (hr.1 k)
    refine ⟨fun i => ?_, fun i => ?_⟩ <;>
      (have := p₀ i; have := p₁ i
       fin_cases i <;> simp [laneCorner] at * <;> linarith)
  · rcases exists_tensor_point _ _ z with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [tensorPlace_left x z hx]
      refine ⟨fun i => ?_, fun i => ?_⟩ <;>
        (have := ((P.sphereChart X X').toHomeomorph x).2.1 i
         fin_cases i <;> simp [laneCorner] at this ⊢ <;> linarith)
    · rw [tensorPlace_right x z hx]
      refine ⟨fun i => ?_, fun i => ?_⟩ <;>
        (have := ((P.sphereChart V V').toHomeomorph x).2.1 i
         fin_cases i <;> simp [laneCorner] at this ⊢ <;> linarith)
  · rcases hr with ⟨k, ⟨l, hp⟩ | ⟨l, hp⟩⟩ | ⟨k, -⟩
    · simp only [laneCells, besideMark, if_pos k, if_pos l]
      exact heightSwitch_diagramCell_outside glyph X X' hp
    · simp only [laneCells, besideMark, if_pos k, if_neg (not_le.2 l)]
      exact heightSwitch_diagramCell_outside glyph V V' hp
    · simp only [laneCells, if_neg (not_le.2 k)]

end Laws

end DefectTQFT

end
