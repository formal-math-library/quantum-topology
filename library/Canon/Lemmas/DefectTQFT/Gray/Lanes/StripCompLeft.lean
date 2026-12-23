/-
Product strips on the left respect horizontal composition.
-/
import Canon.Lemmas.DefectTQFT.Gray.Lanes.StripComp

/-!
# Product strips on the left respect horizontal composition

A horizontal composite put into a strip on the left and two such strips put side by side are both
in normal form in two columns behind a lane of straight surfaces, with the same marks on their
common part, so both are equal.

## Main results

* `DefectTQFT.Presentation.hcomp_leftStrip`.
-/

noncomputable section

open Function Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} (P : Presentation glyph) (hglyph : glyph.IsLineOrTurn)

include hglyph in
/-- A horizontal composite put into a strip on the left is in normal form in two columns and a
lane of straight surfaces. -/
theorem Presentation.isFramedNormal_hcomp_leftStrip (f : SurfaceWord A.data a b)
    {g g' g'' : SurfaceWord A.data b c} (Y Y' : StepSequence G g g') (V V' : StepSequence G g' g'')
    (e : P.sphere (StepSequence.box (.nil (f := f)) (Y.comp V))
        (StepSequence.box (.nil (f := f)) (Y'.comp V')) =
      P.sphere ((StepSequence.box (.nil (f := f)) Y).comp (StepSequence.box (.nil (f := f)) V))
        ((StepSequence.box (.nil (f := f)) Y').comp (StepSequence.box (.nil (f := f)) V'))) :
    IsFramedNormal
      ((P.hcomp Y Y' V V').toHom ≫ ((λ_ _).inv ≫
        ((P.idBall (.nil : StepSequence G f f)).toHom ▷ P.sphere (Y.comp V) (Y'.comp V')) ≫
          (P.box (.nil (f := f)) (.nil (f := f)) (Y.comp V) (Y'.comp V')).toHom) ≫ eqToHom e)
      (fun x => ((P.sphereChart
        ((StepSequence.box (.nil (f := f)) Y).comp (StepSequence.box (.nil (f := f)) V))
        ((StepSequence.box (.nil (f := f)) Y').comp
          (StepSequence.box (.nil (f := f)) V'))).toHomeomorph x).1)
      (sphereMark glyph
        ((StepSequence.box (.nil (f := f)) Y).comp (StepSequence.box (.nil (f := f)) V))
        ((StepSequence.box (.nil (f := f)) Y').comp (StepSequence.box (.nil (f := f)) V')))
      0 ![3, 5, 1]
      (laneCells (besideMark 1 0 (sphereCell glyph V V') (sphereCell glyph Y Y'))
        (diagramCell glyph (.nil : StepSequence G f f)))
      (lanePart (besidePart 1 0 offCube offCube) univ)
      (tensorPlace (fun x => ((P.sphereChart Y Y').toHomeomorph x).1 + Pi.single 1 2)
        fun x => ((P.sphereChart V V').toHomeomorph x).1) := by
  set Z : StepSequence G f f := .nil
  obtain ⟨B, hB⟩ := exists_isBlockBands
  obtain ⟨U, R, h⟩ := exists_isBoxChart glyph hB Z (Y.comp V)
  obtain ⟨U', R', h'⟩ := exists_isBoxChart glyph hB Z (Y'.comp V')
  obtain ⟨k₁, hk₁, hk₁', H₁⟩ := h.exists_isFrameNormal_cells glyph hglyph hB h'
  obtain ⟨k₂, hk₂, -, H₂⟩ := exists_isFrameNormal_idBall glyph hglyph Z
  obtain ⟨k₃, hk₃, -, H₃⟩ := exists_diagramCell_stretch glyph Z
  set t := min k₁ (min k₂ k₃) with ht
  have ht0 : 0 < t := by simp [ht, hk₁, hk₂, hk₃]
  obtain ⟨t₁, t₂, t₃⟩ : t ≤ k₁ ∧ t ≤ k₂ ∧ t ≤ k₃ := by simp [ht]
  have ht8 : t ≤ 1 / 8 := t₁.trans hk₁'
  obtain ⟨σ, hσA, hσ⟩ := exists_stretch (c := t) (by linarith)
  obtain ⟨F, -, -, -, -, hW⟩ := H₁ t ht0 t₁ σ hσA hσ
  obtain ⟨η₁, hη₁, hη₄, hm₁⟩ := exists_hasMargin (glyph := glyph) [Y, Y']
  obtain ⟨η₂, hη₂, -, hm₂⟩ := exists_hasMargin (glyph := glyph) [V, V']
  obtain ⟨η₃, hη₃, -, hm₃⟩ := exists_hasMargin (glyph := glyph) [Z]
  set η := min η₁ (min η₂ η₃)
  have hη₀ : 0 < η := lt_min hη₁ (lt_min hη₂ hη₃)
  have hη : η ≤ 1 / 4 := (min_le_left _ _).trans hη₄
  obtain ⟨τ, Fh, hτ, hFh, -, -, hH⟩ := exists_isFrameNormal_hcomp glyph hglyph P hη₀ hη
    (hm₁ η (by grind) Y (by simp)) (hm₁ η (by grind) Y' (by simp))
    (hm₂ η (by grind) V (by simp)) (hm₂ η (by grind) V' (by simp))
  have hfill := (hW _ _ _ _ (P.box_isBall Z Z (Y.comp V) (Y'.comp V'))).fill_lanes
    (isTame_sphereMark glyph hglyph Z Z) (isRegularPicture_sphereMark glyph hglyph Z Z).steady
    (isTame_sphereMark glyph hglyph _ _) (isRegularPicture_sphereMark glyph hglyph _ _).steady
    (H₂ t ht0 t₂ σ hσA hσ (P.idBall_isBall Z) fun _ => 0)
    (fun p hp => diagramCell_stretch_eq glyph (H₃ t ht0.le t₃) hσ hp)
    (fun p hp => absurd (mem_univ p) hp)
    hH (fun p hp => hcompCells_eq_off glyph Y Y' V V' hη₀ hη hτ hFh hH.boundary hp)
    fun r hr => mem_Icc_of_notMem_columns hr
  obtain ⟨T, hT, side, straight, back, exact₁, below, above⟩ :=
    exists_pushBack hη₀ hη hτ hH.frame.toIsTriangular hFh
  have hmap := hfill.leftUnitor_inv.map (hfill.frame.trans_planes hT below above
      fun i => by fin_cases i <;> norm_num)
    (G' := laneCells (besideMark 1 0 (sphereCell glyph V V') (sphereCell glyph Y Y'))
      (diagramCell glyph Z))
    (R' := lanePart (besidePart 1 0 offCube offCube) univ) ?marks ?part
  case marks =>
    intro r
    show (if _ then _ else _) = (if _ then _ else _)
    simp only [side]
    split_ifs with hr
    · rw [show σ (r - laneCorner) = fun i => stretchCoord t ((r - laneCorner) i) from
        funext (hσ _), H₃ t ht0.le t₃]
      show Z.drawing glyph (T r 0 - 2) ((T r - laneCorner) 1) =
        Z.drawing glyph (r 0 - 2) ((r - laneCorner) 1)
      rw [straight r hr]
      exact (hm₃ η (by grind) Z (by simp)).drawing_cellCoord hη₀.le hη _ _
    · rw [← besideMark_hcomp_boxClamp glyph Y Y' V V', back, besideMark_hcomp_boxClamp]
  case part =>
    intro r
    have k := besideMark_columns_boxClamp (P₀ := fun p => p ∈ offCube)
      (P₁ := fun p => p ∈ offCube) cubeClamp_mem_offCube cubeClamp_mem_offCube
    simp only [besideMark_mem] at k
    have : (T r ∈ besidePart 1 0 offCube offCube) = (Fh r ∈ besidePart 1 0 offCube offCube) := by
      rw [← k (T r), back, k]
    simp only [lanePart, mem_ofPred_eq, mem_univ, and_true, mem_preimage, ← not_le, side, this]
  have place : ∀ p ∈ Icc (0 : Fin 3 → ℝ) ![1, 3, 1], T (Fh.symm p) = p := fun p hp => by
    obtain ⟨u, rfl⟩ := Fh.surjective p
    rw [Fh.symm_apply_apply]
    exact exact₁ u fun i => (hH.frame.mem_Ioo hp i).2.le
  have eπ : (fun x => T (Fh.symm (tensorPlace
      (fun x => ((P.sphereChart Y Y').toHomeomorph x).1 + Pi.single 1 2)
      (fun x => ((P.sphereChart V V').toHomeomorph x).1) x))) =
      tensorPlace (fun x => ((P.sphereChart Y Y').toHomeomorph x).1 + Pi.single 1 2)
        fun x => ((P.sphereChart V V').toHomeomorph x).1 := by
    funext z
    rcases exists_tensor_point _ _ z with ⟨y, hy⟩ | ⟨y, hy⟩
    · rw [tensorPlace_left y z hy]
      refine place _ ⟨fun i => ?_, fun i => ?_⟩ <;>
        (have := ((P.sphereChart Y Y').toHomeomorph y).2.1 i
         fin_cases i <;> simp at this ⊢ <;> linarith)
    · rw [tensorPlace_right y z hy]
      refine place _ ⟨fun i => ?_, fun i => ?_⟩ <;>
        (have := ((P.sphereChart V V').toHomeomorph y).2.1 i
         fin_cases i <;> simp at this ⊢ <;> linarith)
  replace hmap := (congrArg (IsFrameNormal _ _ _ _ _ _ _ _) eπ).mp hmap
  have hres := hmap.comp_eqToHom P rfl rfl (heq_of_eq (StepSequence.box_nil_comp f Y V))
    (heq_of_eq (StepSequence.box_nil_comp f Y' V')) e
  refine ⟨F.trans T, ?_⟩
  convert hres using 1
  simp only [Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, tensorHom_def', Category.assoc]
  rfl

include hglyph in
/-- Two strips on the left side by side are in normal form in two columns and a lane of straight
surfaces. -/
theorem Presentation.isFramedNormal_leftStrips (f : SurfaceWord A.data a b)
    {g g' g'' : SurfaceWord A.data b c} (Y Y' : StepSequence G g g')
    (V V' : StepSequence G g' g'') :
    IsFramedNormal
      ((((λ_ _).inv ≫ ((P.idBall (.nil : StepSequence G f f)).toHom ▷ P.sphere Y Y') ≫
            (P.box (.nil (f := f)) (.nil (f := f)) Y Y').toHom) ⊗ₘ
          ((λ_ _).inv ≫ ((P.idBall (.nil : StepSequence G f f)).toHom ▷ P.sphere V V') ≫
            (P.box (.nil (f := f)) (.nil (f := f)) V V').toHom)) ≫
        (P.hcomp (StepSequence.box (.nil (f := f)) Y) (StepSequence.box (.nil (f := f)) Y')
          (StepSequence.box (.nil (f := f)) V) (StepSequence.box (.nil (f := f)) V')).toHom)
      (fun x => ((P.sphereChart
        ((StepSequence.box (.nil (f := f)) Y).comp (StepSequence.box (.nil (f := f)) V))
        ((StepSequence.box (.nil (f := f)) Y').comp
          (StepSequence.box (.nil (f := f)) V'))).toHomeomorph x).1)
      (sphereMark glyph
        ((StepSequence.box (.nil (f := f)) Y).comp (StepSequence.box (.nil (f := f)) V))
        ((StepSequence.box (.nil (f := f)) Y').comp (StepSequence.box (.nil (f := f)) V')))
      0 ![3, 5, 1]
      (laneCells (besideMark 1 0 (heightSwitch (1 / 2) (diagramCell glyph V) (diagramCell glyph V'))
          (heightSwitch (1 / 2) (diagramCell glyph Y) (diagramCell glyph Y')))
        (diagramCell glyph (.nil : StepSequence G f f)))
      (lanePart (besidePart 1 0 offCube offCube) univ)
      (tensorPlace (fun x => ((P.sphereChart Y Y').toHomeomorph x).1 + Pi.single 1 2)
        fun x => ((P.sphereChart V V').toHomeomorph x).1) := by
  set Z : StepSequence G f f := .nil
  obtain ⟨B, hB⟩ := exists_isBlockBands
  obtain ⟨V₁, S₁, h₁⟩ := exists_isBoxChart glyph hB Z Y
  obtain ⟨V₁', S₁', h₁'⟩ := exists_isBoxChart glyph hB Z Y'
  obtain ⟨V₂, S₂, h₂⟩ := exists_isBoxChart glyph hB Z V
  obtain ⟨V₂', S₂', h₂'⟩ := exists_isBoxChart glyph hB Z V'
  obtain ⟨k₁, hk₁, hk₁', H₁⟩ := h₁.exists_leftStrip glyph hglyph P f hB h₁'
  obtain ⟨k₂, hk₂, -, H₂⟩ := h₂.exists_leftStrip glyph hglyph P f hB h₂'
  set t := min k₁ k₂
  have ht0 : 0 < t := lt_min hk₁ hk₂
  have ht8 : t ≤ 1 / 8 := (min_le_left _ _).trans hk₁'
  obtain ⟨σ, hσA, hσ⟩ := exists_stretch (c := t) (by linarith)
  obtain ⟨L, hLA, hL⟩ := exists_laneMap ht0.le ht8
  obtain ⟨F₁, a2, a1, a0, ext₁, hn₁⟩ := H₁ t ht0 (min_le_left _ _) σ hσA hσ L hLA hL
  obtain ⟨F₂, b2, b1, b0, ext₂, hn₂⟩ := H₂ t ht0 (min_le_right _ _) σ hσA hσ L hLA hL
  obtain ⟨η₁, hη₁, hη₄, hm₁⟩ := exists_hasMargin (glyph := glyph) [Z.box Y, Z.box Y']
  obtain ⟨η₂, hη₂, -, hm₂⟩ := exists_hasMargin (glyph := glyph) [Z.box V, Z.box V']
  obtain ⟨τ, Fh, -, -, -, -, hH⟩ := exists_isFrameNormal_hcomp glyph hglyph P (lt_min hη₁ hη₂)
    ((min_le_left _ _).trans hη₄) (hm₁ _ (min_le_left _ η₂) (Z.box Y) (by simp))
    (hm₁ _ (min_le_left _ η₂) (Z.box Y') (by simp)) (hm₂ _ (min_le_right η₁ _) (Z.box V) (by simp))
    (hm₂ _ (min_le_right η₁ _) (Z.box V') (by simp))
  have off : ∀ p ∉ offCube, p ∈ Icc (0 : Fin 3 → ℝ) 1 := fun p hp =>
    ⟨fun i => (notMem_offCube.1 hp i).1.le, fun i => (notMem_offCube.1 hp i).2.le⟩
  have hsum : besideMark 1 0 (sphereCell glyph (Z.box V) (Z.box V'))
      (sphereCell glyph (Z.box Y) (Z.box Y')) = fun r => if 3 / 2 ≤ r 1 then
        sphereCell glyph (Z.box Y) (Z.box Y') (r - Pi.single 1 2)
        else sphereCell glyph (Z.box V) (Z.box V') r := by
    funext r; simp [besideMark]
  have hpart : besidePart 1 0 offCube offCube = {r : Fin 3 → ℝ |
      (3 / 2 ≤ r 1 ∧ r - Pi.single 1 2 ∈ offCube) ∨ (r 1 < 3 / 2 ∧ r ∈ offCube)} := by
    simp [besidePart]
  rw [hsum, hpart] at hH
  have hQ : ∀ r ∉ lanePart offCube (univ : Set (Fin 3 → ℝ)), r ∈ Icc (0 : Fin 3 → ℝ) ![3, 3, 1] :=
    fun r hr => mem_Icc_of_notMem_lanePart off (fun p hp => absurd (mem_univ p) hp) hr
  have hfill := hH.fill_halves (isTame_sphereMark glyph hglyph _ _)
    (isRegularPicture_sphereMark glyph hglyph _ _).steady (isTame_sphereMark glyph hglyph _ _)
    (isRegularPicture_sphereMark glyph hglyph _ _).steady (k := 1)
    (o := Pi.single 1 2) (by simp) (fun i => by fin_cases i <;> simp)
    (fun i => by fin_cases i <;> norm_num [Pi.single_apply]) hn₁ ext₁ hQ hn₂ ext₂ hQ
  obtain ⟨T, hT, T2, side, up, down, below, above⟩ := exists_stripsStack h₁ h₁' h₂ h₂' ht0 ht8
    (s := 3 / 2) le_rfl (by norm_num) hσ hL hn₁.frame.toIsTriangular hn₂.frame.toIsTriangular
    a2 a1 a0 b2 b1 b0
  have z₁ : ∀ r, T r 2 = (F₁.trans L) (r - Pi.single 1 2) 2 := fun r => by simp [T2, hL, a2, hσ]
  have z₂ : ∀ r, T r 2 = (F₂.trans L) r 2 := fun r => by simp [T2, hL, b2]
  have up' : ∀ r : Fin 3 → ℝ, 3 / 2 ≤ r 1 → T r 0 = (F₁.trans L) (r - Pi.single 1 2) 0 ∧
      max 2 (T r 1) = max 2 ((F₁.trans L) (r - Pi.single 1 2) 1 + 2) := fun r hr =>
    ⟨(up r hr).1, by simpa only [show (3 / 2 + 1 / 2 : ℝ) = 2 by norm_num] using (up r hr).2.1⟩
  have down' : ∀ r : Fin 3 → ℝ, r 1 ≤ 3 / 2 → T r 0 = (F₂.trans L) r 0 ∧
      min 1 (T r 1) = min 1 ((F₂.trans L) r 1) := fun r hr =>
    ⟨(down r hr).1, by simpa only [show (3 / 2 - 1 / 2 : ℝ) = 1 by norm_num] using (down r hr).2.1⟩
  have hmap := hfill.map (hH.frame.trans_planes hT below above
      fun i => by fin_cases i <;> norm_num)
    (laneCells_stackBack (fun p q e => show f.drawing (p 0) = f.drawing (q 0) by rw [e])
      (heightSwitch_diagramCell_clamp glyph V V') (heightSwitch_diagramCell_clamp glyph Y Y')
      side z₁ z₂ up' down')
    (R' := lanePart (besidePart 1 0 offCube offCube) univ) fun r => by
      have k := laneCells_stackBack (S := fun p => p ∈ (univ : Set (Fin 3 → ℝ)))
        (P₀ := fun p => p ∈ offCube) (P₁ := fun p => p ∈ offCube) (fun _ _ _ => rfl)
        cubeClamp_mem_offCube cubeClamp_mem_offCube side z₁ z₂ up' down' r
      simp only [besideMark_mem, laneCells_mem] at k
      refine k.to_iff.trans ?_
      by_cases hr : 3 / 2 ≤ r 1 <;> simp [hr, not_lt.2, not_le.1]
  have eπ : (fun z => T (tensorPlace
      (fun x => (F₁.trans L).symm ((P.sphereChart Y Y').toHomeomorph x).1 + Pi.single 1 2)
      (fun x => (F₂.trans L).symm ((P.sphereChart V V').toHomeomorph x).1) z)) =
      tensorPlace (fun x => ((P.sphereChart Y Y').toHomeomorph x).1 + Pi.single 1 2)
        fun x => ((P.sphereChart V V').toHomeomorph x).1 := by
    funext z
    rcases exists_tensor_point _ _ z with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [tensorPlace_left x z hx, tensorPlace_left x z hx]
      obtain ⟨q, hq⟩ := (F₁.trans L).surjective ((P.sphereChart Y Y').toHomeomorph x).1
      rw [← hq, (F₁.trans L).symm_apply_apply]
      have hm : (F₁.trans L) q ∈ Icc (0 : Fin 3 → ℝ) ![3, 3, 1] :=
        hq ▸ (P.sphereChart_mem Y Y' x).2.1
      have hr : 3 / 2 ≤ (q + Pi.single 1 2 : Fin 3 → ℝ) 1 := by
        simp; linarith [(hn₁.frame.mem_Ioo hm 1).1]
      have hq1 : (0 : ℝ) ≤ (F₁.trans L) q 1 := hm.1 1
      funext i
      fin_cases i
      · simpa using (up _ hr).1
      · have := (up _ hr).2.2 (by rw [add_sub_cancel_right]; norm_num; exact hq1)
        simpa using this
      · have := z₁ (q + Pi.single 1 2)
        rw [add_sub_cancel_right] at this
        simpa using this
    · rw [tensorPlace_right x z hx, tensorPlace_right x z hx]
      obtain ⟨q, hq⟩ := (F₂.trans L).surjective ((P.sphereChart V V').toHomeomorph x).1
      rw [← hq, (F₂.trans L).symm_apply_apply]
      have hm : (F₂.trans L) q ∈ Icc (0 : Fin 3 → ℝ) ![3, 3, 1] :=
        hq ▸ (P.sphereChart_mem V V' x).2.1
      have h1 : (F₂.trans L) q 1 ≤ 1 := by
        rw [hq]; exact (((P.sphereChart V V').toHomeomorph x).2.1 1).2
      have hr : q 1 ≤ 3 / 2 := by linarith [(hn₂.frame.mem_Ioo hm 1).2]
      funext i
      fin_cases i
      · exact (down q hr).1
      · exact (down q hr).2.2 (h1.trans (by norm_num))
      · exact z₂ q
  exact ⟨_, (congrArg (IsFrameNormal _ _ _ _ _ _ _ _) eπ).mp hmap⟩

include hglyph in
/-- A strip on the left respects horizontal composition. -/
theorem Presentation.hcomp_leftStrip (f : SurfaceWord A.data a b)
    {g g' g'' : SurfaceWord A.data b c} (Y Y' : StepSequence G g g') (V V' : StepSequence G g' g'')
    (e : P.sphere (StepSequence.box (.nil (f := f)) (Y.comp V))
        (StepSequence.box (.nil (f := f)) (Y'.comp V')) =
      P.sphere ((StepSequence.box (.nil (f := f)) Y).comp (StepSequence.box (.nil (f := f)) V))
        ((StepSequence.box (.nil (f := f)) Y').comp (StepSequence.box (.nil (f := f)) V'))) :
    (P.hcomp Y Y' V V').toHom ≫ ((λ_ _).inv ≫
        ((P.idBall (.nil : StepSequence G f f)).toHom ▷ P.sphere (Y.comp V) (Y'.comp V')) ≫
          (P.box (.nil (f := f)) (.nil (f := f)) (Y.comp V) (Y'.comp V')).toHom) ≫ eqToHom e =
      (((λ_ _).inv ≫ ((P.idBall (.nil : StepSequence G f f)).toHom ▷ P.sphere Y Y') ≫
            (P.box (.nil (f := f)) (.nil (f := f)) Y Y').toHom) ⊗ₘ
          ((λ_ _).inv ≫ ((P.idBall (.nil : StepSequence G f f)).toHom ▷ P.sphere V V') ≫
            (P.box (.nil (f := f)) (.nil (f := f)) V V').toHom)) ≫
        (P.hcomp (StepSequence.box (.nil (f := f)) Y) (StepSequence.box (.nil (f := f)) Y')
          (StepSequence.box (.nil (f := f)) V) (StepSequence.box (.nil (f := f)) V')).toHom := by
  refine (P.isFramedNormal_hcomp_leftStrip hglyph f Y Y' V V' e).unique_of_eqOn
    (P.isFramedNormal_leftStrips hglyph f Y Y' V V')
    (laneCells_columns_boxClamp' (diagramCell_clamp glyph _) (sphereCell_clamp glyph V V')
      (sphereCell_clamp glyph Y Y'))
    (laneCells_columns_boxClamp' (diagramCell_clamp glyph _)
      (heightSwitch_diagramCell_clamp glyph V V') (heightSwitch_diagramCell_clamp glyph Y Y'))
    (fun r hr => ?_) (fun z => ?_) fun r hr => ?_
  · simp only [lanePart, mem_ofPred_eq, mem_univ, and_true, not_or, not_and] at hr
    obtain ⟨p₀, p₁⟩ := mem_Icc_of_notMem_columns (hr.2 (not_le.1 hr.1))
    refine ⟨p₀, fun i => ?_⟩
    have := p₁ i
    fin_cases i <;> simp at this ⊢ <;> linarith
  · rcases exists_tensor_point _ _ z with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [tensorPlace_left x z hx]
      refine ⟨fun i => ?_, fun i => ?_⟩ <;>
        (have := ((P.sphereChart Y Y').toHomeomorph x).2.1 i
         fin_cases i <;> simp at this ⊢ <;> linarith)
    · rw [tensorPlace_right x z hx]
      refine ⟨fun i => ?_, fun i => ?_⟩ <;>
        (have := ((P.sphereChart V V').toHomeomorph x).2.1 i
         fin_cases i <;> simp at this ⊢ <;> linarith)
  · rcases hr with ⟨k, -⟩ | ⟨k, ⟨l, hp⟩ | ⟨l, hp⟩⟩
    · simp only [laneCells, if_pos k]
    · simp only [laneCells, besideMark, if_neg (not_le.2 k), if_pos l]
      exact heightSwitch_diagramCell_outside glyph Y Y' hp
    · simp only [laneCells, besideMark, if_neg (not_le.2 k), if_neg (not_le.2 l)]
      exact heightSwitch_diagramCell_outside glyph V V' hp

end DefectTQFT

end
