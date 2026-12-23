/-
Product strips with the empty word.
-/
import Canon.Lemmas.DefectTQFT.Gray.Lanes.Strips
import Canon.Lemmas.DefectTQFT.Gray.Frame.Cast
import Canon.Lemmas.DefectTQFT.Gray.SequenceLaws

/-!
# Product strips with the empty word are identities

A strip of the empty word is one bulk, which its neighbouring lane already shows beyond its cell.
So both strips are the cell of the sphere.

## Main results

* `DefectTQFT.Presentation.leftStrip_id₁`, `DefectTQFT.Presentation.rightStrip_id₁`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f g : SurfaceWord A.data a b}

/-- The switch is a bulk before and after the unit interval. -/
theorem heightSwitch_diagramCell_ends (X X' : StepSequence G f g) {r : Fin 3 → ℝ} :
    (r 0 ≤ 0 →
        heightSwitch (1 / 2) (diagramCell glyph X) (diagramCell glyph X') r = .bulk b) ∧
      (1 ≤ r 0 →
        heightSwitch (1 / 2) (diagramCell glyph X) (diagramCell glyph X') r = .bulk a) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    rw [heightSwitch_diagramCell_outside glyph X X' ⟨0, by simp [h]⟩]
  exacts [sphereMark_behind glyph X X' h, sphereMark_front glyph X X' h]

/-- The diagram of the empty word is its bulk. -/
theorem diagramCell_id (d : D.Label 3) (r : Fin 3 → ℝ) :
    diagramCell glyph (.nil : StepSequence G (SurfaceWord.id (D := A.data) d) _) r =
      .bulk d := by
  rfl

variable (P : Presentation glyph) (hglyph : glyph.IsLineOrTurn)

include hglyph in
/-- The product strip of the empty word on the left is the identity. -/
theorem Presentation.leftStrip_id₁ (X Y : StepSequence G f g)
    (e : P.sphere (StepSequence.box (.nil (f := (SurfaceWord.id (D := A.data) a))) X)
      (StepSequence.box (.nil (f := (SurfaceWord.id (D := A.data) a))) Y) =
        P.sphere X Y) :
    ((λ_ _).inv ≫
      ((P.idBall (.nil (f := (SurfaceWord.id (D := A.data) a)))).toHom ▷ P.sphere X Y) ≫
      (P.box (.nil (f := (SurfaceWord.id (D := A.data) a))) .nil X Y).toHom) ≫
        eqToHom e = 𝟙 _ := by
  obtain ⟨B, hB⟩ := exists_isBlockBands
  obtain ⟨V, S, h⟩ := exists_isBoxChart glyph hB
    (.nil (f := (SurfaceWord.id (D := A.data) a))) X
  obtain ⟨V', S', h'⟩ := exists_isBoxChart glyph hB
    (.nil (f := (SurfaceWord.id (D := A.data) a))) Y
  obtain ⟨k₁, hk₁, hk₁', H₁⟩ := h.exists_leftStrip glyph hglyph P _ hB h'
  obtain ⟨k₂, hk₂, -, H₂⟩ := exists_isFrameNormal_id glyph hglyph X Y
  set t := min k₁ k₂
  have ht0 : 0 < t := lt_min hk₁ hk₂
  have ht8 : t ≤ 1 / 8 := (min_le_left _ _).trans hk₁'
  obtain ⟨σ, hσA, hσ⟩ := exists_stretch (c := t) (by linarith)
  obtain ⟨L, hLA, hL⟩ := exists_laneMap ht0.le ht8
  obtain ⟨F, -, -, -, -, hn⟩ := H₁ t ht0 (min_le_left _ _) σ hσA hσ L hLA hL
  have hF : IsCellFrame ((F.trans L).trans (Homeomorph.refl _)) 0 1 := hn.frame.trans_planes
    (.of_axisBox ⟨IsPiecewiseAffine.id, IsPiecewiseAffine.id, fun _ => id, fun _ => strictMono_id,
      fun _ _ => rfl⟩)
    (fun r i hr => ⟨rfl, hr⟩)
    (fun r i hr => ⟨rfl, lt_of_le_of_lt (by fin_cases i <;> norm_num) hr⟩)
    fun i => zero_lt_one
  have hm := hn.map hF
    (G' := heightSwitch (1 / 2) (diagramCell glyph X) (diagramCell glyph Y)) (R' := offCube)
    (fun r => by
      simp only [laneCells, Homeomorph.refl_apply, id_eq]
      split_ifs with hr
      · rw [diagramCell_id, (heightSwitch_diagramCell_ends X Y).2 (by linarith)]
      · rfl)
    fun r => by
      simp only [lanePart, mem_univ, and_true, mem_ofPred_eq, Homeomorph.refl_apply, id_eq]
      exact ⟨fun hr => (le_or_gt (3 / 2) (r 0)).imp id fun h' => ⟨h', hr⟩,
        fun hr => hr.elim (fun h' => ⟨0, .inr (by linarith)⟩) fun h' => h'.2⟩
  exact IsFramedNormal.unique ⟨_, hm.comp_eqToHom P rfl rfl (StepSequence.id_box X)
      (StepSequence.id_box Y) e⟩ ⟨σ, H₂ t ht0 (min_le_right _ _) σ hσA hσ (P.sphereChart X Y)⟩
    (heightSwitch_diagramCell_clamp glyph X Y)
    (fun r hr => ⟨fun i => (notMem_offCube.1 hr i).1.le, fun i => (notMem_offCube.1 hr i).2.le⟩)
    fun x => ⟨fun i => (((P.sphereChart X Y).toHomeomorph x).2.1 i).1,
      fun i => (((P.sphereChart X Y).toHomeomorph x).2.1 i).2⟩

include hglyph in
/-- The product strip of the empty word on the right is the identity. -/
theorem Presentation.rightStrip_id₁ (X Y : StepSequence G f g)
    (e : P.sphere (X.box (.nil (f := (SurfaceWord.id (D := A.data) b))))
      (Y.box (.nil (f := (SurfaceWord.id (D := A.data) b)))) = P.sphere X Y) :
    ((ρ_ _).inv ≫
      (P.sphere X Y ◁ (P.idBall (.nil (f := (SurfaceWord.id (D := A.data) b)))).toHom) ≫
      (P.box X Y (.nil (f := (SurfaceWord.id (D := A.data) b))) .nil).toHom) ≫
        eqToHom e = 𝟙 _ := by
  obtain ⟨B, hB⟩ := exists_isBlockBands
  obtain ⟨V, S, h⟩ := exists_isBoxChart glyph hB X
    (.nil (f := (SurfaceWord.id (D := A.data) b)))
  obtain ⟨V', S', h'⟩ := exists_isBoxChart glyph hB Y
    (.nil (f := (SurfaceWord.id (D := A.data) b)))
  obtain ⟨k₁, hk₁, hk₁', H₁⟩ := h.exists_rightStrip glyph hglyph P _ hB h'
  obtain ⟨k₂, hk₂, -, H₂⟩ := exists_isFrameNormal_id glyph hglyph X Y
  set t := min k₁ k₂
  have ht0 : 0 < t := lt_min hk₁ hk₂
  have ht8 : t ≤ 1 / 8 := (min_le_left _ _).trans hk₁'
  obtain ⟨σ, hσA, hσ⟩ := exists_stretch (c := t) (by linarith)
  obtain ⟨L, hLA, hL⟩ := exists_laneMap ht0.le ht8
  obtain ⟨F, -, -, -, -, hn⟩ := H₁ t ht0 (min_le_left _ _) σ hσA hσ L hLA hL
  obtain ⟨T, T₁, T₂, hT⟩ := exists_axisMap (g := fun i x => x - laneCorner i)
    (fun i => IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const _))
    (fun i x y h => sub_lt_sub_right h _) fun i y => ⟨y + laneCorner i, add_sub_cancel_right y _⟩
  have hT' : ∀ r, T r = r - laneCorner := fun r => funext (hT r)
  have hF : IsCellFrame ((F.trans L).trans T) 0 1 := hn.frame.trans_planes
    (.of_axisBox ⟨T₁, T₂, fun i x => x - laneCorner i, fun i x y h => sub_lt_sub_right h _, hT⟩)
    (fun r i hr => ⟨by simp only [hT], by
      rw [hT]; fin_cases i <;> simp [laneCorner] at hr ⊢ <;> linarith⟩)
    (fun r i hr => ⟨by simp only [hT], by
      rw [hT]; fin_cases i <;> simp [laneCorner] at hr ⊢ <;> linarith⟩)
    fun i => zero_lt_one
  have hm := hn.map hF
    (G' := heightSwitch (1 / 2) (diagramCell glyph X) (diagramCell glyph Y)) (R' := offCube)
    (fun r => by
      simp only [laneCells, hT']
      split_ifs with hr
      · rfl
      · rw [diagramCell_id, (heightSwitch_diagramCell_ends X Y).1 (by
          simp [laneCorner]; linarith)])
    fun r => by
      simp only [lanePart, mem_univ, and_true, mem_ofPred_eq, hT']
      exact ⟨fun hr => (le_or_gt (3 / 2) (r 0)).imp (fun h' => ⟨h', hr⟩) id,
        fun hr => hr.elim (fun h' => h'.2) fun h' =>
          ⟨0, .inl (by simp [laneCorner]; linarith)⟩⟩
  simp only [hT', add_sub_cancel_right] at hm
  exact IsFramedNormal.unique ⟨_, hm.comp_eqToHom P (SurfaceWord.comp_id f)
      (SurfaceWord.comp_id g) (StepSequence.box_id X) (StepSequence.box_id Y) e⟩
    ⟨σ, H₂ t ht0 (min_le_right _ _) σ hσA hσ (P.sphereChart X Y)⟩
    (heightSwitch_diagramCell_clamp glyph X Y)
    (fun r hr => ⟨fun i => (notMem_offCube.1 hr i).1.le, fun i => (notMem_offCube.1 hr i).2.le⟩)
    fun x => ⟨fun i => (((P.sphereChart X Y).toHomeomorph x).2.1 i).1,
      fun i => (((P.sphereChart X Y).toHomeomorph x).2.1 i).2⟩

end DefectTQFT

end
