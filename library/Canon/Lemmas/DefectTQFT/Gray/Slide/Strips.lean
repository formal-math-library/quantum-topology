import Canon.Lemmas.DefectTQFT.Gray.Bend.ClosedBalls
import Canon.Lemmas.DefectTQFT.Gray.Frame.GridAtoms
import Canon.Lemmas.DefectTQFT.Gray.Frame.Renaming
import Canon.Lemmas.DefectTQFT.Gray.Horizontal.IdBall
import Canon.Lemmas.DefectTQFT.Gray.Presented

/-!
# The two strips of the mate

A sphere between product strips on its two sides is in framed normal form in three cells side by
side: the two diagrams of the strips, and between them the two diagrams of the sphere switched at
half height.

## Main results

* `DefectTQFT.stripsMark`, `DefectTQFT.DualPresentation.isFramedNormal_strips`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f₀ f g g₁ : SurfaceWord A.data a b}

/-- Outside the open cube the sphere of a diagram with itself is the diagram. -/
theorem sphereCell_self_of_mem (X : StepSequence G f g) {r : Fin 3 → ℝ} (hr : r ∈ offCube) :
    sphereCell glyph X X r = diagramCell glyph X r := by
  rw [← heightSwitch_diagramCell_outside glyph X X hr, heightSwitch_self]

/-- The two diagrams of a sphere switched at half height between the diagrams of two strips. -/
def stripsMark (L : StepSequence G f₀ f) (X Y : StepSequence G f g) (R : StepSequence G g g₁) :
    (Fin 3 → ℝ) → Mark D.Label :=
  besideMark 1 0 (diagramCell glyph R) (besideMark 1 0
    (heightSwitch (1 / 2) (diagramCell glyph X) (diagramCell glyph Y)) (diagramCell glyph L))

/-- The switched cells of two diagrams are cell data around the sphere. -/
theorem isCellData_switch {Z : Type*} (X Y : StepSequence G f g) {π : Z → Fin 3 → ℝ}
    (hπ : ∀ z, π z ∈ cubeBoundary) :
    IsCellData ![1, 2 * ((0 : ℕ) : ℝ) + 1, 1]
      (heightSwitch (1 / 2) (diagramCell glyph X) (diagramCell glyph Y)) offCube π := by
  have e : (![1, 2 * ((0 : ℕ) : ℝ) + 1, 1] : Fin 3 → ℝ) = 1 := by
    funext i; fin_cases i <;> simp
  obtain ⟨-, h₂, h₃⟩ := isCellData_sphereCell glyph X Y hπ
  rw [e] at h₂ h₃ ⊢
  exact ⟨heightSwitch_diagramCell_clamp glyph X Y, h₂, h₃⟩

/-- The part of the strips off the sphere. -/
theorem besidePart_strips :
    besidePart 1 0 univ (besidePart 1 0 offCube univ) =
      {r : Fin 3 → ℝ | r - Pi.single 1 2 ∈ offCube} := by
  ext r
  simp only [besidePart, mem_ofPred_eq, Nat.cast_zero, mul_zero, zero_add, mem_univ, and_true]
  constructor
  · rintro (⟨-, h | ⟨-, h⟩⟩ | h)
    · exact ⟨1, .inr (by simp at h ⊢; linarith)⟩
    · exact h
    · exact ⟨1, .inl (by simp; linarith)⟩
  · intro h
    by_cases h1 : 3 / 2 ≤ r 1
    · refine .inl ⟨h1, ?_⟩
      by_cases h2 : 3 / 2 ≤ (r - Pi.single 1 2 : Fin 3 → ℝ) 1
      · exact .inl h2
      · exact .inr ⟨not_le.1 h2, h⟩
    · exact .inr (not_le.1 h1)

namespace DualPresentation

variable (P : DualPresentation A) {η : ℝ} {L : FoldedSequence f₀ f} {X Y : FoldedSequence f g}
  {R : FoldedSequence g g₁}

/-- A sphere between two product strips is in framed normal form in three cells side by side. -/
theorem isFramedNormal_strips (hη₀ : 0 < η) (hη : η ≤ 1 / 4)
    (hL : StepSequence.HasMargin FoldedLabel.glyph η L)
    (hX : StepSequence.HasMargin FoldedLabel.glyph η X)
    (hY : StepSequence.HasMargin FoldedLabel.glyph η Y)
    (hR : StepSequence.HasMargin FoldedLabel.glyph η R)
    (hLX : StepSequence.HasMargin FoldedLabel.glyph η (StepSequence.comp L X))
    (hLY : StepSequence.HasMargin FoldedLabel.glyph η (StepSequence.comp L Y)) :
    IsFramedNormal
      ((ρ_ (P.sphere X Y)).inv ≫ (((λ_ (P.sphere X Y)).inv ≫
          ((P.idBall L).toHom ⊗ₘ 𝟙 (P.sphere X Y)) ≫ (P.hcomp L L X Y).toHom) ⊗ₘ
        (P.idBall R).toHom) ≫
        (P.hcomp (StepSequence.comp L X) (StepSequence.comp L Y) R R).toHom)
      (fun x => ((P.sphereChart (StepSequence.comp (StepSequence.comp L X) R)
        (StepSequence.comp (StepSequence.comp L Y) R)).toHomeomorph x).1)
      (sphereMark FoldedLabel.glyph (StepSequence.comp (StepSequence.comp L X) R)
        (StepSequence.comp (StepSequence.comp L Y) R))
      0 ![1, 5, 1] (stripsMark FoldedLabel.glyph L X Y R) {r | r - Pi.single 1 2 ∈ offCube}
      (fun x => ((P.sphereChart X Y).toHomeomorph x).1 + Pi.single 1 2) ∧
    IsCellData ![1, 5, 1] (stripsMark FoldedLabel.glyph L X Y R) {r | r - Pi.single 1 2 ∈ offCube}
      (fun x => ((P.sphereChart X Y).toHomeomorph x).1 + Pi.single 1 2) := by
  set glyph : Glyph A FoldedLabel := FoldedLabel.glyph
  have hglyph : glyph.IsLineOrTurn := FoldedLabel.isLineOrTurn_glyph
  have ha := isLineCoord_cellCoord hη₀ hη
  have ha' : cellCoord η (-1 / 2) < 0 :=
    (strictMono_cellCoord η (by norm_num : (-1 / 2 : ℝ) < 0)).trans ha.zero_lt
  obtain ⟨F₀, -, hF₀⟩ := exists_gridFrame one_pos one_pos ha (isColumnTime_cellCoord hη₀ hη) ha
  let p : (DefectObj.empty D).complex.Space → Fin 3 → ℝ := fun _ => 0
  obtain ⟨τ, hτ, bottom, top, hτz, -, y₀, hy₀, hτy⟩ :=
    StepSequence.exists_hcompTime glyph L L X Y
  obtain ⟨F₁, hF₁, hF₁q⟩ := exists_gridFrame one_pos one_pos ha hτ ha
  have hg := isFrameNormal_hcomp_of_time glyph hglyph P.toPresentation hη₀ hη hL hL hX hY hτ
    bottom top hτz hy₀ hτy hF₁q
  have hfill := (IsFrameNormal.fill_columns
    (isTame_sphereMark glyph hglyph L L) (isRegularPicture_sphereMark glyph hglyph L L).steady
    (isTame_sphereMark glyph hglyph X Y) (isRegularPicture_sphereMark glyph hglyph X Y).steady
    one_pos one_pos ha ha ha' ha' (isColumnTime_cellCoord hη₀ hη) (isColumnTime_cellCoord hη₀ hη)
    hF₀ hF₀ hg (fun r _ => rfl)
    (isFrameNormal_idBall_grid hglyph hη₀ hη hL (P.idBall_isBall L) hF₀ p)
    (isCellData_diagramCell (glyph := glyph) L p)
    (isFrameNormal_id_grid hglyph hη₀ hη hX hY (P.sphereChart X Y) hF₀)
    (isCellData_sphereCell glyph X Y
      fun x => ((P.sphereChart X Y).toHomeomorph x).2)).leftUnitor_inv
  have e3 : (![1, 2 * (((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) + 1) + 1, 1] : Fin 3 → ℝ) = ![1, 3, 1] := by
    norm_num
  have e3' : (![1, 2 * ((1 : ℕ) : ℝ) + 1, 1] : Fin 3 → ℝ) = ![1, 3, 1] := by norm_num
  rw [e3] at hfill
  rw [e3'] at hF₁
  have hsphere : ∀ z, ((P.sphereChart X Y).toHomeomorph z).1 ∈ cubeBoundary :=
    fun z => ((P.sphereChart X Y).toHomeomorph z).2
  have data : ∀ {H : (Fin 3 → ℝ) → Mark D.Label},
      IsCellData ![1, 2 * ((0 : ℕ) : ℝ) + 1, 1] H offCube
        (fun z => ((P.sphereChart X Y).toHomeomorph z).1) →
      IsCellData ![1, 3, 1] (besideMark 1 0 H (diagramCell glyph L)) (besidePart 1 0 offCube univ)
        fun z => ((P.sphereChart X Y).toHomeomorph z).1 := fun {H} hH => by
    have d := (isCellData_diagramCell (glyph := glyph) L p).beside hH
      (i := 1) (n := 0) (m := 0) (hi := ![1, 3, 1])
      (by simp) (by simp) (by norm_num) (fun j hj => by fin_cases j <;> simp at hj ⊢)
      (fun j hj => by fin_cases j <;> simp at hj ⊢)
    refine ⟨d.cell, d.part, fun z => ⟨fun i => ((hsphere z).1 i).1, fun i => ?_⟩⟩
    have := ((hsphere z).1 i).2
    fin_cases i <;> simp at this ⊢ <;> linarith
  have dS := data (isCellData_sphereCell glyph X Y hsphere)
  have dW := data (isCellData_switch glyph X Y hsphere)
  -- off the cube both pictures are the same
  set Γ := besideMark 1 0 (heightSwitch (1 / 2) (diagramCell glyph X) (diagramCell glyph Y))
    (diagramCell glyph L) with hΓ
  have hoff : EqOn Γ (besideMark 1 0 (sphereCell glyph X Y) (diagramCell glyph L))
      (besidePart 1 0 offCube univ) := by
    rintro r (⟨h, -⟩ | ⟨h, hr⟩)
    · simp only [hΓ, besideMark, if_pos h]
    · simp only [hΓ, besideMark, if_neg (not_le.2 h)]
      exact heightSwitch_diagramCell_outside glyph X Y hr
  obtain ⟨δ', hδ', hδ₈, -, hbd'⟩ :=
    exists_flat_hcompCells glyph hη₀ hη hL hL hX hY hτ bottom top hτz hy₀ hτy hF₁q
  have hbd : EqOn (fun q => Γ (F₁ q)) (sphereMark glyph (L.comp X) (L.comp Y)) cubeBoundary := by
    intro q hq
    refine Eq.trans ?_ (hbd' hq)
    have hout : F₁ q ∉ {r : Fin 3 → ℝ | ∀ i, r i ∈ Ioo (0 : ℝ) (![1, 3, 1] i)} := fun h => by
      obtain ⟨i, hi⟩ := hq.2
      have := h i
      rcases hi with hi | hi
      · rw [hF₁.apply_zero q i hi] at this
        exact lt_asymm this.1 (hF₁.zero_lt i)
      · rw [hF₁.apply_one q i hi] at this
        exact lt_asymm this.2 (hF₁.lt_one i)
    obtain ⟨i, hi⟩ : ∃ i, F₁ q i ≤ 0 ∨ ![1, 3, 1] i ≤ F₁ q i := by
      by_contra hn
      simp only [not_exists, not_or, not_le] at hn
      exact hout fun i => ⟨(hn i).1, (hn i).2⟩
    show Γ (F₁ q) = besideMark 1 0 (sphereCell glyph X Y) (sphereCell glyph L L) (F₁ q)
    simp only [hΓ, besideMark, Nat.cast_zero, mul_zero, zero_add]
    by_cases h : 3 / 2 ≤ F₁ q 1
    · rw [if_pos h, if_pos h]
      refine (sphereCell_self_of_mem glyph L ⟨i, ?_⟩).symm
      fin_cases i <;> simp at hi ⊢ <;> grind
    · rw [if_neg h, if_neg h]
      refine heightSwitch_diagramCell_outside glyph X Y ⟨i, ?_⟩
      fin_cases i <;> simp at hi ⊢ <;> grind
  obtain ⟨ε, hε, hε'⟩ : ∃ ε, 0 < ε ∧ ε ≤ min (η / 6) (min (y₀ / 2) (1 / 8)) :=
    ⟨_, lt_min (by linarith) (lt_min (by linarith) (by norm_num)), le_rfl⟩
  simp only [le_min_iff] at hε'
  obtain ⟨ε₁, ε₂, ε₃⟩ := hε'
  have hflat : IsFlat ε fun q => Γ (F₁ q) := by
    simp only [hF₁q]
    refine isFlat_gridPoint (A := 1) (C := 1) (n := 1) (by rw [e3']; exact dW.cell) (by linarith)
      ha.mono (cellCoord_nonpos hη (by linarith)) (one_le_cellCoord hη (by linarith))
      ha.mono (cellCoord_nonpos hη (by linarith)) (one_le_cellCoord hη (by linarith))
      hτ.mono (fun z => ((hτ.mono z).monotone (by linarith : 2 * ε ≤ y₀)).trans (hτy z).1)
      (fun z => le_trans (by norm_num; exact (hτy z).2)
        ((hτ.mono z).monotone (by linarith : 1 - y₀ ≤ 1 - 2 * ε)))
      fun y z z' hz => hτz y z z' (hz.imp (fun h => ⟨by linarith, by linarith⟩)
        fun h => ⟨by linarith, by linarith⟩)
  have h₁ := hfill.reframe hF₁ dS.cell dS.part dS.place hoff hε (by linarith)
    (isSphereDiagram_of_eqOn glyph hglyph hflat hbd) hbd
  -- beside the strip on the right
  obtain ⟨-, F₂, -, -, -, -, hg'⟩ :=
    exists_isFrameNormal_hcomp glyph hglyph P.toPresentation hη₀ hη hLX hLY hR hR
  rw [← e3'] at h₁ dW
  have key := IsFrameNormal.fill_columns
    (isTame_sphereMark glyph hglyph (L.comp X) (L.comp Y))
    (isRegularPicture_sphereMark glyph hglyph (L.comp X) (L.comp Y)).steady
    (isTame_sphereMark glyph hglyph R R) (isRegularPicture_sphereMark glyph hglyph R R).steady
    one_pos one_pos ha ha ha' ha' hτ (isColumnTime_cellCoord hη₀ hη) hF₁q hF₀ hg'
    (fun r _ => rfl) h₁ dW
    (isFrameNormal_idBall_grid hglyph hη₀ hη hR (P.idBall_isBall R) hF₀ p)
    (isCellData_diagramCell (glyph := glyph) R p)
  have e5 : (![1, 2 * (((0 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) + 1, 1] : Fin 3 → ℝ) = ![1, 5, 1] := by
    norm_num
  have eπ : (fun x => ((P.sphereChart X Y).toHomeomorph x).1 +
      Pi.single 1 (2 * ((0 : ℕ) : ℝ) + 2)) =
      fun x => ((P.sphereChart X Y).toHomeomorph x).1 + Pi.single 1 2 := by norm_num
  rw [e5, besidePart_strips, eπ] at key
  refine ⟨let ⟨F, hF⟩ := key; ⟨F, hF.rightUnitor_inv⟩, ?_⟩
  have d := dW.beside (isCellData_diagramCell (glyph := glyph) R p)
    (i := 1) (n := 0) (m := 1) (hi := ![1, 5, 1])
    (by simp) (by simp) (by norm_num) (fun j hj => by fin_cases j <;> simp at hj ⊢)
    (fun j hj => by fin_cases j <;> simp at hj ⊢)
  refine ⟨d.cell, besidePart_strips ▸ d.part, fun z => ⟨fun i => ?_, fun i => ?_⟩⟩
  · have := ((hsphere z).1 i).1
    fin_cases i <;> simp at this ⊢ <;> linarith
  · have := ((hsphere z).1 i).2
    fin_cases i <;> simp at this ⊢ <;> linarith

end DualPresentation

end DefectTQFT

end
