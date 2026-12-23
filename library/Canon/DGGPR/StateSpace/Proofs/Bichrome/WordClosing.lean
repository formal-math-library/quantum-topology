import Canon.DGGPR.StateSpace.Proofs.Bichrome.WordFigure
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.Test
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.Values
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# The closings of words

Any expression in elementary graphs from a row to the linking feet closes up outside the
handlebody.  Its figure is that of the expression on straight ribbons with one loop for each hole,
and it sees the fillings through the trace of their coupons against the value of the expression.

## Main results

* `FieldTheoryResults.DGGPR.exists_wordLinkDiagram`: the drawing of a word in a closing.
* `FieldTheoryResults.DGGPR.exists_upperWordDiagram`: the upper half of the closing and its value.
* `FieldTheoryResults.DGGPR.exists_wordClosing`: **the closings of words**.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TensorCat Canon Canon.SpinTQFT
  DGGPR DGGPR.Spanning DGGPR.StateSpace DGGPR.Universal
open LatticeConjectures.Skein LatticeConjectures.Skein.LabelledLanes
open DefectTQFT.HandlebodyModel (segFigure Foot footColour linkRow linkLegs nestedPairing layerMap
  holeRow labels_linkRow_mem slideLanes linkLanesValue capHoleValue capArchValue)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

/-! ### Off the handlebody -/

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {g : ℕ} {s : Shrink} {δ : ℝ} (X Y : ℕ → C)

/-- The linking feet on a word are off the handlebody. -/
theorem isClear_wordFeet : IsClear g s
    (((wordFeet g (footColour X Y)).map (layerMap (3 / 4) (1 / 4))).map (layerMap 0 (1 / 4)) ⊔
      feetPart g X Y (linkSlide g X Y)) := by
  have h := pointsSatisfy_wordFeet (Q := fun p => IsClearAt g s (layerMap 0 (1 / 4) p)) g
    (fun p hx hy hu => isClearAt_of_row hx hy.le (by simp only [layerMap]; linarith [hu.1]))
    (footColour X Y)
  exact pointsSatisfy_sup (pointsSatisfy_map h.1 h.2) (isClear_feetPart X Y)

/-- **A thin word in a closing is off the handlebody.** -/
theorem isClear_word (hδ : ∀ p ∈ wordCube, wordPlace g δ p ∈ cofillingNhd g s)
    {R : FreeMonoidalCategory (C × Bool)}
    (E : RibbonDiagramB C R (labelRow (footColour X Y) (linkRow (g + 1)))) :
    IsClear g s ((wordLayer g (footColour X Y) E δ).map (layerMap 0 (1 / 4)) ⊔
      feetPart g X Y (linkSlide g X Y)) := by
  have h := pointsSatisfy_wordLayer (Q := fun p => IsClearAt g s (layerMap 0 (1 / 4) p)) g X Y
    (fun p hx hy hu => isClearAt_of_row hx hy.le (by simp only [layerMap]; linarith [hu.1]))
    (δ := δ) (fun p hp hu => by
      have h0 : -(1 / 8) < (layerMap 0 (1 / 4) (layerPlace g δ p)).2.2 := by
        simp only [layerMap, layerPlace, slabPlace]
        linarith [hu.1]
      refine ⟨h0, ?_⟩
      rw [← cofillingFrame_squeeze h0, squeeze_layerPlace]
      exact (hδ p ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩, hu⟩).2) E
  exact pointsSatisfy_sup (pointsSatisfy_map h.1 h.2) (isClear_feetPart X Y)

/-- The part of a closing outside the handlebody in the open cube. -/
theorem sep_openCube_closing {R R' : FreeMonoidalCategory (C × Bool)} (E : RibbonDiagramB C R R')
    (hδ : ∀ p ∈ wordCube, wordPlace g δ p ∈ cofillingNhd g s) {L : Figure C}
    (hL : ∀ z ∈ L.1, z.1 ∈ openCube) :
    (({z ∈ ((rowLines g R 0 (9 / 16) ⊔ E.figure.map (wordPlace g δ)) ⊔ L).1 | z.1 ∈ openCube},
        ((rowLines g R 0 (9 / 16) ⊔ E.figure.map (wordPlace g δ)) ⊔ L).2) : Figure C) =
      ({z ∈ (rowLines g R 0 (9 / 16) ⊔ E.figure.map (wordPlace g δ)).1 | 0 < z.1.2.2},
        (E.figure.map (wordPlace g δ)).2) ⊔ L := by
  have hE := pointsSatisfy_figure E
  have hmem : ∀ z ∈ (E.figure.map (wordPlace g δ)).1, z.1 ∈ openCube := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := hE.1 z hz
    exact (hδ z.1 ⟨⟨h1.1.1.le, h1.1.2.le⟩, ⟨h1.2.1.le, h1.2.2.le⟩, h2⟩).1
  have hrow : ∀ z ∈ (rowLines g R 0 (9 / 16)).1, 0 < z.1.2.2 → z.1 ∈ openCube := by
    intro z hz h0
    simp only [rowLines, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
    obtain ⟨i, t, ht, a, -, b, -, c, rfl⟩ := hz
    obtain ⟨h1, h2⟩ := DGGPR.StateSpace.Handlebody.rowPlace_mem (RibbonDiagramB.ends R).length i
    obtain ⟨h3, h4⟩ := DefectTQFT.HandlebodyModel.half_lt_cubePlace g
      (q := DGGPR.StateSpace.Handlebody.rowPlace _ i) (by linarith)
      (by linarith [g.cast_nonneg (α := ℝ)])
    exact ⟨⟨⟨by norm_num, by norm_num⟩, lt_trans (by norm_num) h3, h4⟩, h0, by
      linarith [ht.2]⟩
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · constructor
    · rintro ⟨hz | hz, h⟩
      · exact Or.inl ⟨hz, h.2.1⟩
      · exact Or.inr hz
    · rintro (⟨hz | hz, h⟩ | hz)
      · exact ⟨Or.inl (Or.inl hz), hrow z hz h⟩
      · exact ⟨Or.inl (Or.inr hz), hmem z hz⟩
      · exact ⟨Or.inr hz, hL z hz⟩
  · have : (rowLines g R 0 (9 / 16)).2 = ∅ := by simp [rowLines, Prod.snd_iSup, segFigure]
    simp only [Prod.snd_sup, this]
    exact congrArg (· ∪ L.2) (empty_union _)

end

/-! ### The drawings -/

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {g : ℕ} {δ : ℝ} {R : FreeMonoidalCategory (C × Bool)}

/-- The drawing of a word in a closing outside the handlebody. -/
theorem exists_wordLinkDiagram (hθ : IsRibbon θ) (Y : ℕ → C)
    (E : RibbonDiagramB C R (labelRow (footColour Y Y) (linkRow (g + 1))))
    (hE : ∀ j : Fin (RibbonDiagramB.ends R).length,
      16 / 5 * RibbonDiagramB.rowY R j - 5 / 2 = DGGPR.StateSpace.Handlebody.rowPlace _ j)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ Γ : Diagram (rowLevel g R (footColour Y Y)) (Boundary.empty : Boundary C),
      Γ.figure = rowLines g R 0 (1 / 2) ⊔
        ((wordLayer g (footColour Y Y) E δ).map (layerMap 0 (1 / 4)) ⊔
          feetPart g Y Y (linkSlide g Y Y)).map (squeeze true) := by
  have hsl := @DefectTQFT.HandlebodyModel.boundary_slideLanes g C (footColour Y Y)
    (labels (linkRow (g + 1))) (fun _ h => (labels_linkRow_mem.1 h).2)
    (DefectTQFT.HandlebodyModel.nodup_linkRow g)
  obtain ⟨L, hL⟩ := MovingPoints.exists_diagram (labelTracks (footColour Y Y)
      (slideLanes (g := g) (l := labels (linkRow (g + 1))) (fun _ h => (labels_linkRow_mem.1 h).2)
        (DefectTQFT.HandlebodyModel.nodup_linkRow g))
      (labels (linkRow (g + 1))).get) _ _ rfl rfl
  obtain ⟨D, hD, -⟩ := exists_wordDiagram g Y Y hθ E hE hδ hδ'
    (DefectTQFT.HandlebodyModel.isCentred_of_pts (hsl false)) (hsl false)
  obtain ⟨Γ, hΓ⟩ := exists_linkDiagramOver g R Y Y hθ (hsl false) (hsl true) D L
  exact ⟨Γ, hΓ.trans (congrArg (fun F => rowLines g R 0 (1 / 2) ⊔ Figure.map (squeeze true) F)
    (congrArg₂ (fun A B => Figure.map (layerMap 0 (1 / 4)) A ⊔ feetPart g Y Y B) hD hL))⟩

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The word does not see the colours of the loops round the holes. -/
theorem exists_recoloured (X Y : ℕ → C)
    (E : RibbonDiagramB C R (labelRow (footColour Y Y) (linkRow (g + 1)))) :
    ∃ E' : RibbonDiagramB C R (labelRow (footColour X Y) (linkRow (g + 1))),
      wordLayer g (footColour X Y) E' δ = wordLayer g (footColour Y Y) E δ ∧
      RibbonDiagramB.eval θ E' = RibbonDiagramB.eval θ E ≫
        eqToHom (congrArg RibbonDiagramB.obj (labelRow_linkRow Y X Y (g + 1))) := by
  have key : ∀ {S T : FreeMonoidalCategory (C × Bool)} (e : S = T) (E : RibbonDiagramB C R S),
      ∃ E' : RibbonDiagramB C R T, E'.figure = E.figure ∧ RibbonDiagramB.eval θ E' =
        RibbonDiagramB.eval θ E ≫ eqToHom (congrArg RibbonDiagramB.obj e) := by
    rintro S _ rfl E
    exact ⟨E, rfl, (Category.comp_id _).symm⟩
  obtain ⟨E', hE', hv⟩ := key (labelRow_linkRow Y X Y (g + 1)) E
  refine ⟨E', ?_, hv⟩
  rw [wordLayer, wordLayer, hE']
  refine congrArg (fun F : Figure C => ((wordLines g R).map (layerMap 0 (1 / 2)) ⊔
    F.map (layerMap (3 / 4) (1 / 4))) ⊔ E.figure.map (layerPlace g δ)) ?_
  rw [wordFeet, wordFeet, slideFigure, slideFigure]
  refine iSup_congr fun x => iSup_congr fun hx => ?_
  obtain ⟨k, j⟩ := x
  rcases (labels_linkRow_mem.1 hx).1 with rfl | rfl <;> rfl

/-- The upper half of a closing with a word, and its value. -/
theorem exists_upperWordDiagram (hθ : IsRibbon θ) (X Y : ℕ → C)
    (E : RibbonDiagramB C R (labelRow (footColour Y Y) (linkRow (g + 1))))
    (hE : ∀ j : Fin (RibbonDiagramB.ends R).length,
      16 / 5 * RibbonDiagramB.rowY R j - 5 / 2 = DGGPR.StateSpace.Handlebody.rowPlace _ j)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ U : Diagram (levelBoundary g R (footColour X Y)) (Boundary.empty : Boundary C),
      U.figure = ((wordLayer g (footColour Y Y) E δ).map (layerMap 0 (1 / 4)) ⊔
        feetPart g Y Y (linkSlide g Y Y)) ⊔ holePart g X Y ∧
      ∀ e, U.presentedVal hθ (isCentred_levelBoundary g R _) Boundary.isCentred_empty =
        (rowComparison _ (R.tensor (labelRow (footColour X Y) (holeRow (g + 1)))) e).hom ≫
          (RibbonDiagramB.eval θ E ≫
              eqToHom (congrArg RibbonDiagramB.obj (labelRow_linkRow Y X Y (g + 1)))) ▷
            labelObj (footColour X Y) (holeRow (g + 1)) ≫
            (linkLanesValue X Y (g + 1) ≫ capHoleValue X Y (g + 1) ≫ capArchValue X Y (g + 1)) ≫
              eqToHom Boundary.evalObj_empty.symm := by
  obtain ⟨E', hE', hv⟩ := exists_recoloured (θ := θ) (δ := δ) X Y E
  obtain ⟨D, hD, hf⟩ := exists_wordLevelDiagram g X Y hθ E' hE hδ hδ'
  obtain ⟨L, hL, hlv⟩ := exists_linkSlideDiagram g X Y hθ
  obtain ⟨U, hU, hval⟩ := exists_upperDiagramOver g R X Y hθ _ D hD hf L hL _ hlv
  exact ⟨U, by rw [hU, hE', linkSlide_eq g Y Y X, feetPart_eq g Y Y X], hv ▸ hval⟩

end

/-! ### The cofillings -/

/-- The loops of the linking feet of the red cycles `0, …, g`. -/
def linkLoops (g j : ℕ) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {z ∈ loopSet g j | j ≤ g}

/-- The loops are off the handlebody, above the words. -/
theorem mem_of_mem_linkLoops {g j : ℕ} (s : Shrink)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hz : z ∈ linkLoops g j) :
    z.1 ∈ cofillingNhd g s ∧ 19 / 32 ≤ z.1.2.2 := by
  obtain ⟨hz, hj⟩ := hz
  obtain ⟨h1, h2⟩ := loopSet_mem hj ⟨z, hz, rfl⟩
  refine ⟨⟨h1, ?_⟩, h2⟩
  let Y : ℕ → FGModuleCat ℚ := fun _ => 𝟙_ _
  obtain ⟨w, hw, e⟩ : (z.1, z.2.1, z.2.2, 𝟙_ (FGModuleCat ℚ)) ∈ ((((wordFeet g (footColour Y Y)).map
      (layerMap (3 / 4) (1 / 4))).map (layerMap 0 (1 / 4)) ⊔
        feetPart g Y Y (linkSlide g Y Y)).map (squeeze true)).1 := by
    rw [map_feet_eq_loops]
    exact ⟨j, hj, hz, rfl⟩
  have h := cofillingFrame_squeeze_notMem ((isClear_wordFeet (g := g) (s := s) Y Y).1 w hw)
  have e' : squeeze true w.1 = z.1 := congrArg Prod.fst e
  rwa [e'] at h

/-- A loop is connected and starts at the ends of its red cycle. -/
theorem isConnected_linkLoops {g j : ℕ} (δ : ℝ) (hj : j ≤ g) :
    _root_.IsConnected (Prod.fst '' linkLoops g j) ∧
      ∀ b, wordPlace g δ (linkSpot g b j) ∈ Prod.fst '' linkLoops g j := by
  obtain ⟨h1, h2⟩ := isConnected_loopSet g j
  have e : linkLoops g j = loopSet g j := by simp [linkLoops, hj]
  rw [e]
  refine ⟨h1, fun b => ?_⟩
  have h3 := h2 (if b then Foot.front else Foot.back) (by cases b <;> simp)
  have e : footAbscissa g (if b then Foot.front else Foot.back, j) =
      1 - (if b then 5 / 8 else 7 / 8) / 2 ^ (g - j) := by cases b <;> simp [footAbscissa]
  rw [e] at h3
  convert h3 using 1
  norm_num [wordPlace, linkSpot]

/-- **The figure of a closing in the open cube**: the word on straight ribbons and the loops. -/
theorem sep_openCube_wordLinkDiagram {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {g : ℕ} {s : Shrink} {δ : ℝ} {R : FreeMonoidalCategory (C × Bool)}
    (hδ : 0 < δ) (hcube : ∀ p ∈ wordCube, wordPlace g δ p ∈ cofillingNhd g s) (Y : ℕ → C)
    (E : RibbonDiagramB C R (labelRow (footColour Y Y) (linkRow (g + 1))))
    (hE : ∀ j : Fin (RibbonDiagramB.ends R).length,
      16 / 5 * RibbonDiagramB.rowY R j - 5 / 2 = DGGPR.StateSpace.Handlebody.rowPlace _ j)
    {Γ : Diagram (rowLevel g R (footColour Y Y)) (Boundary.empty : Boundary C)}
    (hΓ : Γ.figure = rowLines g R 0 (1 / 2) ⊔
      ((wordLayer g (footColour Y Y) E δ).map (layerMap 0 (1 / 4)) ⊔
        feetPart g Y Y (linkSlide g Y Y)).map (squeeze true)) :
    (({z ∈ Γ.figure.1 | z.1 ∈ openCube}, Γ.figure.2) : Figure C) =
      (footedFigure E).map (wordPlace g δ) ⊔
        ({z | ∃ j ≤ g, (z.1, z.2.1, z.2.2.1) ∈ linkLoops g j ∧ z.2.2.2 = Y j}, ∅) := by
  rw [hΓ, closing_figure_eq, map_footedFigure g E hE hδ]
  refine (sep_openCube_closing E hcube ?_).trans
    (congrArg (_ ⊔ ·) (Prod.ext (Set.ext fun z => ?_) rfl))
  · rintro z ⟨j, hj, hz, -⟩
    exact (mem_of_mem_linkLoops s ⟨hz, hj⟩).1.1
  · exact ⟨fun ⟨j, hj, hz, e⟩ => ⟨j, hj, ⟨hz, hj⟩, e⟩, fun ⟨j, hj, hz, e⟩ => ⟨j, hj, hz.1, e⟩⟩

/-! ### The closings -/

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v}
  C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {w : F ⊗ F ⟶ 𝟙_ C}
  {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D dm : k}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k} {Lw : CobordismLaws C}

/-- **The closings of words.** -/
theorem exists_wordClosing (hZ : IsInvariantExtension θ hF Λ t D dm Z)
    (hI : Lyubashenko.IsNonzeroIntegral hF Λ) (hw : IsLeftCoendPairing F i w)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (hD : D ≠ 0) (hdm : dm ≠ 0)
    (g : ℕ) (s : Shrink) :
    ∃ c : k, c ≠ 0 ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      (∀ p ∈ wordCube, wordPlace g δ p ∈ cofillingNhd g s) →
      ∀ (R : FreeMonoidalCategory (C × Bool)) (Y : ℕ → C)
        (E : RibbonDiagramB C R (labelRow (footColour Y Y) (linkRow (g + 1)))),
        (∀ j, 16 / 5 * RibbonDiagramB.rowY R j - 5 / 2 =
          DGGPR.StateSpace.Handlebody.rowPlace (RibbonDiagramB.ends R).length j) →
        ∃ G : CobordismGraph (S := rowSurface g s (RibbonDiagramB.ends R))
            (S' := DecoratedSurface.empty) (Complement.bordism g),
          G.figure = closingImage g s ((footedFigure E).map (wordPlace g δ) ⊔
            ({z | ∃ j ≤ g, (z.1, z.2.1, z.2.2.1) ∈ linkLoops g j ∧ z.2.2.2 = Y j}, ∅)) ∧
          ∀ h : ∃ j, Projective ((RibbonDiagramB.ends R).get j).1,
            ∃ hN : DecoratedCobordism.IsAdmissible
                (⟨Complement.bordism g, G, 0⟩ : DecoratedCobordism
                  (rowSurface g s (RibbonDiagramB.ends R)) DecoratedSurface.empty),
              ∀ (hP : isProjective C ((RibbonDiagramB.obj R)ᘁ : C))
                (b : BraidRep.tensorPow F (g + 1) ⟶ ((RibbonDiagramB.obj R)ᘁ : C)),
                (RibbonDiagramB.eval θ E ≫ linkLegs Y Y (toRightCoendLeg i) (g + 1)) ▷
                    GluingPattern.tensorPow F (g + 1) ≫ nestedPairing w (g + 1) =
                  RibbonDiagramB.obj R ◁ ((powIso F (g + 1)).hom ≫ b) ≫
                    ModifiedTrace.twistedEvaluation θ (RibbonDiagramB.obj R) →
                ∀ (X : ℕ → C)
                  (φ : 𝟙_ C ⟶ rowObj (fillingRow g (RibbonDiagramB.ends R) fun j => X j)),
                  testValue (τ := value hZ.congr)
                      (Cob.homMk (L := Lw) (S := ⟨rowSurface g s (RibbonDiagramB.ends R)⟩)
                        (T := 𝟙_ (Cob Lw)) _ hN)
                      (rowClass Lw (value hZ.congr) g s h (fun j => X j) φ) =
                    c * t ⟨_, hP⟩ (bend (k := k) (RibbonDiagramB.obj R) _
                      (φ ≫ (rowSplit g (RibbonDiagramB.ends R) fun j => X j).hom ≫
                        (rowObjIso R rfl).hom ▷ _) ≫ loopLegs i (g + 1) (fun j => X j) ≫ b) := by
  obtain ⟨c, hc, hN⟩ := exists_testValue_eq_trace_level (g := g) (s := s) (Lw := Lw) hZ hI ht hD hdm
  refine ⟨c, hc, fun {δ} hδ hδ' hcube R Y E hE => ?_⟩
  obtain ⟨Γ, hΓ⟩ := exists_wordLinkDiagram ht.1 Y E hE hδ hδ'
  have hclear := isClear_word Y Y hcube E
  have hsol := notMem_solid_of_linkDiagram g s R Γ hΓ hclear
  have hpts := rowPoints_eq_rowLevel_pts (g := g) R (footColour Y Y)
  refine ⟨(rowCofilling g s (RibbonDiagramB.ends R) hpts Γ hsol).graph,
    (figure_rowCofilling g s _ hpts Γ hsol).trans (congrArg (Figure.image _ _)
      (sep_openCube_wordLinkDiagram hδ hcube Y E hE hΓ)),
    fun h => ⟨isAdmissible_rowCofilling _ hpts Γ hsol, fun hP b hb X φ => ?_⟩⟩
  obtain ⟨U, hU, hval⟩ := exists_upperWordDiagram ht.1 X Y E hE hδ hδ'
  obtain ⟨hQ, hv⟩ := hN R h hpts Γ hΓ hclear X Y φ U hU
  exact hv.trans (congrArg (c * ·) (trace_closingCap g R ht hw hP hb X φ U hval hQ))

end FieldTheoryResults.DGGPR
