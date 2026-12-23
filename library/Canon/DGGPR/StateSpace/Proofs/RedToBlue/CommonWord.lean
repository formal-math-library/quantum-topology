import Canon.DGGPR.StateSpace.Proofs.Words.Unique
import Canon.Lemmas.Export.Skein.Proofs.CutSurroundings
import Canon.Lyubashenko.Proofs.Bichrome.AroundWord

/-!
# The common word of graphs that agree outside a cube

Closed graphs in space agree outside a cube and show parts there that begin at one upward strand.
They are drawn by the closures of the words of the parts, each followed by one and the same word.

## Main results

* `DGGPR.exists_isDrawing_of_equivalent`: equivalent words draw isotopic graphs.
* `DGGPR.isPresentedBy_of_sliced`: a word that draws a graph presents its diagram.
* `DGGPR.exists_commonWord`: the common word.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set
open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory Lyubashenko.Bichrome
open RibbonDiagramB.OtherBridge (BracketedColour bracketWord forgetWord rowsReading rowsExpression
  sliced line)

noncomputable section

universe w v u

namespace Lyubashenko.Bichrome

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A part of a closed diagram that begins at one upward strand is closed by one word above it. -/
theorem exists_closeUp_eq_around {c : κ} {L R T : DiagramCategory κ Coupon}
    (f : 𝟙_ (DiagramCategory κ Coupon) ⟶ L ⊗ ((⟨[(c, true)]⟩ : DiagramCategory κ Coupon) ⊗ R))
    (g : L ⊗ (T ⊗ R) ⟶ 𝟙_ (DiagramCategory κ Coupon)) :
    ∃ (N : List (Slice κ Coupon)) (hN : IsPath T.ends N [(c, true)]),
      ∀ (E : List (Slice κ Coupon)) (hE : IsPath [(c, true)] E T.ends),
        homMk (X := 𝟙_ _) (Y := 𝟙_ _) (SlicedTangle.closeUp ⟨E ++ N, hE.append hN⟩) =
          f ≫ L ◁ homMk (X := ⟨[(c, true)]⟩) (Y := T) ⟨E, hE⟩ ▷ R ≫ g := by
  induction f using hom_ind with | h b => ?_
  induction g using hom_ind with | h a => ?_
  obtain ⟨N, hN, h⟩ := exists_closeUp_equivalent_around (l := L.ends) (r := R.ends) (t := T.ends)
    b.isPath a.isPath
  refine ⟨N, hN, fun E hE => (Quotient.sound (h hE)).trans ?_⟩
  exact homMk_eq_of_slices (by
    simp [SlicedTangle.comp, SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight,
      Slice.whisker_whisker])

end Lyubashenko.Bichrome

namespace DGGPR

section Words

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [RightRigidCategory K]
  [BraidedCategory K] [Canon.RibbonCategory K]

/-- Equivalent words draw isotopic graphs. -/
theorem exists_isDrawing_of_equivalent {d d' : SlicedTangle K (CouponColour K) [] []}
    (h : Equivalent d d') {T : Skein.RibbonLevel.ClosedGraph K}
    (hT : Skein.IsDrawing (Skein.RibbonPicture.ofGraph T.1) d) :
    ∃ T' : Skein.RibbonLevel.ClosedGraph K, ClosedEmbeddedRibbonGraph.IsIsotopic T T' ∧
      Skein.IsDrawing (Skein.RibbonPicture.ofGraph T'.1) d' := by
  obtain ⟨D, hD⟩ := RibbonDiagramB.isDrawn
    (rowsExpression (bracketWord d).slices (bracketWord d).isPath)
  obtain ⟨R⟩ := Diagram.exists_realisation D
  have hfg : ∀ x : SlicedTangle K (CouponColour K) [] [],
      (idTransfer K).mapDiagram (forgetWord (bracketWord x)) = x := fun x =>
    SlicedTangle.ext ((slices_mapDiagram_idTransfer _).trans
      (RibbonDiagramB.OtherBridge.slices_forget_bracketWord x))
  have key : ∀ x : SlicedTangle K (CouponColour K) [] [], Equivalent d x →
      ∃ G : Skein.RibbonLevel.ClosedGraph K, ClosedEmbeddedRibbonGraph.IsIsotopic
        (R.embedded ((idTransfer K).labelling D.colouring) isEmbeddingOn_ofCoords3 (subset_univ _)
          D.not_isFree_empty) G ∧ Skein.IsDrawing (Skein.RibbonPicture.ofGraph G.1) x := by
    intro x hx
    obtain ⟨G, hG, hd⟩ := exists_isDrawing_of_isPresentedBy (d := bracketWord x)
      ⟨D, hD, Relation.EqvGen.refl _⟩
      ((RibbonDiagramB.OtherBridge.rowsValue_rowsExpression (bracketWord d)).trans
        ((Category.id_comp _).trans ((Category.comp_id _).trans (Quotient.sound
          (Equivalent.mapColours _root_.id
            (fun {_ _} f => RibbonDiagramB.OtherBridge.bracketBox f) hx))))) R
    exact ⟨G, hG, hfg x ▸ hd⟩
  obtain ⟨G, hG, hd⟩ := key d (Relation.EqvGen.refl _)
  obtain ⟨G', hG', hd'⟩ := key d' h
  exact ⟨G', .trans _ _ _ (Skein.OneWord.isIsotopic_of_isDrawing hT hd)
    (.trans _ _ _ (.symm _ _ hG) hG'), hd'⟩

/-- **A diagram is presented by the expressions of a word that draws its graph.** -/
theorem isPresentedBy_of_sliced {G : Diagram (Boundary.empty : Boundary K) Boundary.empty}
    (R : G.Realisation) {T : Skein.RibbonLevel.ClosedGraph K}
    (hT : ClosedEmbeddedRibbonGraph.IsIsotopic (R.embedded ((idTransfer K).labelling G.colouring)
      isEmbeddingOn_ofCoords3 (subset_univ _) G.not_isFree_empty) T)
    {d : SlicedTangle K (CouponColour K) [] []}
    (hd : Skein.IsDrawing (Skein.RibbonPicture.ofGraph T.1) d) {e : RibbonDiagramB K .unit .unit}
    (he : sliced e = homMk (X := 𝟙_ _) (Y := 𝟙_ _) d) : G.IsPresentedBy e := by
  obtain ⟨D, hD⟩ := e.isDrawn
  obtain ⟨RD⟩ := Diagram.exists_realisation D
  obtain ⟨d₀, hd₀⟩ : ∃ d : SlicedTangle K (RibbonDiagramB.OtherBridge.BracketedColour K) [] [],
      RibbonDiagramB.OtherBridge.rowsReading.value e = homMk (X := 𝟙_ _) (Y := 𝟙_ _) d :=
    (Quotient.exists_rep (RibbonDiagramB.OtherBridge.rowsReading.value e)).imp fun _ hd => hd.symm
  obtain ⟨T₀, h₀, hdraw⟩ := exists_isDrawing_of_isPresentedBy
    ⟨D, hD, Relation.EqvGen.refl _⟩ hd₀ RD
  rw [show (idTransfer K).mapDiagram (RibbonDiagramB.OtherBridge.forgetWord d₀) =
    RibbonDiagramB.OtherBridge.forgetWord d₀ from
      SlicedTangle.ext (slices_mapDiagram_idTransfer _)] at hdraw
  obtain ⟨T₁, h₁, hdraw₁⟩ := exists_isDrawing_of_equivalent (Quotient.exact
    ((RibbonDiagramB.OtherBridge.sliced_eq_forget hd₀).symm.trans he)) hdraw
  exact ⟨D, hD, RibbonGraphB.Exists.isDeformableTo_of_isIsotopic RD R
    ((idTransfer K).labelling D.colouring) ((idTransfer K).labelling G.colouring)
    (fun _ _ h => h)
    (fun c c' h => (idTransfer K).arrow_eq_of_labelling_lab_eq Function.bijective_id G.colouring
      D.colouring h) CGP.spaceEquiv (.trans _ _ _ h₀ (.trans _ _ _ h₁ (.trans _ _ _
        (Skein.OneWord.isIsotopic_of_isDrawing hdraw₁ hd) (.symm _ _ hT))))⟩

omit [RightRigidCategory K] [BraidedCategory K] [Canon.RibbonCategory K] in
theorem around_coherence {X Y Z Z' V T R : K} (b : 𝟙_ K ⟶ X ⊗ R) (l : X ⟶ Z ⊗ V) (m : Z ⟶ Z')
    (e : V ⟶ T) (u : Z' ⊗ T ⟶ Y) (a : Y ⊗ R ⟶ 𝟙_ K) :
    (b ≫ ((l ≫ (m ⊗ₘ e) ≫ u) ⊗ₘ 𝟙 R)) ≫ a = (b ≫ (l ≫ m ▷ V) ▷ R ≫ (α_ Z' V R).hom) ≫
      Z' ◁ e ▷ R ≫ (α_ Z' T R).inv ≫ u ▷ R ≫ a := by
  simp [MonoidalCategory.tensorHom_def]

open RibbonDiagramB in
/-- **The common word.**  Closed diagrams agree outside a cube and show expressions in it that are
isotopic to parts `e a` on one upward strand beside one expression `M`, between two expressions `L`
and `U`.  Then they are drawn by the closures of the words of the parts followed by one word. -/
theorem exists_commonWord {n : ℕ} (i₀ : Fin n)
    {G : Fin n → Diagram (Boundary.empty : Boundary K) Boundary.empty}
    {X Y Z Z' T : FreeMonoidalCategory (K × Bool)} {V : K} {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}
    {E : Fin n → RibbonDiagramB K X Y}
    (hG : SurfaceDiagram.IsCubePicture ε (fun a => (E a).figure) fun a => (G a).toSurface)
    (L : RibbonDiagramB K X (Z.tensor (.of (V, true)))) (M : RibbonDiagramB K Z Z')
    (U : RibbonDiagramB K (Z'.tensor T) Y) (e : Fin n → RibbonDiagramB K (.of (V, true)) T)
    (hE : ∀ a, IsotopicB (E a) (L.comp ((M.tensor (e a)).comp U))) :
    ∃ (N : List (Slice K (CouponColour K))) (hN : IsPath (line T).ends N [(V, true)]),
      ∀ a (w : List (Slice K (CouponColour K))) (hw : IsPath [(V, true)] w (line T).ends),
        sliced (e a) = homMk (X := ⟨[(V, true)]⟩) (Y := line T) ⟨w, hw⟩ →
        ∀ R : (G a).Realisation, ∃ G' : Skein.RibbonLevel.ClosedGraph K,
          ClosedEmbeddedRibbonGraph.IsIsotopic
            (R.embedded ((idTransfer K).labelling (G a).colouring) isEmbeddingOn_ofCoords3
              (subset_univ _) (G a).not_isFree_empty) G' ∧
            Skein.IsDrawing (Skein.RibbonPicture.ofGraph G'.1)
              (SlicedTangle.closeUp ⟨w ++ N, hw.append hN⟩) := by
  choose D hD using fun a => (E a).isDrawn
  obtain ⟨R, b, a', h⟩ := Export.exists_surroundings i₀ G E D D
    (fun _ => Diagram.IsDeformableTo.refl _) hD (by simpa only [hD] using hG)
  obtain ⟨N, hN, h'⟩ := exists_closeUp_eq_around (c := V) (L := line Z') (R := line R) (T := line T)
    (sliced b ≫ (sliced L ≫ sliced M ▷ _) ▷ _ ≫ (α_ _ _ _).hom)
    ((α_ _ _ _).inv ≫ sliced U ▷ _ ≫ sliced a')
  refine ⟨N, hN, fun a w hw hwe R₁ => ?_⟩
  obtain ⟨G', hG', hdef⟩ := h a
  set k : RibbonDiagramB K .unit .unit := (b.comp ((E a).tensor (RibbonDiagramB.id R))).comp a'
  obtain ⟨d, hd⟩ : ∃ d : SlicedTangle K (BracketedColour K) [] [],
      rowsReading.value k = homMk (X := 𝟙_ _) (Y := 𝟙_ _) d :=
    (Quotient.exists_rep (rowsReading.value k)).imp fun _ hd => hd.symm
  obtain ⟨G₀, h₀, hdraw⟩ := exists_isDrawing_of_isPresentedBy
    ⟨G', hG', Relation.EqvGen.symm _ _ hdef⟩ hd R₁
  rw [show (idTransfer K).mapDiagram (forgetWord d) = forgetWord d from
    SlicedTangle.ext (slices_mapDiagram_idTransfer _)] at hdraw
  have hk : sliced k = homMk (X := 𝟙_ _) (Y := 𝟙_ _)
      (SlicedTangle.closeUp ⟨w ++ N, hw.append hN⟩) := by
    rw [h' w hw, ← hwe]
    change (sliced b ≫ (sliced (E a) ⊗ₘ 𝟙 (line R))) ≫ sliced a' = _
    rw [RibbonDiagramB.OtherBridge.sliced_eq_of_isotopic (hE a)]
    exact around_coherence _ _ _ _ _ _
  obtain ⟨G₁, h₁, hdraw₁⟩ := exists_isDrawing_of_equivalent (Quotient.exact
    ((RibbonDiagramB.OtherBridge.sliced_eq_forget hd).symm.trans hk)) hdraw
  exact ⟨G₁, .trans _ _ _ h₀ h₁, hdraw₁⟩

end Words

end DGGPR

end
