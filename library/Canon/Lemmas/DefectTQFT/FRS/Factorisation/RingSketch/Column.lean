/-
The value of the ring column.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.Value
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.Pieces
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.TopValue

/-!
# The value of the ring column

The window of the sketch and the top stack to the ring column, so its value is the cap with the
coupon `h` inside the ring.

## Main results

* `DefectTQFT.FRS.presentedVal_ringColumn`: the value.

This file is a lemma library.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Autonomous
  Autonomous.WordCat
open TangleB.RibbonCat (signedObj)
open DefectTQFT.FrobeniusNetwork (IsPiece planarValue planarValue_glue)
open DefectTQFT.FrobeniusNetwork.Standard (up)
open RibbonDiagramB (boundary isCentred_boundary rowEval rowListIso colWord_boundary
  evalObjIso_comp_castIso)

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (A : C) [FrobeniusObj A] (V V' : C)

omit [RightRigidCategory C] in
/-- The bottom row of the sketch is the row of `V` and `V'`. -/
theorem pts_ringSketch_row (hc : (ringSketch A V V').IsCut (-1)) :
    (boundary (up V ⊗ up V')).pts = ((ringSketch A V V').row (-1) hc).pts := by
  have e1 : ringPlace (RingRibbon.line.place (-1)) = 1 / 4 := by
    simp only [RingRibbon.place,
      smoothStep_of_le (show (1 / 2 : ℝ) < 9 / 10 by norm_num) (show (-1 : ℝ) ≤ 1 / 2 by norm_num)]
    norm_num [ringPlace]
  have e2 : ringPlace (RingRibbon.core.place (-1)) = 3 / 4 := by
    simp only [RingRibbon.place, smoothStep_of_le (show (37 / 5 : ℝ) < 43 / 5 by norm_num)
      (show (-1 : ℝ) ≤ 37 / 5 by norm_num)]
    norm_num [ringPlace]
  rw [show (boundary (up V ⊗ up V')).pts = _ from IsLaned.boundary_pair V V']
  ext z
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨⟨RingRibbon.line, by show (-2 : ℝ) < -1; norm_num,
        by show (-1 : ℝ) < 69 / 4; norm_num⟩, Prod.ext (Prod.ext rfl e1) rfl⟩
    · exact ⟨⟨RingRibbon.core, by show (-2 : ℝ) < -1; norm_num,
        by show (-1 : ℝ) < 19; norm_num⟩, Prod.ext (Prod.ext rfl e2) rfl⟩
  · rintro ⟨⟨r, h1, h2⟩, rfl⟩
    change (r : RingRibbon).levels.1 < _ at h1
    cases r <;> simp only [RingRibbon.levels] at h1 <;>
      first
        | (exfalso; linarith)
        | exact Or.inl (Prod.ext (Prod.ext rfl e1) rfl)
        | exact Or.inr (Prod.ext (Prod.ext rfl e2) rfl)

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The ring over the line of `V` followed by the coupon and the cap. -/
theorem ringColumn_algebra (h : V ⟶ (V'ᘁ : C)) :
    ((V ◁ ((ρ_ V').hom ≫ ringStrand A V') ≫ (α_ V A (V' ⊗ A)).inv ≫
        (β_ A V).inv ▷ (V' ⊗ A) ≫ (α_ A V (V' ⊗ A)).hom ≫ A ◁ V ◁ V' ◁ (ρ_ A).inv :
          V ⊗ (V' ⊗ 𝟙_ C) ⟶ A ⊗ (V ⊗ (V' ⊗ (A ⊗ 𝟙_ C)))) ≫
      A ◁ ((α_ V V' _).inv ≫ (h ▷ V' ≫ ε_ V' (V'ᘁ : C)) ▷ (A ⊗ 𝟙_ C) ≫ (λ_ _).hom)) =
      V ◁ (ρ_ V').hom ≫ ringArch A (h ▷ V' ≫ ε_ V' (V'ᘁ : C)) ≫ A ◁ (ρ_ A).inv := by
  rw [ringArch]
  monoidal

/-- The value of a column glued from the window of the sketch and the top. -/
theorem planarValue_ringColumn {X : Boundary C}
    (hXp : ∀ hc, X.pts = ((ringSketch A V V').row (-1) hc).pts) (hX : X.IsCentred)
    (h : V ⟶ (V'ᘁ : C)) {B : Boundary C} {B' : Boundary C} {D : Diagram B B'}
    {T : Diagram X (boundary (up A ⊗ up A))} (hT : IsPiece T D 0 1)
    (h0 : ∀ hw : (ringSketch A V V').IsWindow (-1) (259 / 16),
      IsPiece ((ringSketch A V V').diagram hw) D 0 (ringLevel (259 / 16)))
    (h1 : IsPiece (ringTop A V V' h) D (ringLevel (259 / 16)) 1) :
    ∃ (e : X.colWord = [(V, true), (V', true)])
      (e' : (boundary (up A ⊗ up A)).colWord = [(A, true), (A, true)]),
      planarValue hθ T hX (isCentred_boundary _) = (castIso signedObj e).hom ≫
        (V ◁ (ρ_ V').hom ≫ ringArch A (h ▷ V' ≫ ε_ V' (V'ᘁ : C)) ≫ A ◁ (ρ_ A).inv :
          V ⊗ (V' ⊗ 𝟙_ C) ⟶ A ⊗ (A ⊗ 𝟙_ C)) ≫ (castIso signedObj e').inv := by
  obtain ⟨hw, e, e₁, hv⟩ := readsAs_ringSketch A V V' hθ
  obtain ⟨e₁', e', hv'⟩ := planarValue_ringTop A V V' hθ h
  obtain rfl := Boundary.eq_of_pts_eq (hXp hw.low)
  refine ⟨e, e', ?_⟩
  rw [planarValue_glue hθ (b := ringLevel (259 / 16)) (by norm_num [ringLevel])
    (by norm_num [ringLevel]) (h0 hw) h1 hT hX ((ringSketch A V V').isCentred_row _ _)
    (isCentred_boundary _)]
  rw [hv]
  erw [hv']
  rw [← ringColumn_algebra A V V' h]
  have key : ∀ {a b b' c c' d : C} (i : a ≅ b) (i₁ : c ≅ b') (i₂ : c' ≅ d) (x : b ⟶ b')
      (y : b' ⟶ d), (i.hom ≫ x ≫ i₁.inv) ≫ i₁.hom ≫ y ≫ i₂.inv = i.hom ≫ (x ≫ y) ≫ i₂.inv := by
    intros
    simp
  exact key _ _ _ _ _

/-- **The ring column has the value of the cap inside the ring.** -/
theorem presentedVal_ringColumn (h : V ⟶ (V'ᘁ : C)) :
    (ringColumn A V V' h).presentedVal hθ (isCentred_boundary _) (isCentred_boundary _) =
      (rowEval (up V ⊗ up V')).hom ≫ ringArch A (h ▷ V' ≫ ε_ V' (V'ᘁ : C)) ≫
        (rowEval (up A ⊗ up A)).inv := by
  set D := ringColumn A V V' h
  have hD : IsPiece D D 0 1 := by
    rw [IsPiece, ← D.figure_toSurface, SurfaceDiagram.slabPart_figure]
  obtain ⟨e, e', hv⟩ := planarValue_ringColumn A V V' hθ (pts_ringSketch_row A V V')
    (isCentred_boundary _) h hD (isPiece_ringSketch A V V' h) (isPiece_ringTop A V V' h)
  have hR : ∀ X Y : C, (rowListIso (up X ⊗ up Y)).hom =
      (X ◁ (ρ_ Y).inv : X ⊗ Y ⟶ X ⊗ (Y ⊗ 𝟙_ C)) := fun X Y => by
    show ((𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 _) ≫ 𝟙 _ ≫
      (tensorListIso signedObj [(X, true), (Y, true)]).hom = _
    rw [(tensorListIso_small X Y).2.2.1]
    monoidal
  have conj : ∀ X Y : C, ∀ (w : (boundary (up X ⊗ up Y)).colWord = [(X, true), (Y, true)]),
      (boundary (up X ⊗ up Y)).evalObjIso.hom ≫ (castIso signedObj w).hom =
        (rowEval (up X ⊗ up Y)).hom ≫ (X ◁ (ρ_ Y).inv : X ⊗ Y ⟶ X ⊗ (Y ⊗ 𝟙_ C)) :=
    fun X Y w => (evalObjIso_comp_castIso (up X ⊗ up Y)).trans (congrArg (_ ≫ ·) (hR X Y))
  have conj' : (castIso signedObj e').inv ≫ (boundary (up A ⊗ up A)).evalObjIso.inv =
      (A ◁ (ρ_ A).hom : A ⊗ (A ⊗ 𝟙_ C) ⟶ A ⊗ A) ≫ (rowEval (up A ⊗ up A)).inv :=
    congrArg Iso.inv (Iso.ext (conj A A e') :
      (boundary (up A ⊗ up A)).evalObjIso ≪≫ castIso signedObj e' =
        rowEval (up A ⊗ up A) ≪≫ whiskerLeftIso A (ρ_ A).symm)
  have hval : D.presentedVal hθ (isCentred_boundary _) (isCentred_boundary _) =
      (boundary (up V ⊗ up V')).evalObjIso.hom ≫
        planarValue hθ D (isCentred_boundary _) (isCentred_boundary _) ≫
          (boundary (up A ⊗ up A)).evalObjIso.inv := by
    simp [planarValue]
  rw [hval, hv]
  have key : ∀ {P a b a' b' Q c d : C} (p : P ⟶ a) (e₀ : a ⟶ b) (r : P ⟶ c) (s : c ⟶ b)
      (φ : b ⟶ b') (e₁ : b' ⟶ a') (q : a' ⟶ Q) (s' : b' ⟶ d) (r' : d ⟶ Q),
      p ≫ e₀ = r ≫ s → e₁ ≫ q = s' ≫ r' →
        p ≫ (e₀ ≫ φ ≫ e₁) ≫ q = r ≫ (s ≫ φ ≫ s') ≫ r' := by
    intro P a b a' b' Q c d p e₀ r s φ e₁ q s' r' h₀ h₁
    simp only [Category.assoc, h₁]
    rw [reassoc_of% h₀]
  refine (key _ _ _ _ _ _ _ _ _ (conj V V' e) conj').trans ?_
  refine congrArg (_ ≫ ·) ?_
  have cancel : ∀ {Q : C} (φ : V ⊗ V' ⟶ A ⊗ A) (r : A ⊗ A ⟶ Q),
      ((V ◁ (ρ_ V').inv : V ⊗ V' ⟶ V ⊗ (V' ⊗ 𝟙_ C)) ≫
        (V ◁ (ρ_ V').hom ≫ φ ≫ A ◁ (ρ_ A).inv) ≫ A ◁ (ρ_ A).hom) ≫ r = φ ≫ r := by
    intro Q φ r
    simp [← MonoidalCategory.whiskerLeft_comp_assoc, -MonoidalCategory.whiskerLeft_rightUnitor,
      -MonoidalCategory.whiskerLeft_rightUnitor_inv, ← MonoidalCategory.whiskerLeft_comp]
  exact cancel _ _

end DefectTQFT.FRS

end
