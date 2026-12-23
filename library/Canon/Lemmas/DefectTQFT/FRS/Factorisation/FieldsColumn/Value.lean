/-
The value of the column of two fields.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.FieldsColumn.Pieces
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.FieldsSketch.ValleyValue
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Resolution.Arch

/-!
# The value of the column of two fields

Where the coupon of the handle closes the turn to a multiple of a coevaluation, the column of two
fields is worth that multiple of the two bare fields joined by the arch of `U`.

## Main results

* `DefectTQFT.FRS.planarValue_fieldsColumn`: the value.
-/

open CategoryTheory MonoidalCategory RibbonGraphB TangleB.RibbonCat Autonomous MonObj ComonObj
open DefectTQFT.FrobeniusNetwork (IsPiece planarValue planarValue_glue bareField)
open DefectTQFT.FrobeniusNetwork.Standard (up)

universe w v u

noncomputable section

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (A : C)
  [FrobeniusObj A] {U V U' V' : C} (F : Feet) (f : (U ⊗ A) ⊗ V ⟶ A)
  (g : (U' ⊗ A) ⊗ V' ⟶ A)

omit [RightRigidCategory C] in
/-- The top of the valley is the cut of the sketch below its moves. -/
theorem pts_valleyTop :
    (valleyTop F U V U' V').pts =
      ((fieldsSketch A F f g).row (-3) (isWindow_fieldsColumn A F f g).low).pts := by
  have e : ∀ i : Fin 4, FieldsRibbon.place F (FieldsColumn.track i) (-3) = F.all i ∧
      fieldsColour A U V U' V' (FieldsColumn.track i) = ![V, U, U', V'] i ∧
      (FieldsColumn.track i).levels.1 < -3 ∧ -3 < (FieldsColumn.track i).levels.2 := fun i => by
    fin_cases i <;>
      simp [FieldsColumn.track, fieldsColour, Feet.all, FieldsRibbon.levels, FieldsRibbon.place,
        FieldsRibbon.shift, capHalf, capHalfStart, capPlace, CapRibbon.ends,
        CapRibbon.place_of_le _ (show (-3 : ℝ) ≤ 2 by norm_num),
        smoothStep_of_le (show (-2 : ℝ) < -1 by norm_num) (show (-3 : ℝ) ≤ -2 by norm_num)] <;>
      norm_num
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨e1, e2, e3⟩ := e i
    exact ⟨⟨FieldsColumn.track i, e3⟩, Prod.ext (Prod.ext rfl e1) (Prod.ext rfl
      (Prod.ext e2 rfl))⟩
  · rintro ⟨⟨r, hr⟩, rfl⟩
    obtain ⟨i, rfl⟩ : ∃ i, FieldsColumn.track i = r := by
      refine (FieldsColumn.track_cases r).resolve_right fun hp => ?_
      obtain ⟨b, r⟩ := r
      obtain ⟨hr, -⟩ := hr
      change (FieldsRibbon.levels (b, r)).1 < -3 at hr
      cases b <;> cases r <;> first
        | (norm_num [FieldsRibbon.levels, CapRibbon.levels] at hr; done)
        | norm_num [FieldsColumn.span] at hp
    obtain ⟨e1, e2, -⟩ := e i
    exact ⟨i, Prod.ext (Prod.ext rfl e1.symm) (Prod.ext rfl (Prod.ext e2.symm rfl))⟩

omit [RightRigidCategory C] in
/-- The exits are the cut of the sketch above its caps. -/
theorem pts_exits_row :
    (RibbonDiagramB.boundary (up A ⊗ up A)).pts =
      ((fieldsSketch A F f g).row 7 (isWindow_fieldsColumn A F f g).high).pts := by
  have e : ∀ b : Bool, FieldsRibbon.place F (b, .exit) 7 = capHalfStart b + 1 / 4 := fun b => by
    rw [(FieldsRibbon.of_ge F _ (by norm_num)).1, CapRibbon.place_of_ge _ (by norm_num)]
    norm_num [capHalf, capPlace, CapRibbon.ends]
  have m : ∀ b : Bool, (FieldsRibbon.levels (b, .exit)).1 < 7 ∧
      7 < (FieldsRibbon.levels (b, .exit)).2 := fun b => by
    norm_num [FieldsRibbon.levels, CapRibbon.levels]
  rw [pts_exits]
  ext z
  constructor
  · rintro (rfl | rfl)
    · exact ⟨⟨(false, .exit), m false⟩, Prod.ext (Prod.ext rfl
        ((e false).trans (by norm_num [capHalfStart]))) rfl⟩
    · exact ⟨⟨(true, .exit), m true⟩, Prod.ext (Prod.ext rfl
        ((e true).trans (by norm_num [capHalfStart]))) rfl⟩
  · rintro ⟨⟨⟨b, r⟩, -, hr⟩, rfl⟩
    change 7 < (FieldsRibbon.levels (b, r)).2 at hr
    obtain rfl : r = .exit := by
      cases r <;> first
        | rfl
        | norm_num [FieldsRibbon.levels, CapRibbon.levels] at hr
    cases b
    · exact Or.inl (Prod.ext (Prod.ext rfl ((e false).trans (by norm_num [capHalfStart]))) rfl)
    · exact Or.inr (Prod.ext (Prod.ext rfl ((e true).trans (by norm_num [capHalfStart]))) rfl)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [FrobeniusObj A] in
/-- The word of the exits. -/
theorem colWord_exits :
    (RibbonDiagramB.boundary (up A ⊗ up A)).colWord = [(A, true), (A, true)] :=
  RibbonDiagramB.colWord_boundary _

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

/-- The window of the sketch between boundaries with its points. -/
theorem exists_fieldsPiece {Y Z : Boundary C} (hY : Y.IsCentred) (hZ : Z.IsCentred)
    (hYp : Y.pts = ((fieldsSketch A F f g).row (-3) (isWindow_fieldsColumn A F f g).low).pts)
    (hZp : Z.pts = ((fieldsSketch A F f g).row 7 (isWindow_fieldsColumn A F f g).high).pts)
    (h : (U'ᘁ : C) ⟶ U) {w w' : List (C × Bool)} {φ : listObj signedObj w ⟶ listObj signedObj w'}
    (hφ : (fieldsSketch A F f g).ReadsAs hθ (-3) 7 φ) :
    ∃ T : Diagram Y Z, IsPiece T (fieldsColumn A F h f g) (4 / 9) 1 ∧
      ∃ (e : Y.colWord = w) (e' : Z.colWord = w'),
        planarValue hθ T hY hZ =
          (castIso signedObj e).hom ≫ φ ≫ (castIso signedObj e').inv := by
  obtain rfl := Boundary.eq_of_pts_eq hYp
  obtain rfl := Boundary.eq_of_pts_eq hZp
  obtain ⟨_, e, e', hφ⟩ := hφ
  exact ⟨_, isPiece_fieldsSketch A F h f g, e, e', hφ⟩

variable {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C]

omit [RightRigidCategory C] [FrobeniusObj A] in
/-- The valley and the window of the sketch, read together. -/
theorem fieldsColumn_bands [ExactPairing U U'] (s : k) (p : U ⊗ V ⟶ A) (q : U' ⊗ V' ⟶ A) :
    (V ◁ ((λ_ (V' ⊗ 𝟙_ C)).inv ≫ (s • η_ U U') ▷ (V' ⊗ 𝟙_ C) ≫
        (α_ U U' (V' ⊗ 𝟙_ C)).hom)) ≫
      (α_ V U _).inv ≫ (((β_ U V).inv ≫ p) ⊗ₘ (U' ◁ (ρ_ V').hom ≫ q ≫ (ρ_ A).inv)) =
      s • (V ◁ (ρ_ V').hom ≫ fieldArch A p q ≫ A ◁ (ρ_ A).inv) := by
  simp only [fieldArch, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul]
  refine congrArg (HSMul.hSMul s) ?_
  rw [tensorHom_def']
  monoidal

/-- **The value of the column of two fields.** -/
theorem planarValue_fieldsColumn [ExactPairing U U'] (h : (U'ᘁ : C) ⟶ U) {s : k}
    (hη : (TensorCat.twistedPairing θ U').coevaluation' ≫ h ▷ U' = s • η_ U U')
    (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A)
    (hf : f ▷ A ≫ μ[A] = ((BimoduleStructure.self A).induce false true U V).actRight ≫ f)
    (hg : g ▷ A ≫ μ[A] = ((BimoduleStructure.self A).induce false true U' V').actRight ≫ g) :
    planarValue hθ (fieldsColumn A F h f g) (isCentred_valleyBottom F V V')
        (RibbonDiagramB.isCentred_boundary _) =
      (castIso signedObj (colWord_valleyBottom F V V')).hom ≫
        (s • (V ◁ (ρ_ V').hom ≫ fieldArch A (bareField A f) (bareField A g) ≫ A ◁ (ρ_ A).inv) :
          V ⊗ (V' ⊗ 𝟙_ C) ⟶ A ⊗ (A ⊗ 𝟙_ C)) ≫
        (castIso signedObj (colWord_exits A)).inv := by
  set D := fieldsColumn A F h f g
  have hD : IsPiece D D 0 1 := by
    rw [IsPiece, ← D.figure_toSurface, SurfaceDiagram.slabPart_figure]
  have hA := isCentred_valleyBottom F V V'
  have hB := RibbonDiagramB.isCentred_boundary (up A ⊗ up A)
  have hY := isCentred_valleyTop F U V U' V'
  obtain ⟨T, hT, e, e', v₁⟩ := exists_fieldsPiece A F f g hθ hY hB (pts_valleyTop A F f g)
    (pts_exits_row A F f g) h (readsAs_fieldsSketch A hθ hμΔ F f g hf hg)
  rw [planarValue_glue hθ (b := 4 / 9) (by norm_num) (by norm_num)
    (isPiece_valleyDrawing A F h f g) hT hD hA hY hB,
    planarValue_valleyDrawing F h hθ hη, v₁]
  have key : ∀ {a b c a' b' c' : C} (i : a ≅ a') (j : b ≅ b') (l : c ≅ c') (x : a' ⟶ b')
      (y : b' ⟶ c'), (i.hom ≫ x ≫ j.inv) ≫ j.hom ≫ y ≫ l.inv = i.hom ≫ (x ≫ y) ≫ l.inv := by
    intros
    simp
  refine (key _ _ _ _ _).trans (congrArg (fun x => (castIso signedObj _).hom ≫ x ≫
    (castIso signedObj _).inv) ?_)
  exact fieldsColumn_bands A s (bareField A f) (bareField A g)

end DefectTQFT.FRS

end
