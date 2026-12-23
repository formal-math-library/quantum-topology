/-
The structure 2-cells of the oriented bordism bicategory follow the lines.
-/
import Canon.Lemmas.Bordism.Oriented.LineSquares

/-!
# The structure 2-cells follow the lines

In `BordismB.BordismBicat m` the naturality 2-cells follow the collar lines and are the canonical
bijections away from the collars, and all coherence 2-cells follow the segments.

## Main statements

* `Oriented.CobBicat.assocNat_lines`, `leftUnitorNat_lines`, `rightUnitorNat_lines`,
  `braidingNat_lines`: the naturality 2-cells.
* `Oriented.CobBicat.isLineClass_cancelMarks`, `pentagonator_lines`, `twoUnitors_lines`,
  `hexagonators_lines`, `syllepsis_lines`: the coherence 2-cells.
* `Oriented.CobBicat.tensorId_lines`, `tensorComp_lines`: the comparisons of the tensor product.
-/

open scoped Manifold ContDiff CategoryTheory.Prod
open CategoryTheory Bicategory BordismB BordismB.TwoBordism

noncomputable section

namespace Oriented.CobBicat

variable {m : ℕ} {X X' Y Y' Z Z' : CobBicat m}

/-- The 1-morphisms of `X` to `Y` as bordisms. -/
abbrev bord (f : X ⟶ Y) : BordismB X.as Y.as :=
  f

/-- A point of a piece which is outside the collars of the piece is mapped as by the square. -/
theorem isPieceMap_square {A A' : CobBicat m} {φ : Tight X X'} {ψ : Tight Y Y'} {f : X ⟶ Y}
    {g : X' ⟶ Y'} (e : CoreDiffeo f g) (k : A ⟶ A') (i : (bord k).carrier → (bord f).carrier)
    (Θ : BordismB.carrier (f ≫ companion ψ) → BordismB.carrier (companion φ ≫ g))
    (hΘ : ∀ w, w ∉ (bord f).outCollar '' {q | q.1.1 0 < 1} →
      e w ∉ (bord g).inCollar '' {q | q.1.1 0 < 1} →
      Θ (glueL f (companion ψ) w) = glueR (companion φ) g (e w))
    (ho : ∀ p q, (bord f).outCollar q = i p → ∃ y, p = (bord k).outCollar (q.1, y))
    (hi : ∀ p q, (bord g).inCollar q = e (i p) → ∃ x, p = (bord k).inCollar (q.1, x)) :
    IsPieceMap (A := bord (f ≫ companion ψ)) (B := bord (companion φ ≫ g)) Θ (bord k)
      (fun p => glueL f (companion ψ) (i p)) (fun p => glueR (companion φ) g (e (i p))) := by
  refine ⟨1, one_pos, fun p hp hp' => hΘ _ ?_ ?_⟩
  · rintro ⟨q, hq, hqp⟩
    obtain ⟨y, rfl⟩ := ho p q hqp
    exact hp' ⟨_, hq, rfl⟩
  · rintro ⟨q, hq, hqp⟩
    obtain ⟨x, rfl⟩ := hi p q hqp
    exact hp ⟨_, hq, rfl⟩

/-- The naturality 2-cell of the associator follows the lines and regroups the three bordisms. -/
theorem assocNat_lines (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ∃ Θ : (bord (homSum (homSum f g) h ≫ companion (Tight.sumAssoc X' Y' Z'))).carrier →
        (bord (companion (Tight.sumAssoc X Y Z) ≫ homSum f (homSum g h))).carrier,
      Class.IsMappingCylinder ((BordismBicat m).monoidal.assocNat f g h).hom Θ ∧
      IsLineMap ((bicategoryCells m).compLines collarLines productLines)
        ((bicategoryCells m).compLines productLines collarLines) Θ ∧
      IsPieceMap Θ (bord f) (fun p => glueL _ _ (Sum.inl (Sum.inl p)))
        (fun p => glueR _ _ (Sum.inl p)) ∧
      IsPieceMap Θ (bord g) (fun q => glueL _ _ (Sum.inl (Sum.inr q)))
        (fun q => glueR _ _ (Sum.inr (Sum.inl q))) ∧
      IsPieceMap Θ (bord h) (fun r => glueL _ _ (Sum.inr r))
        (fun r => glueR _ _ (Sum.inr (Sum.inr r))) := by
  obtain ⟨Θ, h₁, h₂, h₃⟩ := exists_lineMap_squareCell (φ := Tight.sumAssoc X Y Z)
    (ψ := Tight.sumAssoc X' Y' Z') (sumAssocBordism f g h) (isOver_sumAssocBordism f g h)
    (fun _ x => by rcases x with (x | x) | x <;> rfl)
    (fun _ x => by rcases x with (x | x) | x <;> rfl)
  refine ⟨Θ, h₁, h₂, isPieceMap_square _ f (fun p => Sum.inl (Sum.inl p)) Θ h₃ ?_ ?_,
    isPieceMap_square _ g (fun p => Sum.inl (Sum.inr p)) Θ h₃ ?_ ?_,
    isPieceMap_square _ h Sum.inr Θ h₃ ?_ ?_⟩
  · rintro p ⟨t, (y | y) | y⟩ hp <;> cases hp
    exact ⟨y, rfl⟩
  · rintro p ⟨t, x | x | x⟩ hp <;> cases hp
    exact ⟨x, rfl⟩
  · rintro p ⟨t, (y | y) | y⟩ hp <;> cases hp
    exact ⟨y, rfl⟩
  · rintro p ⟨t, x | x | x⟩ hp <;> cases hp
    exact ⟨x, rfl⟩
  · rintro p ⟨t, (y | y) | y⟩ hp <;> cases hp
    exact ⟨y, rfl⟩
  · rintro p ⟨t, x | x | x⟩ hp <;> cases hp
    exact ⟨x, rfl⟩

/-- The naturality 2-cell of the left unitor follows the lines and fixes the bordism. -/
theorem leftUnitorNat_lines (f : X ⟶ X') :
    ∃ Θ : (bord (homSum (𝟙 (emptyObj m)) f ≫ companion (Tight.emptySum X'))).carrier →
        (bord (companion (Tight.emptySum X) ≫ f)).carrier,
      Class.IsMappingCylinder ((BordismBicat m).monoidal.tensorUnit.lNat
        (X := (show (BordismBicat m).carrier from X))
        (X' := (show (BordismBicat m).carrier from X')) f).hom Θ ∧
      IsLineMap ((bicategoryCells m).compLines collarLines productLines)
        ((bicategoryCells m).compLines productLines collarLines) Θ ∧
      IsPieceMap Θ (bord f) (fun p => glueL _ _ (Sum.inr p)) (fun p => glueR _ _ p) := by
  obtain ⟨Θ, h₁, h₂, h₃⟩ := exists_lineMap_squareCell (φ := Tight.emptySum X)
    (ψ := Tight.emptySum X') (emptyHomSum f) (isOver_emptyHomSum f)
    (fun _ x => by
      rcases x with x | x
      · exact isEmptyElim (α := (ClosedOrientedManifold.empty m).carrier) x
      · rfl)
    (fun _ x => by
      rcases x with x | x
      · exact isEmptyElim (α := (ClosedOrientedManifold.empty m).carrier) x
      · rfl)
  refine ⟨Θ, h₁, h₂, isPieceMap_square _ f Sum.inr Θ h₃ ?_ ?_⟩
  · rintro p ⟨t, y | y⟩ hp <;> cases hp
    exact ⟨y, rfl⟩
  · exact fun p q hp => ⟨q.2, hp.symm⟩

/-- The naturality 2-cell of the right unitor follows the lines and fixes the bordism. -/
theorem rightUnitorNat_lines (f : X ⟶ X') :
    ∃ Θ : (bord (homSum f (𝟙 (emptyObj m)) ≫ companion (Tight.sumEmpty X'))).carrier →
        (bord (companion (Tight.sumEmpty X) ≫ f)).carrier,
      Class.IsMappingCylinder ((BordismBicat m).monoidal.tensorUnit.rNat
        (X := (show (BordismBicat m).carrier from X))
        (X' := (show (BordismBicat m).carrier from X')) f).hom Θ ∧
      IsLineMap ((bicategoryCells m).compLines collarLines productLines)
        ((bicategoryCells m).compLines productLines collarLines) Θ ∧
      IsPieceMap Θ (bord f) (fun p => glueL _ _ (Sum.inl p)) (fun p => glueR _ _ p) := by
  obtain ⟨Θ, h₁, h₂, h₃⟩ := exists_lineMap_squareCell (φ := Tight.sumEmpty X)
    (ψ := Tight.sumEmpty X') (homSumEmpty f) (isOver_homSumEmpty f)
    (fun _ x => by
      rcases x with x | x
      · rfl
      · exact isEmptyElim (α := (ClosedOrientedManifold.empty m).carrier) x)
    (fun _ x => by
      rcases x with x | x
      · rfl
      · exact isEmptyElim (α := (ClosedOrientedManifold.empty m).carrier) x)
  refine ⟨Θ, h₁, h₂, isPieceMap_square _ f Sum.inl Θ h₃ ?_ ?_⟩
  · rintro p ⟨t, y | y⟩ hp <;> cases hp
    exact ⟨y, rfl⟩
  · exact fun p q hp => ⟨q.2, hp.symm⟩

/-- The naturality 2-cell of the braiding follows the lines and exchanges the two bordisms. -/
theorem braidingNat_lines (f : X ⟶ X') (g : Y ⟶ Y') :
    ∃ Θ : (bord (homSum f g ≫ companion (Tight.sumComm X' Y'))).carrier →
        (bord (companion (Tight.sumComm X Y) ≫ homSum g f)).carrier,
      Class.IsMappingCylinder ((BordismBicat m).symmetric.braiding.bNat f g).hom Θ ∧
      IsLineMap ((bicategoryCells m).compLines collarLines productLines)
        ((bicategoryCells m).compLines productLines collarLines) Θ ∧
      IsPieceMap Θ (bord f) (fun p => glueL _ _ (Sum.inl p))
        (fun p => glueR _ _ (Sum.inr p)) ∧
      IsPieceMap Θ (bord g) (fun q => glueL _ _ (Sum.inr q))
        (fun q => glueR _ _ (Sum.inl q)) := by
  obtain ⟨Θ, h₁, h₂, h₃⟩ := exists_lineMap_squareCell (φ := Tight.sumComm X Y)
    (ψ := Tight.sumComm X' Y') (sumCommBordism f g) (isOver_sumCommBordism f g)
    (fun _ x => by rcases x with x | x <;> rfl) (fun _ x => by rcases x with x | x <;> rfl)
  refine ⟨Θ, h₁, h₂, isPieceMap_square _ f Sum.inl Θ h₃ ?_ ?_,
    isPieceMap_square _ g Sum.inr Θ h₃ ?_ ?_⟩ <;>
  · rintro p ⟨t, y | y⟩ hp <;> cases hp
    exact ⟨y, rfl⟩

/-- The composite of two inverse cylinders and the identity are compared along the segments. -/
theorem isLineClass_cancelMarks {φ : Tight X Y} {ψ : Tight Y X}
    (h : φ.trans ψ = Tight.refl X) :
    Class.IsLineClass ((bicategoryCells m).productLines₂ (f := companion φ) (g := companion ψ))
        (productLines (S := 𝟙 X)) (cancelMarks h).hom ∧
      Class.IsLineClass (productLines (S := 𝟙 X))
        ((bicategoryCells m).productLines₂ (f := companion φ) (g := companion ψ))
        (cancelMarks h).inv := by
  have hm : IsLineMark ((bicategoryCells m).productLines₂ (f := companion φ) (g := companion ψ))
      (companionComp φ ψ) :=
    ⟨_, companionComp_hom φ ψ, compLines_companion φ ψ⟩
  exact isLineClass_compareMarks (h := h) hm (isLineMark_markId X)

/-- The mark of a disjoint union of a cylinder and an identity follows the segments. -/
theorem isLineMark_markSum_id (φ : Tight X Y) (Z : CobBicat m) :
    IsLineMark (productLines (S := homSum (companion φ) (𝟙 Z)))
        (markSum (Iso.refl (companion φ)) (markId Z)) ∧
      IsLineMark (productLines (S := homSum (𝟙 Z) (companion φ)))
        (markSum (markId Z) (Iso.refl (companion φ))) :=
  ⟨isLineMark_markSum_refl φ (Tight.refl Z), isLineMark_markSum_refl (Tight.refl Z) φ⟩

/-- The pentagonator follows the segments. -/
theorem pentagonator_lines (A B C D : CobBicat m) :
    Class.IsLineClass ((bicategoryCells m).compLines productLines (bicategoryCells m).productLines₂)
      (bicategoryCells m).productLines₂
      ((BordismBicat m).monoidal.pentagonator.app A B C D).hom :=
  (isLineClass_compareMarks (h := (monoidalCompanions m).pentagon_app A B C D)
    (isLineMark_markComp (isLineMark_markSum_id _ D).1
      (isLineMark_markComp (isLineMark_refl _) (isLineMark_markSum_id _ A).2))
    (isLineMark_markComp (isLineMark_refl _) (isLineMark_refl _))).1

/-- The 2-unitors follow the segments. -/
theorem twoUnitors_lines (A B : CobBicat m) :
    Class.IsLineClass (bicategoryCells m).productLines₂ productLines
        ((BordismBicat m).monoidal.twoUnitors.leftApp A B).hom ∧
      Class.IsLineClass (bicategoryCells m).productLines₂ productLines
        ((BordismBicat m).monoidal.twoUnitors.middleApp A B).hom ∧
      Class.IsLineClass (bicategoryCells m).productLines₂ productLines
        ((BordismBicat m).monoidal.twoUnitors.rightApp A B).hom :=
  ⟨(isLineClass_compareMarks (h := (monoidalCompanions m).left_triangle_app A B)
      (isLineMark_markComp (isLineMark_refl _) (isLineMark_refl _))
      (isLineMark_markSum_id _ B).1).1,
    (isLineClass_compareMarks (h := (monoidalCompanions m).middle_triangle_app A B)
      (isLineMark_markComp (isLineMark_refl _) (isLineMark_markSum_id _ A).2)
      (isLineMark_markSum_id _ B).1).1,
    (isLineClass_compareMarks (h := (monoidalCompanions m).right_triangle_app A B)
      (isLineMark_markComp (isLineMark_refl _) (isLineMark_markSum_id _ A).2)
      (isLineMark_refl _)).1⟩

/-- The hexagonators follow the segments. -/
theorem hexagonators_lines (A B C : CobBicat m) :
    Class.IsLineClass ((bicategoryCells m).compLines productLines (bicategoryCells m).productLines₂)
        ((bicategoryCells m).compLines productLines (bicategoryCells m).productLines₂)
        ((BordismBicat m).symmetric.hexagonators.hexR A B C).hom ∧
      Class.IsLineClass
        ((bicategoryCells m).compLines productLines (bicategoryCells m).productLines₂)
        ((bicategoryCells m).compLines productLines (bicategoryCells m).productLines₂)
        ((BordismBicat m).symmetric.hexagonators.hexS A B C).hom :=
  ⟨(isLineClass_compareMarks (h := (symMonCompanions m).hexR_app A B C)
      (isLineMark_markComp (isLineMark_refl _)
        (isLineMark_markComp (isLineMark_refl _) (isLineMark_refl _)))
      (isLineMark_markComp (isLineMark_markSum_id _ C).1
        (isLineMark_markComp (isLineMark_refl _) (isLineMark_markSum_id _ B).2))).1,
    (isLineClass_compareMarks (h := (symMonCompanions m).hexS_app A B C)
      (isLineMark_markComp (isLineMark_refl _)
        (isLineMark_markComp (isLineMark_refl _) (isLineMark_refl _)))
      (isLineMark_markComp (isLineMark_markSum_id _ A).2
        (isLineMark_markComp (isLineMark_refl _) (isLineMark_markSum_id _ B).1))).1⟩

/-- The syllepsis follows the segments. -/
theorem syllepsis_lines (A B : CobBicat m) :
    Class.IsLineClass productLines productLines
      ((BordismBicat m).symmetric.syllepsis.app A B).hom :=
  (isLineClass_compareMarks (h := (symMonCompanions m).symm_app A B)
    (isLineMark_refl _) (isLineMark_refl _)).1

/-- The comparison of the tensor product of two identities with the identity follows the
segments. -/
theorem tensorId_lines (A B : CobBicat m) :
    TwoBordism.Class.IsLineClass productLines productLines
      ((BordismBicat m).monoidal.tensorIdIso A B).hom :=
  ⟨cylinderSumIso A.as B.as,
    (congrArg (TwoBordism.Class.IsMappingCylinder · _) (CobBicat.tensorMapId_hom A B)).mpr
      (isMappingCylinder_ofDiffeo (cylinderSumIso A.as B.as)),
    isLineMap_of_chart (isProduct_cylinder_sum A.as B.as) (isProduct_cylinderChart _) _
      fun _ => (cylinderSumIso A.as B.as).toDiffeomorph.apply_symm_apply _⟩

/-- The comparison of the tensor product of two composites matches the four pieces. -/
theorem tensorComp_lines {A A' A'' B B' B'' : CobBicat m} (f : A ⟶ A') (f' : A' ⟶ A'') (g : B ⟶ B')
    (g' : B' ⟶ B'') :
    ∃ Θ : BordismB.carrier (homSum (f ≫ f') (g ≫ g')) →
        BordismB.carrier (homSum f g ≫ homSum f' g'),
      TwoBordism.Class.IsMappingCylinder
        ((BordismBicat m).monoidal.tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).hom Θ ∧
      (∀ p, Θ (Sum.inl (glueL f f' p)) = glueL (homSum f g) (homSum f' g') (Sum.inl p)) ∧
      (∀ p, Θ (Sum.inl (glueR f f' p)) = glueR (homSum f g) (homSum f' g') (Sum.inl p)) ∧
      (∀ q, Θ (Sum.inr (glueL g g' q)) = glueL (homSum f g) (homSum f' g') (Sum.inr q)) ∧
      ∀ q, Θ (Sum.inr (glueR g g' q)) = glueR (homSum f g) (homSum f' g') (Sum.inr q) :=
  ⟨(sumGlueDiffeo f g f' g').symm, isMappingCylinder_ofDiffeo (sumGlueDiffeo f g f' g').symm,
    fun p => (congrArg (sumGlueDiffeo f g f' g').symm
      (sumGlueDiffeo_glueL_inl f g f' g' p)).symm.trans
        ((sumGlueDiffeo f g f' g').toDiffeomorph.symm_apply_apply _),
    fun p => (congrArg (sumGlueDiffeo f g f' g').symm
      (sumGlueDiffeo_glueR_inl f g f' g' p)).symm.trans
        ((sumGlueDiffeo f g f' g').toDiffeomorph.symm_apply_apply _),
    fun p => (congrArg (sumGlueDiffeo f g f' g').symm
      (sumGlueDiffeo_glueL_inr f g f' g' p)).symm.trans
        ((sumGlueDiffeo f g f' g').toDiffeomorph.symm_apply_apply _),
    fun p => (congrArg (sumGlueDiffeo f g f' g').symm
      (sumGlueDiffeo_glueR_inr f g f' g' p)).symm.trans
        ((sumGlueDiffeo f g f' g').toDiffeomorph.symm_apply_apply _)⟩

end Oriented.CobBicat
