import Canon.CobordismLow.Framed.SquareCell

/-!
# The laws of squares of framed bordisms

A relabelling of one framed bordism to another over bijections of their ends gives the cell
between the composites with the arcs over the two bijections. These cells paste as the bijections
and the bordisms compose.

## Main results

* `CobordismLow.FramedTwoCell.squareCell_refl`, `squareCell_trans`, `squareCell_glue`,
  `squareCell_idPoints`: the laws of squares.
-/

open CategoryTheory Bicategory Set

noncomputable section

namespace CobordismLow

open FramedPoints
open FramedBordism (Relabelling cylinder arcs isArcsOver_arcs isArcsOver_id)

namespace FramedTwoCell

variable {X X' X'' Y Y' Y'' Z Z' : FramedPoints} {φ : X.Bijection X'} {ψ : Y.Bijection Y'}
  {χ : Z.Bijection Z'} {φ' : X'.Bijection X''} {ψ' : Y'.Bijection Y''} {f : X ⟶ Y} {g : X' ⟶ Y'}
  {h : X'' ⟶ Y''} {k : Y ⟶ Z} {k' : Y' ⟶ Z'}

/-- Transfer along a relabelling carries slides to slides. -/
theorem transfer_sheetSlide (r : Relabelling φ ψ f g) :
    transfer (r.glue (Relabelling.ofPoints ψ 1 zero_le_one))
      ((Relabelling.ofPoints φ 1 zero_le_one).glue r) (sheetSlide f).hom = (sheetSlide g).hom := by
  simp only [sheetSlide, slideVia, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom]
  refine (transfer_comp _ (r.glue (Relabelling.idPoints ψ)) _ _ _).trans (congr_arg₂ _ ?_ ?_)
  · exact (transfer_whiskerLeft _ _ _ _).trans (congrArg _ (transfer_sheetTriv ψ))
  refine (transfer_comp _ r _ _ _).trans (congr_arg₂ _ (transfer_rightUnitor r) ?_)
  refine (transfer_comp _ ((Relabelling.idPoints φ).glue r) _ _ _).trans (congr_arg₂ _ ?_ ?_)
  · exact transfer_inv _ _ (transfer_leftUnitor r)
  · exact (transfer_whiskerRight _ _ _ _).trans
      (congrArg (· ▷ g) (transfer_inv _ _ (transfer_sheetTriv φ)))

/-- The cell of the second of two relabellings is a transfer of the slide of the first bordism. -/
theorem squareCell_eq_after (r : Relabelling φ ψ f g) (s : Relabelling φ' ψ' g h) :
    (squareCell s).hom = transfer (r.glue (Relabelling.after ψ (Relabelling.arcs ψ')))
      ((Relabelling.after φ (Relabelling.arcs φ')).glue (r.trans s)) (sheetSlide f).hom := by
  refine (congrArg _ (transfer_sheetSlide r).symm).trans ((transfer_trans _ _ _ _ _).symm.trans ?_)
  exact transfer_congr (fun q hq ↦ (Relabelling.trans_glue _ _ _ _ hq).trans rfl)
    (fun q hq ↦ (Relabelling.trans_glue _ _ _ _ hq).trans rfl) _

/-- The cell of the identity relabelling is the unitality square. -/
theorem squareCell_refl (f : X ⟶ Y) :
    f ◁ (unitCell Y).hom ≫ (squareCell (Relabelling.refl f)).hom =
      (idNat f).hom ≫ (unitCell X).hom ▷ f := by
  set μX := (sheetTriv X).symm
  set μY := (sheetTriv Y).symm
  have hu : ∀ W : FramedPoints,
      transfer (Relabelling.refl (𝟙 W)) (Relabelling.arcs (Bijection.refl W))
      (sheetTriv W).inv = (unitCell W).hom := fun W ↦ by
    rw [unitCell_eq]
    rfl
  have he : transfer ((Relabelling.refl f).glue (Relabelling.refl (𝟙 Y)))
      ((Relabelling.refl (𝟙 X)).glue (Relabelling.refl f))
      (idNat f).hom = (idNat f).hom :=
    (transfer_congr (Relabelling.glue_refl _) (Relabelling.glue_refl _) _).trans (transfer_refl _)
  rw [← hu X, ← hu Y, ← transfer_whiskerLeft (Relabelling.refl f)]
  rw [show (squareCell (Relabelling.refl f)).hom = transfer _ _ (sheetSlide f).hom from rfl,
    ← transfer_comp]
  rw [← transfer_whiskerRight (Relabelling.refl (𝟙 X)) (Relabelling.arcs (Bijection.refl X))
    (Relabelling.refl f)]
  conv_rhs => rw [← he, ← transfer_comp]
  congr 1
  rw [sheetSlide, ← Iso.symm_hom (sheetTriv Y), slideVia_change μX μY]
  simp only [μX, μY, Iso.symm_self_id, slideVia_refl]
  rfl

/-- The cell of a composite relabelling is the pasting of the cells. -/
theorem squareCell_trans (r : Relabelling φ ψ f g) (s : Relabelling φ' ψ' g h) :
    f ◁ (compCell ψ ψ').hom ≫ (squareCell (r.trans s)).hom =
      (pasteNat (squareCell r) (squareCell s)).hom ≫ (compCell φ φ').hom ▷ h := by
  set μ := fun W : FramedPoints ↦ shapeIso
    (sheetHom W ≫ sheetHom W) (sheetHom W)
    (FramedBordism.cylinder_comp_toSurface W zero_le_one zero_le_one)
  have hc : ∀ {A B C : FramedPoints} (a : A.Bijection B) (b : B.Bijection C),
      transfer ((Relabelling.arcs a).glue (Relabelling.after a (Relabelling.arcs b)))
        (Relabelling.arcs (a.trans b)) (μ A).hom = (compCell a b).hom := by
    intro A B C a b
    have e := congrArg FramedBordism.toSurface
      (FramedBordism.cylinder_comp_cylinder A (zero_le_one' ℝ) (zero_le_one' ℝ))
    have L : (1 : ℝ) + 1 = ((cylinder A 1 zero_le_one).comp (cylinder A 1 zero_le_one)).length :=
      rfl
    rw [compCell_eq]
    refine Eq.symm ?_
    refine ((transfer_congr (s := (Relabelling.ofEq e.symm L).trans
      ((Relabelling.arcs a).glue (Relabelling.after a (Relabelling.arcs b))))
      (s' := (Relabelling.refl _).trans (Relabelling.arcs (a.trans b)))
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _).trans (transfer_trans _ _ _ _ _)).trans ?_
    exact congrArg _ (transfer_shapeIso _ _ _ _ fun _ _ ↦ rfl)
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc]
  rw [← hc φ φ', ← hc ψ ψ', squareCell_eq_after r s,
    ← transfer_whiskerLeft (Relabelling.refl f), ← transfer_whiskerLeft (Relabelling.arcs φ),
    ← transfer_associator_inv (Relabelling.refl f) (Relabelling.arcs ψ)
      (Relabelling.after ψ (Relabelling.arcs ψ')),
    ← transfer_associator (Relabelling.arcs φ) r (Relabelling.after ψ (Relabelling.arcs ψ')),
    ← transfer_associator_inv (Relabelling.arcs φ) (Relabelling.after φ (Relabelling.arcs φ'))
      (r.trans s),
    ← transfer_whiskerRight _ _ (r.trans s)]
  rw [show (squareCell r).hom = transfer _ _ (sheetSlide f).hom from rfl,
    ← transfer_whiskerRight _ _ (Relabelling.after ψ (Relabelling.arcs ψ')),
    show (squareCell (r.trans s)).hom = transfer _ _ (sheetSlide f).hom from rfl]
  have hp := congrArg Iso.hom (slideVia_paste (sheetTriv X) (sheetTriv X) (sheetTriv Y)
    (sheetTriv Y) f)
  rw [trivialisedComp_sheetTriv, trivialisedComp_sheetTriv] at hp
  have hgeo := (slideVia_change (μ X) (μ Y) (sheetTriv X) (sheetTriv Y) f).trans
    (congrArg (· ≫ (μ X).hom ▷ f) hp)
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc] at hgeo
  exact (transfer_comp _ _ _ _ _).symm.trans ((congrArg _ hgeo).trans
    (transfer_comp_eq rfl (transfer_comp_eq rfl (transfer_comp_eq rfl
      (transfer_comp_eq rfl (transfer_comp_eq rfl rfl))))))

/-- The cell of glued relabellings is the horizontal pasting of the cells. -/
theorem squareCell_glue (r : Relabelling φ ψ f g) (s : Relabelling ψ χ k k') :
    (squareCell (r.glue s)).hom =
      (α_ f k _).hom ≫ f ◁ (squareCell s).hom ≫ (α_ f _ k').inv ≫
        (squareCell r).hom ▷ k' ≫ (α_ _ g k').hom := by
  have hs := slideVia_comp (sheetTriv X) (sheetTriv Y) (sheetTriv Z) f k
  refine ((transfer_congr (s := ((Relabelling.refl f).glue (Relabelling.refl k)).glue
    (Relabelling.arcs χ)) (s' := (Relabelling.arcs φ).glue (r.glue s))
    (Relabelling.glue_congr (fun q hq ↦ (Relabelling.glue_refl k hq).symm) fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) _).trans (congrArg _ hs)).trans ?_
  rw [show (squareCell s).hom = transfer _ _ (sheetSlide k).hom from rfl,
    show (squareCell r).hom = transfer _ _ (sheetSlide f).hom from rfl,
    ← transfer_whiskerLeft (Relabelling.refl f), ← transfer_whiskerRight _ _ s,
    ← transfer_associator (Relabelling.refl f) (Relabelling.refl k) (Relabelling.arcs χ),
    ← transfer_associator_inv (Relabelling.refl f) (Relabelling.arcs ψ) s,
    ← transfer_associator (Relabelling.arcs φ) r s]
  exact transfer_comp_eq rfl
    (transfer_comp_eq rfl (transfer_comp_eq rfl (transfer_comp_eq rfl rfl)))

/-- The cell of the relabelling of identities by a bijection. -/
theorem squareCell_idPoints (φ : X.Bijection X') :
    (squareCell (f := 𝟙 X) (g := 𝟙 X') (Relabelling.idPoints φ)).hom =
      (λ_ (arcsHom φ)).hom ≫ (ρ_ (arcsHom φ)).inv := by
  have h₁ := transfer_eqToHom ((Relabelling.refl (𝟙 X)).glue (Relabelling.arcs φ))
    (Relabelling.arcs φ) (FramedBordism.id_comp (sheetHom X))
    (FramedBordism.id_comp (arcsHom φ)) fun q hq ↦
      (Relabelling.glue_congr (fun p hp ↦ (Relabelling.idPoints_refl hp).symm) (fun _ _ ↦ rfl)
        hq).trans (Relabelling.idPoints_glue (Relabelling.arcs φ) hq)
  have h₂ := transfer_inv _ _ (transfer_rightUnitor (Relabelling.arcs φ))
  rw [show (squareCell (f := 𝟙 X) (g := 𝟙 X') (Relabelling.idPoints φ)).hom =
    transfer _ _ (sheetSlide (𝟙 X)).hom from rfl]
  refine (congrArg (transfer _ _) (slideVia_id (sheetTriv X))).trans ?_
  exact (transfer_comp _ (Relabelling.arcs φ) _ _ _).trans (congr_arg₂ _ h₁ h₂)

end FramedTwoCell

end CobordismLow

end
