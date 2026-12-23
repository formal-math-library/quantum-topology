import Canon.HigherFusion.Ribbon.Proofs.FramedReading

/-!
# Pictures as pairs of paths of frames and framed pictures

A picture over a cell is the picture of a family of paths of frames followed by a framed picture.
Such pairs restrict along operators.  Two pairs with the same picture differ by exactly one family
of loops, the quotient of their paths.

## Main definitions

* `HigherFusion.picturePairs X`: the pairs, on boxes.
* `HigherFusion.pairPicture X`: their pictures.
* `HigherFusion.chosenPair`: a pair for every picture.

## Main results

* `HigherFusion.pairPicture_eq`: pairs with the same picture.
-/

open CategoryTheory Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

namespace FramePath

variable {l m : ℕ}

/-- Products of families are associative. -/
theorem mul_assoc' (p q r : FramePath l) : p * q * r = p * (q * r) :=
  ext_of_frame (mul_assoc p.frame q.frame r.frame)

/-- The rotations of the picture of a family before a framed picture. -/
theorem rot_picture_comp {J K : FramedPictureCell} (p : FramePath J.cell.dim) (g : J ⟶ K) :
    (picture p ≫ FramedPictureCell.incl.map g :
      FramedPictureCell.incl.obj J ⟶ FramedPictureCell.incl.obj K).rot = p.rot := by
  refine ContinuousMap.ext fun s => ?_
  change g.1.rot _ * p.rot s = p.rot s
  rw [g.2]
  exact one_mul _

end FramePath

/-- The pairs of a family of paths over the parameters and a framed picture, on boxes. -/
def picturePairs (X : FramedPictureCell) : BoxCellᵒᵖ ⥤ Type where
  obj d := FramePath d.unop.cell.dim × (framedSet X).obj d
  map f := ↾fun x => (x.1.comap f.unop.1.1, (framedSet X).map f x.2)
  map_id d := ConcreteCategory.hom_ext _ _ fun x => by
    refine Prod.ext ?_ ?_
    · exact FramePath.comap_id x.1
    · exact (framedSet X).map_id_apply d x.2
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x => by
    refine Prod.ext ?_ ?_
    · exact (FramePath.comap_comap g.unop.1.1 f.unop.1.1 x.1).symm
    · exact (framedSet X).map_comp_apply f g x.2

variable {X : FramedPictureCell}

/-- The picture of a pair. -/
def pairPicture (X : FramedPictureCell) :
    picturePairs X ⟶ pictureSet (FramedPictureCell.incl.obj X) where
  app d := ↾fun x => ULift.up (FramePath.picture (J := d.unop.cell) x.1 ≫
    FramedPictureCell.incl.map x.2.down.unop).op
  naturality d d' f := by
    ext x
    refine (ULift.ext _ _ (congrArg Quiver.Hom.op ?_)).symm
    change BoxCell.toPicture.map f.unop ≫ (FramePath.picture (J := d.unop.cell) x.1 ≫
        FramedPictureCell.incl.map x.2.down.unop) =
      FramePath.picture (J := d'.unop.cell) (x.1.comap f.unop.1.1) ≫
        (BoxCell.toPicture.map f.unop ≫ FramedPictureCell.incl.map x.2.down.unop)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ FramedPictureCell.incl.map x.2.down.unop)
        (FramePath.toPicture_comp_picture f.unop x.1)).trans (Category.assoc _ _ _))

/-- The framed picture of a pair. -/
def pairElement (X : FramedPictureCell) : picturePairs X ⟶ framedSet X where
  app _ := ↾fun x => x.2

/-- A framed picture as a pair with the constant family. -/
def pairUnit (X : FramedPictureCell) : framedSet X ⟶ picturePairs X where
  app _ := ↾fun g => (1, g)

/-- The pair with the constant family gives the framed picture. -/
theorem pairUnit_comp_pairPicture : pairUnit X ≫ pairPicture X = framedInclusion X := by
  ext d g
  exact ULift.ext _ _ (congrArg Quiver.Hom.op ((congrArg (· ≫ _) FramePath.picture_one).trans
    (Category.id_comp _)))

/-- Every picture is that of some pair. -/
theorem exists_pairPicture_eq {d : BoxCellᵒᵖ}
    (y : (pictureSet (FramedPictureCell.incl.obj X)).obj d) :
    ∃ x, (pairPicture X).app d x = y := by
  obtain ⟨P, h₀, h₁, hd⟩ := Ribbon.exists_rotationPath y.down.unop.rot
  let p : FramePath d.unop.cell.dim := ⟨y.down.unop.rot, P, h₀, h₁, hd⟩
  obtain ⟨g, hg, -⟩ := FramePath.existsUnique_factorisation
    (J := FramedPictureCell.mk d.unop.cell) p y.down.unop rfl
  exact ⟨(p, ULift.up g.op), ULift.ext _ _ (congrArg Quiver.Hom.op hg)⟩

/-- A pair of every picture. -/
def chosenPair {d : BoxCellᵒᵖ} (y : (pictureSet (FramedPictureCell.incl.obj X)).obj d) :
    (picturePairs X).obj d :=
  (exists_pairPicture_eq y).choose

/-- It has the picture. -/
theorem pairPicture_chosenPair {d : BoxCellᵒᵖ}
    (y : (pictureSet (FramedPictureCell.incl.obj X)).obj d) :
    (pairPicture X).app d (chosenPair y) = y :=
  (exists_pairPicture_eq y).choose_spec

/-- **Pairs with the same picture differ by a family of loops.** -/
theorem pairPicture_eq {d : BoxCellᵒᵖ} {x y : (picturePairs X).obj d}
    (h : (pairPicture X).app d x = (pairPicture X).app d y) :
    ∃ hη : (x.1 * y.1⁻¹).rot = 1,
      y.2 = ULift.up (FramePath.loopPicture (J := FramedPictureCell.mk d.unop.cell)
        (x.1 * y.1⁻¹) hη ≫ x.2.down.unop).op := by
  have he : FramePath.picture (J := d.unop.cell) x.1 ≫
        FramedPictureCell.incl.map x.2.down.unop =
      FramePath.picture (J := d.unop.cell) y.1 ≫ FramedPictureCell.incl.map y.2.down.unop :=
    congrArg (fun t => t.down.unop) h
  have hr : x.1.rot = y.1.rot :=
    ((FramePath.rot_picture_comp (J := FramedPictureCell.mk d.unop.cell) x.1
      x.2.down.unop).symm.trans (congrArg Picture.rot he)).trans
      (FramePath.rot_picture_comp (J := FramedPictureCell.mk d.unop.cell) y.1 y.2.down.unop)
  have hη : (x.1 * y.1⁻¹).rot = 1 := by
    change x.1.rot * y.1.rot⁻¹ = 1
    rw [hr, mul_inv_cancel]
  refine ⟨hη, ULift.ext _ _ (congrArg Quiver.Hom.op ?_)⟩
  obtain ⟨g, -, hu⟩ := FramePath.existsUnique_factorisation
    (J := FramedPictureCell.mk d.unop.cell) y.1
    (FramePath.picture (J := d.unop.cell) y.1 ≫ FramedPictureCell.incl.map y.2.down.unop)
    (FramePath.rot_picture_comp (J := FramedPictureCell.mk d.unop.cell) y.1 y.2.down.unop)
  refine (hu _ rfl).trans (hu _ ?_).symm
  refine Eq.trans ?_ he
  change FramePath.picture (J := d.unop.cell) y.1 ≫
      (FramePath.picture (J := d.unop.cell) (x.1 * y.1⁻¹) ≫
        FramedPictureCell.incl.map x.2.down.unop) = _
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact (FramePath.picture_comp _ _).trans (congrArg FramePath.picture
    ((FramePath.mul_assoc' _ _ _).trans ((congrArg (x.1 * ·) (FramePath.inv_mul_self y.1)).trans
      (FramePath.mul_one' _))))

end HigherFusion

end
