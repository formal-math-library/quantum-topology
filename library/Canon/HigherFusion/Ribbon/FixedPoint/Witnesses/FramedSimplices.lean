import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.FrameFamilies
import Canon.Lemmas.HigherFusion.Ribbon.ParameterRestriction
import Canon.Lemmas.InfinityCat.DeformationAnodyne
import Canon.Lemmas.Supplements.HigherCat.ElementsFibrant

/-!
# Restrictions of a cell along framed simplices

The simplices of the parameters of a cell, with a family of rotations for every vertex, form a
simplicial set that contracts onto the simplices whose frames come from a given family.  Such a
simplex restricts the cell to one with frames, and the restrictions are coreflective among the
pictures to the cell from cells with frames: a picture factors uniquely through the restriction
along its operator, whose frames it turns to those of its source.

## Main definitions

* `Supplements.framedSimplices J`: the simplicial set.
* `Supplements.restrictions r J`: the restrictions, as pictures to the cell.
* `Supplements.simplices r J`: the right adjoint.

## Main results

* `Supplements.leftAnodyne_frames`: the inclusion of the simplices with given frames is left
  anodyne.
* `Supplements.restrictions.triangle`: the triangle identity of the adjunction.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherBord
  HigherFusion

noncomputable section

namespace Supplements

/-! ### Frames at the vertices of a simplex -/

variable {r : SimplexCategory}

/-- The simplicial set of frames: a family of rotations for every vertex of a simplex. -/
def frameSSet : SSet.{0} where
  obj m := Fin (m.unop.len + 1) → C(ExtSimplex m.unop.len, Matrix.rotationGroup 3)
  map θ := ↾fun y i => (y (θ.unop.toOrderHom i)).comp
    ⟨ExtSimplex.map θ.unop.toOrderHom, ExtSimplex.continuous_map _⟩
  map_id m := by
    refine ConcreteCategory.hom_ext _ _ fun y => funext fun i => ContinuousMap.ext fun s => ?_
    exact congrArg (y i) (ExtSimplex.map_id s)
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun y => funext fun i => ContinuousMap.ext fun s => ?_
    exact congrArg (y (θ.unop.toOrderHom (θ'.unop.toOrderHom i)))
      (ExtSimplex.map_comp θ'.unop.toOrderHom θ.unop.toOrderHom s)

/-- The simplicial set of operators to a simplex. -/
def operatorSSet (r : SimplexCategory) : SSet.{0} where
  obj m := Fin (m.unop.len + 1) →o Fin (r.len + 1)
  map θ := ↾fun b => b.comp θ.unop.toOrderHom

/-- The frames of one family at the vertices before a cut and those of another after it. -/
def mixFrames : (frameSSet ⊗ frameSSet) ⊗ (Δ[1] : SSet.{0}) ⟶ frameSSet where
  app m := ↾fun x i => if SSet.stdSimplex.asOrderHom x.2 i = 0 then x.1.1 i else x.1.2 i
  naturality m m' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => funext fun i => ?_
    exact (apply_ite (fun y : C(ExtSimplex m.unop.len, Matrix.rotationGroup 3) => y.comp
      ⟨ExtSimplex.map θ.unop.toOrderHom, ExtSimplex.continuous_map _⟩) _ _ _).symm

/-- An operator, with the vertices before a cut moved to the first vertex. -/
def cutOperator : operatorSSet r ⊗ (Δ[1] : SSet.{0}) ⟶ operatorSSet r where
  app m := ↾fun x =>
    { toFun i := if SSet.stdSimplex.asOrderHom x.2 i = 0 then 0 else
        (show Fin (m.unop.len + 1) →o Fin (r.len + 1) from x.1) i
      monotone' i j h := by
        dsimp only
        split_ifs with h₁ h₂ h₂
        · exact le_rfl
        · exact Fin.zero_le _
        · exact (h₁ (Fin.le_zero_iff.1 (((SSet.stdSimplex.asOrderHom x.2).monotone h).trans_eq
            h₂))).elim
        · exact OrderHom.monotone _ h }

/-- The simplices with frames and operators contract onto those whose frames come from a given
family and whose operators are constant at the first vertex. -/
theorem leftAnodyne_frames {n : ℕ} (x : frameSSet _⦋n⦌) :
    SSet.leftAnodyne (lift (𝟙 Δ[n]) (lift (SSet.yonedaEquiv.symm x)
      (SSet.yonedaEquiv (X := operatorSSet r).symm (OrderHom.const _ 0)))) := by
  let o : Δ[n] ⟶ operatorSSet r := SSet.yonedaEquiv.symm (OrderHom.const _ 0)
  have : Mono (lift (𝟙 Δ[n]) (lift (SSet.yonedaEquiv.symm x) o)) := mono_of_mono_fac (lift_fst _ _)
  refine SSet.leftAnodyne_of_deformation _ (fst _ _) (lift (fst _ _ ≫ fst _ _)
    (lift (lift (lift (fst _ _ ≫ fst _ _ ≫ SSet.yonedaEquiv.symm x)
        (fst _ _ ≫ snd _ _ ≫ fst _ _)) (snd _ _) ≫ mixFrames)
      (lift (fst _ _ ≫ snd _ _ ≫ snd _ _) (snd _ _) ≫ cutOperator))) (fst _ _) ?_ ?_ ?_
  · refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_
    exact Prod.ext rfl (Prod.ext (funext fun i => if_pos (e := (z.2.1 : frameSSet.obj m) i)
      (show (0 : Fin 2) = 0 from rfl)) (OrderHom.ext _ _ (funext fun i => if_pos
        (e := (show Fin (m.unop.len + 1) →o Fin (r.len + 1) from z.2.2) i)
        (show (0 : Fin 2) = 0 from rfl))))
  · refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_
    exact Prod.ext rfl (Prod.ext (funext fun i => if_neg
      (t := ((SSet.yonedaEquiv.symm x).app m z.1 : frameSSet.obj m) i)
      (show (1 : Fin 2) ≠ 0 by decide)) (OrderHom.ext _ _ (funext fun i => if_neg
        (t := (0 : Fin (r.len + 1))) (show (1 : Fin 2) ≠ 0 by decide))))
  · refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_
    exact Prod.ext rfl (Prod.ext (funext fun i => (ite_self _).symm)
      (OrderHom.ext _ _ (funext fun i => (ite_self _).symm)))

/-! ### Restrictions of a cell -/

section Face

variable {J : Cell} {Z : SSet.{0}}

/-- The operator of a simplex of the parameters. -/
abbrev simplexOperator (w : (Δ[J.dim] ⊗ Z).Elements) : Fin (w.1.unop.len + 1) →o Fin (J.dim + 1) :=
  SSet.stdSimplex.asOrderHom w.2.1

variable {w w' : (Δ[J.dim] ⊗ Z).Elements}

/-- The operator of a face of a simplex. -/
theorem simplexOperator_eq (f : w ⟶ w') :
    simplexOperator w' = (simplexOperator w).comp f.1.unop.toOrderHom :=
  congrArg (fun x : (Δ[J.dim] ⊗ Z : SSet.{0}).obj w'.1 => SSet.stdSimplex.asOrderHom x.1) f.2.symm

/-- The restriction along a face of a simplex includes uniquely in the restriction along the
simplex. -/
theorem existsUnique_faceInclusion (f : w ⟶ w') :
    ∃! g : PictureCell.mk (J.restrictParam (simplexOperator w')) ⟶
        PictureCell.mk (J.restrictParam (simplexOperator w)),
      g ≫ restrictPicture J (simplexOperator w) = restrictPicture J (simplexOperator w') ∧
        g.tube.param = f.1.unop.toOrderHom :=
  exists_unique_factor_restrictPicture (restrictPicture J (simplexOperator w'))
    f.1.unop.toOrderHom (simplexOperator_eq f)

/-- The inclusion of the restriction along a face in the restriction along a simplex. -/
def faceInclusion (f : w ⟶ w') : PictureCell.mk (J.restrictParam (simplexOperator w')) ⟶
    PictureCell.mk (J.restrictParam (simplexOperator w)) :=
  (existsUnique_faceInclusion f).choose

/-- The inclusion is one over the cell. -/
theorem faceInclusion_comp (f : w ⟶ w') :
    faceInclusion f ≫ restrictPicture J (simplexOperator w) =
      restrictPicture J (simplexOperator w') :=
  (existsUnique_faceInclusion f).choose_spec.1.1

/-- The operator of the inclusion. -/
theorem faceInclusion_param (f : w ⟶ w') :
    (faceInclusion f).tube.param = f.1.unop.toOrderHom :=
  (existsUnique_faceInclusion f).choose_spec.1.2

/-- A picture over the cell with the operator of the face is the inclusion. -/
theorem eq_faceInclusion (f : w ⟶ w')
    {g : PictureCell.mk (J.restrictParam (simplexOperator w')) ⟶
      PictureCell.mk (J.restrictParam (simplexOperator w))}
    (h : g ≫ restrictPicture J (simplexOperator w) = restrictPicture J (simplexOperator w'))
    (h' : g.tube.param = f.1.unop.toOrderHom) : g = faceInclusion f :=
  (existsUnique_faceInclusion f).choose_spec.2 g ⟨h, h'⟩

end Face

variable (r) (J : Cell)

/-- The simplices of the parameters of a cell, with a family of rotations for every vertex and an
operator to a simplex. -/
abbrev framedSimplices : SSet.{0} := Δ[J.dim] ⊗ (frameSSet ⊗ operatorSSet r)

/-- The pictures to a cell, on the cells with frames and an operator. -/
abbrev picturesTo : (framesOver r).Elements ⥤ Type :=
  CategoryOfElements.π (framesOver r) ⋙ coyoneda.obj (op (op (PictureCell.mk J)))

variable {r J} {w w' : (framedSimplices r J).Elements}

/-- The inclusion restricts the frames of the simplex to those of the face. -/
theorem map_faceInclusion (f : w ⟶ w') :
    (framesOver r).map (faceInclusion f).op w.2.2 = w'.2.2 := by
  have h : (faceInclusion f).rot = 1 := (comp_restrictPicture (faceInclusion f)).2.2.1.symm.trans
    (congrArg (fun g => g.rot) (faceInclusion_comp f))
  refine Eq.trans ?_ (congrArg Prod.snd f.2)
  refine Prod.ext (funext fun i => ContinuousMap.ext fun s => ?_) (congrArg
    (OrderHom.comp (show Fin _ →o Fin (r.len + 1) from w.2.2.2)) (faceInclusion_param f))
  change ((faceInclusion f).rot s)⁻¹ * w.2.2.1 ((faceInclusion f).tube.param i)
    (ExtSimplex.map (faceInclusion f).tube.param s) = _
  rw [h, faceInclusion_param]
  exact (congrArg (· * _) inv_one).trans (one_mul _)

variable (r J) in
/-- The restrictions of a cell along its simplices with frames, as pictures to the cell. -/
def restrictions : (framedSimplices r J).Elements ⥤ (picturesTo r J).Elements where
  obj w := ⟨(framesOver r).elementsMk (op (PictureCell.mk (J.restrictParam (simplexOperator w))))
    w.2.2, (restrictPicture J (simplexOperator w)).op⟩
  map f := ⟨⟨(faceInclusion f).op, map_faceInclusion f⟩,
    congrArg Quiver.Hom.op (faceInclusion_comp f)⟩
  map_id w := Subtype.ext (Subtype.ext (congrArg Quiver.Hom.op
    (eq_faceInclusion (𝟙 w) (Category.id_comp _) rfl).symm))
  map_comp f g := Subtype.ext (Subtype.ext (congrArg Quiver.Hom.op
    (eq_faceInclusion (f ≫ g) (g := faceInclusion g ≫ faceInclusion f)
      (by rw [Category.assoc, faceInclusion_comp, faceInclusion_comp])
      (congrArg₂ OrderHom.comp (faceInclusion_param f) (faceInclusion_param g))).symm))

/-! ### The simplices of pictures -/

/-- The frames that a picture turns to given ones, when it keeps the simplex of parameters. -/
def turnBack {K L : PictureCell} (g : K ⟶ L) (z : (framesOver r).obj (op K)) :
    (frameSSet ⊗ operatorSSet r).obj (op (pictureParam.obj K)) :=
  (fun i => ⟨fun s => g.rot s * z.1 i s, g.rot.continuous.mul (z.1 i).continuous⟩, z.2)

/-- Pictures act on these frames by their operators. -/
theorem map_turnBack {K L N : PictureCell} (φ : L ⟶ K) (g : K ⟶ N) (z : (framesOver r).obj (op K)) :
    (frameSSet ⊗ operatorSSet r).map (pictureParam.map φ).op (turnBack g z) =
      turnBack (φ ≫ g) ((framesOver r).map φ.op z) := by
  refine Prod.ext (funext fun i => ContinuousMap.ext fun s => ?_) rfl
  change _ = g.rot (ExtSimplex.map φ.tube.param s) * φ.rot s * ((φ.rot s)⁻¹ * _)
  rw [mul_assoc, mul_inv_cancel_left]
  rfl

variable (r J) in
/-- The simplices of the parameters along which pictures to a cell go, with the frames that the
pictures turn to those of their sources. -/
def simplices : (picturesTo r J).Elements ⥤ (framedSimplices r J).Elements where
  obj q := (framedSimplices r J).elementsMk (op (pictureParam.obj q.1.1.unop))
    ⟨SSet.stdSimplex.objEquiv.symm (pictureParam.map q.2.unop), turnBack q.2.unop q.1.2⟩
  map u := ⟨(pictureParam.map u.1.1.unop).op, Prod.ext
    (congrArg (fun g => SSet.stdSimplex.objEquiv.symm (pictureParam.map g))
      (congrArg Quiver.Hom.unop u.2))
    ((map_turnBack _ _ _).trans (congrArg₂ turnBack (congrArg Quiver.Hom.unop u.2) u.1.2))⟩
  map_id _ := Subtype.ext (congrArg Quiver.Hom.op (pictureParam.map_id _))
  map_comp _ _ := Subtype.ext (congrArg Quiver.Hom.op (pictureParam.map_comp _ _))

/-- A simplex with frames is the one along which the restriction goes. -/
def restrictions.unit : 𝟭 _ ⟶ restrictions r J ⋙ simplices r J where
  app w := ⟨𝟙 w.1, ((framedSimplices r J).map_id_apply _ _).trans (Prod.ext rfl (Prod.ext
    (funext fun _ => ContinuousMap.ext fun _ => (one_mul _).symm) rfl))⟩
  naturality w w' f := Subtype.ext <| (Category.comp_id f.1).trans <| Eq.trans
    (congrArg (fun α => Quiver.Hom.op (show w'.1.unop ⟶ w.1.unop from SimplexCategory.Hom.mk α))
      (faceInclusion_param f).symm) (Category.id_comp _).symm

variable (q : (picturesTo r J).Elements)

/-- A picture factors uniquely through the restriction along its operator. -/
theorem existsUnique_factor :
    ∃! g : q.1.1.unop ⟶ PictureCell.mk (J.restrictParam (simplexOperator ((simplices r J).obj q))),
      g ≫ restrictPicture J _ = q.2.unop ∧ g.tube.param = OrderHom.id :=
  exists_unique_factor_restrictPicture q.2.unop OrderHom.id rfl

/-- The factor of a picture that keeps the simplex of parameters. -/
def factor :
    q.1.1.unop ⟶ PictureCell.mk (J.restrictParam (simplexOperator ((simplices r J).obj q))) :=
  (existsUnique_factor q).choose

/-- The factorisation. -/
theorem factor_comp : factor q ≫ restrictPicture J _ = q.2.unop :=
  (existsUnique_factor q).choose_spec.1.1

/-- The operator of the factor. -/
theorem factor_param : (factor q).tube.param = OrderHom.id :=
  (existsUnique_factor q).choose_spec.1.2

/-- The factor turns the frames of the restriction to those of the source. -/
theorem map_factor : (framesOver r).map (factor q).op (turnBack q.2.unop q.1.2) = q.1.2 := by
  have h : (factor q).rot = q.2.unop.rot :=
    (comp_restrictPicture (factor q)).2.2.1.symm.trans (congrArg (fun g => g.rot) (factor_comp q))
  refine Prod.ext (funext fun i => ContinuousMap.ext fun s => ?_)
    (congrArg (OrderHom.comp q.1.2.2) (factor_param q))
  change ((factor q).rot s)⁻¹ * (turnBack q.2.unop q.1.2).1 ((factor q).tube.param i)
    (ExtSimplex.map (factor q).tube.param s) = _
  rw [factor_param, h]
  exact (congrArg (fun t => (q.2.unop.rot s)⁻¹ * (turnBack q.2.unop q.1.2).1 i t)
    (ExtSimplex.map_id s)).trans (inv_mul_cancel_left _ _)

/-- Pictures factor through restrictions. -/
def restrictions.counit : simplices r J ⋙ restrictions r J ⟶ 𝟭 _ where
  app q := ⟨⟨(factor q).op, map_factor q⟩, congrArg Quiver.Hom.op (factor_comp q)⟩
  naturality q q' u := by
    have h : u.1.1.unop ≫ q.2.unop = q'.2.unop := congrArg Quiver.Hom.unop u.2
    refine Subtype.ext (Subtype.ext (congrArg Quiver.Hom.op ((exists_unique_factor_restrictPicture
      (α := simplexOperator ((simplices r J).obj q)) q'.2.unop u.1.1.unop.tube.param
        (congrArg (fun g => g.tube.param) h.symm)).unique
          (y₁ := factor q' ≫ faceInclusion ((simplices r J).map u))
          (y₂ := u.1.1.unop ≫ factor q) ⟨?_, ?_⟩ ⟨?_, ?_⟩)))
    · exact (Category.assoc _ _ _).trans ((congrArg (factor q' ≫ ·) (faceInclusion_comp _)).trans
        (factor_comp q'))
    · exact congrArg₂ OrderHom.comp (faceInclusion_param _) (factor_param q')
    · exact (Category.assoc _ _ _).trans ((congrArg (u.1.1.unop ≫ ·) (factor_comp q)).trans h)
    · exact congrArg (OrderHom.comp · u.1.1.unop.tube.param) (factor_param q)

/-- The triangle identity at the restrictions. -/
theorem restrictions.triangle (w : (framedSimplices r J).Elements) :
    (restrictions r J).map (restrictions.unit.app w) ≫
      restrictions.counit.app ((restrictions r J).obj w) = 𝟙 _ := by
  refine Subtype.ext (Subtype.ext (congrArg Quiver.Hom.op ((exists_unique_factor_restrictPicture
    (α := simplexOperator w) (restrictPicture J (simplexOperator w)) OrderHom.id
      (OrderHom.comp_id _).symm).unique
        (y₁ := factor ((restrictions r J).obj w) ≫ faceInclusion (restrictions.unit.app w))
        ⟨?_, ?_⟩ ⟨Category.id_comp _, rfl⟩)))
  · exact (Category.assoc _ _ _).trans ((congrArg (factor ((restrictions r J).obj w) ≫ ·)
      (faceInclusion_comp _)).trans (factor_comp _))
  · exact congrArg₂ OrderHom.comp (faceInclusion_param _) (factor_param _)

end Supplements
