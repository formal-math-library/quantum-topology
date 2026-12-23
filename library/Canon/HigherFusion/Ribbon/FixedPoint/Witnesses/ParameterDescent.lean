import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.FrameDescent

/-!
# Descent along the simplices of a contractible simplicial set

Let a diagram on boxes with a simplex of a contractible simplicial set be injectively fibrant and
only depend on the simplex of parameters up to weak equivalence.  Then its sections over all the
simplices are equivalent to its value at each of them.

## Main definitions

* `Supplements.simplicesOver P X`: the simplices of `X` over the parameters of the elements of `P`.
* `Supplements.elementRestrictions X c`: the restrictions of an element along the simplices of its
  parameters.

## Main result

* `Supplements.isWeakEquivalence_counit_simplicesOver`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord HigherFusion
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace Supplements

/-- The simplices of a simplicial set over the parameters of the elements of a diagram on boxes. -/
abbrev simplicesOver (P : PictureCellᵒᵖ ⥤ Type) (X : SSet.{0}) : P.Elements ⥤ Type :=
  CategoryOfElements.π P ⋙ pictureParam.op ⋙ X

variable {P : PictureCellᵒᵖ ⥤ Type} (X : SSet.{0}) (c : P.Elements)

/-- The restrictions of an element along the simplices of its parameters. -/
noncomputable def elementRestrictions :
    (Δ[c.1.unop.cell.dim] ⊗ X).Elements ⥤ ArrowsTo (simplicesOver P X) c where
  obj w := ⟨(simplicesOver P X).elementsMk
      (P.elementsMk (op (PictureCell.mk (c.1.unop.cell.restrictParam (simplexOperator w))))
        (P.map (restrictPicture c.1.unop.cell (simplexOperator w)).op c.2)) w.2.2,
    elementsPush P (restrictPicture c.1.unop.cell (simplexOperator w)).op c.2⟩
  map {w w'} f := ⟨⟨⟨(faceInclusion f).op, by
      refine (P.map_comp_apply (restrictPicture c.1.unop.cell (simplexOperator w)).op
        (faceInclusion f).op c.2).symm.trans ?_
      rw [← op_comp, faceInclusion_comp]⟩,
    (congrArg (fun θ => X.map (Quiver.Hom.op (show w'.1.unop ⟶ w.1.unop from
      SimplexCategory.Hom.mk θ)) w.2.2) (faceInclusion_param f)).trans (congrArg Prod.snd f.2)⟩,
    Subtype.ext (congrArg Quiver.Hom.op (faceInclusion_comp f))⟩
  map_id w := Subtype.ext (Subtype.ext (Subtype.ext (congrArg Quiver.Hom.op
    (eq_faceInclusion (𝟙 w) (Category.id_comp _) rfl).symm)))
  map_comp f g := Subtype.ext (Subtype.ext (Subtype.ext (congrArg Quiver.Hom.op
    (eq_faceInclusion (f ≫ g) (g := faceInclusion g ≫ faceInclusion f)
      (by rw [Category.assoc, faceInclusion_comp, faceInclusion_comp])
      (congrArg₂ OrderHom.comp (faceInclusion_param f) (faceInclusion_param g))).symm)))

/-- The simplices of the parameters of an element along which arrows from it go. -/
noncomputable def elementSimplices :
    ArrowsTo (simplicesOver P X) c ⥤ (Δ[c.1.unop.cell.dim] ⊗ X).Elements where
  obj q := (Δ[c.1.unop.cell.dim] ⊗ X).elementsMk (op (pictureParam.obj q.1.1.1.unop))
    ⟨SSet.stdSimplex.objEquiv.symm (pictureParam.map q.2.1.unop), q.1.2⟩
  map {_ q'} u := ⟨(pictureParam.map u.1.1.1.unop).op, Prod.ext
    (congrArg (fun g : c ⟶ q'.1.1 => SSet.stdSimplex.objEquiv.symm (pictureParam.map g.1.unop))
      u.2) u.1.2⟩
  map_id _ := Subtype.ext (congrArg Quiver.Hom.op (pictureParam.map_id _))
  map_comp _ _ := Subtype.ext (congrArg Quiver.Hom.op (pictureParam.map_comp _ _))

/-- A simplex of parameters is the one along which the restriction goes. -/
noncomputable def elementRestrictions.unit : 𝟭 _ ⟶ elementRestrictions X c ⋙ elementSimplices X c where
  app w := ⟨𝟙 w.1, (Δ[c.1.unop.cell.dim] ⊗ X : SSet.{0}).map_id_apply _ _⟩
  naturality w w' f := Subtype.ext <| (Category.comp_id f.1).trans <| Eq.trans
    (congrArg (fun α => Quiver.Hom.op (show w'.1.unop ⟶ w.1.unop from SimplexCategory.Hom.mk α))
      (faceInclusion_param f).symm) (Category.id_comp _).symm

section Factor

variable {X c} (q : ArrowsTo (simplicesOver P X) c)

/-- An arrow from an element factors uniquely through the restriction along its operator. -/
theorem existsUnique_restrictionFactor : ∃! g : q.1.1.1.unop ⟶ PictureCell.mk
      (c.1.unop.cell.restrictParam (simplexOperator ((elementSimplices X c).obj q))),
    g ≫ restrictPicture c.1.unop.cell _ = q.2.1.unop ∧ g.tube.param = OrderHom.id :=
  exists_unique_factor_restrictPicture q.2.1.unop OrderHom.id rfl

/-- The factor of an arrow that keeps the simplex of parameters. -/
noncomputable def restrictionFactor : q.1.1.1.unop ⟶ PictureCell.mk
    (c.1.unop.cell.restrictParam (simplexOperator ((elementSimplices X c).obj q))) :=
  (existsUnique_restrictionFactor q).choose

/-- The factorisation. -/
theorem restrictionFactor_comp :
    restrictionFactor q ≫ restrictPicture c.1.unop.cell _ = q.2.1.unop :=
  (existsUnique_restrictionFactor q).choose_spec.1.1

/-- The operator of the factor. -/
theorem restrictionFactor_param : (restrictionFactor q).tube.param = OrderHom.id :=
  (existsUnique_restrictionFactor q).choose_spec.1.2

/-- The factor goes from the restriction of the element to the target of the arrow. -/
theorem map_restrictionFactor : P.map (restrictionFactor q).op (P.map (restrictPicture
    c.1.unop.cell (simplexOperator ((elementSimplices X c).obj q))).op c.2) = q.1.1.2 := by
  refine (P.map_comp_apply (restrictPicture c.1.unop.cell
    (simplexOperator ((elementSimplices X c).obj q))).op (restrictionFactor q).op c.2).symm.trans ?_
  rw [← op_comp, restrictionFactor_comp]
  exact q.2.2

end Factor

/-- Arrows factor through restrictions. -/
noncomputable def elementRestrictions.counit : elementSimplices X c ⋙ elementRestrictions X c ⟶ 𝟭 _ where
  app q := ⟨⟨⟨(restrictionFactor q).op, map_restrictionFactor q⟩,
    (congrArg (fun θ => X.map (Quiver.Hom.op (show pictureParam.obj q.1.1.1.unop ⟶
      pictureParam.obj q.1.1.1.unop from SimplexCategory.Hom.mk θ)) q.1.2)
        (restrictionFactor_param q)).trans (X.map_id_apply _ _)⟩,
    Subtype.ext (congrArg Quiver.Hom.op (restrictionFactor_comp q))⟩
  naturality q q' u := by
    have h : u.1.1.1.unop ≫ q.2.1.unop = q'.2.1.unop :=
      congrArg (fun g : c ⟶ q'.1.1 => g.1.unop) u.2
    refine Subtype.ext (Subtype.ext (Subtype.ext (congrArg Quiver.Hom.op
      ((exists_unique_factor_restrictPicture (α := simplexOperator ((elementSimplices X c).obj q))
        q'.2.1.unop u.1.1.1.unop.tube.param (congrArg (fun g => g.tube.param) h.symm)).unique
          (y₁ := restrictionFactor q' ≫ faceInclusion ((elementSimplices X c).map u))
          (y₂ := u.1.1.1.unop ≫ restrictionFactor q) ⟨?_, ?_⟩ ⟨?_, ?_⟩))))
    · exact (Category.assoc _ _ _).trans ((congrArg (restrictionFactor q' ≫ ·)
        (faceInclusion_comp _)).trans (restrictionFactor_comp q'))
    · exact congrArg₂ OrderHom.comp (faceInclusion_param _) (restrictionFactor_param q')
    · exact (Category.assoc _ _ _).trans
        ((congrArg (u.1.1.1.unop ≫ ·) (restrictionFactor_comp q)).trans h)
    · exact congrArg (OrderHom.comp · u.1.1.1.unop.tube.param) (restrictionFactor_param q)

/-- The triangle identity at the restrictions. -/
theorem elementRestrictions.triangle (w : (Δ[c.1.unop.cell.dim] ⊗ X).Elements) :
    (elementRestrictions X c).map ((elementRestrictions.unit X c).app w) ≫
      (elementRestrictions.counit X c).app ((elementRestrictions X c).obj w) = 𝟙 _ := by
  refine Subtype.ext (Subtype.ext (Subtype.ext (congrArg Quiver.Hom.op
    ((exists_unique_factor_restrictPicture (α := simplexOperator w)
      (restrictPicture c.1.unop.cell (simplexOperator w)) OrderHom.id
        (OrderHom.comp_id _).symm).unique (y₁ := restrictionFactor ((elementRestrictions X c).obj w) ≫
          faceInclusion ((elementRestrictions.unit X c).app w))
        ⟨?_, ?_⟩ ⟨Category.id_comp _, rfl⟩))))
  · exact (Category.assoc _ _ _).trans
      ((congrArg (restrictionFactor ((elementRestrictions X c).obj w) ≫ ·)
        (faceInclusion_comp _)).trans (restrictionFactor_comp _))
  · exact congrArg₂ OrderHom.comp (faceInclusion_param _) (restrictionFactor_param _)

variable {X c}

/-- The graph of a simplex of a contractible simplicial set is anodyne. -/
theorem anodyneExtensions_graph (hX : IsWeakEquivalence (toUnit X)) {n : ℕ} (x : X _⦋n⦌) :
    SSet.anodyneExtensions ((SSet.yonedaEquiv (X := Δ[n] ⊗ X)).symm
      (SSet.stdSimplex.objEquiv.symm (𝟙 _), x)) := by
  have h : (SSet.yonedaEquiv (X := Δ[n] ⊗ X)).symm (SSet.stdSimplex.objEquiv.symm (𝟙 _), x) ≫
      fst Δ[n] X = 𝟙 _ := by
    refine (SSet.yonedaEquiv_symm_comp _ _).trans (SSet.yonedaEquiv.symm_apply_eq.2 rfl)
  have := mono_of_mono_fac h
  refine TangleGeneral.anodyneExtensions_of_isWeakEquivalence (.of_comp_right (g := fst Δ[n] X) ?_
    (h ▸ isWeakEquivalence_id _))
  have e : fst (Δ[n] : SSet.{0}) X = Δ[n] ◁ toUnit X ≫ fst _ _ := (whiskerLeft_fst _ _).symm
  rw [e]
  exact (hX.tensor_left _).comp (isWeakEquivalence_of_isIso (ρ_ (Δ[n] : SSet.{0})).hom)

/-- **Descent along the simplices of a contractible simplicial set.** If a diagram is injectively
fibrant and its maps along operators of cells that keep the numbers of intervals are weak
equivalences, its sections have its values. -/
theorem isWeakEquivalence_counit_simplicesOver (hX : IsWeakEquivalence (toUnit X))
    {H : (simplicesOver P X).Elements ⥤ SSet.{0}} (hH : IsInjectivelyFibrant H)
    (hc : ∀ {J K : BoxCell} (e : J ⟶ K), IsIso (BoxCell.toIndex.map e) → ∀ {x y a b}
      (f : (simplicesOver P X).elementsMk (P.elementsMk (op (BoxCell.toPicture.obj K)) x) a ⟶
        (simplicesOver P X).elementsMk (P.elementsMk (op (BoxCell.toPicture.obj J)) y) b),
        f.1.1 = (BoxCell.toPicture.map e).op → IsWeakEquivalence (H.map f))
    (w : (simplicesOver P X).Elements) : IsWeakEquivalence ((descend.counit H).app w) := by
  let c := w.1
  let J : Cell := c.1.unop.cell
  have hT (v : (Δ[J.dim] ⊗ X).Elements) : ∀ (m : SimplexCategoryᵒᵖ)
      (b : (Δ[J.dim] ⊗ X : SSet.{0}).obj m) (θ : v.1 ⟶ m)
      (hθ : (Δ[J.dim] ⊗ X : SSet.{0}).map θ v.2 = b),
        IsWeakEquivalence (H.map ((elementRestrictions X c).map
          (show v ⟶ (Δ[J.dim] ⊗ X : SSet.{0}).elementsMk m b from ⟨θ, hθ⟩)).1) := by
    rintro m _ θ rfl
    exact hc (restrictOperatorTo J (simplexOperator v) θ.unop.toOrderHom)
      (isIso_toIndex_map_restrictOperatorTo J _ _) _
      (congrArg Quiver.Hom.op (faceInclusion_push v θ))
  let y : (Δ[J.dim] ⊗ X : SSet.{0}) _⦋J.dim⦌ := (SSet.stdSimplex.objEquiv.symm (𝟙 _), w.2)
  have h₁ := isWeakEquivalence_of_rlp_monomorphisms (descend.rlp_monomorphisms_eval hH
    (elementRestrictions.unit X c) (elementRestrictions.counit X c)
      (elementRestrictions.triangle X c) (fun {v v'} f => hT v v'.1 v'.2 f.1 f.2) y
      (anodyneExtensions_graph hX w.2))
  let v₀ := (Δ[J.dim] ⊗ X : SSet.{0}).elementsMk _ y
  let f : w ⟶ ((elementRestrictions X c).obj v₀).1 :=
    ⟨elementsPush P (restrictPicture J (simplexOperator v₀)).op c.2, X.map_id_apply _ _⟩
  have h₂ : IsWeakEquivalence (H.map f) :=
    hc (restrictOperator J (simplexOperator v₀)) (isIso_toIndex_map_restrictOperator J _) f rfl
  refine .of_comp_right h₂ ?_
  exact (congrArg IsWeakEquivalence (descend.eval_map (H := H) (q := ⟨w, 𝟙 w.1⟩)
    (q' := (elementRestrictions X c).obj v₀)
      ⟨f, show 𝟙 w.1 ≫ f.1 = f.1 from Category.id_comp f.1⟩)).mpr h₁

end Supplements
