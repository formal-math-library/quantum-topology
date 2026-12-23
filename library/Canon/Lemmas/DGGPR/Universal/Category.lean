/-
The category of admissible decorated cobordisms.
-/
import Canon.Lemmas.DGGPR.Operations.Gluing
import Canon.Lemmas.DGGPR.Universal.Laws
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The category of admissible decorated cobordisms

Given the laws of gluing, disjoint union and mapping cylinders, decorated surfaces and
diffeomorphism classes of admissible decorated cobordisms form a symmetric monoidal category.
The identities and the structural isomorphisms are classes of mapping cylinders.

## Main definitions

* `DGGPR.Cob L`: the decorated surfaces as objects of this category.
* `DGGPR.Cob.homMk`: the morphism of an admissible decorated cobordism.
* `DGGPR.Cob.isoMk`: the isomorphism of an isomorphism of decorated surfaces.

## Main results

* `DGGPR.Cob.homMk_comp`, `DGGPR.Cob.homMk_tensor`, `DGGPR.Cob.ofIso_eq_homMk`.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A decorated surface, as an object of the category of admissible decorated cobordisms with
laws `L`. -/
structure Cob (L : CobordismLaws C) where
  /-- The decorated surface. -/
  surface : DecoratedSurface C

namespace Cob

variable {L : CobordismLaws C}

/-- Diffeomorphism of admissible decorated cobordisms. -/
def admissibleSetoid (S T : DecoratedSurface C) :
    Setoid {M : DecoratedCobordism S T // M.IsAdmissible} where
  r M N := M.1.IsDiffeomorphic N.1
  iseqv := ⟨fun M => DecoratedCobordism.isDiffeomorphic_refl M.1, .symm, .trans⟩

/-- A chosen gluing of two admissible decorated cobordisms. -/
def glue {S T U : DecoratedSurface C} (M : {M : DecoratedCobordism S T // M.IsAdmissible})
    (N : {N : DecoratedCobordism T U // N.IsAdmissible}) :
    {X : DecoratedCobordism S U // X.IsAdmissible} :=
  ⟨(DecoratedCobordism.exists_isGluing M.1 N.1).choose,
    (DecoratedCobordism.exists_isGluing M.1 N.1).choose_spec.isAdmissible M.2 N.2⟩

theorem isGluing_glue {S T U : DecoratedSurface C}
    (M : {M : DecoratedCobordism S T // M.IsAdmissible})
    (N : {N : DecoratedCobordism T U // N.IsAdmissible}) : M.1.IsGluing N.1 (glue M N).1 :=
  (DecoratedCobordism.exists_isGluing M.1 N.1).choose_spec

variable (L) in
/-- A chosen mapping cylinder of an isomorphism of decorated surfaces. -/
def cylinder {S T : DecoratedSurface C} (g : SurfaceIso S T) :
    {A : DecoratedCobordism S T // A.IsAdmissible} :=
  ⟨(L.exists_cylinder g).choose, (L.exists_cylinder g).choose_spec.1⟩

theorem isMappingCylinder_cylinder {S T : DecoratedSurface C} (g : SurfaceIso S T) :
    (cylinder L g).1.IsMappingCylinder g.toDiffeomorph :=
  (L.exists_cylinder g).choose_spec.2

variable (L) in
/-- A chosen disjoint union of two admissible decorated cobordisms. -/
def union {S T S' T' : DecoratedSurface C} (M : {M : DecoratedCobordism S T // M.IsAdmissible})
    (N : {N : DecoratedCobordism S' T' // N.IsAdmissible}) :
    {U : DecoratedCobordism (S.sum S') (T.sum T') // U.IsAdmissible} :=
  ⟨(L.exists_union M.1 N.1 M.2 N.2).choose, (L.exists_union M.1 N.1 M.2 N.2).choose_spec.1⟩

theorem isDisjointUnion_union {S T S' T' : DecoratedSurface C}
    (M : {M : DecoratedCobordism S T // M.IsAdmissible})
    (N : {N : DecoratedCobordism S' T' // N.IsAdmissible}) :
    M.1.IsDisjointUnion N.1 (union L M N).1 :=
  (L.exists_union M.1 N.1 M.2 N.2).choose_spec.2

instance category : Category (Cob L) where
  Hom S T := Quotient (admissibleSetoid S.surface T.surface)
  id S := Quotient.mk _ (cylinder L (SurfaceIso.refl S.surface))
  comp f g := Quotient.map₂ glue (fun _ _ h _ _ h' =>
    L.gluing_congr _ _ _ _ _ _ h h' (isGluing_glue _ _) (isGluing_glue _ _)) f g
  id_comp := by
    rintro S T ⟨M⟩
    exact Quotient.sound (L.refl_gluing _ _ _ (isMappingCylinder_cylinder _) (isGluing_glue _ _))
  comp_id := by
    rintro S T ⟨M⟩
    exact Quotient.sound (L.gluing_refl _ _ _ (isMappingCylinder_cylinder _) (isGluing_glue _ _))
  assoc := by
    rintro R S T U ⟨M⟩ ⟨N⟩ ⟨P⟩
    exact Quotient.sound (L.gluing_assoc _ _ _ _ _ _ _ (isGluing_glue _ _) (isGluing_glue _ _)
      (isGluing_glue _ _) (isGluing_glue _ _))

variable {S T U S' T' U' : Cob L}

/-- The morphism of an admissible decorated cobordism. -/
def homMk (M : DecoratedCobordism S.surface T.surface) (h : M.IsAdmissible) : S ⟶ T :=
  Quotient.mk (admissibleSetoid S.surface T.surface) ⟨M, h⟩

theorem exists_homMk (f : S ⟶ T) : ∃ M h, homMk M h = f := by
  obtain ⟨⟨M, h⟩⟩ := f
  exact ⟨M, h, rfl⟩

theorem homMk_congr {M N : DecoratedCobordism S.surface T.surface} (hM : M.IsAdmissible)
    (hN : N.IsAdmissible) (h : M.IsDiffeomorphic N) : homMk M hM = homMk N hN :=
  Quotient.sound h

/-- A gluing represents the composite. -/
theorem homMk_comp {M : DecoratedCobordism S.surface T.surface}
    {N : DecoratedCobordism T.surface U.surface} {X : DecoratedCobordism S.surface U.surface}
    (hM : M.IsAdmissible) (hN : N.IsAdmissible) (hX : X.IsAdmissible) (h : M.IsGluing N X) :
    homMk M hM ≫ homMk N hN = homMk X hX :=
  Quotient.sound (L.gluing_congr _ _ _ _ _ _ (DecoratedCobordism.isDiffeomorphic_refl _)
    (DecoratedCobordism.isDiffeomorphic_refl _) (isGluing_glue _ _) h)

/-- The morphism of an isomorphism of decorated surfaces. -/
def ofIso (g : SurfaceIso S.surface T.surface) : S ⟶ T :=
  Quotient.mk _ (cylinder L g)

/-- Every mapping cylinder represents the morphism of the isomorphism. -/
theorem ofIso_eq_homMk (g : SurfaceIso S.surface T.surface)
    {A : DecoratedCobordism S.surface T.surface} (hA : A.IsAdmissible)
    (h : A.IsMappingCylinder g.toDiffeomorph) : ofIso g = homMk A hA :=
  Quotient.sound (L.cylinder_congr g _ _ (isMappingCylinder_cylinder _) h)

@[simp]
theorem ofIso_refl (S : Cob L) : ofIso (SurfaceIso.refl S.surface) = 𝟙 S :=
  rfl

theorem ofIso_comp_ofIso (g : SurfaceIso S.surface T.surface) (h : SurfaceIso T.surface U.surface) :
    ofIso g ≫ ofIso h = ofIso (g.trans h) :=
  Quotient.sound (L.cylinder_gluing _ _ _ _ _ _ (isMappingCylinder_cylinder _)
    (isMappingCylinder_cylinder _) (isGluing_glue _ _) (isMappingCylinder_cylinder _))

/-- The isomorphism of an isomorphism of decorated surfaces. -/
@[simps]
def isoMk (g : SurfaceIso S.surface T.surface) : S ≅ T where
  hom := ofIso g
  inv := ofIso g.symm
  hom_inv_id := by rw [ofIso_comp_ofIso, SurfaceIso.trans_symm, ofIso_refl]
  inv_hom_id := by rw [ofIso_comp_ofIso, SurfaceIso.symm_trans, ofIso_refl]

/-- The disjoint union of two morphisms. -/
def sumHom (f : S ⟶ T) (g : S' ⟶ T') :
    (⟨S.surface.sum S'.surface⟩ : Cob L) ⟶ ⟨T.surface.sum T'.surface⟩ :=
  Quotient.map₂ (union L) (fun _ _ h _ _ h' =>
    L.union_congr _ _ _ _ _ _ h h' (isDisjointUnion_union _ _) (isDisjointUnion_union _ _)) f g

theorem sumHom_ofIso (g : SurfaceIso S.surface T.surface) (h : SurfaceIso S'.surface T'.surface) :
    sumHom (ofIso g) (ofIso h) = ofIso (g.sumCongr h) :=
  Quotient.sound (L.cylinder_union _ _ _ _ _ _ (isMappingCylinder_cylinder _)
    (isMappingCylinder_cylinder _) (isDisjointUnion_union _ _) (isMappingCylinder_cylinder _))

theorem sumHom_id (S T : Cob L) : sumHom (𝟙 S) (𝟙 T) = 𝟙 _ := by
  rw [← ofIso_refl S, ← ofIso_refl T, sumHom_ofIso, ← ofIso_refl]
  exact congrArg ofIso (SurfaceIso.ext_apply (by rintro (x | x) <;> rfl))

theorem sumHom_comp (f : S ⟶ T) (g : T ⟶ U) (f' : S' ⟶ T') (g' : T' ⟶ U') :
    sumHom (f ≫ g) (f' ≫ g') = sumHom f f' ≫ sumHom g g' := by
  induction f using Quotient.inductionOn with | _ M => ?_
  induction g using Quotient.inductionOn with | _ N => ?_
  induction f' using Quotient.inductionOn with | _ M' => ?_
  induction g' using Quotient.inductionOn with | _ N' => ?_
  exact Quotient.sound (DecoratedCobordism.IsDiffeomorphic.symm
    (L.union_gluing _ _ _ _ _ _ _ _ _ _ (isGluing_glue _ _) (isGluing_glue _ _)
      (isDisjointUnion_union _ _) (isDisjointUnion_union _ _) (isGluing_glue _ _)
      (isDisjointUnion_union _ _)))

theorem sumHom_comm (f : S ⟶ T) (g : S' ⟶ T') :
    sumHom f g ≫ ofIso (SurfaceIso.sumComm T.surface T'.surface) =
      ofIso (SurfaceIso.sumComm S.surface S'.surface) ≫ sumHom g f := by
  induction f using Quotient.inductionOn with | _ M => ?_
  induction g using Quotient.inductionOn with | _ N => ?_
  exact Quotient.sound (L.comm_natural _ _ _ _ _ _ _ _ (isDisjointUnion_union _ _)
    (isDisjointUnion_union _ _) (isMappingCylinder_cylinder _) (isMappingCylinder_cylinder _)
    (isGluing_glue _ _) (isGluing_glue _ _))

theorem sumHom_sumEmpty (f : S ⟶ T) :
    sumHom f (𝟙 (⟨DecoratedSurface.empty⟩ : Cob L)) ≫ ofIso (SurfaceIso.sumEmpty T.surface) =
      ofIso (SurfaceIso.sumEmpty S.surface) ≫ f := by
  induction f using Quotient.inductionOn with | _ M => ?_
  exact Quotient.sound (L.empty_natural _ _ _ _ _ _ _ (isMappingCylinder_cylinder _)
    (isDisjointUnion_union _ _) (isMappingCylinder_cylinder _) (isMappingCylinder_cylinder _)
    (isGluing_glue _ _) (isGluing_glue _ _))

/-- The left unit is the symmetry followed by the right unit. -/
theorem ofIso_emptySum (X : Cob L) :
    ofIso (S := ⟨DecoratedSurface.empty.sum X.surface⟩) (T := X)
        (SurfaceIso.emptySum X.surface) =
      ofIso (T := ⟨X.surface.sum DecoratedSurface.empty⟩)
          (SurfaceIso.sumComm DecoratedSurface.empty X.surface) ≫
        ofIso (SurfaceIso.sumEmpty X.surface) := by
  refine ((ofIso_comp_ofIso _ _).trans (congrArg ofIso (SurfaceIso.ext_apply ?_))).symm
  rintro (x | x)
  · exact isEmptyElim (α := (DecoratedSurface.empty : DecoratedSurface C).surface.carrier) x
  · rfl

instance monoidalCategoryStruct : MonoidalCategoryStruct (Cob L) where
  tensorObj S T := ⟨S.surface.sum T.surface⟩
  whiskerLeft S _ _ g := sumHom (𝟙 S) g
  whiskerRight f T := sumHom f (𝟙 T)
  tensorHom f g := sumHom f g
  tensorUnit := ⟨DecoratedSurface.empty⟩
  associator S T U := isoMk (SurfaceIso.sumAssoc S.surface T.surface U.surface)
  leftUnitor S := isoMk (SurfaceIso.emptySum S.surface)
  rightUnitor S := isoMk (SurfaceIso.sumEmpty S.surface)

theorem sumHom_ofIso_id (g : SurfaceIso S.surface T.surface) (U : Cob L) :
    sumHom (ofIso g) (𝟙 U) = ofIso (g.sumCongr (SurfaceIso.refl U.surface)) := by
  rw [← sumHom_ofIso, ofIso_refl]

theorem sumHom_id_ofIso (U : Cob L) (g : SurfaceIso S.surface T.surface) :
    sumHom (𝟙 U) (ofIso g) = ofIso ((SurfaceIso.refl U.surface).sumCongr g) := by
  rw [← sumHom_ofIso, ofIso_refl]

instance monoidalCategory : MonoidalCategory (Cob L) :=
  .ofTensorHom
    (id_tensorHom_id := sumHom_id)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => (sumHom_comp f₁ g₁ f₂ g₂).symm)
    (associator_naturality := fun f g h => by
      induction f using Quotient.inductionOn with | _ M => ?_
      induction g using Quotient.inductionOn with | _ N => ?_
      induction h using Quotient.inductionOn with | _ P => ?_
      exact Quotient.sound (L.assoc_natural _ _ _ _ _ _ _ _ _ _ _ (isDisjointUnion_union _ _)
        (isDisjointUnion_union _ _) (isDisjointUnion_union _ _) (isDisjointUnion_union _ _)
        (isMappingCylinder_cylinder _) (isMappingCylinder_cylinder _) (isGluing_glue _ _)
        (isGluing_glue _ _)))
    (leftUnitor_naturality := fun {S T} f => (congrArg (sumHom _ f ≫ ·) (ofIso_emptySum T)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (sumHom_comm (𝟙 _) f)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sumHom_sumEmpty f)).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (ofIso_emptySum S).symm)))))))
    (rightUnitor_naturality := sumHom_sumEmpty)
    (pentagon := fun W X Y Z => by
      show sumHom (ofIso _) (𝟙 Z) ≫ ofIso _ ≫ sumHom (𝟙 W) (ofIso _) = ofIso _ ≫ ofIso _
      simp only [sumHom_ofIso_id, sumHom_id_ofIso]
      refine Eq.trans ((congrArg (_ ≫ ·) (ofIso_comp_ofIso _ _)).trans (ofIso_comp_ofIso _ _))
        ((congrArg (ofIso (L := L)) (SurfaceIso.ext_apply ?_)).trans (ofIso_comp_ofIso _ _).symm)
      rintro (((x | x) | x) | x) <;> rfl)
    (triangle := fun X Y => by
      show ofIso _ ≫ sumHom (𝟙 X) (ofIso _) = sumHom (ofIso _) (𝟙 Y)
      simp only [sumHom_ofIso_id, sumHom_id_ofIso]
      refine (ofIso_comp_ofIso _ _).trans (congrArg (ofIso (L := L)) (SurfaceIso.ext_apply ?_))
      rintro ((x | x) | x)
      · rfl
      · exact isEmptyElim (α := (DecoratedSurface.empty : DecoratedSurface C).surface.carrier) x
      · rfl)

/-- A disjoint union represents the tensor product. -/
theorem homMk_tensor {M : DecoratedCobordism S.surface T.surface}
    {N : DecoratedCobordism S'.surface T'.surface}
    {U : DecoratedCobordism (S.surface.sum S'.surface) (T.surface.sum T'.surface)}
    (hM : M.IsAdmissible) (hN : N.IsAdmissible) (hU : U.IsAdmissible)
    (h : M.IsDisjointUnion N U) : homMk M hM ⊗ₘ homMk N hN = homMk U hU :=
  Quotient.sound (L.union_congr _ _ _ _ _ _ (DecoratedCobordism.isDiffeomorphic_refl _)
    (DecoratedCobordism.isDiffeomorphic_refl _) (isDisjointUnion_union _ _) h)

instance symmetricCategory : SymmetricCategory (Cob L) where
  braiding S T := isoMk (SurfaceIso.sumComm S.surface T.surface)
  braiding_naturality_right S _ _ g := sumHom_comm (𝟙 S) g
  braiding_naturality_left f T := sumHom_comm f (𝟙 T)
  hexagon_forward X Y Z := by
    show ofIso _ ≫ ofIso _ ≫ ofIso _ = sumHom (ofIso _) (𝟙 Z) ≫ ofIso _ ≫ sumHom (𝟙 Y) (ofIso _)
    simp only [sumHom_ofIso_id, sumHom_id_ofIso]
    refine Eq.trans ((congrArg (_ ≫ ·) (ofIso_comp_ofIso _ _)).trans (ofIso_comp_ofIso _ _))
      ((congrArg (ofIso (L := L)) (SurfaceIso.ext_apply ?_)).trans (Eq.symm ((congrArg (_ ≫
          ·) (ofIso_comp_ofIso _ _)).trans (ofIso_comp_ofIso _ _))))
    rintro ((x | x) | x) <;> rfl
  hexagon_reverse X Y Z := by
    show ofIso _ ≫ ofIso _ ≫ ofIso _ = sumHom (𝟙 X) (ofIso _) ≫ ofIso _ ≫ sumHom (ofIso _) (𝟙 Y)
    simp only [sumHom_ofIso_id, sumHom_id_ofIso]
    refine Eq.trans ((congrArg (_ ≫ ·) (ofIso_comp_ofIso _ _)).trans (ofIso_comp_ofIso _ _))
      ((congrArg (ofIso (L := L)) (SurfaceIso.ext_apply ?_)).trans (Eq.symm ((congrArg (_ ≫
          ·) (ofIso_comp_ofIso _ _)).trans (ofIso_comp_ofIso _ _))))
    rintro (x | x | x) <;> rfl
  symmetry X Y := by
    show ofIso _ ≫ ofIso _ = 𝟙 (X ⊗ Y)
    rw [ofIso_comp_ofIso, ← ofIso_refl]
    refine congrArg ofIso (SurfaceIso.ext_apply ?_)
    rintro (x | x) <;> rfl

end Cob

end DGGPR

end
