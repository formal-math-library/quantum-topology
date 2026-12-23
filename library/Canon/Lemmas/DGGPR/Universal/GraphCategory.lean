/-
The symmetric monoidal category of all decorated cobordisms.
-/
import Canon.Lemmas.DGGPR.LawsHold

/-!
# The category of all decorated cobordisms

Decorated surfaces and the diffeomorphism classes of all decorated cobordisms, with no condition
on their graphs, form a symmetric monoidal category under gluing and disjoint union: the laws of
`DGGPR.cobordismLaws` do not use admissibility.

## Main definitions

* `SkeinStructure.GraphBasis.GraphCob C`: the decorated surfaces as objects of this category.
* `SkeinStructure.GraphBasis.GraphCob.homMk`: the morphism of a decorated cobordism.
* `SkeinStructure.GraphBasis.GraphCob.ofIso`: the morphism of an isomorphism of surfaces.

## Main results

* `SkeinStructure.GraphBasis.GraphCob.homMk_comp`, `GraphCob.homMk_tensor`,
  `GraphCob.ofIso_eq_homMk`.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.DecoratedCobordism

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A decorated surface as an object of the category of all decorated cobordisms. -/
structure GraphCob where
  /-- The decorated surface. -/
  surface : DecoratedSurface C

namespace GraphCob

/-- Decorated cobordisms up to diffeomorphism. -/
def cobordismSetoid (S T : DecoratedSurface C) : Setoid (DecoratedCobordism S T) where
  r M N := M.IsDiffeomorphic N
  iseqv := ⟨isDiffeomorphic_refl, .symm, .trans⟩

variable {C}

/-- The class of a decorated cobordism. -/
abbrev classOf {S T : DecoratedSurface C} (M : DecoratedCobordism S T) :
    Quotient (cobordismSetoid C S T) :=
  Quotient.mk _ M

/-- The class of a gluing of two classes. -/
def glueClass {S T U : DecoratedSurface C} :
    Quotient (cobordismSetoid C S T) → Quotient (cobordismSetoid C T U) →
      Quotient (cobordismSetoid C S U) :=
  Quotient.map₂ (fun M N => (exists_isGluing M N).choose) fun _ _ h _ _ h' =>
    (cobordismLaws C).gluing_congr _ _ _ _ _ _ h h' (exists_isGluing _ _).choose_spec
      (exists_isGluing _ _).choose_spec

/-- Every gluing represents the class of the gluing. -/
theorem glueClass_classOf {S T U : DecoratedSurface C} {M : DecoratedCobordism S T}
    {N : DecoratedCobordism T U} {X : DecoratedCobordism S U} (h : M.IsGluing N X) :
    glueClass (classOf M) (classOf N) = classOf X :=
  Quotient.sound ((cobordismLaws C).gluing_congr _ _ _ _ _ _ (isDiffeomorphic_refl _)
    (isDiffeomorphic_refl _) (exists_isGluing _ _).choose_spec h)

/-- The class of the mapping cylinders of an isomorphism. -/
def isoClass {S T : DecoratedSurface C} (g : SurfaceIso S T) : Quotient (cobordismSetoid C S T) :=
  classOf (exists_isMappingCylinder g).choose

/-- Every mapping cylinder represents the class of its isomorphism. -/
theorem isoClass_eq {S T : DecoratedSurface C} {g : SurfaceIso S T}
    {A : DecoratedCobordism S T} (h : A.IsMappingCylinder g.toDiffeomorph) :
    isoClass g = classOf A :=
  Quotient.sound ((cobordismLaws C).cylinder_congr g _ _
    (exists_isMappingCylinder g).choose_spec.2 h)

/-- Decorated surfaces and classes of decorated cobordisms under gluing. -/
instance category : Category (GraphCob C) where
  Hom S T := Quotient (cobordismSetoid C S.surface T.surface)
  id S := isoClass (SurfaceIso.refl S.surface)
  comp f g := glueClass f g
  id_comp {S _} f := by
    induction f using Quotient.inductionOn with | _ M => ?_
    exact Quotient.sound ((cobordismLaws C).refl_gluing _ _ _
      (exists_isMappingCylinder (SurfaceIso.refl S.surface)).choose_spec.2
      (exists_isGluing _ _).choose_spec)
  comp_id {_ T} f := by
    induction f using Quotient.inductionOn with | _ M => ?_
    exact Quotient.sound ((cobordismLaws C).gluing_refl _ _ _
      (exists_isMappingCylinder (SurfaceIso.refl T.surface)).choose_spec.2
      (exists_isGluing _ _).choose_spec)
  assoc f g h := by
    induction f using Quotient.inductionOn with | _ M => ?_
    induction g using Quotient.inductionOn with | _ N => ?_
    induction h using Quotient.inductionOn with | _ P => ?_
    exact Quotient.sound ((cobordismLaws C).gluing_assoc _ _ _ _ _ _ _
      (exists_isGluing _ _).choose_spec (exists_isGluing _ _).choose_spec
      (exists_isGluing _ _).choose_spec (exists_isGluing _ _).choose_spec)

variable {S T U S' T' U' : GraphCob C}

/-- The morphism of a decorated cobordism. -/
def homMk (M : DecoratedCobordism S.surface T.surface) : S ⟶ T :=
  classOf M

/-- Every morphism comes from a decorated cobordism. -/
theorem exists_homMk (f : S ⟶ T) : ∃ M, homMk M = f :=
  Quotient.exists_rep f

/-- Diffeomorphic decorated cobordisms give one morphism. -/
theorem homMk_congr {M N : DecoratedCobordism S.surface T.surface} (h : M.IsDiffeomorphic N) :
    homMk M = homMk N :=
  Quotient.sound h

/-- A gluing represents the composite. -/
theorem homMk_comp {M : DecoratedCobordism S.surface T.surface}
    {N : DecoratedCobordism T.surface U.surface} {X : DecoratedCobordism S.surface U.surface}
    (h : M.IsGluing N X) : homMk M ≫ homMk N = homMk X :=
  glueClass_classOf h

/-- The morphism of an isomorphism of decorated surfaces. -/
def ofIso (g : SurfaceIso S.surface T.surface) : S ⟶ T :=
  isoClass g

/-- The morphism of an isomorphism is that of each of its mapping cylinders. -/
theorem ofIso_eq_homMk (g : SurfaceIso S.surface T.surface)
    {A : DecoratedCobordism S.surface T.surface} (h : A.IsMappingCylinder g.toDiffeomorph) :
    ofIso g = homMk A :=
  isoClass_eq h

/-- The identity isomorphism gives the identity. -/
@[simp]
theorem ofIso_refl (S : GraphCob C) : ofIso (SurfaceIso.refl S.surface) = 𝟙 S :=
  rfl

/-- The morphism of a composite isomorphism is the composite. -/
theorem ofIso_comp (g : SurfaceIso S.surface T.surface) (h : SurfaceIso T.surface U.surface) :
    ofIso g ≫ ofIso h = ofIso (g.trans h) :=
  Quotient.sound ((cobordismLaws C).cylinder_gluing _ _ _ _ _ _
    (exists_isMappingCylinder g).choose_spec.2 (exists_isMappingCylinder h).choose_spec.2
    (exists_isGluing _ _).choose_spec (exists_isMappingCylinder (g.trans h)).choose_spec.2)

/-- The isomorphism of an isomorphism of decorated surfaces. -/
@[simps]
def isoMk (g : SurfaceIso S.surface T.surface) : S ≅ T where
  hom := ofIso g
  inv := ofIso g.symm
  hom_inv_id := by rw [ofIso_comp, SurfaceIso.trans_symm, ofIso_refl]
  inv_hom_id := by rw [ofIso_comp, SurfaceIso.symm_trans, ofIso_refl]

/-- The disjoint union of two morphisms. -/
def sumHom (f : S ⟶ T) (g : S' ⟶ T') :
    (⟨S.surface.sum S'.surface⟩ : GraphCob C) ⟶ ⟨T.surface.sum T'.surface⟩ :=
  Quotient.map₂ (fun M N => (exists_isDisjointUnion M N).choose) (fun _ _ h _ _ h' =>
    (cobordismLaws C).union_congr _ _ _ _ _ _ h h' (exists_isDisjointUnion _ _).choose_spec.2
      (exists_isDisjointUnion _ _).choose_spec.2) f g

/-- Every disjoint union represents the sum of the morphisms. -/
theorem sumHom_homMk {M : DecoratedCobordism S.surface T.surface}
    {N : DecoratedCobordism S'.surface T'.surface}
    {W : DecoratedCobordism (S.surface.sum S'.surface) (T.surface.sum T'.surface)}
    (h : M.IsDisjointUnion N W) :
    sumHom (homMk M) (homMk N) = homMk (S := ⟨_⟩) (T := ⟨_⟩) W :=
  Quotient.sound ((cobordismLaws C).union_congr _ _ _ _ _ _ (isDiffeomorphic_refl _)
    (isDiffeomorphic_refl _) (exists_isDisjointUnion _ _).choose_spec.2 h)

/-- The sum of two isomorphisms gives the sum of their morphisms. -/
theorem sumHom_ofIso (g : SurfaceIso S.surface T.surface) (h : SurfaceIso S'.surface T'.surface) :
    sumHom (ofIso g) (ofIso h) = ofIso (g.sumCongr h) :=
  Quotient.sound ((cobordismLaws C).cylinder_union _ _ _ _ _ _
    (exists_isMappingCylinder g).choose_spec.2 (exists_isMappingCylinder h).choose_spec.2
    (exists_isDisjointUnion _ _).choose_spec.2
    (exists_isMappingCylinder (g.sumCongr h)).choose_spec.2)

/-- The sum of identities is the identity. -/
theorem sumHom_id (S T : GraphCob C) : sumHom (𝟙 S) (𝟙 T) = 𝟙 _ := by
  rw [← ofIso_refl S, ← ofIso_refl T, sumHom_ofIso, ← ofIso_refl]
  exact congrArg ofIso (SurfaceIso.ext_apply (by rintro (x | x) <;> rfl))

/-- The sum respects composition. -/
theorem sumHom_comp (f : S ⟶ T) (g : T ⟶ U) (f' : S' ⟶ T') (g' : T' ⟶ U') :
    sumHom (f ≫ g) (f' ≫ g') = sumHom f f' ≫ sumHom g g' := by
  obtain ⟨M, rfl⟩ := exists_homMk f
  obtain ⟨N, rfl⟩ := exists_homMk g
  obtain ⟨M', rfl⟩ := exists_homMk f'
  obtain ⟨N', rfl⟩ := exists_homMk g'
  obtain ⟨X, hX⟩ := exists_isGluing M N
  obtain ⟨X', hX'⟩ := exists_isGluing M' N'
  obtain ⟨P, -, hP⟩ := exists_isDisjointUnion M M'
  obtain ⟨Q, -, hQ⟩ := exists_isDisjointUnion N N'
  obtain ⟨Y, hY⟩ := exists_isGluing P Q
  obtain ⟨Z, -, hZ⟩ := exists_isDisjointUnion X X'
  refine ((congrArg₂ sumHom (homMk_comp hX) (homMk_comp hX')).trans (sumHom_homMk hZ)).trans ?_
  refine Eq.trans ?_
    ((congrArg₂ (· ≫ ·) (sumHom_homMk hP) (sumHom_homMk hQ)).trans (homMk_comp hY)).symm
  exact (homMk_congr
    ((cobordismLaws C).union_gluing _ _ _ _ _ _ _ _ _ _ hX hX' hP hQ hY hZ)).symm

/-- The sum commutes up to the exchange of the surfaces. -/
theorem sumHom_comm (f : S ⟶ T) (g : S' ⟶ T') :
    sumHom f g ≫ ofIso (SurfaceIso.sumComm T.surface T'.surface) =
      ofIso (SurfaceIso.sumComm S.surface S'.surface) ≫ sumHom g f := by
  obtain ⟨M, rfl⟩ := exists_homMk f
  obtain ⟨N, rfl⟩ := exists_homMk g
  exact Quotient.sound ((cobordismLaws C).comm_natural _ _ _ _ _ _ _ _
    (exists_isDisjointUnion M N).choose_spec.2 (exists_isDisjointUnion N M).choose_spec.2
    (exists_isMappingCylinder (SurfaceIso.sumComm T.surface T'.surface)).choose_spec.2
    (exists_isMappingCylinder (SurfaceIso.sumComm S.surface S'.surface)).choose_spec.2
    (exists_isGluing _ _).choose_spec (exists_isGluing _ _).choose_spec)

/-- The empty surface is a unit for the sum. -/
theorem sumHom_sumEmpty (f : S ⟶ T) :
    sumHom f (𝟙 (⟨DecoratedSurface.empty⟩ : GraphCob C)) ≫
        ofIso (SurfaceIso.sumEmpty T.surface) =
      ofIso (SurfaceIso.sumEmpty S.surface) ≫ f := by
  obtain ⟨M, rfl⟩ := exists_homMk f
  exact Quotient.sound ((cobordismLaws C).empty_natural _ _ _ _ _ _ _
    (exists_isMappingCylinder (SurfaceIso.refl DecoratedSurface.empty)).choose_spec.2
    (exists_isDisjointUnion _ _).choose_spec.2
    (exists_isMappingCylinder (SurfaceIso.sumEmpty T.surface)).choose_spec.2
    (exists_isMappingCylinder (SurfaceIso.sumEmpty S.surface)).choose_spec.2
    (exists_isGluing _ _).choose_spec (exists_isGluing _ _).choose_spec)

/-- The left unit is the symmetry followed by the right unit. -/
theorem ofIso_emptySum (X : GraphCob C) :
    ofIso (S := ⟨DecoratedSurface.empty.sum X.surface⟩) (T := X)
        (SurfaceIso.emptySum X.surface) =
      ofIso (T := ⟨X.surface.sum DecoratedSurface.empty⟩)
          (SurfaceIso.sumComm DecoratedSurface.empty X.surface) ≫
        ofIso (SurfaceIso.sumEmpty X.surface) := by
  refine ((ofIso_comp _ _).trans (congrArg ofIso (SurfaceIso.ext_apply ?_))).symm
  rintro (x | x)
  · exact isEmptyElim (α := (DecoratedSurface.empty : DecoratedSurface C).surface.carrier) x
  · rfl

/-- The tensor product is the disjoint union. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct (GraphCob C) where
  tensorObj S T := ⟨S.surface.sum T.surface⟩
  whiskerLeft S _ _ g := sumHom (𝟙 S) g
  whiskerRight f T := sumHom f (𝟙 T)
  tensorHom f g := sumHom f g
  tensorUnit := ⟨DecoratedSurface.empty⟩
  associator S T U := isoMk (SurfaceIso.sumAssoc S.surface T.surface U.surface)
  leftUnitor S := isoMk (SurfaceIso.emptySum S.surface)
  rightUnitor S := isoMk (SurfaceIso.sumEmpty S.surface)

/-- The sum of an isomorphism with an identity is that of an isomorphism. -/
theorem sumHom_ofIso_id (g : SurfaceIso S.surface T.surface) (U : GraphCob C) :
    sumHom (ofIso g) (𝟙 U) = ofIso (g.sumCongr (SurfaceIso.refl U.surface)) := by
  rw [← sumHom_ofIso, ofIso_refl]

/-- The sum of an identity with an isomorphism is that of an isomorphism. -/
theorem sumHom_id_ofIso (U : GraphCob C) (g : SurfaceIso S.surface T.surface) :
    sumHom (𝟙 U) (ofIso g) = ofIso ((SurfaceIso.refl U.surface).sumCongr g) := by
  rw [← sumHom_ofIso, ofIso_refl]

/-- The sum is associative up to the associativity of disjoint union. -/
theorem sumHom_assoc {S'' T'' : GraphCob C} (f : S ⟶ T) (g : S' ⟶ T') (h : S'' ⟶ T'') :
    sumHom (sumHom f g) h ≫
        ofIso (T := ⟨T.surface.sum (T'.surface.sum T''.surface)⟩)
          (SurfaceIso.sumAssoc T.surface T'.surface T''.surface) =
      ofIso (T := ⟨S.surface.sum (S'.surface.sum S''.surface)⟩)
          (SurfaceIso.sumAssoc S.surface S'.surface S''.surface) ≫ sumHom f (sumHom g h) := by
  obtain ⟨M, rfl⟩ := exists_homMk f
  obtain ⟨N, rfl⟩ := exists_homMk g
  obtain ⟨P, rfl⟩ := exists_homMk h
  exact Quotient.sound ((cobordismLaws C).assoc_natural _ _ _ _ _ _ _ _ _ _ _
    (exists_isDisjointUnion M N).choose_spec.2 (exists_isDisjointUnion _ P).choose_spec.2
    (exists_isDisjointUnion N P).choose_spec.2 (exists_isDisjointUnion M _).choose_spec.2
    (exists_isMappingCylinder
      (SurfaceIso.sumAssoc T.surface T'.surface T''.surface)).choose_spec.2
    (exists_isMappingCylinder
      (SurfaceIso.sumAssoc S.surface S'.surface S''.surface)).choose_spec.2
    (exists_isGluing _ _).choose_spec (exists_isGluing _ _).choose_spec)

/-- All decorated cobordisms form a monoidal category. -/
instance monoidalCategory : MonoidalCategory (GraphCob C) :=
  .ofTensorHom
    (id_tensorHom_id := sumHom_id)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => (sumHom_comp f₁ g₁ f₂ g₂).symm)
    (associator_naturality := fun f g h => sumHom_assoc f g h)
    (leftUnitor_naturality := fun {S T} f => (congrArg (sumHom _ f ≫ ·) (ofIso_emptySum T)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (sumHom_comm (𝟙 _) f)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sumHom_sumEmpty f)).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (ofIso_emptySum S).symm)))))))
    (rightUnitor_naturality := sumHom_sumEmpty)
    (pentagon := fun W X Y Z => by
      show sumHom (ofIso _) (𝟙 Z) ≫ ofIso _ ≫ sumHom (𝟙 W) (ofIso _) = ofIso _ ≫ ofIso _
      simp only [sumHom_ofIso_id, sumHom_id_ofIso]
      refine Eq.trans ((congrArg (_ ≫ ·) (ofIso_comp _ _)).trans (ofIso_comp _ _))
        ((congrArg ofIso (SurfaceIso.ext_apply ?_)).trans (ofIso_comp _ _).symm)
      rintro (((x | x) | x) | x) <;> rfl)
    (triangle := fun X Y => by
      show ofIso _ ≫ sumHom (𝟙 X) (ofIso _) = sumHom (ofIso _) (𝟙 Y)
      simp only [sumHom_ofIso_id, sumHom_id_ofIso]
      refine (ofIso_comp _ _).trans (congrArg ofIso (SurfaceIso.ext_apply ?_))
      rintro ((x | x) | x)
      · rfl
      · exact isEmptyElim (α := (DecoratedSurface.empty : DecoratedSurface C).surface.carrier) x
      · rfl)

/-- A disjoint union represents the tensor product. -/
theorem homMk_tensor {M : DecoratedCobordism S.surface T.surface}
    {N : DecoratedCobordism S'.surface T'.surface}
    {W : DecoratedCobordism (S.surface.sum S'.surface) (T.surface.sum T'.surface)}
    (h : M.IsDisjointUnion N W) : homMk M ⊗ₘ homMk N = homMk W :=
  sumHom_homMk h

/-- All decorated cobordisms form a symmetric monoidal category. -/
instance symmetricCategory : SymmetricCategory (GraphCob C) where
  braiding S T := isoMk (SurfaceIso.sumComm S.surface T.surface)
  braiding_naturality_right S _ _ g := sumHom_comm (𝟙 S) g
  braiding_naturality_left f T := sumHom_comm f (𝟙 T)
  hexagon_forward X Y Z := by
    show ofIso _ ≫ ofIso _ ≫ ofIso _ = sumHom (ofIso _) (𝟙 Z) ≫ ofIso _ ≫ sumHom (𝟙 Y) (ofIso _)
    simp only [sumHom_ofIso_id, sumHom_id_ofIso]
    refine Eq.trans ((congrArg (_ ≫ ·) (ofIso_comp _ _)).trans (ofIso_comp _ _))
      ((congrArg ofIso (SurfaceIso.ext_apply ?_)).trans
        (Eq.symm ((congrArg (_ ≫ ·) (ofIso_comp _ _)).trans (ofIso_comp _ _))))
    rintro ((x | x) | x) <;> rfl
  hexagon_reverse X Y Z := by
    show ofIso _ ≫ ofIso _ ≫ ofIso _ = sumHom (𝟙 X) (ofIso _) ≫ ofIso _ ≫ sumHom (ofIso _) (𝟙 Y)
    simp only [sumHom_ofIso_id, sumHom_id_ofIso]
    refine Eq.trans ((congrArg (_ ≫ ·) (ofIso_comp _ _)).trans (ofIso_comp _ _))
      ((congrArg ofIso (SurfaceIso.ext_apply ?_)).trans
        (Eq.symm ((congrArg (_ ≫ ·) (ofIso_comp _ _)).trans (ofIso_comp _ _))))
    rintro (x | x | x) <;> rfl
  symmetry X Y := by
    show ofIso _ ≫ ofIso _ = 𝟙 (X ⊗ Y)
    rw [ofIso_comp, ← ofIso_refl]
    refine congrArg ofIso (SurfaceIso.ext_apply ?_)
    rintro (x | x) <;> rfl

end GraphCob

end SkeinStructure.GraphBasis

end
