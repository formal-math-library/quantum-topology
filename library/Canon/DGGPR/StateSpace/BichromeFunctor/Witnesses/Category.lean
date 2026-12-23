import Canon.Lemmas.DGGPR.Bichrome.BlueCylinder
import Canon.Lemmas.DGGPR.Bichrome.BlueOperations
import Canon.Lemmas.DGGPR.Universal.GraphCategory
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# The category of admissible cobordisms with bichrome graphs

Decorated surfaces and the diffeomorphism classes of admissible cobordisms with bichrome graphs form
a symmetric monoidal category: a subcategory of that of all coloured cobordisms, closed under
composition and disjoint union, which contains the isomorphisms of surfaces.

## Main definitions

* `DGGPR.BichromeCob i`: the decorated surfaces as objects of this category.
* `DGGPR.BichromeCob.homMk`: the morphism of an admissible bichrome cobordism.
* `DGGPR.BichromeCob.incl`: the inclusion into the category of all coloured cobordisms.
-/

open BordismB CategoryTheory MonoidalCategory
open SkeinStructure.GraphBasis (GraphCob)

universe v u

noncomputable section

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}

/-- A decorated surface as an object of the category of admissible bichrome cobordisms. -/
structure BichromeCob (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) where
  /-- The decorated surface. -/
  surface : DecoratedSurface C

namespace BichromeCob

variable {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {S T U S' T' : BichromeCob i}

/-- The surface with blue marked points, in the category of all coloured cobordisms. -/
abbrev blue (S : BichromeCob i) : GraphCob (BichromeColour C) :=
  ⟨S.surface.blue⟩

/-- The class of a bichrome cobordism. -/
abbrev classOf (M : BichromeCobordism i S.surface T.surface) : S.blue ⟶ T.blue :=
  GraphCob.homMk M.toDecorated

/-- An isomorphism of surfaces is an admissible bichrome cobordism. -/
theorem exists_classOf_eq_ofIso (g : SurfaceIso S.surface T.surface) :
    ∃ M : BichromeCobordism i S.surface T.surface, M.IsAdmissible ∧
      classOf M = GraphCob.ofIso (S := S.blue) (T := T.blue) g.blue :=
  have ⟨A, hA, h⟩ := DecoratedCobordism.exists_isMappingCylinder g
  ⟨.ofBlue i A, BichromeCobordism.isAdmissible_ofBlue_iff.2 hA,
    (GraphCob.ofIso_eq_homMk (S := S.blue) (T := T.blue) g.blue h.blue).symm⟩

/-- The classes of admissible bichrome cobordisms under gluing. -/
instance category : Category (BichromeCob i) where
  Hom S T := {f : S.blue ⟶ T.blue // ∃ M : BichromeCobordism i S.surface T.surface,
    M.IsAdmissible ∧ classOf M = f}
  id S := ⟨𝟙 S.blue, exists_classOf_eq_ofIso (SurfaceIso.refl S.surface)⟩
  comp f g := ⟨f.1 ≫ g.1, by
    obtain ⟨M, hM, hf⟩ := f.2
    obtain ⟨N, hN, hg⟩ := g.2
    obtain ⟨X, hX⟩ := M.exists_isGluing N
    exact ⟨X, hM.of_isGluing hN hX, by rw [← hf, ← hg]; exact (GraphCob.homMk_comp hX).symm⟩⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The morphism of an admissible bichrome cobordism. -/
def homMk (M : BichromeCobordism i S.surface T.surface) (h : M.IsAdmissible) : S ⟶ T :=
  ⟨classOf M, M, h, rfl⟩

/-- Every morphism comes from an admissible bichrome cobordism. -/
theorem exists_homMk (f : S ⟶ T) : ∃ M h, homMk M h = f :=
  have ⟨M, h, hf⟩ := f.2
  ⟨M, h, Subtype.ext hf⟩

/-- The isomorphism of an isomorphism of decorated surfaces. -/
def isoMk (g : SurfaceIso S.surface T.surface) : S ≅ T where
  hom := ⟨GraphCob.ofIso g.blue, exists_classOf_eq_ofIso g⟩
  inv := ⟨GraphCob.ofIso g.symm.blue, exists_classOf_eq_ofIso g.symm⟩
  hom_inv_id := Subtype.ext ((GraphCob.ofIso_comp (S := S.blue) (T := T.blue) (U := S.blue) _ _).trans
    (congrArg GraphCob.ofIso (g.blue.trans_symm)))
  inv_hom_id := Subtype.ext ((GraphCob.ofIso_comp (S := T.blue) (T := S.blue) (U := T.blue) _ _).trans
    (congrArg GraphCob.ofIso (g.blue.symm_trans)))

/-- A gluing represents the composite. -/
theorem homMk_comp {M : BichromeCobordism i S.surface T.surface}
    {N : BichromeCobordism i T.surface U.surface} {X : BichromeCobordism i S.surface U.surface}
    (hM : M.IsAdmissible) (hN : N.IsAdmissible) (hX : X.IsAdmissible)
    (h : M.toDecorated.IsGluing N.toDecorated X.toDecorated) :
    homMk M hM ≫ homMk N hN = homMk X hX :=
  Subtype.ext (GraphCob.homMk_comp h)

/-- The morphism of an isomorphism is that of each of its mapping cylinders. -/
theorem isoMk_hom_eq_homMk (g : SurfaceIso S.surface T.surface)
    {M : BichromeCobordism i S.surface T.surface} (h : M.IsAdmissible)
    (hM : M.IsMappingCylinder g.toDiffeomorph) : (isoMk g).hom = homMk M h :=
  Subtype.ext (GraphCob.ofIso_eq_homMk (S := S.blue) (T := T.blue) g.blue hM)

/-- The inclusion into the category of all coloured cobordisms. -/
def incl : BichromeCob i ⥤ GraphCob (BichromeColour C) where
  obj S := S.blue
  map f := f.1

instance : (incl (i := i)).Faithful where
  map_injective h := Subtype.ext h

section Tensor

/-- The blue marked points of a disjoint union are those of the surfaces. -/
abbrev sumIso (S T : BichromeCob i) :
    S.blue ⊗ T.blue ≅ (⟨(S.surface.sum T.surface).blue⟩ : GraphCob (BichromeColour C)) :=
  GraphCob.isoMk (S := S.blue ⊗ T.blue) (T := ⟨(S.surface.sum T.surface).blue⟩)
    (SurfaceIso.blueSum S.surface T.surface).symm

/-- A cobordism with its ends read through isomorphisms is a composite with their cylinders. -/
private theorem homMk_relabel {K : Type*} [Category K] [MonoidalCategory K] [RightRigidCategory K]
    {R S T U : GraphCob K} (M : DecoratedCobordism S.surface T.surface)
    (g : SurfaceIso R.surface S.surface) (g' : SurfaceIso T.surface U.surface) :
    GraphCob.homMk (S := R) (T := U) ((M.relabelIn g).relabelOut g') =
      GraphCob.ofIso g ≫ GraphCob.homMk M ≫ GraphCob.ofIso g' := by
  obtain ⟨A, -, hA⟩ := DecoratedCobordism.exists_isMappingCylinder g
  obtain ⟨B, -, hB⟩ := DecoratedCobordism.exists_isMappingCylinder g'
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing M B
  obtain ⟨Y, hY⟩ := DecoratedCobordism.exists_isGluing A X
  rw [GraphCob.ofIso_eq_homMk g hA, GraphCob.ofIso_eq_homMk g' hB, GraphCob.homMk_comp hX,
    GraphCob.homMk_comp hY]
  exact (GraphCob.homMk_congr ((hA.gluing_left hY).trans ((hB.gluing_right hX).relabelIn g))).symm

/-- Disjoint unions are tensor products. -/
theorem classOf_tensor {M : BichromeCobordism i S.surface T.surface}
    {M' : BichromeCobordism i S'.surface T'.surface}
    {X : BichromeCobordism i (S.surface.sum S'.surface) (T.surface.sum T'.surface)}
    (h : M.toDecorated.IsDisjointUnion M'.toDecorated ((X.toDecorated.relabelIn
        (SurfaceIso.blueSum S.surface S'.surface).symm).relabelOut
          (SurfaceIso.blueSum T.surface T'.surface))) :
    (classOf M ⊗ₘ classOf M') ≫ (sumIso T T').hom = (sumIso S S').hom ≫
      classOf (S := ⟨S.surface.sum S'.surface⟩) (T := ⟨T.surface.sum T'.surface⟩) X := by
  have e := (GraphCob.homMk_tensor (S := S.blue) (T := T.blue) (S' := S'.blue) (T' := T'.blue)
    h).trans (homMk_relabel (R := S.blue ⊗ S'.blue) (S := ⟨(S.surface.sum S'.surface).blue⟩)
      (T := ⟨(T.surface.sum T'.surface).blue⟩) (U := T.blue ⊗ T'.blue) X.toDecorated
      (SurfaceIso.blueSum S.surface S'.surface).symm (SurfaceIso.blueSum T.surface T'.surface))
  rw [e, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (sumIso T T').inv_hom_id).trans (Category.comp_id _))

/-- The disjoint union of two morphisms. -/
def sumHom (f : S ⟶ T) (g : S' ⟶ T') :
    (⟨S.surface.sum S'.surface⟩ : BichromeCob i) ⟶ ⟨T.surface.sum T'.surface⟩ :=
  ⟨(sumIso S S').inv ≫ (f.1 ⊗ₘ g.1) ≫ (sumIso T T').hom, by
    obtain ⟨M, hM, hf⟩ := f.2
    obtain ⟨M', hM', hg⟩ := g.2
    obtain ⟨X, hX, h⟩ := M.exists_isDisjointUnion M'
    refine ⟨X, hX hM hM', ?_⟩
    rw [← hf, ← hg, classOf_tensor h, Iso.inv_hom_id_assoc]⟩

/-- The tensor product is the disjoint union. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct (BichromeCob i) where
  tensorObj S T := ⟨S.surface.sum T.surface⟩
  tensorHom f g := sumHom f g
  whiskerLeft S _ _ f := sumHom (𝟙 S) f
  whiskerRight f T := sumHom f (𝟙 T)
  tensorUnit := ⟨DecoratedSurface.empty⟩
  associator S T U := isoMk (SurfaceIso.sumAssoc S.surface T.surface U.surface)
  leftUnitor S := isoMk (SurfaceIso.emptySum S.surface)
  rightUnitor S := isoMk (SurfaceIso.sumEmpty S.surface)

/-- A disjoint union represents the tensor product. -/
theorem homMk_tensor {M : BichromeCobordism i S.surface T.surface}
    {M' : BichromeCobordism i S'.surface T'.surface}
    {X : BichromeCobordism i (S.surface.sum S'.surface) (T.surface.sum T'.surface)}
    (hM : M.IsAdmissible) (hM' : M'.IsAdmissible) (hX : X.IsAdmissible)
    (h : M.toDecorated.IsDisjointUnion M'.toDecorated ((X.toDecorated.relabelIn
        (SurfaceIso.blueSum S.surface S'.surface).symm).relabelOut
          (SurfaceIso.blueSum T.surface T'.surface))) :
    homMk M hM ⊗ₘ homMk M' hM' = homMk (S := S ⊗ S') (T := T ⊗ T') X hX :=
  Subtype.ext ((congrArg (_ ≫ ·) (classOf_tensor h)).trans (Iso.inv_hom_id_assoc _ _))

variable (C) in
/-- The empty surface with blue marked points is the empty surface. -/
def emptyBlue : SurfaceIso (DecoratedSurface.empty : DecoratedSurface (BichromeColour C))
    (DecoratedSurface.empty : DecoratedSurface C).blue where
  toDiffeomorph := Diffeomorph.refl _ _ _
  preserves := Manifold.Orientation.Preserves.id _
  image_marks := (Set.image_empty _).trans (Set.image_empty _).symm
  comap_lagrangian := (SurfaceIso.refl (DecoratedSurface.empty : DecoratedSurface C)).comap_lagrangian

/-- The inclusion keeps the operations. -/
def inducingData : Monoidal.InducingFunctorData (incl (i := i)) where
  μIso S T := sumIso S T
  εIso := GraphCob.isoMk (S := 𝟙_ _) (T := ⟨DecoratedSurface.empty.blue⟩) (emptyBlue C)
  whiskerLeft_eq S {T T'} f := by
    rw [← id_tensorHom]
    rfl
  whiskerRight_eq f T := by
    rw [← tensorHom_id]
    rfl
  tensorHom_eq _ _ := rfl
  associator_eq S T U := by
    have h1 := GraphCob.sumHom_ofIso_id (S := ⟨(S.surface.sum T.surface).blue⟩)
      (T := S.blue ⊗ T.blue) (SurfaceIso.blueSum S.surface T.surface) U.blue
    have h2 := GraphCob.sumHom_id_ofIso S.blue (S := T.blue ⊗ U.blue)
      (T := ⟨(T.surface.sum U.surface).blue⟩) (SurfaceIso.blueSum T.surface U.surface).symm
    refine Eq.trans ?_ (Eq.symm (congrArg₂ (· ≫ ·)
      ((congrArg (_ ≫ ·) h1).trans (GraphCob.ofIso_comp _ _))
      ((congrArg (_ ≫ ·) ((congrArg (· ≫ _) h2).trans (GraphCob.ofIso_comp _ _))).trans
        (GraphCob.ofIso_comp _ _))))
    refine Eq.trans (congrArg GraphCob.ofIso (SurfaceIso.ext_apply ?_))
      (GraphCob.ofIso_comp _ _).symm
    rintro ((x | x) | x) <;> rfl
  leftUnitor_eq S := by
    have h1 := GraphCob.sumHom_ofIso_id (S := ⟨DecoratedSurface.empty.blue⟩)
      (T := 𝟙_ (GraphCob (BichromeColour C))) (emptyBlue C).symm S.blue
    refine Eq.trans ?_ (Eq.symm (congrArg (· ≫ _)
      ((congrArg (_ ≫ ·) h1).trans (GraphCob.ofIso_comp _ _))))
    refine Eq.trans (congrArg GraphCob.ofIso (SurfaceIso.ext_apply ?_))
      (GraphCob.ofIso_comp _ _).symm
    rintro (x | x)
    · exact isEmptyElim (α := (DecoratedSurface.empty : DecoratedSurface C).surface.carrier) x
    · rfl
  rightUnitor_eq S := by
    have h1 := GraphCob.sumHom_id_ofIso S.blue (S := ⟨DecoratedSurface.empty.blue⟩)
      (T := 𝟙_ (GraphCob (BichromeColour C))) (emptyBlue C).symm
    refine Eq.trans ?_ (Eq.symm (congrArg (· ≫ _)
      ((congrArg (_ ≫ ·) h1).trans (GraphCob.ofIso_comp _ _))))
    refine Eq.trans (congrArg GraphCob.ofIso (SurfaceIso.ext_apply ?_))
      (GraphCob.ofIso_comp _ _).symm
    rintro (x | x)
    · rfl
    · exact isEmptyElim (α := (DecoratedSurface.empty : DecoratedSurface C).surface.carrier) x

/-- The category of admissible bichrome cobordisms is monoidal. -/
instance monoidalCategory : MonoidalCategory (BichromeCob i) :=
  Monoidal.induced incl inducingData

instance monoidal_incl : (incl (i := i)).Monoidal :=
  Monoidal.fromInducedMonoidal incl inducingData

/-- The exchange of two surfaces in the category of all coloured cobordisms. -/
theorem μ_map_isoMk_sumComm (S T : BichromeCob i) :
    Functor.LaxMonoidal.μ incl S T ≫
        incl.map (isoMk (S := S ⊗ T) (T := T ⊗ S) (SurfaceIso.sumComm S.surface T.surface)).hom =
      (β_ (incl.obj S) (incl.obj T)).hom ≫ Functor.LaxMonoidal.μ incl T S := by
  refine (GraphCob.ofIso_comp _ _).trans (Eq.trans (congrArg GraphCob.ofIso
    (SurfaceIso.ext_apply ?_)) (GraphCob.ofIso_comp _ _).symm)
  rintro (x | x) <;> rfl

instance braidedCategory : BraidedCategory (BichromeCob i) :=
  .ofFaithful incl (fun S T => isoMk (SurfaceIso.sumComm S.surface T.surface))
    μ_map_isoMk_sumComm

instance braided_incl : (incl (i := i)).Braided where
  braided := μ_map_isoMk_sumComm

/-- The category of admissible bichrome cobordisms is symmetric. -/
instance symmetricCategory : SymmetricCategory (BichromeCob i) :=
  .ofFaithful incl

end Tensor

end BichromeCob

end DGGPR

end
