import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.ComplexFunctor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal transformations on complexes

A monoidal transformation of functors `H ⟶ F ⋙ G` induces a monoidal transformation on complexes.
A natural transformation of functors on a localized category is monoidal if it is monoidal on the
objects of the original category.
-/

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace ComplementaryLemmas.TensorComplexes

section General

variable {C D E : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  [Category* E] [MonoidalCategory E]

/-- A natural transformation of strong monoidal functors is monoidal if it respects the inverses of
the structure maps. -/
lemma isMonoidal_of_oplax {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (τ : F ⟶ G)
    (h₁ : τ.app (𝟙_ C) ≫ η G = η F)
    (h₂ : ∀ X Y, τ.app (X ⊗ Y) ≫ δ G X Y = δ F X Y ≫ (τ.app X ⊗ₘ τ.app Y)) : τ.IsMonoidal where
  unit := by
    rw [← cancel_mono (η G), Category.assoc, h₁, Functor.Monoidal.ε_η, Functor.Monoidal.ε_η]
  tensor X Y := by
    rw [← cancel_mono (δ G X Y), Category.assoc, h₂, Functor.Monoidal.μ_δ_assoc, Category.assoc,
      Functor.Monoidal.μ_δ, Category.comp_id]

/-- A composition of monoidal transformations is monoidal. -/
lemma isMonoidal_comp {F₁ F₂ F₃ : C ⥤ D} {_ : F₁.LaxMonoidal} {_ : F₂.LaxMonoidal}
    {_ : F₃.LaxMonoidal} {τ : F₁ ⟶ F₂} {τ' : F₂ ⟶ F₃} (h : τ.IsMonoidal) (h' : τ'.IsMonoidal) :
    (τ ≫ τ').IsMonoidal :=
  NatTrans.IsMonoidal.comp τ τ'

/-- A natural transformation of functors on a localized category is monoidal if it is monoidal on
the objects that come from the original category. -/
lemma isMonoidal_of_whiskerLeft (L : C ⥤ D) [L.Monoidal] [L.EssSurj] {F G : D ⥤ E} [F.LaxMonoidal]
    [G.LaxMonoidal] (τ : F ⟶ G) (h : (Functor.whiskerLeft L τ).IsMonoidal) : τ.IsMonoidal where
  unit := by
    have h₁ := h.unit
    simp only [comp_ε, Functor.whiskerLeft_app, Category.assoc, NatTrans.naturality] at h₁
    rw [← cancel_mono (G.map (ε L)), Category.assoc, h₁]
  tensor X Y := by
    let eX := L.objObjPreimageIso X
    let eY := L.objObjPreimageIso Y
    have h₁ := h.tensor (L.objPreimage X) (L.objPreimage Y)
    simp only [comp_μ, Functor.whiskerLeft_app, Category.assoc, NatTrans.naturality,
      Functor.comp_obj] at h₁
    rw [← Category.assoc, ← Category.assoc, cancel_mono] at h₁
    rw [← cancel_epi (F.map eX.hom ⊗ₘ F.map eY.hom), μ_natural_assoc, NatTrans.naturality,
      reassoc_of% h₁, tensorHom_comp_tensorHom_assoc, NatTrans.naturality, NatTrans.naturality,
      ← tensorHom_comp_tensorHom_assoc, μ_natural]

end General

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} (τ : H ⟶ F ⋙ G)

/-- The component of a natural transformation to a composition of functors. -/
def compApp (X : C) : H.obj X ⟶ G.obj (F.obj X) := τ.app X

/-- The components of a natural transformation are natural. -/
@[reassoc]
lemma compApp_naturality {X Y : C} (f : X ⟶ Y) :
    H.map f ≫ compApp τ Y = compApp τ X ≫ G.map (F.map f) :=
  τ.naturality f

section Preadditive

variable [Preadditive C] [Preadditive D] [Preadditive E] [F.Additive] [G.Additive] [H.Additive]

/-- A natural transformation, applied to a complex. -/
def onComplexMap (K : CochainComplex C ℤ) : onComplex H K ⟶ onComplex G (onComplex F K) :=
  (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app K

set_option backward.isDefEq.respectTransparency false in
/-- The tensor product of two natural maps of complexes on a summand. -/
lemma ιOn_tensorHom [MonoidalCategory E] [MonoidalPreadditive E]
    [∀ X Y : GradedObject ℤ E, GradedObject.HasTensor X Y]
    (K L : CochainComplex C ℤ) (p q n : ℤ) (h : p + q = n) :
    ιOn H K L p q n h ≫
        (HomologicalComplex.tensorHom (onComplexMap τ K) (onComplexMap τ L)).f n =
      (compApp τ (K.X p) ⊗ₘ compApp τ (L.X q)) ≫ ιOn G (onComplex F K) (onComplex F L) p q n h := by
  rw [tensorHom_def, Category.assoc]
  exact ι_mapBifunctorMap _ _ _ _ p q n h

end Preadditive

variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  [F.LaxMonoidal] [G.LaxMonoidal] [H.LaxMonoidal] [τ.IsMonoidal]

/-- The components of a monoidal natural transformation respect tensor products. -/
@[reassoc]
lemma compApp_tensor (X Y : C) :
    μ H X Y ≫ compApp τ (X ⊗ Y) =
      (compApp τ X ⊗ₘ compApp τ Y) ≫ μ G (F.obj X) (F.obj Y) ≫ G.map (μ F X Y) :=
  NatTrans.IsMonoidal.tensor X Y

/-- The components of a monoidal natural transformation respect units. -/
@[reassoc]
lemma compApp_unit : ε H ≫ compApp τ (𝟙_ C) = ε G ≫ G.map (ε F) :=
  NatTrans.IsMonoidal.unit

variable [Preadditive C] [Preadditive D] [Preadditive E] [F.Additive] [G.Additive] [H.Additive]

set_option backward.isDefEq.respectTransparency false in
/-- The structure map of the unit complex for a composition of functors. -/
lemma complexEps_comp [HasZeroObject C] [HasZeroObject D] [HasZeroObject E] :
    complexEps H ≫ onComplexMap τ (HomologicalComplex.tensorUnit C (ComplexShape.up ℤ)) =
      complexEps G ≫ (G.mapHomologicalComplex (ComplexShape.up ℤ)).map (complexEps F) := by
  refine from_single_hom_ext ?_
  rw [← cancel_epi (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ E)).inv]
  have h₁ := reassoc_of% (complexEps_f_zero H)
  have h₂ := reassoc_of% (complexEps_f_zero G)
  refine (h₁ _).trans (Eq.trans ?_ (h₂ _).symm)
  refine (congrArg (ε H ≫ ·)
    (compApp_naturality τ (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ C)).inv)).trans ?_
  rw [compApp_unit_assoc, ← Functor.map_comp, ← complexEps_f_zero F, Functor.map_comp]
  rfl

variable [MonoidalPreadditive C] [MonoidalPreadditive D] [MonoidalPreadditive E]
  [∀ X Y : GradedObject ℤ C, GradedObject.HasTensor X Y]
  [∀ X Y : GradedObject ℤ D, GradedObject.HasTensor X Y]
  [∀ X Y : GradedObject ℤ E, GradedObject.HasTensor X Y]

set_option backward.isDefEq.respectTransparency false in
/-- The structure maps of complexes for a composition of functors, in one degree. -/
lemma complexMuX_comp (K L : CochainComplex C ℤ) (n : ℤ) :
    complexMuX H K L n ≫ compApp τ ((HomologicalComplex.tensorObj K L).X n) =
      (HomologicalComplex.tensorHom (onComplexMap τ K) (onComplexMap τ L)).f n ≫
        complexMuX G (onComplex F K) (onComplex F L) n ≫ G.map (complexMuX F K L n) := by
  refine ιOn_ext H fun p q h => ?_
  have h₁ : ιOn G (onComplex F K) (onComplex F L) p q n h ≫
      complexMuX G (onComplex F K) (onComplex F L) n ≫ G.map (complexMuX F K L n) =
    μ G (F.obj (K.X p)) (F.obj (L.X q)) ≫ G.map (μ F (K.X p) (L.X q)) ≫
      G.map (F.map (ιTensorObj K L p q n h)) := by
    rw [← Functor.map_comp, ← ιOn_complexMuX F K L p q n h, Functor.map_comp]
    exact ιOn_complexMuX_assoc G (onComplex F K) (onComplex F L) p q n h _
  rw [ιOn_complexMuX_assoc, compApp_naturality, compApp_tensor_assoc,
    ← Category.assoc (ιOn H K L p q n h), ιOn_tensorHom, Category.assoc, h₁]

/-- The structure maps of complexes for a composition of functors. -/
lemma complexMu_comp (K L : CochainComplex C ℤ) :
    complexMu H K L ≫ onComplexMap τ (HomologicalComplex.tensorObj K L) =
      HomologicalComplex.tensorHom (onComplexMap τ K) (onComplexMap τ L) ≫
        complexMu G (onComplex F K) (onComplex F L) ≫
          (G.mapHomologicalComplex (ComplexShape.up ℤ)).map (complexMu F K L) :=
  HomologicalComplex.hom_ext _ _ fun n => complexMuX_comp τ K L n

end ComplementaryLemmas.TensorComplexes
