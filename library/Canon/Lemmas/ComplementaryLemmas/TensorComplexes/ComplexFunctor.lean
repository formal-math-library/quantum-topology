import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.Complexes
import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.GradedFunctor
import Mathlib.Algebra.Homology.Additive

/-!
# Monoidal functors on complexes

An additive lax monoidal functor is lax monoidal on cochain complexes, and braided if it is braided.
If it is strongly monoidal and commutes with the coproducts in the tensor product of complexes, then
it is strongly monoidal on complexes.
-/

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open Functor.LaxMonoidal

noncomputable section

namespace ComplementaryLemmas.TensorComplexes

section Unitors

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasZeroObject C]

/-- The inverse of the left unitor of a complex. -/
lemma leftUnitor_inv_f
    [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
    (K : CochainComplex C ℤ) (n : ℤ) :
    (HomologicalComplex.leftUnitor K).inv.f n =
      (λ_ (K.X n)).inv ≫ ((singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ C)).inv ▷ K.X n) ≫
        ιTensorObj (HomologicalComplex.tensorUnit C (ComplexShape.up ℤ)) K 0 n n (zero_add n) :=
  leftUnitor'_inv K n

/-- The inverse of the right unitor of a complex. -/
lemma rightUnitor_inv_f
    [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X)]
    (K : CochainComplex C ℤ) (n : ℤ) :
    (HomologicalComplex.rightUnitor K).inv.f n =
      (ρ_ (K.X n)).inv ≫ (K.X n ◁ (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ C)).inv) ≫
        ιTensorObj K (HomologicalComplex.tensorUnit C (ComplexShape.up ℤ)) n 0 n (add_zero n) :=
  rightUnitor'_inv K n

end Unitors

section Eps

variable {C D : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [HasZeroObject C]
  [Category* D] [Preadditive D] [MonoidalCategory D] [HasZeroObject D]
  (F : C ⥤ D) [F.Additive] [F.LaxMonoidal]

/-- The structure map from the unit complex to the image of the unit complex. -/
def complexEps : HomologicalComplex.tensorUnit D (ComplexShape.up ℤ) ⟶
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (HomologicalComplex.tensorUnit C (ComplexShape.up ℤ)) :=
  mkHomFromSingle (ε F ≫ F.map (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ C)).inv) fun k _ => by
    change (ε F ≫ F.map _) ≫ F.map _ = 0
    rw [Category.assoc, ← Functor.map_comp, single_obj_d, comp_zero, Functor.map_zero, comp_zero]

/-- The structure map of the units in degree zero. -/
lemma complexEps_f_zero :
    (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ D)).inv ≫ (complexEps F).f 0 =
      ε F ≫ F.map (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ C)).inv :=
  (Iso.inv_comp_eq _).2 (mkHomFromSingle_f _ _)

end Eps

variable {C D : Type*} [Category* C] [Preadditive C]
  [Category* D] [MonoidalCategory D] [Preadditive D] [MonoidalPreadditive D]
  [∀ X Y : GradedObject ℤ D, GradedObject.HasTensor X Y]
  (F : C ⥤ D) [F.Additive]

/-- A functor applied to a complex. -/
abbrev onComplex (K : CochainComplex C ℤ) : CochainComplex D ℤ :=
  (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K

/-- The inclusion of the summand `F K^p ⊗ F L^q` in `F K ⊗ F L`. -/
def ιOn (K L : CochainComplex C ℤ) (p q n : ℤ) (h : p + q = n) :
    F.obj (K.X p) ⊗ F.obj (L.X q) ⟶
      (HomologicalComplex.tensorObj (onComplex F K) (onComplex F L)).X n :=
  ιTensorObj (onComplex F K) (onComplex F L) p q n h

/-- Maps out of `F K ⊗ F L` are determined on the summands. -/
lemma ιOn_ext {K L : CochainComplex C ℤ} {n : ℤ} {A : D}
    {f g : (HomologicalComplex.tensorObj (onComplex F K) (onComplex F L)).X n ⟶ A}
    (h : ∀ (p q : ℤ) (h : p + q = n), ιOn F K L p q n h ≫ f = ιOn F K L p q n h ≫ g) : f = g :=
  mapBifunctor.hom_ext h

/-- The differential of `F K ⊗ F L` on a summand. -/
@[reassoc]
lemma ιOn_d (K L : CochainComplex C ℤ) (p q n : ℤ) (h : p + q = n) :
    ιOn F K L p q n h ≫
        (HomologicalComplex.tensorObj (onComplex F K) (onComplex F L)).d n (n + 1) =
      (F.map (K.d p (p + 1)) ▷ F.obj (L.X q)) ≫ ιOn F K L (p + 1) q (n + 1) (by omega) +
        p.negOnePow • ((F.obj (K.X p) ◁ F.map (L.d q (q + 1))) ≫
          ιOn F K L p (q + 1) (n + 1) (by omega)) :=
  ι_tensorObj_d (onComplex F K) (onComplex F L) p q n h

variable [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X Y : GradedObject ℤ C, GradedObject.HasTensor X Y] [F.LaxMonoidal]

/-- The structure map `F K ⊗ F L ⟶ F (K ⊗ L)` in one degree. -/
def complexMuX (K L : CochainComplex C ℤ) (n : ℤ) :
    (HomologicalComplex.tensorObj (onComplex F K) (onComplex F L)).X n ⟶
      F.obj ((HomologicalComplex.tensorObj K L).X n) :=
  gradedMu F K.X L.X n

/-- The structure map on the summand `F K^p ⊗ F L^q`. -/
@[reassoc]
lemma ιOn_complexMuX (K L : CochainComplex C ℤ) (p q n : ℤ) (h : p + q = n) :
    ιOn F K L p q n h ≫ complexMuX F K L n =
      μ F (K.X p) (L.X q) ≫ F.map (ιTensorObj K L p q n h) :=
  ι_gradedMu F K.X L.X p q n h

/-- The structure maps commute with the differentials. -/
lemma complexMuX_comm (K L : CochainComplex C ℤ) (n : ℤ) :
    complexMuX F K L n ≫ F.map ((HomologicalComplex.tensorObj K L).d n (n + 1)) =
      (HomologicalComplex.tensorObj (onComplex F K) (onComplex F L)).d n (n + 1) ≫
        complexMuX F K L (n + 1) := by
  refine ιOn_ext F fun p q h => ?_
  rw [ιOn_complexMuX_assoc, ← Functor.map_comp, ι_tensorObj_d K L p q n h, ιOn_d_assoc,
    Functor.map_add, Functor.map_units_smul, Preadditive.comp_add, Linear.comp_units_smul,
    Preadditive.add_comp, Linear.units_smul_comp, Category.assoc, Category.assoc,
    ιOn_complexMuX, ιOn_complexMuX, μ_natural_left_assoc, μ_natural_right_assoc,
    ← Functor.map_comp, ← Functor.map_comp]

/-- The structure map `F K ⊗ F L ⟶ F (K ⊗ L)` for complexes. -/
def complexMu (K L : CochainComplex C ℤ) :
    HomologicalComplex.tensorObj (onComplex F K) (onComplex F L) ⟶
      onComplex F (HomologicalComplex.tensorObj K L) where
  f := complexMuX F K L
  comm' := by
    rintro n _ rfl
    exact complexMuX_comm F K L n

section Unit

variable [HasZeroObject C] [HasZeroObject D]

set_option backward.isDefEq.respectTransparency false in
/-- The structure maps are compatible with the left unitors. -/
lemma complexMu_left
    [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
    [∀ X : D, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).flip.obj X)]
    (K : CochainComplex C ℤ) :
    (HomologicalComplex.leftUnitor (onComplex F K)).inv ≫
      HomologicalComplex.tensorHom (complexEps F) (𝟙 (onComplex F K)) ≫
        complexMu F (HomologicalComplex.tensorUnit C (ComplexShape.up ℤ)) K =
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (HomologicalComplex.leftUnitor K).inv := by
  ext n
  have h₁ : (λ_ (F.obj (K.X n))).inv ≫ ((singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ D)).inv ▷
      F.obj (K.X n)) ≫ ((complexEps F).f 0 ▷ F.obj (K.X n)) ≫
        ιOn F (HomologicalComplex.tensorUnit C (ComplexShape.up ℤ)) K 0 n n (zero_add n) ≫
          complexMuX F (HomologicalComplex.tensorUnit C (ComplexShape.up ℤ)) K n =
      F.map ((HomologicalComplex.leftUnitor K).inv.f n) := by
    rw [ιOn_complexMuX, ← comp_whiskerRight_assoc, complexEps_f_zero, comp_whiskerRight_assoc,
      μ_natural_left_assoc, leftUnitor_inv_f, Functor.map_comp, Functor.map_comp,
      left_unitality_inv_assoc]
  refine Eq.trans ?_ h₁
  simp only [HomologicalComplex.comp_f, leftUnitor_inv_f, Category.assoc, ι_mapBifunctorMap_assoc,
    HomologicalComplex.id_f, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The structure maps are compatible with the right unitors. -/
lemma complexMu_right
    [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X)]
    [∀ X : D, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).obj X)]
    (K : CochainComplex C ℤ) :
    (HomologicalComplex.rightUnitor (onComplex F K)).inv ≫
      HomologicalComplex.tensorHom (𝟙 (onComplex F K)) (complexEps F) ≫
        complexMu F K (HomologicalComplex.tensorUnit C (ComplexShape.up ℤ)) =
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (HomologicalComplex.rightUnitor K).inv := by
  ext n
  have h₁ : (ρ_ (F.obj (K.X n))).inv ≫ (F.obj (K.X n) ◁
      (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ D)).inv) ≫ (F.obj (K.X n) ◁ (complexEps F).f 0) ≫
        ιOn F K (HomologicalComplex.tensorUnit C (ComplexShape.up ℤ)) n 0 n (add_zero n) ≫
          complexMuX F K (HomologicalComplex.tensorUnit C (ComplexShape.up ℤ)) n =
      F.map ((HomologicalComplex.rightUnitor K).inv.f n) := by
    rw [ιOn_complexMuX, ← whiskerLeft_comp_assoc, complexEps_f_zero, whiskerLeft_comp_assoc,
      μ_natural_right_assoc, rightUnitor_inv_f, Functor.map_comp, Functor.map_comp,
      right_unitality_inv_assoc]
  refine Eq.trans ?_ h₁
  simp only [HomologicalComplex.comp_f, rightUnitor_inv_f, Category.assoc, ι_mapBifunctorMap_assoc,
    HomologicalComplex.id_f, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  rfl

section Monoidal

variable [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X)]
  [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
  [∀ X : D, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).obj X)]
  [∀ X : D, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).flip.obj X)]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [∀ X Y Z T : GradedObject ℤ C, GradedObject.HasTensor₄ObjExt X Y Z T]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [∀ X Y Z T : GradedObject ℤ D, GradedObject.HasTensor₄ObjExt X Y Z T]

/-- An additive lax monoidal functor is lax monoidal on complexes. -/
@[implicit_reducible]
def complexLaxMonoidal : (F.mapHomologicalComplex (ComplexShape.up ℤ)).LaxMonoidal where
  ε := complexEps F
  μ := complexMu F
  μ_natural_left f M := HomologicalComplex.hom_ext _ _ fun n =>
    gradedMu_natural_left F f.f M.X n
  μ_natural_right M f := HomologicalComplex.hom_ext _ _ fun n =>
    gradedMu_natural_right F M.X f.f n
  associativity K L M := HomologicalComplex.hom_ext _ _ fun n =>
    gradedMu_associativity F K.X L.X M.X n
  left_unitality K := by
    have h := (Iso.inv_comp_eq _).1 (complexMu_left F K)
    refine Eq.trans ?_ (((congrArg (· ≫ (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (HomologicalComplex.leftUnitor K).hom) h).symm.trans (Category.assoc _ _ _)))
    rw [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
    rfl
  right_unitality K := by
    have h := (Iso.inv_comp_eq _).1 (complexMu_right F K)
    refine Eq.trans ?_ (((congrArg (· ≫ (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (HomologicalComplex.rightUnitor K).hom) h).symm.trans (Category.assoc _ _ _)))
    rw [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
    rfl

end Monoidal

end Unit

section Strong

variable {C D : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X Y : GradedObject ℤ C, GradedObject.HasTensor X Y] [Category* D]

/-- Maps out of `F (K ⊗ L)` in one degree are determined on the summands. -/
lemma map_tensorObj_ext {F : C ⥤ D} [PreservesColimitsOfSize.{0, 0} F]
    {K L : CochainComplex C ℤ} {n : ℤ} {A : D}
    {f g : F.obj ((HomologicalComplex.tensorObj K L).X n) ⟶ A}
    (h : ∀ (p q : ℤ) (h : p + q = n),
      F.map (ιTensorObj K L p q n h) ≫ f = F.map (ιTensorObj K L p q n h) ≫ g) : f = g :=
  (isColimitOfPreserves F (colimit.isColimit _)).hom_ext fun ⟨⟨(p, q), hpq⟩⟩ ↦ h p q hpq

variable [Preadditive D] [MonoidalCategory D] [MonoidalPreadditive D]
  [∀ X Y : GradedObject ℤ D, GradedObject.HasTensor X Y]
  (F : C ⥤ D) [F.Additive] [F.Monoidal] [PreservesColimitsOfSize.{0, 0} F]

open Functor.OplaxMonoidal

/-- The inverse of the structure map in one degree. -/
def complexMuInvX (K L : CochainComplex C ℤ) (n : ℤ) :
    F.obj ((HomologicalComplex.tensorObj K L).X n) ⟶
      (HomologicalComplex.tensorObj (onComplex F K) (onComplex F L)).X n :=
  (isColimitOfPreserves F (colimit.isColimit _)).desc
    (Cocone.mk _ (Discrete.natTrans fun p ↦
      δ F (K.X p.as.1.1) (L.X p.as.1.2) ≫ ιOn F K L p.as.1.1 p.as.1.2 n p.as.2))

/-- The inverse of the structure map on a summand. -/
@[reassoc]
lemma map_ι_complexMuInvX (K L : CochainComplex C ℤ) (p q n : ℤ) (h : p + q = n) :
    F.map (ιTensorObj K L p q n h) ≫ complexMuInvX F K L n =
      δ F (K.X p) (L.X q) ≫ ιOn F K L p q n h :=
  (isColimitOfPreserves F (colimit.isColimit (Discrete.functor _))).fac _
    (Discrete.mk (⟨(p, q), h⟩ :
      (ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) ⁻¹' {n}))

/-- If the functor is strongly monoidal and commutes with coproducts, then its structure maps for
complexes are isomorphisms. -/
instance isIso_complexMu (K L : CochainComplex C ℤ) : IsIso (complexMu F K L) := by
  have (n : ℤ) : IsIso ((complexMu F K L).f n) := by
    refine ⟨complexMuInvX F K L n, ?_, ?_⟩
    · refine ιOn_ext F fun p q h => ?_
      change ιOn F K L p q n h ≫ complexMuX F K L n ≫ _ = _
      rw [ιOn_complexMuX_assoc, map_ι_complexMuInvX, Functor.Monoidal.μ_δ_assoc]
      exact (Category.comp_id _).symm
    · refine map_tensorObj_ext fun p q h => ?_
      change F.map (ιTensorObj K L p q n h) ≫ _ ≫ complexMuX F K L n = _
      rw [map_ι_complexMuInvX_assoc, ιOn_complexMuX, Functor.Monoidal.δ_μ_assoc]
      exact (Category.comp_id _).symm
  exact HomologicalComplex.Hom.isIso_of_components _

variable [HasZeroObject C] [HasZeroObject D]

/-- If the functor is strongly monoidal, then its structure map for the unit complexes is an
isomorphism. -/
instance isIso_complexEps : IsIso (complexEps F) := by
  have (n : ℤ) : IsIso ((complexEps F).f n) := by
    by_cases h : n = 0
    · subst h
      rw [← isIso_comp_left_iff (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ D)).inv,
        complexEps_f_zero]
      have := (F.mapIso (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ C)).symm).isIso_hom
      exact IsIso.comp_isIso' inferInstance this
    · exact ⟨0, (isZero_single_obj_X _ _ _ _ h).eq_of_src _ _,
        (F.map_isZero (isZero_single_obj_X _ _ _ _ h)).eq_of_src _ _⟩
  exact HomologicalComplex.Hom.isIso_of_components _

variable [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X)]
  [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [∀ X Y Z T : GradedObject ℤ C, GradedObject.HasTensor₄ObjExt X Y Z T]
  [∀ X : D, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).obj X)]
  [∀ X : D, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).flip.obj X)]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [∀ X Y Z T : GradedObject ℤ D, GradedObject.HasTensor₄ObjExt X Y Z T]

/-- An additive monoidal functor that commutes with coproducts is monoidal on complexes. -/
@[implicit_reducible]
def complexMonoidal : (F.mapHomologicalComplex (ComplexShape.up ℤ)).Monoidal :=
  letI := complexLaxMonoidal F
  haveI : IsIso (ε (F.mapHomologicalComplex (ComplexShape.up ℤ))) := isIso_complexEps F
  haveI : ∀ K L, IsIso (μ (F.mapHomologicalComplex (ComplexShape.up ℤ)) K L) := isIso_complexMu F
  Functor.Monoidal.ofLaxMonoidal _

attribute [local instance] complexBraided

/-- An additive braided functor that commutes with coproducts is braided on complexes. -/
@[implicit_reducible]
def complexBraidedFunctor {C D : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
    [BraidedCategory C] [MonoidalPreadditive C] [Category* D] [Preadditive D] [MonoidalCategory D]
    [BraidedCategory D] [MonoidalPreadditive D] (F : C ⥤ D) [F.Additive] [F.Braided]
    [PreservesColimitsOfSize.{0, 0} F] [HasZeroObject C] [HasZeroObject D]
    [∀ X Y : GradedObject ℤ C, GradedObject.HasTensor X Y]
    [∀ X Y : GradedObject ℤ D, GradedObject.HasTensor X Y]
    [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X)]
    [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
    [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
    [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
    [∀ X Y Z T : GradedObject ℤ C, GradedObject.HasTensor₄ObjExt X Y Z T]
    [∀ X : D, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).obj X)]
    [∀ X : D, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).flip.obj X)]
    [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
    [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
    [∀ X Y Z T : GradedObject ℤ D, GradedObject.HasTensor₄ObjExt X Y Z T] :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).Braided where
  toMonoidal := complexMonoidal F
  braided K L := HomologicalComplex.hom_ext _ _ fun n => gradedMu_braiding F K.X L.X n

end Strong

end ComplementaryLemmas.TensorComplexes
