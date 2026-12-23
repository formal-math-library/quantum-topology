/-
Fourier–Mukai transforms between points.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Exactness
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalLine
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PointLike
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackIso
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PushforwardPoint
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SingleExternal

/-!
# Fourier–Mukai transforms between points

On a diagram that is a point every pullback is a restriction, so the transform of the line of
weight `j` in degree `i` is the twist `{j}` followed by the shift `[-i]`, and that of any bounded
coherent kernel is the sum of these over a basis of its bigraded cohomology: the tensor product
with the cohomology of the kernel.

## Main results

* `GradedRingDiagram.fourierMukaiLineIso`
* `GradedRingDiagram.exists_fourierMukai_iso_biproduct`
-/

open CategoryTheory CategoryTheory.Linear Limits

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

/-- The Fourier–Mukai transform is additive in the kernel. -/
instance fourierMukai_additive {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type}
    [Preorder Q] (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q) :
    (fourierMukai X Y).Additive where
  map_add {_ _ f g} := NatTrans.ext <| funext fun A =>
    (congrArg (derivedPushforwardSnd X Y).map
      (((derivedTensor (X.prod Y)).obj ((derivedPullback (Map.fst X Y)).obj A)).map_add
        (f := f) (g := g))).trans ((derivedPushforwardSnd X Y).map_add)

variable {P Q : Type} [Preorder P] [Preorder Q] {W : GradedRingDiagram P}
  {V : GradedRingDiagram Q}

/-- Morphisms of points identify the functions. -/
theorem bijective_app_pointLike [hW : IsPointLike W] [hV : IsPointLike V] (φ : Map W V) (U : P) :
    Function.Bijective (φ.app U) := by
  refine (Function.Bijective.of_comp_iff (φ.app U) (hV.bijective_algebraMap (φ.base U))).1 ?_
  rw [show ⇑(φ.app U) ∘ ⇑(algebraMap ℂ (V.ring (φ.base U))) = ⇑(algebraMap ℂ (W.ring U)) from
    funext fun r => (φ.app U).commutes r]
  exact hW.bijective_algebraMap U

section Line

variable [Nonempty P] [IsPointLike W] (j : ℤ)

/-- The generator of the line. -/
def lineGenerator (U : P) : (pointLikeLine W j).obj.obj (⟨U, j⟩ : W.Site) :=
  (GradedObject.singleObjApplyIso j (ModuleCat.of ℂ ℂ)).inv (1 : ℂ)

theorem bijective_lineGenerator (U : P) :
    Function.Bijective fun c : ℂ => c • lineGenerator (W := W) j U := by
  have h : (fun c : ℂ => c • lineGenerator (W := W) j U) =
      fun c => (GradedObject.singleObjApplyIso j (ModuleCat.of ℂ ℂ)).inv c :=
    funext fun c => ((map_smul (GradedObject.singleObjApplyIso j (ModuleCat.of ℂ ℂ)).inv.hom c
      (1 : ℂ)).symm.trans (congrArg _ (mul_one c)))
  rw [h]
  exact (GradedObject.singleObjApplyIso j (ModuleCat.of ℂ ℂ)).toLinearEquiv.symm.bijective

theorem subsingleton_pointLikeLine (U : P) {j' : ℤ} (h : j' ≠ j) :
    Subsingleton ((pointLikeLine W j).obj.obj (⟨U, j'⟩ : W.Site)) :=
  ModuleCat.subsingleton_of_isZero (GradedVectorPoint.isZero_line_apply ℂ h)

variable (W) in
/-- The twist `{j}` of the line of weight `0` is the line of weight `j`. -/
def pointLikeLineTwistIso : (W.twist j).obj (pointLikeLine W 0) ≅ pointLikeLine W j :=
  let e : ∀ A : W.Site,
      ((W.twist j).obj (pointLikeLine W 0)).obj.obj A ≅ (pointLikeLine W j).obj.obj A := fun A =>
    if h : A.wt = j then
      GradedObject.singleObjApplyIsoOfEq 0 (ModuleCat.of ℂ ℂ) (A.wt - j) (by omega) ≪≫
        (GradedObject.singleObjApplyIsoOfEq j (ModuleCat.of ℂ ℂ) A.wt h).symm
    else
      IsZero.iso (GradedVectorPoint.isZero_line_apply ℂ (i := A.wt - j) (j := 0) (by omega))
        (GradedVectorPoint.isZero_line_apply ℂ (i := A.wt) (j := j) h)
  ObjectProperty.isoMk _
    (NatIso.ofComponents e fun f => naturality_pointLike (fun A => (e A).hom) f)

end Line

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Unique ι]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) [IsPointLike X]

instance : Nonempty {s : Finset ι // s.Nonempty} := ⟨chartPos {default}⟩

/-- Restriction to the square, external product with a line, restriction to the diagonal and to
the second factor, as one functor of modules. -/
abbrev lineKernelFunctor (j : ℤ) : X.Modules ⥤ X.Modules :=
  RightModule.restrict (k := ℂ)
      ((Map.fst X X).siteFunctor (bijective_app_pointLike (Map.fst X X))) ⋙
    (externalProduct (X.prod X) (X.prod X)).flip.obj (pointLikeLine (X.prod X) j) ⋙
      RightModule.restrict (k := ℂ)
          ((Map.diagonal (X.prod X)).siteFunctor (bijective_app_pointLike _)) ⋙
        RightModule.restrict (k := ℂ) (sndSite X X (chartPos {default}))

/-- It is the twist. -/
def lineKernelFunctorIso (j : ℤ) : lineKernelFunctor X j ≅ X.twist j :=
  isoOfSiteValues fun A =>
    (Functor.isoWhiskerLeft
        (RightModule.restrict (k := ℂ)
          ((Map.fst X X).siteFunctor (bijective_app_pointLike (Map.fst X X))))
        (externalLineValueIso (N := pointLikeLine (X.prod X) j) (i := A.wt - j)
          (A := ((Map.diagonal (X.prod X)).siteFunctor (bijective_app_pointLike _)).obj
            ((sndSite X X (chartPos {default})).obj A))
          (Int.sub_add_cancel A.wt j) (lineGenerator j _) (bijective_lineGenerator j _)
          (fun _ h => subsingleton_pointLikeLine j _ h))).symm ≪≫
      NatIso.ofComponents
        (fun M => valueIso X M (A := ⟨chartPos {default}, A.wt - j⟩)
          (B := ⟨A.pos, A.wt - j⟩) rfl)
        fun φ => valueIso_naturality X φ _

/-- **The transform of a line in one degree is a twist and a shift.** -/
def fourierMukaiLineIso (j i : ℤ) :
    (fourierMukai X X).obj
        ((DerivedCategory.singleFunctor (X.prod X).Modules i).obj (pointLikeLine (X.prod X) j)) ≅
      X.derivedTwist j ⋙ shiftFunctor _ (-i) :=
  let R₁ := RightModule.restrict (k := ℂ)
    ((Map.fst X X).siteFunctor (bijective_app_pointLike (Map.fst X X)))
  let R₂ := RightModule.restrict (k := ℂ)
    ((Map.diagonal (X.prod X)).siteFunctor (bijective_app_pointLike _))
  let R₃ := RightModule.restrict (k := ℂ) (sndSite X X (chartPos {default}))
  let E := (externalProduct (X.prod X) (X.prod X)).flip.obj (pointLikeLine (X.prod X) j)
  let L := (DerivedCategory.singleFunctor (X.prod X).Modules i).obj (pointLikeLine (X.prod X) j)
  let e₁ : (derivedTensor (X.prod X)).flip.obj L ≅
      (derivedExternalProduct (X.prod X) (X.prod X)).flip.obj L ⋙
        derivedPullback (Map.diagonal (X.prod X)) :=
    NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm
  let e₂ : (derivedTensor (X.prod X)).flip.obj L ≅
      (E.mapDerivedCategory ⋙ R₂.mapDerivedCategory) ⋙ shiftFunctor _ (-i) :=
    e₁ ≪≫ Functor.isoWhiskerRight (derivedExternalProductSingleIso _ i) _ ≪≫
      Functor.isoWhiskerLeft _ (derivedPullbackIsoRestrict _ (bijective_app_pointLike _)) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (R₂.mapDerivedCategory.commShiftIso (-i)) ≪≫
      (Functor.associator _ _ _).symm
  Functor.isoWhiskerRight
      (Functor.isoWhiskerRight (derivedPullbackIsoRestrict (Map.fst X X)
        (bijective_app_pointLike (Map.fst X X))) _ ≪≫ Functor.isoWhiskerLeft _ e₂)
      (derivedPushforwardSnd X X) ≪≫
    Functor.isoWhiskerLeft _ (derivedPushforwardSndUniqueIso X X) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (R₃.mapDerivedCategory.commShiftIso (-i)) ≪≫
      (Functor.associator _ _ _).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft _
          (Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft _ (R₂.mapDerivedCategoryCompIso R₃) ≪≫
            E.mapDerivedCategoryCompIso (R₂ ⋙ R₃)) ≪≫
        R₁.mapDerivedCategoryCompIso (E ⋙ R₂ ⋙ R₃) ≪≫
        Functor.mapDerivedCategoryIso _ (lineKernelFunctorIso X j)) _

/-- The transform of a twist in one degree of a line of weight `0`: shift, then twist. -/
def fourierMukaiTwistSingleIso {O : (X.prod X).Modules} (e : O ≅ pointLikeLine (X.prod X) 0)
    (j i : ℤ) :
    (fourierMukai X X).obj ((derivedTwist (X.prod X) j).obj
        ((DerivedCategory.singleFunctor (X.prod X).Modules i).obj O)) ≅
      shiftFunctor _ (-i) ⋙ X.derivedTwist j :=
  (fourierMukai X X).mapIso ((((X.prod X).twist j).mapDerivedCategorySingleFunctor i).app O ≪≫
      (DerivedCategory.singleFunctor (X.prod X).Modules i).mapIso
        (((X.prod X).twist j).mapIso e ≪≫ pointLikeLineTwistIso (X.prod X) j)) ≪≫
    fourierMukaiLineIso X j i ≪≫ ((X.twist j).mapDerivedCategory.commShiftIso (-i)).symm

/-- The line of weight `0` in degree `0` is the kernel of the identity. -/
def fourierMukaiIdentityIso {O : (X.prod X).Modules} (e : O ≅ pointLikeLine (X.prod X) 0) :
    (fourierMukai X X).obj ((DerivedCategory.singleFunctor (X.prod X).Modules 0).obj O) ≅ 𝟭 _ :=
  have : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))
      ((𝟭 X.Modules).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) (𝟭 _) :=
    ⟨Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight (Functor.mapHomologicalComplexIdIso _ _).symm _⟩
  (fourierMukai X X).mapIso ((DerivedCategory.singleFunctor _ 0).mapIso e) ≪≫
    fourierMukaiLineIso X 0 0 ≪≫
    Functor.isoWhiskerLeft _
      (shiftFunctorZero' (DerivedCategory X.Modules) (-0 : ℤ) neg_zero) ≪≫
    Functor.rightUnitor _ ≪≫
    (Functor.mapDerivedCategoryIso _ (F' := 𝟭 X.Modules) (isoOfSiteValues fun A =>
      NatIso.ofComponents (fun M => valueIso X M (A := ⟨A.pos, A.wt - 0⟩) (B := A) (sub_zero _))
        fun φ => valueIso_naturality X φ _)) ≪≫
    Localization.liftNatIso DerivedCategory.Q
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))
      ((𝟭 X.Modules).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
      ((𝟭 X.Modules).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
      (𝟭 X.Modules).mapDerivedCategory (𝟭 _) (Iso.refl _)

attribute [local instance] Abelian.hasFiniteBiproducts HasFiniteBiproducts.of_hasFiniteProducts in
/-- **Transforms between points are tensor products with the cohomology of the kernel**: a sum
of twists and shifts, one for each member of a basis of the bigraded cohomology. -/
theorem exists_fourierMukai_iso_biproduct {K : DerivedCategory (X.prod X).Modules}
    (hK : isBoundedCoherent (X.prod X) K) :
    ∃ s t : Finset ℤ, Nonempty ((fourierMukai X X).obj K ≅
      ⨁ fun p : (Σ i : s, Σ j : t, Fin (Module.finrank ℂ (DerivedCategory.weightPiece
          ((pointLikeEquivalence (X.prod X)).trans pointEquivalence) K i.1 j.1))) =>
        X.derivedTwist p.2.1.1 ⋙ shiftFunctor _ (-p.1.1)) := by
  obtain ⟨s, t, ⟨e⟩⟩ := exists_biproduct_lines_iso_pointLike (X.prod X) hK
  exact ⟨s, t, ⟨((fourierMukai X X).mapIso e).symm ≪≫ (fourierMukai X X).mapBiproduct _ ≪≫
    biproduct.mapIso fun p => fourierMukaiLineIso X p.2.1.1 p.1.1⟩⟩

end AlgebraicGeometry.GradedRingDiagram

end
