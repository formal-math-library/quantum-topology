import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.Tensor
import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.Complexes
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Localization.Monoidal.Braided
import Mathlib.CategoryTheory.Localization.Monoidal.Functor
import Mathlib.CategoryTheory.Localization.Prod

/-!
# The projection formula

Restriction of functors is monoidal for the derived tensor product. Along a functor to a groupoid
whose left Kan extension is exact, the direct image with compact support satisfies the projection
formula: the left Kan extension at an object is a colimit, and tensor products keep colimits.
-/

open CategoryTheory Limits MonoidalCategory HomologicalComplex

universe w w'

noncomputable section

namespace ComplementaryLemmas.DerivedFunctors

section Functors

open Functor

variable {𝒳 𝒴 V : Type*} [Category* 𝒳] [Category* 𝒴] [Category* V] [MonoidalCategory V]
  [IsGroupoid 𝒴] (φ : 𝒳 ⥤ 𝒴) [∀ F : 𝒳 ⥤ V, φ.HasPointwiseLeftKanExtension F]
  [∀ y (K : V), PreservesColimitsOfShape (CostructuredArrow φ y) (tensorRight K)]

/-- The unit of the left Kan extension, tensored with a functor on the target. -/
def projectionUnit (F : 𝒳 ⥤ V) (G : 𝒴 ⥤ V) : F ⊗ φ ⋙ G ⟶ φ ⋙ (φ.lan.obj F ⊗ G) :=
  φ.lanUnit.app F ▷ (φ ⋙ G)

/-- Tensor products with functors on the target keep left Kan extensions along functors to
groupoids. -/
lemma isLeftKanExtension_projectionUnit (F : 𝒳 ⥤ V) (G : 𝒴 ⥤ V) :
    (φ.lan.obj F ⊗ G).IsLeftKanExtension (projectionUnit φ F G) := by
  refine LeftExtension.IsPointwiseLeftKanExtension.isLeftKanExtension
    (E := LeftExtension.mk _ (projectionUnit φ F G)) fun y => ?_
  let α : CostructuredArrow.proj φ y ⋙ (F ⊗ φ ⋙ G) ≅
      (CostructuredArrow.proj φ y ⋙ F) ⋙ tensorRight (G.obj y) :=
    NatIso.ofComponents (fun f => whiskerLeftIso (F.obj f.left)
      (G.mapIso (@asIso _ _ _ y f.hom (IsGroupoid.all_isIso _)))) fun {f f'} m => by
        change (F.map m.left ⊗ₘ G.map (φ.map m.left)) ≫ F.obj f'.left ◁ G.map f'.hom =
          F.obj f.left ◁ G.map f.hom ≫ F.map m.left ▷ G.obj y
        rw [← CostructuredArrow.w m, G.map_comp, whisker_exchange, MonoidalCategory.tensorHom_def,
          Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  refine IsColimit.equivOfNatIsoOfIso α.symm _
    ((LeftExtension.mk _ (projectionUnit φ F G)).coconeAt y)
    (Cocone.ext (Iso.refl _) fun f => (Category.comp_id _).trans ?_)
    (isColimitOfPreserves (tensorRight (G.obj y))
      (φ.isPointwiseLeftKanExtensionLeftKanExtensionUnit F y))
  change F.obj f.left ◁ G.map f.hom ≫ ((φ.lanUnit.app F).app f.left ≫ (φ.lan.obj F).map f.hom) ▷ _ =
    (φ.lanUnit.app F).app f.left ▷ _ ≫ ((φ.lan.obj F).map f.hom ⊗ₘ G.map f.hom)
  rw [comp_whiskerRight, MonoidalCategory.tensorHom_def', whisker_exchange_assoc]

/-- The projection formula for left Kan extensions along functors to groupoids. -/
def lanProjection : (𝟭 (𝒳 ⥤ V)).prod ((whiskeringLeft 𝒳 𝒴 V).obj φ) ⋙ tensor (𝒳 ⥤ V) ⋙ φ.lan ≅
    φ.lan.prod (𝟭 (𝒴 ⥤ V)) ⋙ tensor (𝒴 ⥤ V) :=
  NatIso.ofComponents (fun p =>
    @asIso _ _ _ _ (((φ.lanAdjunction V).homEquiv _ _).symm (projectionUnit φ p.1 p.2))
      ((φ.isIso_lanAdjunction_homEquiv_symm_iff _).2 (isLeftKanExtension_projectionUnit φ p.1 p.2)))
    fun {p q} f => by
      refine ((φ.lanAdjunction V).homEquiv_naturality_left_symm _ _).symm.trans (Eq.trans
        (congrArg _ ?_) ((φ.lanAdjunction V).homEquiv_naturality_right_symm _ _))
      ext x
      change (f.1.app x ⊗ₘ f.2.app (φ.obj x)) ≫ (φ.lanUnit.app q.1).app x ▷ _ =
        (φ.lanUnit.app p.1).app x ▷ _ ≫ ((φ.lan.map f.1).app _ ⊗ₘ f.2.app _)
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        Category.comp_id, Category.id_comp]
      exact congrArg (· ⊗ₘ _) (congrArg (fun τ => τ.app x) (φ.lanUnit.naturality f.1))

end Functors

/-- Tensor products with a complex of vector spaces keep colimits. -/
instance {k : Type w} [Field k] (L : CochainComplex (ModuleCat.{w} k) ℤ) (J : Type w)
    [SmallCategory J] : PreservesColimitsOfShape J (tensorRight L) :=
  preservesColimitsOfShape_of_eval _ fun n => by
    let S : CochainComplex (ModuleCat.{w} k) ℤ ⥤
        (Discrete (ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) ⁻¹' {n}) ⥤ ModuleCat.{w} k) :=
      { obj K := Discrete.functor fun i => K.X i.1.1 ⊗ L.X i.1.2
        map f := Discrete.natTrans fun i => f.f _ ▷ _ }
    have : PreservesColimitsOfShape J S := preservesColimitsOfShape_of_evaluation _ _ fun i =>
      preservesColimitsOfShape_of_natIso (NatIso.ofComponents fun K => Iso.refl _ :
        eval _ _ i.as.1.1 ⋙ tensorRight (L.X i.as.1.2) ≅ S ⋙ (evaluation _ _).obj i)
    refine preservesColimitsOfShape_of_natIso (NatIso.ofComponents (fun K => Iso.refl _)
      fun {K K'} f => colimit.hom_ext fun i => ?_ : S ⋙ colim ≅ tensorRight L ⋙ eval _ _ n)
    have h := ι_mapBifunctorMap f (𝟙 L) (curriedTensor _) (.up ℤ) i.as.1.1 i.as.1.2 n i.as.2
    rw [HomologicalComplex.id_f, CategoryTheory.Functor.map_id, Category.id_comp] at h
    exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans ((ι_colimMap _ _).trans
      (h.symm.trans (congrArg (_ ≫ ·) (Category.id_comp _).symm)))

variable (k : Type w) [Field k] [∀ X : Cat.{w, w}, HasDerivedCategory.{w'} (X ⥤ ModuleCat.{w} k)]

/-- The derived tensor product is symmetric. -/
@[implicit_reducible]
def derivedSymmetric (X : Cat.{w, w}) :
    letI := derivedTensor k X
    SymmetricCategory (Sheaves k X) :=
  let _ : SymmetricCategory (CochainComplex (ModuleCat.{w} k) ℤ) := TensorComplexes.complexSymmetric
  (inferInstance : SymmetricCategory
    (LocalizedMonoidal (derivedClass k X) (pointwiseQuasiIso k X) (Iso.refl _)))

attribute [local instance] derivedTensor derivedSymmetric

instance (X : Cat.{w, w}) : (derivedClass k X).Monoidal :=
  (inferInstance : (Localization.Monoidal.toMonoidalCategory (derivedClass k X)
    (pointwiseQuasiIso k X) (Iso.refl _)).Monoidal)

/-- Tensor products of the classes of functors to complexes. -/
def tensorFactors (X : Cat.{w, w}) : (derivedClass k X).prod (derivedClass k X) ⋙
    tensor (Sheaves k X) ≅ tensor _ ⋙ derivedClass k X :=
  NatIso.ofComponents (fun p => Functor.Monoidal.μIso (derivedClass k X) p.1 p.2) fun f =>
    Functor.LaxMonoidal.μ_natural (derivedClass k X) f.1 f.2

/-- The tensor product with its two factors exchanged. -/
def tensorSwap (X : Cat.{w, w}) :
    tensor (Sheaves k X) ≅ CategoryTheory.Prod.swap _ _ ⋙ tensor (Sheaves k X) :=
  NatIso.ofComponents (fun p => β_ p.1 p.2) fun f => BraidedCategory.braiding_naturality f.1 f.2

variable {X Y : Cat.{w, w}} (φ : X ⥤ Y)

/-- Restriction on the classes of functors to complexes. -/
def restrictFactors : derivedClass k Y ⋙ restrict k φ ≅
    (Functor.whiskeringLeft X Y _).obj φ ⋙ derivedClass k X :=
  let R := (Functor.whiskeringLeft X Y (ModuleCat.{w} k)).obj φ
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (complexes k Y) R.mapDerivedCategoryFactors ≪≫
    Functor.isoWhiskerRight (NatIso.ofComponents fun F => Hom.isoOfComponents fun n => Iso.refl _ :
      complexes k Y ⋙ R.mapHomologicalComplex _ ≅
        (Functor.whiskeringLeft X Y _).obj φ ⋙ complexes k X) DerivedCategory.Q

/-- Restriction is a monoidal functor. -/
lemma nonempty_monoidal_restrict : Nonempty (restrict k φ).Monoidal :=
  have : Localization.Lifting (derivedClass k Y) (pointwiseQuasiIso k Y)
      ((Functor.whiskeringLeft X Y _).obj φ ⋙ derivedClass k X) (restrict k φ) :=
    ⟨restrictFactors k φ⟩
  ⟨Localization.Monoidal.functorMonoidalOfComp (derivedClass k Y) (pointwiseQuasiIso k Y) _
    ((Functor.whiskeringLeft X Y _).obj φ ⋙ derivedClass k X)⟩

/-- The left Kan extension of functors to complexes, degree by degree. -/
def complexesLan : φ.lan ⋙ complexes k Y ≅
    complexes k X ⋙ (φ.lan : (X ⥤ ModuleCat.{w} k) ⥤ _).mapHomologicalComplex (.up ℤ) :=
  ((φ.lanAdjunction _).comp (complexesEquivalence k Y).symm.toAdjunction).leftAdjointUniq
    (((complexesEquivalence k X).symm.toAdjunction.comp
      (φ.lanAdjunction (ModuleCat.{w} k)).mapComplexes).ofNatIsoRight
        (NatIso.ofComponents fun K => NatIso.ofComponents fun x =>
          Hom.isoOfComponents fun n => Iso.refl _))

variable [PreservesFiniteLimits (φ.lan : (X ⥤ ModuleCat.{w} k) ⥤ _)]

/-- The left Kan extension on the classes of functors to complexes. -/
def lowerShriekFactors : derivedClass k X ⋙ lowerShriek k φ ≅ φ.lan ⋙ derivedClass k Y :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (complexes k X)
    (φ.lan : (X ⥤ ModuleCat.{w} k) ⥤ _).mapDerivedCategoryFactors ≪≫
      Functor.isoWhiskerRight (complexesLan k φ).symm DerivedCategory.Q

variable [IsGroupoid Y]

/-- **The projection formula.** -/
def projectionFormula : (𝟭 (Sheaves k X)).prod (restrict k φ) ⋙ tensor _ ⋙ lowerShriek k φ ≅
    (lowerShriek k φ).prod (𝟭 (Sheaves k Y)) ⋙ tensor _ :=
  let L := (derivedClass k X).prod (derivedClass k Y)
  let e : L ⋙ (𝟭 (Sheaves k X)).prod (restrict k φ) ⋙ tensor _ ⋙ lowerShriek k φ ≅
      L ⋙ (lowerShriek k φ).prod (𝟭 (Sheaves k Y)) ⋙ tensor _ :=
    Functor.isoWhiskerRight (NatIso.prod (Iso.refl (derivedClass k X)) (restrictFactors k φ))
        (tensor _ ⋙ lowerShriek k φ) ≪≫
      Functor.isoWhiskerLeft ((𝟭 _).prod ((Functor.whiskeringLeft X Y _).obj φ))
        (Functor.isoWhiskerRight (tensorFactors k X) (lowerShriek k φ) ≪≫
          Functor.isoWhiskerLeft (tensor _) (lowerShriekFactors k φ)) ≪≫
      Functor.isoWhiskerRight (lanProjection φ) (derivedClass k Y) ≪≫
      Functor.isoWhiskerLeft (φ.lan.prod (𝟭 _)) (tensorFactors k Y).symm ≪≫
      Functor.isoWhiskerRight (NatIso.prod (lowerShriekFactors k φ).symm
        (Iso.refl (derivedClass k Y))) (tensor _)
  have := Localization.Lifting.mk (W := (pointwiseQuasiIso k X).prod (pointwiseQuasiIso k Y)) e
  Localization.liftNatIso L ((pointwiseQuasiIso k X).prod (pointwiseQuasiIso k Y)) _ _ _ _ e

/-- The projection formula with the restricted object on the left. -/
def projectionFormula' : (restrict k φ).prod (𝟭 (Sheaves k X)) ⋙ tensor _ ⋙ lowerShriek k φ ≅
    (𝟭 (Sheaves k Y)).prod (lowerShriek k φ) ⋙ tensor _ :=
  Functor.isoWhiskerLeft ((restrict k φ).prod (𝟭 _))
      (Functor.isoWhiskerRight (tensorSwap k X) (lowerShriek k φ)) ≪≫
    Functor.isoWhiskerLeft (CategoryTheory.Prod.swap _ _) (projectionFormula k φ) ≪≫
    Functor.isoWhiskerLeft ((𝟭 _).prod (lowerShriek k φ)) (tensorSwap k Y).symm

end ComplementaryLemmas.DerivedFunctors
