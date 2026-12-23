import Canon.Lemmas.EtaleDuality.EtaleRestriction
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ClosedAdjunction

/-!
# Extension by zero along étale morphisms

Let `j : U ⟶ X` be an étale morphism. The restriction of étale sheaves along `j` has a left adjoint
`j_!`, which is exact. So the restriction of an injective sheaf is injective, and `j_!` is left
adjoint to the restriction of complexes too.

## Main definitions

* `EtaleDuality.EtaleSheaf.shriek κ j`, `EtaleDuality.EtaleComplex.shriek κ j`: the functor `j_!`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme ComplementaryLemmas
open ComparisonTheorems.GeometricCanonicalBasis

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

variable {κ : Type u} [CommRing κ] {U X : Scheme.{u}} (j : U ⟶ X) [Etale j]

namespace EtaleSheaf

section Skyscraper

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {x : Spec (.of Ω) ⟶ X} {M : ModuleCat.{u} κ}

/-- A geometric point of an étale scheme over `U`, as a geometric point over `X`. -/
def geomCompose {u : Spec (.of Ω) ⟶ U} (hu : u ≫ j = x) {W : U.Etale}
    (w : (pointSmallEtale u).fiber.obj W) : (pointSmallEtale x).fiber.obj (j.etaleCompose.obj W) :=
  Over.homMk w.left ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ j) (Over.w w)).trans hu))

/-- The projections of a skyscraper sheaf are compatible with restriction. -/
theorem skyscraper_map_π {V V' : X.Etale} (f : V' ⟶ V) (v : (pointSmallEtale x).fiber.obj V') :
    ((pointSmallEtale x).skyscraperSheafFunctor.obj M).obj.map f.op ≫ Pi.π (fun _ ↦ M) v =
      Pi.π (fun _ ↦ M) ((pointSmallEtale x).fiber.map f v) :=
  (Pi.map'_comp_π (f := fun _ ↦ M) (g := fun _ ↦ M) _ (fun _ ↦ 𝟙 M) v).trans (Category.comp_id _)

/-- The restriction of an injective skyscraper sheaf is injective. -/
instance injective_restrict_skyscraper [Injective M] :
    Injective ((restrict κ j).obj ((pointSmallEtale x).skyscraperSheafFunctor.obj M)) where
  factors {F G} φ i _ := by
    let ψ (u : Spec (.of Ω) ⟶ U) (hu : u ≫ j = x) :
        (pointSmallEtale u).sheafFiber.obj F ⟶ M :=
      (pointSmallEtale u).presheafFiberDesc
        (fun W w ↦ φ.hom.app (op W) ≫ Pi.π (fun _ ↦ M) (geomCompose j hu w)) fun W W' f w ↦
          (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Pi.π _ _) (φ.hom.naturality f.op)).trans
            ((Category.assoc _ _ _).trans (congrArg (φ.hom.app (op W') ≫ ·)
              (skyscraper_map_π (j.etaleCompose.map f) (geomCompose j hu w)))))
    let ψ' (u : Spec (.of Ω) ⟶ U) (hu : u ≫ j = x) :
        (pointSmallEtale u).sheafFiber.obj G ⟶ M :=
      Injective.factorThru (ψ u hu) ((pointSmallEtale u).sheafFiber.map i)
    have hψ (u : Spec (.of Ω) ⟶ U) (hu : u ≫ j = x) :
        (pointSmallEtale u).sheafFiber.map i ≫ ψ' u hu = ψ u hu := Injective.comp_factorThru _ _
    let χ {W : U.Etale} (w : Spec (.of Ω) ⟶ W.left) (u : Spec (.of Ω) ⟶ U) (hw : w ≫ W.hom = u)
        (hu : u ≫ j = x) : G.obj.obj (op W) ⟶ M :=
      (pointSmallEtale u).toPresheafFiber W (Over.homMk w hw) G.obj ≫ ψ' u hu
    have hχ {W W' : U.Etale} (f : W' ⟶ W) (w : Spec (.of Ω) ⟶ W'.left) (u u' : Spec (.of Ω) ⟶ U)
        (hw : w ≫ W'.hom = u) (hu : u ≫ j = x) (hw' : (w ≫ f.left) ≫ W.hom = u')
        (hu' : u' ≫ j = x) : G.obj.map f.op ≫ χ w u hw hu = χ (w ≫ f.left) u' hw' hu' := by
      obtain rfl : u = u' := hw.symm.trans ((congrArg (w ≫ ·)
        (MorphismProperty.Over.w f)).symm.trans ((Category.assoc _ _ _).symm.trans hw'))
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ψ' u hu)
        ((pointSmallEtale u).toPresheafFiber_w f (Over.homMk w hw) G.obj))
    refine ⟨⟨{
      app W := Pi.lift fun w ↦ χ w.left (w.left ≫ W.unop.hom) rfl
        ((Category.assoc _ _ _).trans (Over.w w))
      naturality W W' f := ?_ }⟩, ?_⟩
    · refine Pi.hom_ext _ _ fun w ↦ ?_
      refine (Category.assoc _ _ _).trans ((congrArg (G.obj.map f ≫ ·) (Pi.lift_π _ _)).trans ?_)
      refine (hχ f.unop _ _ _ _ _ rfl ((Category.assoc _ _ _).trans
        (Over.w ((pointSmallEtale x).fiber.map (j.etaleCompose.map f.unop) w)))).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      exact ((congrArg (_ ≫ ·) (skyscraper_map_π (j.etaleCompose.map f.unop) w)).trans
        (Pi.lift_π _ _)).symm
    · ext W : 3
      refine Pi.hom_ext _ _ fun w ↦ ?_
      refine (Category.assoc _ _ _).trans ((congrArg (i.hom.app W ≫ ·) (Pi.lift_π _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ψ' _ _)
        ((pointSmallEtale _).toPresheafFiber_naturality i.hom _ _).symm).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hψ _ _)).trans ?_)
      exact (pointSmallEtale _).toPresheafFiber_presheafFiberDesc _ _ _ _

end Skyscraper

variable (κ)

instance : (restrict κ j).Additive where

instance : PreservesLimitsOfSize.{u, u} (restrict κ j) := by
  have : PreservesLimitsOfSize.{u, u}
      (restrict κ j ⋙ sheafToPresheaf U.smallEtaleTopology (ModuleCat.{u} κ)) :=
    inferInstanceAs (PreservesLimitsOfSize.{u, u}
      (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} κ) ⋙
        (Functor.whiskeringLeft _ _ (ModuleCat.{u} κ)).obj j.etaleCompose.op))
  exact preservesLimits_of_reflects_of_preserves _
    (sheafToPresheaf U.smallEtaleTopology (ModuleCat.{u} κ))

instance : (restrict κ j).IsRightAdjoint :=
  have : LocallySmall.{u} (EtaleSheaf κ U) := IsGrothendieckAbelian.locallySmall
  isRightAdjoint_of_isGrothendieckAbelian.{u} _

/-- Extension by zero along an étale morphism. -/
def shriek : EtaleSheaf κ U ⥤ EtaleSheaf κ X :=
  (restrict κ j).leftAdjoint

/-- Extension by zero is left adjoint to the restriction. -/
def shriekRestrictAdj : shriek κ j ⊣ restrict κ j :=
  .ofIsRightAdjoint _

/-- Extension by zero is left adjoint to the inverse image. -/
def shriekPullAdj : shriek κ j ⊣ pull κ j :=
  (shriekRestrictAdj κ j).ofNatIsoRight (restrictIso κ j)

instance : (shriek κ j).IsLeftAdjoint :=
  (shriekPullAdj κ j).isLeftAdjoint

instance : (shriek κ j).Additive :=
  (shriekPullAdj κ j).left_adjoint_additive

instance : (shriek κ j).PreservesMonomorphisms where
  preserves {F G} i _ := by
    rw [((isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectMonomorphisms
      (ModuleCat.{u} κ)).mono_iff]
    rintro ⟨_, ⟨x⟩⟩
    let Φ := pointSmallEtale ((SpecToEquivOfField (SeparableClosure (X.residueField x)) _).2
      ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) _)⟩)
    have : (Φ.skyscraperSheafFunctor (A := ModuleCat.{u} κ) ⋙
      restrict κ j).PreservesInjectiveObjects := ⟨fun _ ↦ injective_restrict_skyscraper j⟩
    have := Functor.preservesMonomorphisms_of_adjunction_of_preservesInjectiveObjects
      ((shriekRestrictAdj κ j).comp (Φ.skyscraperSheafAdjunction (A := ModuleCat.{u} κ)))
    exact (shriek κ j ⋙ Φ.sheafFiber).map_mono i

/-- Extension by zero is exact. -/
instance : PreservesFiniteLimits (shriek κ j) :=
  preservesFiniteLimits_of_preservesMonomorphisms _

/-- The restriction of an injective sheaf is injective. -/
instance : (restrict κ j).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (shriekRestrictAdj κ j)

/-- The inverse image of an injective sheaf along an étale morphism is injective. -/
instance : (pull κ j).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (shriekPullAdj κ j)

end EtaleSheaf

namespace EtaleComplex

variable (κ)

/-- Extension by zero of complexes along an étale morphism. -/
def shriek : EtaleComplex κ U ⥤ EtaleComplex κ X :=
  (EtaleSheaf.shriek κ j).mapDerivedPlus

/-- Extension by zero of complexes is left adjoint to the inverse image. -/
def shriekPullAdj : shriek κ j ⊣ pull κ j :=
  (EtaleSheaf.shriekPullAdj κ j).derivedPlus.ofNatIsoRight
    (WebsterWilliamson.rightDerivedExactIso (EtaleSheaf.pull κ j))

instance : (shriek κ j).IsLeftAdjoint :=
  (shriekPullAdj κ j).isLeftAdjoint

/-- Extension by zero of complexes commutes with shifts. -/
instance : (shriek κ j).CommShift ℤ :=
  (shriekPullAdj κ j).leftAdjointCommShift ℤ

instance : (shriekPullAdj κ j).CommShift ℤ :=
  Adjunction.commShift_of_rightAdjoint _ ℤ

/-- Extension by zero of complexes is triangulated. -/
instance : (shriek κ j).IsTriangulated :=
  (shriekPullAdj κ j).isTriangulated_leftAdjoint

/-- Extension by zero of complexes commutes with cohomology. -/
def shriekHomologyIso (n : ℤ) :
    shriek κ j ⋙ DerivedCategory.Plus.homologyFunctor _ n ≅
      DerivedCategory.Plus.homologyFunctor _ n ⋙ EtaleSheaf.shriek κ j :=
  DerivedCategory.Plus.ι.isoWhiskerLeft (mapDerivedCategoryHomologyIso (EtaleSheaf.shriek κ j) n)

/-- The extension by zero of a sheaf, as a complex in one degree. -/
def shriekSingleIso (n : ℤ) :
    DerivedCategory.Plus.singleFunctor _ n ⋙ shriek κ j ≅
      EtaleSheaf.shriek κ j ⋙ DerivedCategory.Plus.singleFunctor _ n :=
  mapDerivedPlusSingleIso (EtaleSheaf.shriek κ j) n

end EtaleComplex

end EtaleDuality
