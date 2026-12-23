import Canon.Lemmas.ComplementaryLemmas.EtalePush.Basic
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Coseparator
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Sites.Point.Comap

/-!
# Direct images of étale sheaves preserve injective objects

## Main results

* `ComplementaryLemmas.isRightAdjoint_etalePush`: the direct image along any morphism of schemes has a left
  adjoint.
* `ComplementaryLemmas.preservesInjectiveObjects_etalePush`: it preserves injective sheaves, because the
  left adjoint is exact at the geometric points.
-/

universe w v₁ v₂ u u₁ u₂

open CategoryTheory Limits Opposite

noncomputable section

namespace ComplementaryLemmas

open AlgebraicGeometry AlgebraicGeometry.Scheme

/-- The adjoint functor theorem for functors out of a Grothendieck abelian category. -/
theorem isRightAdjoint_of_isGrothendieckAbelian {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [Abelian D] [IsGrothendieckAbelian.{w} D] [LocallySmall.{w} C]
    (G : D ⥤ C) [PreservesLimitsOfSize.{w, w} G] : G.IsRightAdjoint := by
  let eC := ShrinkHoms.equivalence.{w} C
  let eD := ShrinkHoms.equivalence.{w} D
  have h1 : (eD.inverse ⋙ G ⋙ eC.functor).IsRightAdjoint :=
    isRightAdjoint_of_preservesLimits_of_isCoseparating.{w} (isCoseparator_coseparator _) _
  let e : eD.functor ⋙ (eD.inverse ⋙ G ⋙ eC.functor) ⋙ eC.inverse ≅ G :=
    NatIso.hcomp eD.unitIso.symm (Functor.isoWhiskerLeft G eC.unitIso.symm)
  exact Functor.isRightAdjoint_of_iso e

variable {X Y : Scheme.{u}} (q : Y ⟶ X)

/-- The direct image preserves limits, which are computed on sections. -/
instance preservesLimits_etalePush : PreservesLimitsOfSize.{u, u} (etalePush q) := by
  have : PreservesLimitsOfSize.{u, u}
      (etalePush q ⋙ sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
    inferInstanceAs (PreservesLimitsOfSize.{u, u}
      (sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u} ⋙
        (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj q.etaleBaseChange.op))
  exact preservesLimits_of_reflects_of_preserves _
    (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u})

/-- The direct image along any morphism of schemes has a left adjoint. -/
instance isRightAdjoint_etalePush : (etalePush q).IsRightAdjoint :=
  have : LocallySmall.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
    IsGrothendieckAbelian.locallySmall
  isRightAdjoint_of_isGrothendieckAbelian.{u} _

/-- A geometric point of `Y` and its image in `X` have the same liftings to étale `X`-schemes. -/
def fiberPointSmallEtaleIso {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y) :
    (pointSmallEtale (s ≫ q)).fiber ≅ q.etaleBaseChange ⋙ (pointSmallEtale s).fiber :=
  Functor.isoWhiskerLeft (Etale.forget X)
    ((Over.mapPullbackAdj q).compCoyonedaIso.app (op (Over.mk s)))

/-- The liftings of a geometric point to base changes of étale `X`-schemes are initially small. -/
theorem initiallySmall_elements_fiber {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Y) :
    InitiallySmall.{u} (q.etaleBaseChange ⋙ (pointSmallEtale s).fiber).Elements :=
  let e : (pointSmallEtale (s ≫ q)).fiber.Elements ≌
      (q.etaleBaseChange ⋙ (pointSmallEtale s).fiber).Elements :=
    Cat.equivOfIso (Functor.elementsFunctor.mapIso (fiberPointSmallEtaleIso q s))
  initiallySmall_of_initial_of_initiallySmall e.functor

/-- The left adjoint of the direct image preserves monomorphisms. -/
instance preservesMonomorphisms_sheafPullback :
    (q.etaleBaseChange.sheafPullback AddCommGrpCat.{u} X.smallEtaleTopology
      Y.smallEtaleTopology).PreservesMonomorphisms where
  preserves {F G} f _ := by
    rw [((isConservativeFamilyOfPoints_pointSmallEtale' Y).jointlyReflectMonomorphisms
      AddCommGrpCat.{u}).mono_iff]
    rintro ⟨_, ⟨y⟩⟩
    have := initiallySmall_elements_fiber q
      ((SpecToEquivOfField (SeparableClosure (Y.residueField y)) _).2
        ⟨y, CommRingCat.ofHom (algebraMap (Y.residueField y) _)⟩)
    have := Functor.PreservesMonomorphisms.of_iso
      ((pointSmallEtale ((SpecToEquivOfField (SeparableClosure (Y.residueField y)) _).2
        ⟨y, CommRingCat.ofHom (algebraMap (Y.residueField y) _)⟩)).sheafFiberComapIso
          q.etaleBaseChange (coverPreserving_etaleBaseChange q) AddCommGrpCat.{u})
    exact (q.etaleBaseChange.sheafPullback AddCommGrpCat.{u} X.smallEtaleTopology
      Y.smallEtaleTopology ⋙ (pointSmallEtale _).sheafFiber).map_mono f

/-- The direct image along any morphism of schemes preserves injective sheaves. -/
instance preservesInjectiveObjects_etalePush : (etalePush q).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (q.etaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{u} X.smallEtaleTopology
      Y.smallEtaleTopology)

end ComplementaryLemmas
