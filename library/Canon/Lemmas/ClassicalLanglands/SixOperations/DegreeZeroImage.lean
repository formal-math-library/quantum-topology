import Canon.Lemmas.Algebra.Homology.AcyclicClassKInjective
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Canon.Lemmas.ClassicalLanglands.SixOperations.ExactLeftAdjoint
import Canon.Lemmas.ClassicalLanglands.SixOperations.FreeAcyclic
import Canon.Lemmas.ClassicalLanglands.SixOperations.SplitSections
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-!
# Direct images in degree zero

Let `g` be an affine morphism of schemes and `M` a module over any sheaf of rings on the source
whose sections split on affines. Then direct image keeps every quasi-isomorphism from `M` in degree
zero to a K-injective complex, so the derived direct image of `M` is its direct image. With a
bimodule locally free from the right, the same holds after the derived tensor product: this is how
the direct image of a connection along an affine immersion is a module in degree zero.

## Main results

* `ClassicalLanglands.quasiIso_pushforward_map_of_hasSplitSections`
* `ClassicalLanglands.RelativeBimodule.nonempty_iso_pushforward_of_isKInjective`
-/

universe w v u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

noncomputable section

namespace ClassicalLanglands

variable {X Y : Scheme.{u}} {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (g : X ⟶ Y) [IsAffineHom g]
  (φ : R ⟶ ((Opens.map g.base).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R')

/-- Direct image of sheaves of modules is additive. -/
local instance pushforwardAdditive : (SheafOfModules.pushforward.{u} φ).Additive where
  map_add := rfl

/-- Direct image of sheaves of modules is left exact. -/
local instance pushforwardLeftExact :
    PreservesFiniteLimits (SheafOfModules.pushforward.{u} φ) :=
  have : (PresheafOfModules.pushforward.{u} φ.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top _)
  have : PreservesLimitsOfSize.{0, 0} (SheafOfModules.pushforward.{u} φ) :=
    (SheafOfModules.pullbackPushforwardAdjunction φ).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits _

/-- **Degree zero.** For an affine morphism and a module whose sections split on affines, direct
image keeps a quasi-isomorphism to a K-injective complex. -/
theorem quasiIso_pushforward_map_of_hasSplitSections {M : SheafOfModules.{u} R'}
    (hM : HasSplitSections g M) {I : CochainComplex (SheafOfModules.{u} R') ℤ} [I.IsKInjective]
    (i : (CochainComplex.singleFunctor (SheafOfModules.{u} R') 0).obj M ⟶ I) [QuasiIso i] :
    QuasiIso (((SheafOfModules.pushforward.{u} φ).mapHomologicalComplex _).map i) := by
  have := SheafOfModules.isGrothendieckAbelian R'
  have hP := isAcyclicClass_pushforward_splitsOnAffines g φ
  refine hP.quasiIso_map_of_isKInjective 0 (fun n ↦ ?_) i
  rcases eq_or_ne n 0 with rfl | hn
  · exact hP.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).symm hM
  · exact hP.of_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn)

/-- A transformation of functors to complexes that is a quasi-isomorphism on an object is one on
every equal object. -/
theorem quasiIso_app_of_eq {C B : Type*} [Category C] [Category B] [Abelian B]
    {F G : C ⥤ CochainComplex B ℤ} {η : F ⟶ G} {Z Z' : C} (q : QuasiIso (η.app Z)) (h : Z = Z') :
    QuasiIso (η.app Z') :=
  h ▸ q

namespace RelativeBimodule

variable {k : Type u} [Field k] {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (α : constRing X.toTopCat k ⟶ S.obj) (T : RelativeBimodule (𝟙 X.toTopCat) R'.obj S.obj)
  [HasDerivedCategory.{w} (SheafOfModules.{u} R')] [HasDerivedCategory.{v} (SheafOfModules.{u} R)]

/-- **Derived direct image of a module along a bimodule, in degree zero.** If `T` is locally free
from the right, the sections of `T ⊗ L` split on affines and `I` is a K-injective complex
representing the derived tensor product of `L` with `T`, then the direct image of `I` is the
direct image of `T ⊗ L` in degree zero. -/
theorem nonempty_iso_pushforward_of_isKInjective (hT : T.IsLocallyFreeRight)
    (L : SheafOfModules.{u} S) (hL : HasSplitSections g (T.sheafTensorOnSheaves.obj L))
    {I : CochainComplex (SheafOfModules.{u} R') ℤ} [I.IsKInjective]
    (e : DerivedCategory.Q.obj ((tensorComplex α T).obj
      ((CochainComplex.singleFunctor (SheafOfModules.{u} S) 0).obj L)) ≅ DerivedCategory.Q.obj I) :
    Nonempty (DerivedCategory.Q.obj
        (((SheafOfModules.pushforward.{u} φ).mapHomologicalComplex _).obj I) ≅
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor (SheafOfModules.{u} R) 0).obj
        ((SheafOfModules.pushforward.{u} φ).obj (T.sheafTensorOnSheaves.obj L)))) := by
  have := quasiIso_app_of_eq (T.quasiIso_tensorComplexAugmentation_single α hT L)
    (Z' := (CochainComplex.singleFunctor (SheafOfModules.{u} S) 0).obj L) rfl
  let M := T.sheafTensorOnSheaves.obj L
  let a : DerivedCategory.Q.obj ((tensorComplex α T).obj
      ((CochainComplex.singleFunctor (SheafOfModules.{u} S) 0).obj L)) ≅
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor (SheafOfModules.{u} R') 0).obj M) :=
    asIso (DerivedCategory.Q.map ((tensorComplexAugmentation α T).app _)) ≪≫
      DerivedCategory.Q.mapIso
        ((HomologicalComplex.singleMapHomologicalComplex T.sheafTensorOnSheaves
          (ComplexShape.up ℤ) 0).app L)
  obtain ⟨i, hi⟩ := DerivedCategory.Q_map_surjective_of_isKInjective _ I (a.inv ≫ e.hom)
  dsimp only at hi
  have : IsIso (DerivedCategory.Q.map i) := by rw [hi]; infer_instance
  have : QuasiIso i := (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := i)).1 inferInstance
  have := quasiIso_pushforward_map_of_hasSplitSections g φ hL i
  exact ⟨(asIso (DerivedCategory.Q.map
      (((SheafOfModules.pushforward.{u} φ).mapHomologicalComplex _).map i))).symm ≪≫
    DerivedCategory.Q.mapIso
      ((HomologicalComplex.singleMapHomologicalComplex (SheafOfModules.pushforward.{u} φ)
        (ComplexShape.up ℤ) 0).app M)⟩

end RelativeBimodule

end ClassicalLanglands
