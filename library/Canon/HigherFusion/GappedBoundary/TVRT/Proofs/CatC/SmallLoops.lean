/-
The endomorphisms of the unit of a lifted 3-category.
-/
import Canon.CobordismLurie.AnyUniverse
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.LiftDwyerKan
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.Strictification

/-!
# Small models of the endomorphisms of the unit

The endomorphisms of the unit of a small symmetric monoidal 3-category form a small `Γ`-object. The
same endomorphisms formed one universe up are levelwise equivalent to its lift.

## Main definitions and results

* `FurtherProofs.CatC.liftLoopGamma A e`: the lifted loops are the loops of the lift.
* `FurtherProofs.CatC.exists_liftLoops`: they are equivalent to the loops of a resolution.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie
  FurtherProofs.TVRT

universe u

noncomputable section

namespace FurtherProofs.CatC

/-- The lifted spaces of arrows are the spaces of arrows of the lift, for maps with named ends. -/
theorem whiskerRight_homSpaceMapOfEq {n : ℕ} {X Y : NUpleSimplicialSpace.{0} (n + 1)} (f : X ⟶ Y)
    {x y : X.Obj} {x' y' : Y.Obj} (hx : objMap f x = x') (hy : objMap f y = y') :
    Functor.whiskerRight (homSpaceMapOfEq f hx hy) SSet.uliftFunctor.{u} ≫
        homSpaceTo (𝟙 (Y ⋙ SSet.uliftFunctor.{u})) x' y' =
      homSpaceTo (𝟙 (X ⋙ SSet.uliftFunctor.{u})) x y ≫
        homSpaceMapOfEq (Functor.whiskerRight f SSet.uliftFunctor.{u}) (x := ULift.up x)
          (y := ULift.up y) (congrArg ULift.up hx) (congrArg ULift.up hy) := by
  subst hx hy
  have e : Functor.whiskerRight f SSet.uliftFunctor.{u} ≫ 𝟙 _ =
    𝟙 _ ≫ Functor.whiskerRight f SSet.uliftFunctor.{u} := by simp
  refine Eq.trans ?_ (whiskerRight_homSpaceMap e x y rfl rfl)
  exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (homSpaceMapOfEq_id _ _ rfl rfl)).trans
    (Category.comp_id _)).symm

/-- The lifted loops are the loops of the lift. -/
def liftLoopGamma {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1))
    (e : (A.obj (0 : ℕ)).Obj) :
    liftGamma.{u} (loopGamma 1 A e) ⟶ loopGamma 1 (liftGamma.{u} A) (ULift.up e) where
  app m := homSpaceTo (𝟙 (A.obj m ⋙ SSet.uliftFunctor.{u})) (gammaBase A e m) (gammaBase A e m)
  naturality _ _ f := whiskerRight_homSpaceMapOfEq (A.map f) (objMap_map_gammaBase A e f)
    (objMap_map_gammaBase A e f)

/-- The comparison is an isomorphism on every level. -/
theorem isWeakEquivalence_liftLoopGamma_app {n : ℕ}
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) (e : (A.obj (0 : ℕ)).Obj) (m : SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((liftLoopGamma.{u} A e).app m).app K) :=
  @isWeakEquivalence_of_isIso _ _ _ ((NatTrans.isIso_iff_isIso_app _).1
    (isIso_homSpaceTo (𝟙 (A.obj m ⋙ SSet.uliftFunctor.{u})) (gammaBase A e m)
      (gammaBase A e m)) K)

/-- Loops in a `Γ`-object of Kan complexes are levelwise equivalent to loops in its resolution. -/
theorem exists_resolutionLoops {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (kA : ∀ m M, SSet.KanComplex ((A.obj m).obj M)) (a : (A.obj (0 : ℕ)).Obj) :
    ∃ (e : ((symmMonoidalFun.resolution A).obj (0 : ℕ)).Obj)
      (s : loopGamma 1 A a ⟶ loopGamma 1 (symmMonoidalFun.resolution A) e),
      ∀ m K, IsWeakEquivalence ((s.app m).app K) :=
  ⟨_, loopGammaMap 1 (symmMonoidalFun.resolutionUnit A) rfl, fun m K =>
    isWeakEquivalence_iteratedLoopingMap_app 1 ((symmMonoidalFun.resolutionUnit A).app m)
      (objMap_app_gammaBase_of_eq _ rfl m) (kA m)
      (symmMonoidalFun.kanComplex_resolution_obj_obj A m)
      (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A m) K⟩

/-- **The loops of a lift**: the lifted loops of a small `Γ`-object are levelwise equivalent to
loops in the resolution of its lift. -/
theorem exists_liftLoops {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
    (kA : ∀ m M, SSet.KanComplex ((A.obj m).obj M)) (a : (A.obj (0 : ℕ)).Obj) :
    ∃ (e : ((symmMonoidalFun.resolution (liftGamma.{u} A)).obj (0 : ℕ)).Obj)
      (ζ : liftGamma.{u} (loopGamma 1 A a) ⟶
        loopGamma 1 (symmMonoidalFun.resolution (liftGamma.{u} A)) e),
      ∀ m K, IsWeakEquivalence ((ζ.app m).app K) := by
  obtain ⟨e, s, hs⟩ := exists_resolutionLoops (A := liftGamma.{u} A)
    (fun m M => @CobordismGeneral.Localisation.kanComplex_ulift.{u} _ (kA m M)) (ULift.up a)
  exact ⟨e, liftLoopGamma A a ≫ s, fun m K =>
    (isWeakEquivalence_liftLoopGamma_app A a m K).comp (hs m K)⟩

end FurtherProofs.CatC
