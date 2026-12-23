import Canon.HigherCat.LoopGamma.Sanity
import Canon.HigherFusion.GappedBoundary.Truncation
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# Truncations formed with another Kan replacement

The truncation of a theory is formed with a strict model, whose values lie in a resolution of the
target by Kan complexes. Any other functorial Kan replacement gives another resolution and another
strict model. Both truncations become equal in a common target, to which both targets map by
levelwise weak homotopy equivalences.

* `HigherFusion.resolutionBy R A`, `HigherFusion.strictifyBy r Z`: the resolution and the strict
  model formed with the functor `R`.
* `HigherFusion.truncationBy r e Z`: the truncation formed with them.
* `HigherFusion.exists_common_truncation`: the truncation does not depend on the replacement.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

variable {n : ℕ} {R : SSet.{u} ⥤ SSet.{u}}

/-- The resolution of `A` formed with the functor `R` in place of the chosen Kan replacement. -/
def resolutionBy (R : SSet.{u} ⥤ SSet.{u}) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  Functor.curry.obj (cobar (Functor.uncurry.obj A) ⋙ R)

/-- The strict model of a symmetric monoidal functor `Z` with values in the resolution formed with
`R`, for a natural map `r` from simplicial sets to their images under `R`. -/
def strictifyBy {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (r : 𝟭 SSet.{u} ⟶ R)
    (Z : (symmMonoidalFun F A).Obj) : F ⟶ resolutionBy R A :=
  curryHom (symmMonoidalFun.pointCell F ≫ cobar.transpose Z ≫
    Functor.whiskerLeft (cobar (Functor.uncurry.obj A)) r)

/-- With the chosen Kan replacement it is the strict model of the library. -/
theorem strictifyBy_kanReplacementUnit {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (Z : (symmMonoidalFun F A).Obj) :
    strictifyBy kanReplacementUnit Z = symmMonoidalFun.strictify Z :=
  rfl

/-- The map of resolutions given by a natural transformation of replacements. -/
def resolutionMap {R R' : SSet.{u} ⥤ SSet.{u}} (θ : R ⟶ R')
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) : resolutionBy R A ⟶ resolutionBy R' A :=
  Functor.curry.map (Functor.whiskerLeft (cobar (Functor.uncurry.obj A)) θ)

theorem strictifyBy_comp_resolutionMap {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    {R' : SSet.{u} ⥤ SSet.{u}} (r : 𝟭 SSet.{u} ⟶ R) (θ : R ⟶ R')
    (Z : (symmMonoidalFun F A).Obj) :
    strictifyBy r Z ≫ resolutionMap θ A = strictifyBy (r ≫ θ) Z :=
  rfl

variable {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}

/-- The target of the truncation of `Z` formed with `R`. -/
abbrev truncationTargetBy (r : 𝟭 SSet.{u} ⟶ R) (e : (F.obj (0 : ℕ)).Obj)
    (Z : (symmMonoidalFun F A).Obj) : SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  loopGamma 1 (resolutionBy R A) (objMap ((strictifyBy r Z).app (0 : ℕ)) e)

/-- The truncation of `Z` formed with `R`, a strict map. -/
def truncationBy (r : 𝟭 SSet.{u} ⟶ R) (e : (F.obj (0 : ℕ)).Obj) (Z : (symmMonoidalFun F A).Obj) :
    loopGamma 1 F e ⟶ truncationTargetBy r e Z :=
  loopGammaMap 1 (strictifyBy r Z) rfl

/-- With the chosen Kan replacement it is the truncation. -/
theorem ofNatTrans_truncationBy_kanReplacementUnit (e : (F.obj (0 : ℕ)).Obj)
    (Z : (symmMonoidalFun F A).Obj) :
    symmMonoidalFun.ofNatTrans (truncationBy kanReplacementUnit e Z) = truncation e Z :=
  rfl

/-- Two ways round a commutative square of maps of functors out of `Γ` induce the same map of
loopings. -/
theorem loopGammaMap_square {F A A' B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} {a : F ⟶ A}
    {a' : F ⟶ A'} {b : A ⟶ B} {b' : A' ⟶ B} (h : a ≫ b = a' ≫ b') (e : (F.obj (0 : ℕ)).Obj)
    (h' : objMap (b'.app (0 : ℕ)) (objMap (a'.app (0 : ℕ)) e) =
      objMap (b.app (0 : ℕ)) (objMap (a.app (0 : ℕ)) e)) :
    loopGammaMap 1 a (e := e) rfl ≫ loopGammaMap 1 b rfl =
      loopGammaMap 1 a' (e := e) rfl ≫ loopGammaMap 1 b' h' := by
  have key : ∀ (c : F ⟶ B) (_ : a ≫ b = c)
      (hc : objMap (c.app (0 : ℕ)) e = objMap (b.app (0 : ℕ)) (objMap (a.app (0 : ℕ)) e)),
      loopGammaMap 1 a (e := e) rfl ≫ loopGammaMap 1 b rfl = loopGammaMap 1 c hc := by
    rintro c rfl hc
    exact (LoopGammaSanity.loopGammaMap_comp a b rfl rfl hc).symm
  exact (key _ h h').trans (LoopGammaSanity.loopGammaMap_comp a' b' rfl h' h')

/-- **Independence of the Kan replacement**: for every functor `R` from simplicial sets to Kan
complexes with a natural weak homotopy equivalence `r` from the identity, the truncation of `Z`
formed with `R` and the truncation of `Z` become equal in a common target, to which their targets
map by levelwise weak homotopy equivalences. -/
theorem exists_common_truncation (r : 𝟭 SSet.{u} ⟶ R) (hR : ∀ X, SSet.KanComplex (R.obj X))
    (hr : ∀ X, IsWeakEquivalence (r.app X)) (e : (F.obj (0 : ℕ)).Obj)
    (Z : (symmMonoidalFun F A).Obj) :
    ∃ (W : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (p : truncationTarget e Z ⟶ W)
      (q : truncationTargetBy r e Z ⟶ W),
      (∀ m k, IsWeakEquivalence ((p.app m).app k)) ∧ (∀ m k, IsWeakEquivalence ((q.app m).app k)) ∧
        loopGammaMap 1 (symmMonoidalFun.strictify Z) rfl ≫ p = truncationBy r e Z ≫ q := by
  let θ : kanReplacement.{u} ⟶ kanReplacement ⋙ R :=
    { app := fun X => r.app (kanReplacement.obj X)
      naturality := fun _ _ f => r.naturality (kanReplacement.map f) }
  let θ' : R ⟶ kanReplacement ⋙ R :=
    { app := fun X => R.map (kanReplacementUnit.app X)
      naturality := fun _ _ f => by
        show R.map f ≫ R.map _ = R.map _ ≫ R.map _
        rw [← R.map_comp, ← R.map_comp]
        exact congrArg R.map (kanReplacementUnit.naturality f) }
  have h : kanReplacementUnit ≫ θ = r ≫ θ' :=
    NatTrans.ext (funext fun X => r.naturality (kanReplacementUnit.app X))
  have hs : symmMonoidalFun.strictify Z ≫ resolutionMap θ A =
      strictifyBy r Z ≫ resolutionMap θ' A :=
    congrArg (fun t => strictifyBy t Z) h
  have hb : objMap ((resolutionMap θ' A).app (0 : ℕ)) (objMap ((strictifyBy r Z).app (0 : ℕ)) e) =
      objMap ((resolutionMap θ A).app (0 : ℕ))
        (objMap ((symmMonoidalFun.strictify Z).app (0 : ℕ)) e) :=
    congrArg (fun t => objMap (t.app (0 : ℕ)) e) hs.symm
  have hθ : ∀ X, IsWeakEquivalence (θ.app X) := fun X => hr _
  have hθ' : ∀ X, IsWeakEquivalence (θ'.app X) := fun X =>
    (hr X).of_comp_left (r.naturality (kanReplacementUnit.app X) ▸
      (isWeakEquivalence_kanReplacementUnit_app X).comp (hr _))
  refine ⟨loopGamma 1 (resolutionBy (kanReplacement ⋙ R) A) _,
    loopGammaMap 1 (resolutionMap θ A) rfl, loopGammaMap 1 (resolutionMap θ' A) hb,
    fun m k => ?_, fun m k => ?_, loopGammaMap_square hs e hb⟩
  · exact isWeakEquivalence_iteratedLoopingMap_app 1 _
      (objMap_app_gammaBase_of_eq (resolutionMap θ A) rfl m)
      (fun _ => kanComplex_kanReplacement_obj _) (fun _ => hR _) (fun _ => hθ _) k
  · exact isWeakEquivalence_iteratedLoopingMap_app 1 _
      (objMap_app_gammaBase_of_eq (resolutionMap θ' A) hb m)
      (fun _ => hR _) (fun _ => hR _) (fun _ => hθ' _) k

end HigherFusion

end
