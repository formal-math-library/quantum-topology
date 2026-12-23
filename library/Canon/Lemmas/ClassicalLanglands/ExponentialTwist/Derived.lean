import Canon.ClassicalLanglands.DModule.HolonomicComplexes
import Canon.ClassicalLanglands.DModule.InverseImage
import Canon.Lemmas.ClassicalLanglands.ExponentialTwist.Holonomic
import Canon.Lemmas.ClassicalLanglands.ExponentialTwist.Transfer
import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentShiftPropertiesFunctor
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjection

/-!
# Twists of complexes of D-modules by the exponential of a function

The twist by the exponential of a function is exact and so acts on complexes. It keeps bounded
complexes with holonomic cohomology and commutes with inverse images and componentwise shifts.

## Main definitions

* `ClassicalLanglands.derivedInverseImageExpTwistIso`.
* `ClassicalLanglands.componentShiftExpTwistIso`.

## Main results

* `ClassicalLanglands.holonomicComplexes_expTwist`.
-/

universe w w' w₁ w₂ u t

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits TopologicalSpace

namespace ClassicalLanglands

section Restriction

variable {T : TopCat.{u}} {R R' : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} (φ : R ≅ R')
  (W : Opens T)

theorem isZero_restrictModules_restrictScalars {M : SheafOfModules.{u} R'}
    (h : IsZero ((restrictModules W R').obj M)) :
    IsZero ((restrictModules W R).obj ((SheafOfModules.restrictScalars.{u} φ.hom).obj M)) := by
  refine (IsZero.iff_id_eq_zero _).2 (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V =>
    ModuleCat.hom_ext (LinearMap.ext fun s => ?_)))
  exact congrArg (fun g : (restrictModules W R').obj M ⟶ (restrictModules W R').obj M =>
    (g.val.app V).hom s) ((IsZero.iff_id_eq_zero _).1 h)

variable [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} R')]
  [HasDerivedCategory.{w₁} (SheafOfModules.{u} (restrictSheafRing W R))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (restrictSheafRing W R'))]

/-- Restriction of scalars along an isomorphism keeps complexes vanishing on an open. -/
theorem isZero_restrict_restrictScalars {A : DerivedCategory (SheafOfModules.{u} R')}
    (h : IsZero ((restrictModules W R').mapDerivedCategory.obj A)) :
    IsZero ((restrictModules W R).mapDerivedCategory.obj
      ((SheafOfModules.restrictScalars.{u} φ.hom).mapDerivedCategory.obj A)) := by
  let Z := (restrictModules W R).mapDerivedCategory.obj
    ((SheafOfModules.restrictScalars.{u} φ.hom).mapDerivedCategory.obj A)
  suffices h0 : IsIso (0 : Z ⟶ Z) from (IsZero.iff_id_eq_zero _).2 (by
    have e := @IsIso.hom_inv_id _ _ _ _ (0 : Z ⟶ Z) h0
    rw [zero_comp] at e
    exact e.symm)
  rw [DerivedCategory.isIso_iff]
  intro n
  have hn : IsZero ((DerivedCategory.homologyFunctor _ n).obj Z) :=
    (isZero_restrictModules_restrictScalars φ W (((DerivedCategory.homologyFunctor _ n).map_isZero
      h).of_iso (((restrictModules W R').mapDerivedHomologyIso n).app A).symm)).of_iso
        (((restrictModules W R).mapDerivedHomologyIso n).app _ ≪≫ (restrictModules W R).mapIso
          (((SheafOfModules.restrictScalars.{u} φ.hom).mapDerivedHomologyIso n).app A))
  exact ⟨0, hn.eq_of_src _ _, hn.eq_of_src _ _⟩

end Restriction

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [NoetherianSpace X.left] [NoetherianSpace Y.left]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **Twists keep bounded complexes with holonomic cohomology.** -/
theorem holonomicComplexes_expTwist [Smooth X.hom] (F : Γ(X.left, ⊤))
    {A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hA : holonomicComplexes X A) :
    holonomicComplexes X ((expTwist F).mapDerivedCategory.obj A) :=
  DerivedCategory.boundedHomologyIn_mapDerivedCategory (expTwist F)
    (fun _ h => isHolonomicDModule_expTwist F h) hA

section InverseImage

variable (f : X ⟶ Y) (F : Γ(Y.left, ⊤))

omit [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))] in
/-- Conjugation by an exponential fixes the constants. -/
theorem constantsHom_expAutomorphism :
    constantsHom Y ≫ (presheafIso (expAutomorphism F)).hom = constantsHom Y :=
  NatTrans.ext (funext fun U => RingCat.hom_ext (RingHom.ext fun c =>
    (expConjugation F U.unop).commutes c))

/-- **Inverse images commute with twists.** -/
def derivedInverseImageExpTwistIso :
    (expTwist F).mapDerivedCategory ⋙ derivedInverseImage f ≅
      derivedInverseImage f ⋙ (expTwist (inverseFunction f F)).mapDerivedCategory :=
  ((transferConjugation f F).derivedTensorIso (constantsHom Y)).symm ≪≫
    Functor.isoWhiskerRight (eqToIso (congrArg
      (fun α => RelativeBimodule.derivedTensor α (transferBimodule f))
        (constantsHom_expAutomorphism F))) _

end InverseImage

section Shift

variable {ι : Type t} {W : ι → X.left.Opens} (hdisj : Pairwise fun i j => W i ⊓ W j = ⊥)
  (hcov : ⨆ i, W i = ⊤) [CompactSpace X.left]

/-- **Twists commute with componentwise shifts.** -/
def componentShiftExpTwistIso (F : Γ(X.left, ⊤)) (d : ι → ℤ) :
    componentShift (differentialOperatorSheaf X) hdisj hcov d ⋙ (expTwist F).mapDerivedCategory ≅
      (expTwist F).mapDerivedCategory ⋙
        componentShift (differentialOperatorSheaf X) hdisj hcov d :=
  letI : ∀ i, HasDerivedCategory
      (SheafOfModules.{u} (restrictSheafRing (W i) (differentialOperatorSheaf X))) :=
    fun _ => HasDerivedCategory.standard _
  componentShiftCompIso hdisj hcov hdisj hcov id (expTwist F).mapDerivedCategory (fun _ _ => rfl)
    fun _ m hm _ hA => isZero_restrict_restrictScalars (expAutomorphism F) (W m) (hA m hm)

end Shift

/-- **Extraordinary inverse images commute with twists.** -/
def shriekPullbackExpTwistIso (f : X ⟶ Y) [Smooth X.hom] [Smooth Y.hom] [QuasiCompact X.hom]
    (F : Γ(Y.left, ⊤)) :
    (expTwist F).mapDerivedCategory ⋙ shriekPullback f ≅
      shriekPullback f ⋙ (expTwist (inverseFunction f F)).mapDerivedCategory :=
  haveI : CompactSpace X.left := compactSpace_of_quasiCompact X
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (derivedInverseImageExpTwistIso f F) _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (derivedInverseImage f)
      (componentShiftExpTwistIso (pairwise_disjoint_dimensionPairLocus f)
        (iSup_dimensionPairLocus f) (inverseFunction f F) fun p => (p.1 : ℤ) - p.2).symm ≪≫
    (Functor.associator _ _ _).symm

end ClassicalLanglands

end
