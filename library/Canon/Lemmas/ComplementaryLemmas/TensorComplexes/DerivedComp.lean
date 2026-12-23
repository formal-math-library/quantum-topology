import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.DerivedPullback

/-!
# Derived inverse images and compositions of ring maps

The derived inverse image along a composition of maps of commutative rings is the composition of the
derived inverse images, and the derived inverse image along the identity is the identity.
-/

universe w w' w'' u

open CategoryTheory Limits MonoidalCategory HomologicalComplex

noncomputable section

namespace ComplementaryLemmas.TensorComplexes

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (ψ : S →+* T)

/-- Extension of scalars of K-flat complexes along a composition. -/
def kFlatExtendComp : kFlatExtend (ψ.comp φ) ≅ kFlatExtend φ ⋙ kFlatExtend ψ :=
  NatIso.ofComponents (fun K => (kFlat T).isoMk
    ((NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp φ ψ)
      (ComplexShape.up ℤ)).app K.obj))
    fun f => (kFlat T).ι.map_injective
      ((NatTrans.mapHomologicalComplex (ModuleCat.extendScalarsComp φ ψ).hom
        (ComplexShape.up ℤ)).naturality f.hom)

variable (R) in
/-- Extension of scalars of K-flat complexes along the identity. -/
def kFlatExtendId : kFlatExtend (RingHom.id R) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun K => (kFlat R).isoMk
    ((NatIso.mapHomologicalComplex (ModuleCat.extendScalarsId R) (ComplexShape.up ℤ)).app K.obj))
    fun f => (kFlat R).ι.map_injective
      ((NatTrans.mapHomologicalComplex (ModuleCat.extendScalarsId R).hom
        (ComplexShape.up ℤ)).naturality f.hom)

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} S)]
  [HasDerivedCategory.{w''} (ModuleCat.{u} T)]

/-- The composition of two derived inverse images, on K-flat complexes. -/
def kFlatPullComp : kFlatQ R ⋙ derivedPull φ ⋙ derivedPull ψ ≅
    (kFlatExtend φ ⋙ kFlatExtend ψ) ⋙ kFlatQ T :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Localization.Lifting.iso (kFlatQ R) (kFlatQuasiIso R)
      (kFlatExtend φ ⋙ kFlatQ S) (derivedPull φ)) (derivedPull ψ) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (kFlatExtend φ) (Localization.Lifting.iso (kFlatQ S) (kFlatQuasiIso S)
      (kFlatExtend ψ ⋙ kFlatQ T) (derivedPull ψ)) ≪≫
    (Functor.associator _ _ _).symm

instance : Localization.Lifting (kFlatQ R) (kFlatQuasiIso R)
    ((kFlatExtend φ ⋙ kFlatExtend ψ) ⋙ kFlatQ T) (derivedPull φ ⋙ derivedPull ψ) :=
  ⟨kFlatPullComp φ ψ⟩

/-- The derived inverse image along a composition is the composition of the derived inverse
images. -/
def derivedPullComp : derivedPull (ψ.comp φ) ≅ derivedPull φ ⋙ derivedPull ψ :=
  Localization.liftNatIso (kFlatQ R) (kFlatQuasiIso R) (kFlatExtend (ψ.comp φ) ⋙ kFlatQ T)
    ((kFlatExtend φ ⋙ kFlatExtend ψ) ⋙ kFlatQ T) _ _
    (Functor.isoWhiskerRight (kFlatExtendComp φ ψ) (kFlatQ T))

variable (R) in
/-- The derived inverse image along the identity is the identity. -/
def derivedPullId : derivedPull (RingHom.id R) ≅ 𝟭 (DerivedCategory (ModuleCat.{u} R)) :=
  Localization.liftNatIso (kFlatQ R) (kFlatQuasiIso R) (kFlatExtend (RingHom.id R) ⋙ kFlatQ R)
    (kFlatQ R) _ _ (Functor.isoWhiskerRight (kFlatExtendId R) (kFlatQ R))

end ComplementaryLemmas.TensorComplexes
