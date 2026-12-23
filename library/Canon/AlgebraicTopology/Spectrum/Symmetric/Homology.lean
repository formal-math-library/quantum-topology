import Canon.AlgebraicTopology.Spectrum.Symmetric.StableHomotopyCategory
import Canon.AlgebraicTopology.Spectrum.Symmetric.GradedHom
import Canon.AlgebraicTopology.Spectrum.Symmetric.DerivedSmashProduct
import Canon.AlgebraicTopology.Spectrum.Symmetric.Ring
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic


universe w v v' u u' u₀

open CategoryTheory MonoidalCategory Opposite

namespace SymmetricSpectrum.HomotopySetting

variable {C : Type u} [Category.{v} C] (S : HomotopySetting.{w} C)
  {D : Type u'} [Category.{v'} D] (L : C ⥤ D) [L.IsLocalization S.stableEquivalence]

noncomputable abbrev localizedSuspension : D ⥤ D :=
  Localization.lift (S.susp ⋙ L) (fun _ _ f hf =>
    Localization.inverts L S.stableEquivalence _ (S.stableEquivalence_susp f hf)) L

noncomputable instance liftingLocalizedSuspension : Localization.Lifting L S.stableEquivalence
    (S.susp ⋙ L) (S.localizedSuspension L) :=
  Localization.liftingLift _ _ _

noncomputable def localizedTrueSuspIso (k : ℤ) :
    S.trueHomotopyLift L k ≅ S.localizedSuspension L ⋙ S.trueHomotopyLift L (1 + k) :=
  Localization.liftNatIso L S.stableEquivalence (S.trueHomotopy k)
    (S.susp ⋙ S.trueHomotopy (1 + k)) (S.trueHomotopyLift L k)
    (S.localizedSuspension L ⋙ S.trueHomotopyLift L (1 + k))
    (h₂ := ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (Localization.Lifting.iso L S.stableEquivalence (S.susp ⋙ L)
        (S.localizedSuspension L)) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft S.susp (Localization.Lifting.iso L
        S.stableEquivalence (S.trueHomotopy (1 + k)) (S.trueHomotopyLift L (1 + k)))⟩)
    (NatIso.ofComponents (S.suspIso k) fun f => (S.trueSusp k).naturality f)

variable [MonoidalCategory D]

noncomputable def generalizedHomology (E : D) (k : ℤ) : D ⥤ AddCommGrpCat.{w} :=
  tensorLeft E ⋙ S.trueHomotopyLift L k

noncomputable def generalizedCohomology [Preadditive D] (E : D) (k : ℤ) :
    Dᵒᵖ ⥤ AddCommGrpCat.{v'} :=
  (tensorLeft (S.sphereObj L (-k))).op ⋙ preadditiveYoneda.obj E

section Homology

variable [SymmetricCategory D] {S₁ : D}
  (e : S.localizedSuspension L ≅ tensorLeft S₁)

noncomputable def homologySuspIso (E : D) (k : ℤ) (X : D) :
    (S.trueHomotopyLift L k).obj (E ⊗ X) ≅
      (S.trueHomotopyLift L (1 + k)).obj (E ⊗ (S.localizedSuspension L).obj X) :=
  (S.localizedTrueSuspIso L k).app (E ⊗ X) ≪≫
    (S.trueHomotopyLift L (1 + k)).mapIso (SymmetricSpectrum.smashSuspIso e E X).symm

variable (Φ : PointedSSet.{u₀} ⥤ C) (μ : Φ ⋙ L ⋙ tensorRight S₁ ≅
  Prod.sectL _ PointedSSet.circle ⋙ PointedSSet.smash ⋙ Φ ⋙ L)

noncomputable def simplicialHomologySuspIso (E : D) (k : ℤ) (K : PointedSSet.{u₀}) :
    (S.trueHomotopyLift L k).obj (E ⊗ L.obj (Φ.obj K)) ≅ (S.trueHomotopyLift L
      (1 + k)).obj (E ⊗ L.obj (Φ.obj (PointedSSet.smash.obj (K, PointedSSet.circle)))) :=
  S.homologySuspIso L e E k _ ≪≫ (S.trueHomotopyLift L (1 + k)).mapIso
    (whiskerLeftIso E (e.app _ ≪≫ β_ S₁ _ ≪≫ μ.app K))

end Homology

section Cohomology

variable [SymmetricCategory D] [Preadditive D] (P : SpherePairingData S L)
  [∀ m n, IsIso (P.spherePairing m n)] (e : S.localizedSuspension L ≅ tensorLeft (S.sphereObj L 1))

noncomputable def cohomologySuspIso (E : D) (k : ℤ) (X : D) :
    (preadditiveYoneda.obj E).obj (op (S.sphereObj L (-k) ⊗ X)) ≅
      (preadditiveYoneda.obj E).obj
        (op (S.sphereObj L (-(k + 1)) ⊗ (S.localizedSuspension L).obj X)) :=
  (preadditiveYoneda.obj E).mapIso (P.gradingShiftIso e (-(k + 1)) X ≪≫
    whiskerRightIso (eqToIso (congrArg (S.sphereObj L) (by omega))) X).op

variable (Φ : PointedSSet.{u₀} ⥤ C) (μ : Φ ⋙ L ⋙ tensorRight (S.sphereObj L 1) ≅
  Prod.sectL _ PointedSSet.circle ⋙ PointedSSet.smash ⋙ Φ ⋙ L)

noncomputable def simplicialCohomologySuspIso (E : D) (k : ℤ) (K : PointedSSet.{u₀}) :
    (preadditiveYoneda.obj E).obj (op (S.sphereObj L (-k) ⊗ L.obj (Φ.obj K))) ≅
      (preadditiveYoneda.obj E).obj (op (S.sphereObj L (-(k + 1)) ⊗
        L.obj (Φ.obj (PointedSSet.smash.obj (K, PointedSSet.circle))))) :=
  S.cohomologySuspIso L P e E k _ ≪≫ (preadditiveYoneda.obj E).mapIso
    (whiskerLeftIso _ (e.app _ ≪≫ β_ (S.sphereObj L 1) _ ≪≫ μ.app K)).op.symm

end Cohomology

end SymmetricSpectrum.HomotopySetting

namespace SymmetricSpectrum.HomotopySetting

open SSet.SymmetricSpectrum (bimorphisms eilenbergMacLane smash ev freeAdjunction
  toSymmetricSequence)

variable (S : HomotopySetting.{w} SSet.SymmetricSpectrum.{u}) (A : Type u) [AddCommGroup A]

noncomputable def ordinaryHomology (k : ℤ) (X : SSet.SymmetricSpectrum.{u})
    [(bimorphisms (eilenbergMacLane A) X).IsCorepresentable] :
    AddCommGrpCat.{w} :=
  (S.trueHomotopy k).obj (smash (eilenbergMacLane A) X)

noncomputable def ordinaryCohomology {D : Type u'} [Category.{v'} D]
    (L : SSet.SymmetricSpectrum.{u} ⥤ D) [L.IsLocalization S.stableEquivalence]
    [MonoidalCategory D] [Preadditive D] (k : ℤ) : Dᵒᵖ ⥤ AddCommGrpCat.{v'} :=
  S.generalizedCohomology L (L.obj (eilenbergMacLane A)) k

noncomputable def eilenbergMacLaneComparison {D : Type u'} [Category.{v'} D]
    (L : SSet.SymmetricSpectrum.{u} ⥤ D) [L.IsLocalization S.stableEquivalence]
    [toSymmetricSequence.{u}.IsRightAdjoint] (k : ℕ) {K : PointedSSet.{u}}
    (f : K ⟶ (ev k).obj (eilenbergMacLane A)) :
    L.obj ((SSet.SymmetricSpectrum.free k).obj K) ⟶ L.obj (eilenbergMacLane A) :=
  L.map (((freeAdjunction k).homEquiv _ _).symm f)

end SymmetricSpectrum.HomotopySetting
