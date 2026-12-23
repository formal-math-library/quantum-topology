/-
Coevaluations induced along monoidal functors.
-/
import Canon.BraidedDualizability.TensDuality.Proofs.Evaluation
import Canon.BraidedDualizability.TensDuality.Proofs.MopProduct
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.InductionChain
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.InductionExtension
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.InductionGenerators
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.InductionVect
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Reverse
import Canon.Lemmas.PrTensor.Tensor

/-!
# Induction of the coevaluation

Let `F : D → C` be a monoidal functor. The coevaluation of `D`, induced along the functor
`D' ⊠ D → D' ⊠ C` of `1 ⊠ F`, is the coevaluation of `C` restricted along `F' ⊠ 1`:
`D ⊠_{D' ⊠ D} (D' ⊠ C) ≅ C`.

* `BraidedDualizability.TensBridge.nonempty_composite_coevaluation_induced`: this composite, for
  any products and functors agreeing with `1 ⊠ F` and `F' ⊠ 1` on pairs.
-/

open CategoryTheory MonoidalCategory PrTensor TensorCat
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.TensBridge

open TensDual

universe u v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v₅ u₅

/-- A functor linear over a composite `U ⋙ H` is linear over `U` into the restricted action. -/
def rightLinearOverRestrict {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
    {W : Type u₂} [Category.{v₂} W] [MonoidalCategory W] {W' : Type u₃} [Category.{v₃} W']
    [MonoidalCategory W'] {Y : Type u₄} [Category.{v₄} Y] [MonoidalRightAction X Y] {L : Type u₅}
    [Category.{v₅} L] [MonoidalRightAction W' L] {U : X ⥤ W} [U.Monoidal] {H : W ⥤ W'}
    [H.Monoidal] {V : Y ⥤ L} (r : RightLinearOver (U ⋙ H) V) :
    letI := Canon.restrictRightAction H L
    RightLinearOver U V :=
  letI := Canon.restrictRightAction H L
  { iso := r.iso
    naturality_left := r.naturality_left
    naturality_right := r.naturality_right
    associativity := fun y x x' => by
      have h := r.associativity y x x'
      rw [comp_δ, MonoidalRightAction.actionHomRight_comp, Category.assoc] at h
      exact h
    unitality := fun y => by
      have h := r.unitality y
      rw [comp_η, MonoidalRightAction.actionHomRight_comp, Category.assoc] at h
      exact h }

/-- A functor linear over `W` is linear over `U ⋙ W` for the action restricted along `U`. -/
def rightLinearOverPrecomp {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
    {W : Type u₂} [Category.{v₂} W] [MonoidalCategory W] {W' : Type u₃} [Category.{v₃} W']
    [MonoidalCategory W'] {Y : Type u₄} [Category.{v₄} Y] [MonoidalRightAction W Y] {L : Type u₅}
    [Category.{v₅} L] [MonoidalRightAction W' L] (U : X ⥤ W) [U.Monoidal] {H : W ⥤ W'}
    [H.Monoidal] {V : Y ⥤ L} (r : RightLinearOver H V) :
    letI := Canon.restrictRightAction U Y
    RightLinearOver (U ⋙ H) V :=
  letI := Canon.restrictRightAction U Y
  { iso := fun y x => r.iso y (U.obj x)
    naturality_left := fun g x => r.naturality_left g (U.obj x)
    naturality_right := fun y _ _ f => r.naturality_right y (U.map f)
    associativity := fun y x x' => by
      change _ = V.map (y ⊴ᵣ δ U x x' ≫ (αᵣ y (U.obj x) (U.obj x')).hom) ≫
        (r.iso (y ⊙ᵣ U.obj x) (U.obj x')).hom ≫ (r.iso y (U.obj x)).hom ⊵ᵣ H.obj (U.obj x')
      dsimp only [Functor.comp_obj]
      rw [comp_δ, MonoidalRightAction.actionHomRight_comp, Category.assoc, V.map_comp,
        Category.assoc, ← r.associativity, reassoc_of% (r.naturality_right y (δ U x x'))]
    unitality := fun y => by
      change _ = V.map (y ⊴ᵣ η U ≫ (ρᵣ y).hom)
      rw [comp_η, MonoidalRightAction.actionHomRight_comp, Category.assoc, V.map_comp,
        ← r.unitality, reassoc_of% (r.naturality_right y (η U))] }

variable {k : Type u} [Field k] {C D E E₁ E₂ : TensCat k} {F : D.carrier ⥤ C.carrier} [F.Monoidal]
  {PD : TensCat.Product (mop D) D E₁} {P : TensCat.Product (mop D) C E₂}
  {PC : TensCat.Product (mop C) C E}

/-- A functor read between the monoidal opposites of tensor categories. -/
abbrev mopPairs (F : D.carrier ⥤ C.carrier) :
    (mop D).carrier × C.carrier ⥤ (mop C).carrier × C.carrier :=
  inductionPairs F

instance : (mopPairs F).Monoidal :=
  inferInstanceAs (inductionPairs F).Monoidal

/-- An identification on pairs, read on the monoidal opposite. -/
def mopPairsIso {G : E₁.carrier ⥤ E₂.carrier}
    (i : (leftMopProduct PD).functor ⋙ G ≅
      (𝟭 D.mulOpposite.carrier).prod F ⋙ (leftMopProduct P).functor) :
    PD.functor ⋙ G ≅ (𝟭 (mop D).carrier).prod F ⋙ P.functor :=
  NatIso.ofComponents (fun x => i.app (x.1.unmop, x.2))
    (fun f => i.hom.naturality (Prod.mkHom f.1.unmop f.2))

instance {G : E₁.carrier ⥤ E₂.carrier} [G.Monoidal]
    (i : (leftMopProduct PD).functor ⋙ G ≅
      (𝟭 D.mulOpposite.carrier).prod F ⋙ (leftMopProduct P).functor)
    [NatTrans.IsMonoidal i.hom] : NatTrans.IsMonoidal (mopPairsIso i).hom where
  unit := NatTrans.IsMonoidal.unit (τ := i.hom)
  tensor x y := NatTrans.IsMonoidal.tensor (τ := i.hom) (x.1.unmop, x.2) (y.1.unmop, y.2)

/-- The coevaluation of `D` induced along `1 ⊠ F` is that of `C` restricted along `F' ⊠ 1`. -/
theorem nonempty_composite_coevaluation_induced (hF : IsCocontinuousLinear k F)
    {G₁ : E₁.carrier ⥤ E₂.carrier} [G₁.Monoidal] (h₁ : IsCocontinuousLinear k G₁)
    (i₁ : (leftMopProduct PD).functor ⋙ G₁ ≅
      (𝟭 D.mulOpposite.carrier).prod F ⋙ (leftMopProduct P).functor)
    [NatTrans.IsMonoidal i₁.hom]
    {G₂ : E₂.carrier ⥤ E.carrier} [G₂.Monoidal] (h₂ : IsCocontinuousLinear k G₂)
    (i₂ : (leftMopProduct P).functor ⋙ G₂ ≅
      (reverseFunctor F).prod (𝟭 C.carrier) ⋙ (leftMopProduct PC).functor)
    [NatTrans.IsMonoidal i₂.hom] :
    Nonempty (BimodCatB.Composite (coevaluation PD)
      (restrictLeft G₁ h₁ (BimodCatB.regular E₂)) (restrictRight G₂ h₂ (coevaluation PC))) := by
  let Q := restrictRight G₂ h₂ (coevaluation PC)
  let actD : MonoidalRightAction ((mop D).carrier × D.carrier) (coevaluation PD).carrier :=
    envelopingRightAction D
  let actQ : MonoidalRightAction ((mop D).carrier × C.carrier) Q.carrier :=
    (inductionRightAction (C := C.carrier) F :)
  have hlp : IsLocallyPresentable.{u} Q.carrier := Q.isLocallyPresentable
  let r : RightLinearOver PD.functor (𝟭 (coevaluation PD).carrier) :=
    (coevaluationData PD).linearOver
  let F' : (coevaluation PD).carrier ⥤ Q.carrier := F
  let r₀ : RightLinearOver ((𝟭 (mop D).carrier).prod F) F' := inductionLinearOver F
  let β : mopPairs F ⋙ PC.functor ≅ P.functor ⋙ G₂ :=
    (NatIso.ofComponents (fun x => i₂.app (x.1.unmop, x.2))
      (fun f => i₂.hom.naturality (Prod.mkHom f.1.unmop f.2)) :
        P.functor ⋙ G₂ ≅ mopPairs F ⋙ PC.functor).symm
  have : NatTrans.IsMonoidal β.symm.hom :=
    { unit := NatTrans.IsMonoidal.unit (τ := i₂.hom)
      tensor := fun x y =>
        NatTrans.IsMonoidal.tensor (τ := i₂.hom) (x.1.unmop, x.2) (y.1.unmop, y.2) }
  have : NatTrans.IsMonoidal β.hom := inferInstanceAs (NatTrans.IsMonoidal β.symm.inv)
  let rQ : RightLinearOver P.functor (𝟭 Q.carrier) :=
    letI : MonoidalRightAction ((mop C).carrier × C.carrier) C.carrier := envelopingRightAction C
    letI : MonoidalRightAction E.carrier C.carrier := (coevaluationData PC).rightAction
    letI := Canon.restrictRightAction (mopPairs F) C.carrier
    rightLinearOverRestrict
      ((rightLinearOverPrecomp (mopPairs F) (coevaluationData PC).linearOver).ofIso β)
  have : NatTrans.IsMonoidal (mopPairsIso i₁).symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal (mopPairsIso i₁).inv)
  obtain ⟨r', hr'⟩ := exists_rightLinearOver_of_dense (coevaluation PD).rightAction_bilinear
    Q.rightAction_bilinear E₁.isPrTensor.isCocontinuousBilinear_curriedTensor
    (isCocontDense_tensProduct PD) h₁ hF r ((r₀.comp rQ).ofIso (mopPairsIso i₁).symm)
  obtain ⟨l⟩ := exists_leftLinearOver_vect (M := coevaluation PD) (Q := Q) (F := F') hF
  have hlr := isBilinearOver_vect (M := coevaluation PD) (Q := Q) (F := F') hF l r'
  exact nonempty_composite_of_generators (mopPairsIso i₁) h₁ hF (isCocontDense_tensProduct PD)
    (isCocontDense_tensProduct P) r r₀ rQ r' (fun m x => (hr' m x).trans (Category.assoc _ _ _))
    l hlr (𝟙_ D.carrier)
    (Prod.sectR (MonoidalOpposite.mop (𝟙_ D.carrier)) C.carrier)
    (P.isDeligneKellyProduct.isCocontinuousBilinear.1 _)
    (inductionDataUnitIso F) (fun _ _ Γ => ⟨inductionDataIso F Γ⟩)

end BraidedDualizability.TensBridge
