import Canon.Lemmas.CategoryTheory.FourierMukai.Graph
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Adjoints of transforms and of convolutions

If the pullbacks and pushforwards along the projections that occur, and the tensor product with
a kernel, have adjoints, then the adjoints of the transform and of convolution with that kernel
are again given by kernels: the kernel of the adjoint lives on `X ⊗ Y`, moved to `Y ⊗ X` as the
correspondence with the two projections exchanged.

## Main results

* `FourierMukai.KernelTheory.transformRightAdjoint`, `transformLeftAdjoint`: adjoints of `Φ_P`.
* `FourierMukai.KernelTheory.convRightAdjoint`, `convLeftAdjoint`: adjoints of `Q * -`, by the
  same kernels.
* `FourierMukai.KernelTheory.convCounit`: the morphism from the convolution of an adjoint pair to
  the diagonal that induces the counit.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped CategoryTheory.Prod

noncomputable section

namespace FourierMukai.KernelTheory

variable {S : Type u₁} [Category.{v₁} S] [CartesianMonoidalCategory S] {W : MorphismProperty S}
  {D : S → Type u₂} [∀ X, Category.{v₂} (D X)] (T : KernelTheory W D)

/-- Tensoring on the right with a fixed object. -/
abbrev tenRight {X : S} (L : D X) : D X ⥤ D X :=
  T.ten (𝟭 (D X)) ((Functor.const (D X)).obj L)

/-- Tensoring twice is tensoring with the product. -/
def tenRightTenRight {X : S} (L M : D X) :
    T.tenRight L ⋙ T.tenRight M ≅ T.tenRight ((T.tensor X).obj (L, M)) :=
  NatIso.ofComponents (fun A => (T.assoc X).app ((A, L), M))
    fun f => ((T.assoc X).hom.naturality ((f ×ₘ 𝟙 L) ×ₘ 𝟙 M)).trans
      (congrArg (fun t => _ ≫ (T.tensor X).map (f ×ₘ t)) ((T.tensor X).map_id (L, M)))

/-- The kernel of an adjoint: an object on `X ⊗ Y` moved to `Y ⊗ X`. -/
abbrev exchange {X Y : S} (K : D (X ⊗ Y)) : D (Y ⊗ X) :=
  (T.push (lift (snd X Y) (fst X Y))).obj K

/-- The transform by an exchanged kernel runs through the projections in the other order. -/
def transformExchange {X Y : S} (K : D (X ⊗ Y)) :
    T.kernelTransform (T.exchange K) ≅
      T.pull (snd X Y) ⋙ T.tenRight K ⋙ T.push (fst X Y) :=
  T.transformCongr (Functor.constComp _ _ _).symm (Iso.refl _) ≪≫
    T.transformGraph (snd X Y) (fst X Y) _ (𝟭 (D Y))

/-- Convolution with a fixed kernel, as a functor of the kernel applied first. -/
abbrev convWith (X : S) {Y Z : S} (Q : D (Y ⊗ Z)) : D (X ⊗ Y) ⥤ D (X ⊗ Z) :=
  T.conv (𝟭 (D (X ⊗ Y))) ((Functor.const (D (X ⊗ Y))).obj Q)

variable (hW : ProjectionsIn W)
include hW

/-- Convolution with an exchanged kernel runs through the projections in the other order. -/
def convExchange (X : S) {Y Z : S} (K : D (Y ⊗ Z)) :
    T.convWith X (T.exchange K) ≅
      T.pull (X ◁ snd Y Z) ⋙ T.tenRight ((T.pull (snd X (Y ⊗ Z))).obj K) ⋙
        T.push (X ◁ fst Y Z) :=
  T.convCongr (Iso.refl _) (Functor.constComp _ _ _).symm ≪≫
    T.convGraphRight hW (snd Y Z) (fst Y Z) (𝟭 (D (X ⊗ Z))) _ ≪≫
    Functor.isoWhiskerRight (T.tenCongr (Iso.refl _) (Functor.constComp _ _ _)) _

omit hW

/-- **The right adjoint of a transform is a transform.**  The dual `P'` of the kernel and the
relative dualizing object `ω` of the second projection give its kernel. -/
def transformRightAdjoint {X Y : S} {P P' ω : D (X ⊗ Y)}
    (adjPull : T.pull (fst X Y) ⊣ T.push (fst X Y)) (adjTen : T.tenRight P ⊣ T.tenRight P')
    (adjPush : T.push (snd X Y) ⊣ T.pull (snd X Y) ⋙ T.tenRight ω) :
    T.kernelTransform P ⊣ T.kernelTransform (T.exchange ((T.tensor _).obj (ω, P'))) :=
  ((adjPull.comp adjTen).comp adjPush).ofNatIsoRight
    (Functor.isoWhiskerLeft (T.pull (snd X Y))
        (Functor.isoWhiskerRight (T.tenRightTenRight ω P') (T.push (fst X Y))) ≪≫
      (T.transformExchange _).symm)

/-- **The left adjoint of a transform is a transform.** -/
def transformLeftAdjoint {X Y : S} {P P' ω : D (X ⊗ Y)}
    (adjPull : T.pull (snd X Y) ⊣ T.push (snd X Y)) (adjTen : T.tenRight P' ⊣ T.tenRight P)
    (adjPush : T.tenRight ω ⋙ T.push (fst X Y) ⊣ T.pull (fst X Y)) :
    T.kernelTransform (T.exchange ((T.tensor _).obj (P', ω))) ⊣ T.kernelTransform P :=
  ((adjPull.comp adjTen).comp adjPush).ofNatIsoLeft
    (Functor.isoWhiskerLeft (T.pull (snd X Y))
        (Functor.isoWhiskerRight (T.tenRightTenRight P' ω) (T.push (fst X Y))) ≪≫
      (T.transformExchange _).symm)

include hW

/-- **The right adjoint of convolution with `Q` is convolution with the adjoint kernel**, given
adjunctions along the projections of the triple product and the comparison `e` of the dual and
dualizing object there with those of `Y ⊗ Z`. -/
def convRightAdjoint (X : S) {Y Z : S} {Q K : D (Y ⊗ Z)} {Q' ω : D (X ⊗ (Y ⊗ Z))}
    (adjPull : T.pull (X ◁ fst Y Z) ⊣ T.push (X ◁ fst Y Z))
    (adjTen : T.tenRight ((T.pull (snd X (Y ⊗ Z))).obj Q) ⊣ T.tenRight Q')
    (adjPush : T.push (X ◁ snd Y Z) ⊣ T.pull (X ◁ snd Y Z) ⋙ T.tenRight ω)
    (e : (T.tensor _).obj (ω, Q') ≅ (T.pull (snd X (Y ⊗ Z))).obj K) :
    T.convWith X Q ⊣ T.convWith X (T.exchange K) :=
  (((adjPull.comp adjTen).comp adjPush).ofNatIsoRight
      (Functor.isoWhiskerLeft (T.pull (X ◁ snd Y Z))
          (Functor.isoWhiskerRight (T.tenRightTenRight ω Q' ≪≫
            T.tenCongr (Iso.refl _) ((Functor.const _).mapIso e)) (T.push (X ◁ fst Y Z))) ≪≫
        (T.convExchange hW X K).symm)).ofNatIsoLeft
    (Functor.isoWhiskerRight (T.tenCongr (Iso.refl _) (Functor.constComp _ _ _).symm) _)

/-- **The left adjoint of convolution with `Q` is convolution with the adjoint kernel.** -/
def convLeftAdjoint (X : S) {Y Z : S} {Q K : D (Y ⊗ Z)} {Q' ω : D (X ⊗ (Y ⊗ Z))}
    (adjPull : T.pull (X ◁ snd Y Z) ⊣ T.push (X ◁ snd Y Z))
    (adjTen : T.tenRight Q' ⊣ T.tenRight ((T.pull (snd X (Y ⊗ Z))).obj Q))
    (adjPush : T.tenRight ω ⋙ T.push (X ◁ fst Y Z) ⊣ T.pull (X ◁ fst Y Z))
    (e : (T.tensor _).obj (Q', ω) ≅ (T.pull (snd X (Y ⊗ Z))).obj K) :
    T.convWith X (T.exchange K) ⊣ T.convWith X Q :=
  (((adjPull.comp adjTen).comp adjPush).ofNatIsoLeft
      (Functor.isoWhiskerLeft (T.pull (X ◁ snd Y Z))
          (Functor.isoWhiskerRight (T.tenRightTenRight Q' ω ≪≫
            T.tenCongr (Iso.refl _) ((Functor.const _).mapIso e)) (T.push (X ◁ fst Y Z))) ≪≫
        (T.convExchange hW X K).symm)).ofNatIsoRight
    (Functor.isoWhiskerRight (T.tenCongr (Iso.refl _) (Functor.constComp _ _ _).symm) _)

/-- The morphism from the convolution of an adjoint pair of kernels to the diagonal: the counit
at the diagonal kernel. -/
def convCounit {X Y : S} {P : D (X ⊗ Y)} {R : D (Y ⊗ X)}
    (adj : T.convWith Y P ⊣ T.convWith Y R) :
    T.kernelConv R P ⟶ (T.push (lift (𝟙 Y) (𝟙 Y))).obj (T.unit Y) :=
  (T.convWith Y P).map ((T.convCongr (Functor.constComp _ _ _).symm (Iso.refl _) ≪≫
      T.convDiagonalLeft hW ((Functor.const (Discrete PUnit.{1})).obj R)).inv.app ⟨PUnit.unit⟩) ≫
    adj.counit.app _

end FourierMukai.KernelTheory
