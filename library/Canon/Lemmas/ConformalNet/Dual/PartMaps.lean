/-
Maps from the continued parts of a bicoloured net.
-/
import Canon.ConformalNet.Fusion
import Canon.Lemmas.VonNeumann.ElementFunctions

/-!
# Maps from the continued parts of a bicoloured net

The fusion of two defects has a map from the first on the white part of an interval, continued a
little, and a map from the second on the black part. Here the laws of such families of maps have
names, so that a theorem on them need not write them out.

## Main definitions

* `ConformalNet.BicolouredNet.IsLeftNatural`, `ConformalNet.BicolouredNet.IsRightNatural`: the maps
  are natural.
* `ConformalNet.BicolouredNet.IsLeftWhite`, `ConformalNet.BicolouredNet.IsRightBlack`: they keep the
  white or the black intervals.
* `ConformalNet.BicolouredNet.IsLeftStandard`, `ConformalNet.BicolouredNet.IsRightStandard`: on the
  standard interval they are the map of the inclusion.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet.BicolouredNet

attribute [local instance 2000] homFunCoe normalFunCoe
attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open BiInterval (standard)

variable {A B C : Net} {D : BicolouredNet A B} {E : BicolouredNet B C} {F : BicolouredNet A C}

/-- Maps from the continued white parts are natural. -/
def IsLeftNatural (ι : ∀ I : BiInterval, NormalStarAlgHom (D.alg I.leftPart).alg (F.alg I).alg) :
    Prop :=
  ∀ {I J : BiInterval} (f : BiInterval.Emb I J) (f' : BiInterval.Emb I.leftPart J.leftPart),
    BiInterval.IsLeftContinuation f f' → ∀ x, ι J (D.map f' x) = F.map f (ι I x)

/-- Maps from the continued black parts are natural. -/
def IsRightNatural (κ : ∀ I : BiInterval, NormalStarAlgHom (E.alg I.rightPart).alg (F.alg I).alg) :
    Prop :=
  ∀ {I J : BiInterval} (f : BiInterval.Emb I J) (f' : BiInterval.Emb I.rightPart J.rightPart),
    BiInterval.IsRightContinuation f f' → ∀ x, κ J (E.map f' x) = F.map f (κ I x)

/-- Maps from the continued white parts keep the white intervals. -/
def IsLeftWhite (ι : ∀ I : BiInterval, NormalStarAlgHom (D.alg I.leftPart).alg (F.alg I).alg) :
    Prop :=
  ∀ {J : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb J I)
    (g' : BiInterval.WhiteEmb J I.leftPart), (∀ u, (g'.toFun u : ℝ) = g.toFun u) →
      ∀ x, ι I (D.white g' x) = F.white g x

/-- Maps from the continued black parts keep the black intervals. -/
def IsRightBlack (κ : ∀ I : BiInterval, NormalStarAlgHom (E.alg I.rightPart).alg (F.alg I).alg) :
    Prop :=
  ∀ {J : Interval} {I : BiInterval} (g : BiInterval.BlackEmb J I)
    (g' : BiInterval.BlackEmb J I.rightPart), (∀ u, (g'.toFun u : ℝ) = g.toFun u) →
      ∀ x, κ I (E.black g' x) = F.black g x

/-- Maps of a net from its continued white parts are the inclusion on the standard interval. -/
def IsLeftStandard
    (ι : ∀ I : BiInterval, NormalStarAlgHom (D.alg I.leftPart).alg (D.alg I).alg) : Prop :=
  ∀ x, ι standard x = D.map (BiInterval.Emb.incl (I := standard.leftPart) (J := standard) le_rfl
    (by norm_num [standard, BiInterval.leftPart])) x

/-- Maps of a net from its continued black parts are the inclusion on the standard interval. -/
def IsRightStandard
    (κ : ∀ I : BiInterval, NormalStarAlgHom (E.alg I.rightPart).alg (E.alg I).alg) : Prop :=
  ∀ x, κ standard x = E.map (BiInterval.Emb.incl (I := standard.rightPart) (J := standard)
    (by norm_num [standard, BiInterval.rightPart]) le_rfl) x

end ConformalNet.BicolouredNet

end
