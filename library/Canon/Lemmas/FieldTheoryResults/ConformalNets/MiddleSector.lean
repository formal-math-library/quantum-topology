/-
A sector between two gluing intervals.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionMove
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalUpper

/-!
# A sector between two gluing intervals

In a fusion of three sectors the middle one is glued on both sides: the white gluing interval
acts from the left and the black one from the right. Its fusion with a sector on the left is a
bimodule over the net on the black side, on which the fused defect acts.

## Main definitions

* `FieldTheoryResults.ConformalNets.middleBimodule`: the middle sector as a bimodule.
* `FieldTheoryResults.ConformalNets.IsPairAction`, `IsPairAction'`: the action of a fused defect on such
  a fusion, the middle sector second or first.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval

variable {A B C : Net}

/-- A sector with both gluing intervals: the white one acts from the left and the black one from
the right. -/
def middleBimodule {D E : BicolouredNet B C} (K : Sector D E) :
    Bimodule (B.alg gluingInterval).alg (C.alg gluingInterval).alg where
  space := K.space
  left := K.secondBimodule.left
  right := K.firstBimodule.right
  left_normal := K.secondBimodule.left_normal
  right_normal := K.firstBimodule.right_normal
  left_right_comm _ _ := K.white_black_comm isWhite_gluingWhite isBlack_gluingBlack _ _

variable {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C} {F : BicolouredNet A C}

/-- A homomorphism with the values of an intertwining family on generators commutes with what
commutes with these. -/
theorem commute_of_generators {Hq E : Type} [NormedAddCommGroup Hq] [InnerProductSpace ℂ Hq]
    [CompleteSpace Hq] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Q : VonNeumannAlgebra Hq} {G : Set (Hq →L[ℂ] Hq)} (hG : Q ≤ generated G)
    (Φ : Q.toStarSubalgebra →⋆ₐ[ℂ] (E →L[ℂ] E)) (hΦ : IsNormalMap fun z => Φ z) (T : E →L[ℂ] E)
    (h : ∀ s ∈ G, ∃ x : Q.toStarSubalgebra, (x : Hq →L[ℂ] Hq) = s ∧ T ∘L Φ x = Φ x ∘L T ∧
      T ∘L Φ (star x) = Φ (star x) ∘L T) (z : Q.toStarSubalgebra) : T ∘L Φ z = Φ z ∘L T :=
  IsNormalMap.comp_eq_comp_of_generators hG Φ Φ hΦ hΦ T h z

/-- `Φ` is the action of the fused defect on an interval around the upper defect point, on a
fusion of bimodules with the spaces of two sectors: the two defects act on the two factors. -/
def IsPairAction (φ : BicolouredNet.Fusion D₁ D₂ F) (H : Sector D₁ E₁) (K : Sector D₂ E₂)
    {S : StandardForm (B.alg gluingInterval).alg}
    (R : RelativeTensorProduct S H.firstBimodule (middleBimodule K)) {I : BiInterval}
    (hI : I.IsUpper)
    (Φ : (F.alg I).Elements →⋆ₐ[ℂ] (R.toBimodule.space →L[ℂ] R.toBimodule.space)) : Prop :=
  IsNormalMap (fun z => Φ z) ∧
    (∀ x, Φ (φ.left I x) = R.mapFirst R (H.upper _ (IsUpper.leftPart hI) x)
      (upper_leftPart_comp_right H hI x)) ∧
    ∀ y, Φ (φ.right I y) = R.mapSecond R (Y' := middleBimodule K)
      (K.upper _ (IsUpper.rightPart hI) y) (upper_rightPart_comp_left K hI y)

/-- The same for a fusion whose first bimodule is the middle sector. -/
def IsPairAction' (φ : BicolouredNet.Fusion D₁ D₂ F) (H : Sector D₁ E₁) (K : Sector D₂ E₂)
    {S : StandardForm (B.alg gluingInterval).alg}
    (R : RelativeTensorProduct S (middleBimodule H) K.secondBimodule) {I : BiInterval}
    (hI : I.IsUpper)
    (Φ : (F.alg I).Elements →⋆ₐ[ℂ] (R.toBimodule.space →L[ℂ] R.toBimodule.space)) : Prop :=
  IsNormalMap (fun z => Φ z) ∧
    (∀ x, Φ (φ.left I x) = R.mapFirst R (X' := middleBimodule H)
      (H.upper _ (IsUpper.leftPart hI) x) (upper_leftPart_comp_right H hI x)) ∧
    ∀ y, Φ (φ.right I y) = R.mapSecond R (K.upper _ (IsUpper.rightPart hI) y)
      (upper_rightPart_comp_left K hI y)

end FieldTheoryResults.ConformalNets
