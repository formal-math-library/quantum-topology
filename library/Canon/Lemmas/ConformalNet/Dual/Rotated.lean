/-
Sectors turned by a half turn.
-/
import Canon.ConformalNet.Sector
import Canon.Lemmas.ConformalNet.Dual.CirclePairs
import Canon.Lemmas.ConformalNet.Dual.Exchanged

/-!
# Sectors turned by a half turn

A half turn of the circle exchanges the two defect points and the two colours and keeps the
orientation. So a sector from `D` to `E` gives one from `E` to `D`, both with the colours
exchanged, on the same space and with the same operators.

## Main definitions

* `ConformalNet.Sector.rotated`: the sector after the half turn.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace Interval

variable {J : Interval}

/-- A white interval moves to the black half. -/
theorem IsWhite.isBlack_shifted (h : J.IsWhite) : (J.shifted 2).IsBlack :=
  ⟨by show 0 < J.lo + 2; linarith [h.1], by show J.hi + 2 < 2; linarith [h.2]⟩

/-- A black interval moves to the white half. -/
theorem IsBlack.isWhite_shifted (h : J.IsBlack) : (J.shifted (-2)).IsWhite :=
  ⟨by show -2 < J.lo + -2; linarith [h.1], by show J.hi + -2 < 0; linarith [h.2]⟩

end Interval

namespace BiInterval

variable {I : BiInterval}

/-- An interval around the upper point becomes one around the lower. -/
theorem IsUpper.isLower_exchanged (h : I.IsUpper) : I.exchanged.IsLower :=
  ⟨by show (!I.positive) = false; simp [h.1],
    by show -2 < -I.hi; linarith [h.2.2], by show -I.lo < 2; linarith [h.2.1]⟩

/-- An interval around the lower point becomes one around the upper. -/
theorem IsLower.isUpper_exchanged (h : I.IsLower) : I.exchanged.IsUpper :=
  ⟨by show (!I.positive) = true; simp [h.1],
    by show -2 < -I.hi; linarith [h.2.2], by show -I.lo < 2; linarith [h.2.1]⟩

end BiInterval

namespace Sector

variable {A B : Net} {D E : BicolouredNet A B} (H : Sector D E)

/-- The sector after a half turn of the circle. -/
def rotated : Sector E.exchanged D.exchanged where
  space := H.space
  white J h := compHom (H.black _ h.isBlack_shifted) (B.map (J.toShifted 2)) (B.isOrientedHom _)
    (Interval.Emb.isPreserving_shift _ le_rfl le_rfl)
  black J h := compHom (H.white _ h.isWhite_shifted) (A.map (J.toShifted (-2))) (A.isOrientedHom _)
    (Interval.Emb.isPreserving_shift _ le_rfl le_rfl)
  upper I h := H.lower I.exchanged h.isLower_exchanged
  lower I h := H.upper I.exchanged h.isUpper_exchanged
  white_normal J h := isNormalMap_comp (φ := fun x => B.map (J.toShifted 2) x)
    (π := fun z => H.black _ h.isBlack_shifted z) (B.map_normal _) (H.black_normal _ _)
  black_normal J h := isNormalMap_comp (φ := fun x => A.map (J.toShifted (-2)) x)
    (π := fun z => H.white _ h.isWhite_shifted z) (A.map_normal _) (H.white_normal _ _)
  upper_normal _ _ := H.lower_normal _ _
  lower_normal _ _ := H.upper_normal _ _
  white_incl {J K} hJ hK h₁ h₂ x := by
    refine (congrArg (H.black _ hK.isBlack_shifted) ?_).trans
      (H.black_incl hJ.isBlack_shifted hK.isBlack_shifted (by show K.lo + 2 ≤ J.lo + 2; linarith)
        (by show J.hi + 2 ≤ K.hi + 2; linarith) _)
    exact (B.map_map_eq _ _ ((Interval.Emb.incl (I := J.shifted 2) (J := K.shifted 2)
      (by show K.lo + 2 ≤ J.lo + 2; linarith) (by show J.hi + 2 ≤ K.hi + 2; linarith)).comp
      (J.toShifted 2)) (fun _ => rfl) x).trans (B.map_comp _ _ x)
  black_incl {J K} hJ hK h₁ h₂ x := by
    refine (congrArg (H.white _ hK.isWhite_shifted) ?_).trans
      (H.white_incl hJ.isWhite_shifted hK.isWhite_shifted
        (by show K.lo + -2 ≤ J.lo + -2; linarith) (by show J.hi + -2 ≤ K.hi + -2; linarith) _)
    exact (A.map_map_eq _ _ ((Interval.Emb.incl (I := J.shifted (-2)) (J := K.shifted (-2))
      (by show K.lo + -2 ≤ J.lo + -2; linarith) (by show J.hi + -2 ≤ K.hi + -2; linarith)).comp
      (J.toShifted (-2))) (fun _ => rfl) x).trans (A.map_comp _ _ x)
  upper_incl hI hK h₁ h₂ x :=
    (congrArg (fun f => H.lower _ hK.isLower_exchanged (E.map f x))
        (BiInterval.Emb.ext (funext fun u => Subtype.ext (neg_neg (u : ℝ))))).trans
      (H.lower_incl hI.isLower_exchanged hK.isLower_exchanged (neg_le_neg h₂) (neg_le_neg h₁) x)
  lower_incl hI hK h₁ h₂ x :=
    (congrArg (fun f => H.upper _ hK.isUpper_exchanged (D.map f x))
        (BiInterval.Emb.ext (funext fun u => Subtype.ext (neg_neg (u : ℝ))))).trans
      (H.upper_incl hI.isUpper_exchanged hK.isUpper_exchanged (neg_le_neg h₂) (neg_le_neg h₁) x)
  upper_white {J I} hJ hI h x := by
    have h' : 2 - (J.shifted 2).lo ≤ I.exchanged.hi := by
      show 2 - (J.lo + 2) ≤ -I.lo; linarith
    refine Eq.trans (congrArg (H.lower _ hI.isLower_exchanged) ?_)
      (H.lower_black hJ.isBlack_shifted hI.isLower_exchanged h' _)
    refine (congrArg (fun g => E.black g x) ?_).trans (E.black_comp _ (J.toShifted 2) x)
    exact BiInterval.BlackEmb.ext (funext fun u => Subtype.ext (by
      show -(u : ℝ) = 2 - ((u : ℝ) + 2)
      ring))
  upper_black {J I} hJ hI h x := by
    have h' : I.exchanged.lo ≤ -2 - (J.shifted (-2)).hi := by
      show -I.hi ≤ -2 - (J.hi + -2); linarith
    refine Eq.trans (congrArg (H.lower _ hI.isLower_exchanged) ?_)
      (H.lower_white hJ.isWhite_shifted hI.isLower_exchanged h' _)
    refine (congrArg (fun g => E.white g x) ?_).trans (E.white_comp _ (J.toShifted (-2)) x)
    exact BiInterval.WhiteEmb.ext (funext fun u => Subtype.ext (by
      show -(u : ℝ) = -2 - ((u : ℝ) + -2)
      ring))
  lower_white {J I} hJ hI h x := by
    have h' : (J.shifted 2).hi ≤ I.exchanged.hi := by
      show J.hi + 2 ≤ -I.lo; linarith
    refine Eq.trans (congrArg (H.upper _ hI.isUpper_exchanged) ?_)
      (H.upper_black hJ.isBlack_shifted hI.isUpper_exchanged h' _)
    refine (congrArg (fun g => D.black g x) ?_).trans (D.black_comp _ (J.toShifted 2) x)
    exact BiInterval.BlackEmb.ext (funext fun u => Subtype.ext (by
      show -(-2 - (u : ℝ)) = (u : ℝ) + 2
      ring))
  lower_black {J I} hJ hI h x := by
    have h' : I.exchanged.lo ≤ (J.shifted (-2)).lo := by
      show -I.hi ≤ J.lo + -2; linarith
    refine Eq.trans (congrArg (H.upper _ hI.isUpper_exchanged) ?_)
      (H.upper_white hJ.isWhite_shifted hI.isUpper_exchanged h' _)
    refine (congrArg (fun g => D.white g x) ?_).trans (D.white_comp _ (J.toShifted (-2)) x)
    exact BiInterval.WhiteEmb.ext (funext fun u => Subtype.ext (by
      show -(2 - (u : ℝ)) = (u : ℝ) + -2
      ring))
  white_white_comm {J K} hJ hK h _ _ := H.black_black_comm hJ.isBlack_shifted hK.isBlack_shifted
    (by show J.hi + 2 ≤ K.lo + 2; linarith) _ _
  black_black_comm {J K} hJ hK h _ _ := H.white_white_comm hJ.isWhite_shifted hK.isWhite_shifted
    (by show J.hi + -2 ≤ K.lo + -2; linarith) _ _
  white_black_comm hJ hK _ _ :=
    (H.white_black_comm hK.isWhite_shifted hJ.isBlack_shifted _ _).symm
  white_upper_comm {J I} hJ hI h _ _ := H.black_lower_comm hJ.isBlack_shifted hI.isLower_exchanged
    (by show -I.lo ≤ 2 - (J.hi + 2); linarith) _ _
  black_upper_comm {J I} hJ hI h _ _ := H.white_lower_comm hJ.isWhite_shifted hI.isLower_exchanged
    (by show -2 - (J.lo + -2) ≤ -I.hi; linarith) _ _
  white_lower_comm {J I} hJ hI h _ _ := H.black_upper_comm hJ.isBlack_shifted hI.isUpper_exchanged
    (by show -I.lo ≤ J.lo + 2; linarith) _ _
  black_lower_comm {J I} hJ hI h _ _ := H.white_upper_comm hJ.isWhite_shifted hI.isUpper_exchanged
    (by show J.hi + -2 ≤ -I.hi; linarith) _ _
  upper_lower_comm {I K} hI hK h₁ h₂ _ _ := (H.upper_lower_comm hK.isUpper_exchanged
    hI.isLower_exchanged (by show -K.lo + -I.lo ≤ 2; linarith)
    (by show -2 ≤ -K.hi + -I.hi; linarith) _ _).symm

/-- The upper half of the rotated sector is the lower half. -/
theorem rotated_upper (I : BiInterval) (h : I.IsUpper) (x : (E.alg I.exchanged).Elements) :
    H.rotated.upper I h x = H.lower I.exchanged h.isLower_exchanged x := rfl

/-- The lower half of the rotated sector is the upper half. -/
theorem rotated_lower (I : BiInterval) (h : I.IsLower) (x : (D.alg I.exchanged).Elements) :
    H.rotated.lower I h x = H.upper I.exchanged h.isUpper_exchanged x := rfl

end Sector

end ConformalNet
