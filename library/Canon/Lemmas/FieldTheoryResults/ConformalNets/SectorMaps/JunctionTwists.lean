/-
Twists of identity sectors along the collapses of a gap shift.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.GapShift
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityTwist
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityTwistRight

/-!
# Twists at a junction

The two collapses of a gap shift give collapses of the gaps of identity sectors that are
translations on the whole identity segment beyond the colour change. Twists through these respect
the gluing interval also on the side of the identity defect, so they can be fused.

## Main results

* `FieldTheoryResults.ConformalNets.GapShift.isGapCollapse_left`,
  `FieldTheoryResults.ConformalNets.GapShift.isGapCollapse_right`: the collapses.
* `FieldTheoryResults.ConformalNets.IsLeftTwist.comp_left`: the white gluing interval of a left identity.
* `FieldTheoryResults.ConformalNets.IsRightTwist.comp_right`: the black gluing interval of a right identity.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard isUpper_standard isLower_standard_reverse)

namespace GapShift

variable (G : GapShift)

/-- The collapse for left identity sectors. -/
theorem isGapCollapse_left : IsGapCollapse fun y => G.left (y + 1 / 3) :=
  isGapCollapse_of_isLeftCollapse G.isLeftCollapse

/-- The collapse whose mirror serves right identity sectors. -/
theorem isGapCollapse_right : IsGapCollapse fun y => -G.right (-(y + 1 / 3)) :=
  isGapCollapse_of_isLeftCollapse G.isRightCollapse

/-- On the identity segment the left collapse is a translation. -/
theorem left_translation {y : ℝ} (hy : y ≤ -1) : G.left (y + 1 / 3) = y + 2 / 3 := by
  rw [G.left_lo _ (by linarith [G.margin_pos])]
  ring

/-- On the identity segment the right collapse is a translation. -/
theorem right_translation {y : ℝ} (hy : y ≤ -1) : -G.right (-(y + 1 / 3)) = y + 2 / 3 := by
  rw [G.right_hi _ (by linarith [G.margin_pos])]
  ring

end GapShift

variable {O : Operations} {A B : FiniteNet} {c : ℝ → ℝ} {hc : IsGapCollapse c} {D : Defect A B}

/-- **A twist through a collapse that translates the identity segment respects the white gluing
interval.** -/
theorem IsLeftTwist.comp_left {a : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
    (ha : IsLeftTwist O hc a) (hshift : ∀ y ≤ (-1 : ℝ), c y = y + 2 / 3)
    (n : (A.net.alg gluingInterval).Elements) (v : (O.vacuum D).sector.space) :
    a ((O.vacuum D).sector.secondBimodule.left n v) =
      (O.leftUnit D).sector.secondBimodule.left n (a v) := by
  obtain ⟨α, hα, hu, hl⟩ := ha
  let H := (O.vacuum D).sector
  let K := (O.leftUnit D).sector
  let T : H.space →L[ℂ] K.space := a.toContinuousLinearEquiv
  have upper : ∀ (P : Interval) (hP : P.IsWhite), -1 ≤ P.lo → P.hi ≤ -(1 / 3) → ∀ x,
      T ∘L H.white P hP x = K.white P hP x ∘L T := fun P hP hlo hhi x => by
    rw [← H.upper_white hP isUpper_standard hlo, ← K.upper_white hP isUpper_standard hlo]
    let g : BiInterval.WhiteEmb P standard := BiInterval.WhiteEmb.incl hlo hP.2
    have e : α ((O.comp (Defect.identity A) D).net.white g x) = D.net.white g x := by
      rw [FusionAxioms.white_eq (O.fusion (Defect.identity A) D)]
      refine (hα.2.1 _).trans ((D.net.white_comp _ _ x).symm.trans
        (congrArg (fun k => D.net.white k x) (BiInterval.WhiteEmb.ext ?_)))
      funext t
      refine Subtype.ext ?_
      show c (1 * (1 * (t : ℝ)) + -(2 / 3 : ℝ)) = (t : ℝ)
      rw [hshift _ (by linarith [show (t : ℝ) ≤ P.hi from t.2.2])]
      ring
    exact ContinuousLinearMap.ext fun v =>
      (congrArg (fun z => a (H.upper _ isUpper_standard z v)) e).symm.trans (hu _ v)
  have lower : ∀ (P : Interval) (hP : P.IsWhite), P.hi ≤ -1 → ∀ x,
      T ∘L H.white P hP x = K.white P hP x ∘L T := fun P hP hhi x => by
    have hlo : standard.reverse.lo ≤ -2 - P.hi := by
      show (-1 : ℝ) ≤ _
      linarith
    rw [← H.lower_white hP isLower_standard_reverse hlo,
      ← K.lower_white hP isLower_standard_reverse hlo]
    exact ContinuousLinearMap.ext fun v => hl _ v
  let P : Interval := ⟨-5 / 3, -1, by norm_num⟩
  let Q : Interval := ⟨-1, -1 / 3, by norm_num⟩
  have hP : P.IsWhite := ⟨show (-2 : ℝ) < -5 / 3 by norm_num, show (-1 : ℝ) < 0 by norm_num⟩
  have hQ : Q.IsWhite := ⟨show (-2 : ℝ) < -1 by norm_num, show (-1 / 3 : ℝ) < 0 by norm_num⟩
  refine DFunLike.congr_fun (f := T ∘L H.white _ isWhite_gluingWhite (A.net.map toGluingWhite n))
    (g := K.white _ isWhite_gluingWhite (A.net.map toGluingWhite n) ∘L T) ?_ v
  refine Sector.comp_eq_of_generated (H.white_normal _ _) (K.white_normal _ _) (A.net.map_star _)
    (A.net.map_star _) (A.isConformal.strongAdditivity
      (Interval.Emb.incl (I := P) (J := gluingWhite) le_rfl
        (show (-1 : ℝ) ≤ -1 / 3 by norm_num))
      (Interval.Emb.incl (I := Q) (J := gluingWhite) (show (-5 / 3 : ℝ) ≤ -1 by norm_num) le_rfl)
      ?_) T (fun x => ?_) (fun x => ?_) _
  · exact (congrArg₂ (· ∪ ·) (Interval.Emb.range_incl _ _) (Interval.Emb.range_incl _ _)).trans
      (Set.Icc_union_Icc_eq_Icc (show (-5 / 3 : ℝ) ≤ -1 by norm_num)
        (show (-1 : ℝ) ≤ -1 / 3 by norm_num))
  · exact ((congrArg (T ∘L ·) (H.white_incl hP isWhite_gluingWhite _ _ x)).trans
      (lower P hP le_rfl x)).trans
        (congrArg (· ∘L T) (K.white_incl hP isWhite_gluingWhite _ _ x)).symm
  · exact ((congrArg (T ∘L ·) (H.white_incl hQ isWhite_gluingWhite _ _ x)).trans
      (upper Q hQ le_rfl (show (-1 / 3 : ℝ) ≤ -(1 / 3) by norm_num) x)).trans
        (congrArg (· ∘L T) (K.white_incl hQ isWhite_gluingWhite _ _ x)).symm

/-- **A twist through the mirror of such a collapse respects the black gluing interval.** -/
theorem IsRightTwist.comp_right
    {b : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}
    (hb : IsRightTwist O hc b) (hshift : ∀ y ≤ (-1 : ℝ), c y = y + 2 / 3)
    (n : (B.net.alg gluingInterval).Elements) (v : (O.vacuum D).sector.space) :
    b (((O.vacuum D).sector.firstBimodule.right n).unop v) =
      ((O.rightUnit D).sector.firstBimodule.right n).unop (b v) := by
  obtain ⟨α, hα, hu, hl⟩ := hb
  let H := (O.vacuum D).sector
  let K := (O.rightUnit D).sector
  let T : H.space →L[ℂ] K.space := b.toContinuousLinearEquiv
  have upper : ∀ (P : Interval) (hP : P.IsBlack), 1 / 3 ≤ P.lo → P.hi ≤ 1 → ∀ x,
      T ∘L H.black P hP x = K.black P hP x ∘L T := fun P hP hlo hhi x => by
    rw [← H.upper_black hP isUpper_standard hhi, ← K.upper_black hP isUpper_standard hhi]
    let g : BiInterval.BlackEmb P standard := BiInterval.BlackEmb.incl hP.1 hhi
    have e : α ((O.comp D (Defect.identity B)).net.black g x) = D.net.black g x := by
      rw [FusionAxioms.black_eq (O.fusion D (Defect.identity B))]
      refine (hα.2.2 _).trans ((D.net.black_comp _ _ x).symm.trans
        (congrArg (fun k => D.net.black k x) (BiInterval.BlackEmb.ext ?_)))
      funext t
      refine Subtype.ext ?_
      show -c (-(1 * (1 * (t : ℝ)) + (2 / 3 : ℝ))) = (t : ℝ)
      rw [hshift _ (by linarith [show P.lo ≤ (t : ℝ) from t.2.1])]
      ring
    exact ContinuousLinearMap.ext fun v =>
      (congrArg (fun z => b (H.upper _ isUpper_standard z v)) e).symm.trans (hu _ v)
  have lower : ∀ (P : Interval) (hP : P.IsBlack), 1 ≤ P.lo → ∀ x,
      T ∘L H.black P hP x = K.black P hP x ∘L T := fun P hP hlo x => by
    have hhi : 2 - P.lo ≤ standard.reverse.hi := by
      show _ ≤ (1 : ℝ)
      linarith
    rw [← H.lower_black hP isLower_standard_reverse hhi,
      ← K.lower_black hP isLower_standard_reverse hhi]
    exact ContinuousLinearMap.ext fun v => hl _ v
  let P : Interval := ⟨1 / 3, 1, by norm_num⟩
  let Q : Interval := ⟨1, 5 / 3, by norm_num⟩
  have hP : P.IsBlack := ⟨show (0 : ℝ) < 1 / 3 by norm_num, show (1 : ℝ) < 2 by norm_num⟩
  have hQ : Q.IsBlack := ⟨show (0 : ℝ) < 1 by norm_num, show (5 / 3 : ℝ) < 2 by norm_num⟩
  refine DFunLike.congr_fun (f := T ∘L H.black _ isBlack_gluingBlack (B.net.map toGluingBlack n))
    (g := K.black _ isBlack_gluingBlack (B.net.map toGluingBlack n) ∘L T) ?_ v
  refine Sector.comp_eq_of_generated (H.black_normal _ _) (K.black_normal _ _) (B.net.map_star _)
    (B.net.map_star _) (B.isConformal.strongAdditivity
      (Interval.Emb.incl (I := P) (J := gluingBlack) le_rfl
        (show (1 : ℝ) ≤ 5 / 3 by norm_num))
      (Interval.Emb.incl (I := Q) (J := gluingBlack) (show (1 / 3 : ℝ) ≤ 1 by norm_num) le_rfl)
      ?_) T (fun x => ?_) (fun x => ?_) _
  · exact (congrArg₂ (· ∪ ·) (Interval.Emb.range_incl _ _) (Interval.Emb.range_incl _ _)).trans
      (Set.Icc_union_Icc_eq_Icc (show (1 / 3 : ℝ) ≤ 1 by norm_num)
        (show (1 : ℝ) ≤ 5 / 3 by norm_num))
  · exact ((congrArg (T ∘L ·) (H.black_incl hP isBlack_gluingBlack _ _ x)).trans
      (upper P hP le_rfl le_rfl x)).trans
        (congrArg (· ∘L T) (K.black_incl hP isBlack_gluingBlack _ _ x)).symm
  · exact ((congrArg (T ∘L ·) (H.black_incl hQ isBlack_gluingBlack _ _ x)).trans
      (lower Q hQ le_rfl x)).trans
        (congrArg (· ∘L T) (K.black_incl hQ isBlack_gluingBlack _ _ x)).symm

end FieldTheoryResults.ConformalNets

end
