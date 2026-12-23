/-
Maps over translation collapses and the gluing intervals.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.JunctionTwists
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.WhiskerDewhisker

/-!
# Collapses that translate an identity segment

A map that intertwines both halves of two sectors over collapses of gaps which translate the
segment of the identity defect respects the gluing interval on that side: above and below the
junction this interval acts through the halves, and the collapses do not move it.

## Main results

* `FieldTheoryResults.ConformalNets.IsMirroredCollapseHom.apply_black`,
  `FieldTheoryResults.ConformalNets.IsCollapseHom.apply_white`: what the collapses fix.
* `FieldTheoryResults.ConformalNets.comp_black_of_mirroredCollapse`,
  `FieldTheoryResults.ConformalNets.comp_white_of_collapse`: the gluing intervals.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval

variable {A B : Net} {D E F G : BicolouredNet A B} {c d : ℝ → ℝ} {hc : IsGapCollapse c}
  {hd : IsGapCollapse d}

/-- **A mirrored collapse that translates the identity segment fixes the black elements over
it.** -/
theorem IsMirroredCollapseHom.apply_black
    {φ : BicolouredNet.Fusion D (BicolouredNet.identity B) F}
    {α : NormalStarAlgHom (F.alg standard).alg (D.alg standard).alg}
    (hα : IsMirroredCollapseHom φ hc α) (hshift : ∀ y ≤ (-1 : ℝ), c y = y + 2 / 3) {P : Interval}
    (g : BlackEmb P standard) (hg : ∀ t, (1 / 3 : ℝ) ≤ g.toFun t) (x : (B.alg P).Elements) :
    α (F.black g x) = D.black g x := by
  rw [FusionAxioms.black_eq φ]
  refine (hα.2.2 _).trans ((D.black_comp _ _ x).symm.trans
    (congrArg (fun k => D.black k x) (BlackEmb.ext ?_)))
  funext t
  refine Subtype.ext ?_
  show -c (-(1 * (1 * (g.toFun t : ℝ)) + (2 / 3 : ℝ))) = (g.toFun t : ℝ)
  rw [hshift _ (by linarith [hg t])]
  ring

/-- **A collapse that translates the identity segment fixes the white elements over it.** -/
theorem IsCollapseHom.apply_white
    {φ : BicolouredNet.Fusion (BicolouredNet.identity A) D F}
    {α : NormalStarAlgHom (F.alg standard).alg (D.alg standard).alg}
    (hα : IsCollapseHom φ hc α) (hshift : ∀ y ≤ (-1 : ℝ), c y = y + 2 / 3) {P : Interval}
    (g : WhiteEmb P standard) (hg : ∀ t, (g.toFun t : ℝ) ≤ -(1 / 3)) (x : (A.alg P).Elements) :
    α (F.white g x) = D.white g x := by
  rw [FusionAxioms.white_eq φ]
  refine (hα.2.1 _).trans ((D.white_comp _ _ x).symm.trans
    (congrArg (fun k => D.white k x) (WhiteEmb.ext ?_)))
  funext t
  refine Subtype.ext ?_
  show c (1 * (1 * (g.toFun t : ℝ)) + -(2 / 3 : ℝ)) = (g.toFun t : ℝ)
  rw [hshift _ (by linarith [hg t])]
  ring

variable {W : Sector F G} {H : Sector D E} {T : W.space →L[ℂ] H.space}
  {α : NormalStarAlgHom (F.alg standard).alg (D.alg standard).alg}
  {β : NormalStarAlgHom (G.alg standard).alg (E.alg standard).alg}

/-- **A map over mirrored collapses that translate the identity segment respects the black gluing
interval.** -/
theorem comp_black_of_mirroredCollapse (hB : B.IsConformal)
    {φ : BicolouredNet.Fusion D (BicolouredNet.identity B) F}
    {ψ : BicolouredNet.Fusion E (BicolouredNet.identity B) G}
    (hα : IsMirroredCollapseHom φ hc α) (hcshift : ∀ y ≤ (-1 : ℝ), c y = y + 2 / 3)
    (hβ : IsMirroredCollapseHom ψ hd β) (hdshift : ∀ y ≤ (-1 : ℝ), d y = y + 2 / 3)
    (hu : ∀ x, T ∘L W.upper _ isUpper_standard x = H.upper _ isUpper_standard (α x) ∘L T)
    (hl : ∀ y, T ∘L (W.toBimodule.right y).unop = (H.toBimodule.right (β y)).unop ∘L T)
    (z : (B.alg gluingBlack).Elements) :
    T ∘L W.black _ isBlack_gluingBlack z = H.black _ isBlack_gluingBlack z ∘L T := by
  have upper : ∀ (P : Interval) (hP : P.IsBlack), 1 / 3 ≤ P.lo → P.hi ≤ 1 → ∀ x,
      T ∘L W.black P hP x = H.black P hP x ∘L T := fun P hP hlo hhi x => by
    rw [← W.upper_black hP isUpper_standard hhi, ← H.upper_black hP isUpper_standard hhi, hu,
      hα.apply_black hcshift _ (fun t => hlo.trans t.2.1) x]
  have lower : ∀ (P : Interval) (hP : P.IsBlack), 1 ≤ P.lo → P.hi ≤ 5 / 3 → ∀ x,
      T ∘L W.black P hP x = H.black P hP x ∘L T := fun P hP hlo hhi x => by
    have hh : 2 - P.lo ≤ standard.reverse.hi := by
      show _ ≤ (1 : ℝ)
      linarith
    let g : BlackEmb P standard :=
      (BicolouredNet.flipBack standard).compBlack (BlackEmb.below hP.2 hh)
    have hg : ∀ t, (1 / 3 : ℝ) ≤ g.toFun t := fun t => by
      show (1 / 3 : ℝ) ≤ 2 - (t : ℝ)
      linarith [show (t : ℝ) ≤ P.hi from t.2.2]
    rw [← W.lower_black hP isLower_standard_reverse hh,
      ← H.lower_black hP isLower_standard_reverse hh,
      show BlackEmb.below hP.2 hh = standard.flip.compBlack g from rfl, G.map_black, E.map_black]
    exact (hl (G.black g x)).trans
      (congrArg (fun y => (H.toBimodule.right y).unop ∘L T) (hβ.apply_black hdshift g hg x))
  let P : Interval := ⟨1 / 3, 1, by norm_num⟩
  let Q : Interval := ⟨1, 5 / 3, by norm_num⟩
  have hP : P.IsBlack := ⟨show (0 : ℝ) < 1 / 3 by norm_num, show (1 : ℝ) < 2 by norm_num⟩
  have hQ : Q.IsBlack := ⟨show (0 : ℝ) < 1 by norm_num, show (5 / 3 : ℝ) < 2 by norm_num⟩
  refine Sector.comp_eq_of_generated (W.black_normal _ _) (H.black_normal _ _) (B.map_star _)
    (B.map_star _) (hB.strongAdditivity
      (Interval.Emb.incl (I := P) (J := gluingBlack) le_rfl
        (show (1 : ℝ) ≤ 5 / 3 by norm_num))
      (Interval.Emb.incl (I := Q) (J := gluingBlack) (show (1 / 3 : ℝ) ≤ 1 by norm_num) le_rfl)
      ?_) T (fun x => ?_) (fun x => ?_) z
  · exact (congrArg₂ (· ∪ ·) (Interval.Emb.range_incl _ _) (Interval.Emb.range_incl _ _)).trans
      (Set.Icc_union_Icc_eq_Icc (show (1 / 3 : ℝ) ≤ 1 by norm_num)
        (show (1 : ℝ) ≤ 5 / 3 by norm_num))
  · exact ((congrArg (T ∘L ·) (W.black_incl hP isBlack_gluingBlack _ _ x)).trans
      (upper P hP le_rfl le_rfl x)).trans
        (congrArg (· ∘L T) (H.black_incl hP isBlack_gluingBlack _ _ x)).symm
  · exact ((congrArg (T ∘L ·) (W.black_incl hQ isBlack_gluingBlack _ _ x)).trans
      (lower Q hQ le_rfl le_rfl x)).trans
        (congrArg (· ∘L T) (H.black_incl hQ isBlack_gluingBlack _ _ x)).symm

/-- **A map over collapses that translate the identity segment respects the white gluing
interval.** -/
theorem comp_white_of_collapse (hA : A.IsConformal)
    {φ : BicolouredNet.Fusion (BicolouredNet.identity A) D F}
    {ψ : BicolouredNet.Fusion (BicolouredNet.identity A) E G}
    (hα : IsCollapseHom φ hc α) (hcshift : ∀ y ≤ (-1 : ℝ), c y = y + 2 / 3)
    (hβ : IsCollapseHom ψ hd β) (hdshift : ∀ y ≤ (-1 : ℝ), d y = y + 2 / 3)
    (hu : ∀ x, T ∘L W.upper _ isUpper_standard x = H.upper _ isUpper_standard (α x) ∘L T)
    (hl : ∀ y, T ∘L (W.toBimodule.right y).unop = (H.toBimodule.right (β y)).unop ∘L T)
    (z : (A.alg gluingWhite).Elements) :
    T ∘L W.white _ isWhite_gluingWhite z = H.white _ isWhite_gluingWhite z ∘L T := by
  have upper : ∀ (P : Interval) (hP : P.IsWhite), -1 ≤ P.lo → P.hi ≤ -(1 / 3) → ∀ x,
      T ∘L W.white P hP x = H.white P hP x ∘L T := fun P hP hlo hhi x => by
    rw [← W.upper_white hP isUpper_standard hlo, ← H.upper_white hP isUpper_standard hlo, hu,
      hα.apply_white hcshift _ (fun t => le_trans t.2.2 hhi) x]
  have lower : ∀ (P : Interval) (hP : P.IsWhite), -(5 / 3) ≤ P.lo → P.hi ≤ -1 → ∀ x,
      T ∘L W.white P hP x = H.white P hP x ∘L T := fun P hP hlo hhi x => by
    have hh : standard.reverse.lo ≤ -2 - P.hi := by
      show (-1 : ℝ) ≤ _
      linarith
    let g : WhiteEmb P standard :=
      (BicolouredNet.flipBack standard).compWhite (WhiteEmb.below hP.1 hh)
    have hg : ∀ t, (g.toFun t : ℝ) ≤ -(1 / 3) := fun t => by
      show -2 - (t : ℝ) ≤ -(1 / 3)
      linarith [show P.lo ≤ (t : ℝ) from t.2.1]
    rw [← W.lower_white hP isLower_standard_reverse hh,
      ← H.lower_white hP isLower_standard_reverse hh,
      show WhiteEmb.below hP.1 hh = standard.flip.compWhite g from rfl, G.map_white, E.map_white]
    exact (hl (G.white g x)).trans
      (congrArg (fun y => (H.toBimodule.right y).unop ∘L T) (hβ.apply_white hdshift g hg x))
  let P : Interval := ⟨-5 / 3, -1, by norm_num⟩
  let Q : Interval := ⟨-1, -1 / 3, by norm_num⟩
  have hP : P.IsWhite := ⟨show (-2 : ℝ) < -5 / 3 by norm_num, show (-1 : ℝ) < 0 by norm_num⟩
  have hQ : Q.IsWhite := ⟨show (-2 : ℝ) < -1 by norm_num, show (-1 / 3 : ℝ) < 0 by norm_num⟩
  refine Sector.comp_eq_of_generated (W.white_normal _ _) (H.white_normal _ _) (A.map_star _)
    (A.map_star _) (hA.strongAdditivity
      (Interval.Emb.incl (I := P) (J := gluingWhite) le_rfl
        (show (-1 : ℝ) ≤ -1 / 3 by norm_num))
      (Interval.Emb.incl (I := Q) (J := gluingWhite) (show (-5 / 3 : ℝ) ≤ -1 by norm_num) le_rfl)
      ?_) T (fun x => ?_) (fun x => ?_) z
  · exact (congrArg₂ (· ∪ ·) (Interval.Emb.range_incl _ _) (Interval.Emb.range_incl _ _)).trans
      (Set.Icc_union_Icc_eq_Icc (show (-5 / 3 : ℝ) ≤ -1 by norm_num)
        (show (-1 : ℝ) ≤ -1 / 3 by norm_num))
  · exact ((congrArg (T ∘L ·) (W.white_incl hP isWhite_gluingWhite _ _ x)).trans
      (lower P hP (show -(5 / 3 : ℝ) ≤ -5 / 3 by norm_num) le_rfl x)).trans
        (congrArg (· ∘L T) (H.white_incl hP isWhite_gluingWhite _ _ x)).symm
  · exact ((congrArg (T ∘L ·) (W.white_incl hQ isWhite_gluingWhite _ _ x)).trans
      (upper Q hQ le_rfl (show (-1 / 3 : ℝ) ≤ -(1 / 3) by norm_num) x)).trans
        (congrArg (· ∘L T) (H.white_incl hQ isWhite_gluingWhite _ _ x)).symm

end FieldTheoryResults.ConformalNets

end
