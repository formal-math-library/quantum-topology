/-
Uniqueness of vacuum sectors on the two halves and on the gluing intervals.
-/
import Canon.ConformalNet.Fusion
import Canon.Lemmas.ConformalNet.Gluing
import Canon.Lemmas.VonNeumann.StandardForm.Uniqueness

/-!
# Vacuum sectors on the halves and on the gluing intervals

Two vacuum sectors of a defect are unitarily equivalent on the two halves of the circle, standard
forms being unique. A gluing interval is covered by a piece of each half, so by strong additivity
of its net the unitary also intertwines the actions of the gluing intervals.

## Main results

* `ConformalNet.Sector.IsVacuum.exists_unitary_halves`: the unitary.
* `ConformalNet.Sector.map_black_gluing`, `ConformalNet.Sector.map_white_gluing`: a unitary that
  intertwines the halves intertwines the gluing intervals.
-/

open VonNeumannAlgebra Set

noncomputable section

namespace ConformalNet.Sector

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open BiInterval

variable {A B : Net} {D E : BicolouredNet A B}

/-- **Vacuum sectors are unique on the two halves.** -/
theorem IsVacuum.exists_unitary_halves {H H' : Sector D D} (hH : H.IsVacuum)
    (hH' : H'.IsVacuum) : ∃ U : H.space ≃ₗᵢ[ℂ] H'.space,
      (∀ x v, U (H.upper _ isUpper_standard x v) = H'.upper _ isUpper_standard x (U v)) ∧
      ∀ y v, U (H.lower _ isLower_standard_reverse y v) =
        H'.lower _ isLower_standard_reverse y (U v) := by
  obtain ⟨S, a, hal, har⟩ := hH
  obtain ⟨S', a', hal', har'⟩ := hH'
  obtain ⟨W, hl, -, hr, -⟩ := S.exists_unitary S'
  let back : Emb standard.reverse standard := ⟨Interval.Emb.id _, 1, one_pos, fun _ _ => rfl⟩
  refine ⟨(a.symm.trans W).trans a', fun x v => ?_, fun y v => ?_⟩
  · obtain ⟨v, rfl⟩ := a.surjective v
    show a' (W (a.symm (H.upper _ isUpper_standard x (a v)))) =
      H'.upper _ isUpper_standard x (a' (W (a.symm (a v))))
    rw [a.symm_apply_apply]
    exact (congrArg (fun u => a' (W (a.symm u))) (hal x v).symm).trans
      ((congrArg (fun u => a' (W u)) (a.symm_apply_apply _)).trans
        ((congrArg a' (hl x v)).trans (hal' x (W v))))
  · obtain ⟨v, rfl⟩ := a.surjective v
    have hy : D.map standard.flip (D.map back y) = y :=
      (D.map_comp _ _ y).symm.trans (D.map_id _ y)
    rw [← hy]
    show a' (W (a.symm ((H.toBimodule.right (D.map back y)).unop (a v)))) =
      (H'.toBimodule.right (D.map back y)).unop (a' (W (a.symm (a v))))
    rw [a.symm_apply_apply]
    exact (congrArg (fun u => a' (W (a.symm u))) (har _ v).symm).trans
      ((congrArg (fun u => a' (W u)) (a.symm_apply_apply _)).trans
        ((congrArg a' (hr _ v)).trans (har' _ (W v))))

variable {H H' : Sector D E} (U : H.space ≃ₗᵢ[ℂ] H'.space)
  (hu : ∀ x v, U (H.upper _ isUpper_standard x v) = H'.upper _ isUpper_standard x (U v))
  (hl : ∀ y v, U (H.lower _ isLower_standard_reverse y v) =
    H'.lower _ isLower_standard_reverse y (U v))

include hu hl in
/-- **The black gluing interval follows the halves.** -/
theorem map_black_gluing (hB : B.IsConformal) (z : (B.alg gluingBlack).Elements) (v : H.space) :
    U (H.black _ isBlack_gluingBlack z v) = H'.black _ isBlack_gluingBlack z (U v) := by
  let π : (B.alg gluingBlack).Elements →⋆ₐ[ℂ] (H'.space →L[ℂ] H'.space) :=
    U.conjStarAlgEquiv.toStarAlgHom.comp (H.black _ isBlack_gluingBlack)
  have hπ : IsNormalMap fun z => π z := by
    have h := (H.black_normal _ isBlack_gluingBlack).compress
      (U.symm.toContinuousLinearEquiv : H'.space →L[ℂ] H.space)
      U.symm.toLinearIsometry.norm_toContinuousLinearMap_le
    rwa [U.symm.adjoint_eq_symm] at h
  let P : Interval := ⟨1 / 3, 1, by norm_num⟩
  let Q : Interval := ⟨1, 5 / 3, by norm_num⟩
  have hP : P.IsBlack := ⟨by norm_num [P], by norm_num [P]⟩
  have hQ : Q.IsBlack := ⟨by norm_num [Q], by norm_num [Q]⟩
  have h₁ : gluingBlack.lo ≤ P.lo := le_rfl
  have h₂ : P.hi ≤ gluingBlack.hi := by norm_num [P, gluingBlack]
  have h₃ : gluingBlack.lo ≤ Q.lo := by norm_num [Q, gluingBlack]
  have h₄ : Q.hi ≤ gluingBlack.hi := le_rfl
  have key : π = H'.black _ isBlack_gluingBlack := by
    refine hB.rep_ext (Interval.Emb.incl h₁ h₂) (Interval.Emb.incl h₃ h₄) ?_ π _ hπ
      (H'.black_normal _ _) (fun x => ?_) fun x => ?_
    · rw [Interval.Emb.range_incl, Interval.Emb.range_incl]
      exact Icc_union_Icc_eq_Icc (by norm_num [P]) (by norm_num [Q])
    · refine Eq.trans ?_ (H'.black_incl hP isBlack_gluingBlack h₁ h₂ x).symm
      refine ContinuousLinearMap.ext fun w => ?_
      show U (H.black _ isBlack_gluingBlack _ (U.symm w)) = _
      rw [H.black_incl hP, ← H.upper_black hP isUpper_standard (le_refl (1 : ℝ)),
        ← H'.upper_black hP isUpper_standard (le_refl (1 : ℝ))]
      exact (hu _ _).trans (congrArg _ (U.apply_symm_apply w))
    · refine Eq.trans ?_ (H'.black_incl hQ isBlack_gluingBlack h₃ h₄ x).symm
      refine ContinuousLinearMap.ext fun w => ?_
      show U (H.black _ isBlack_gluingBlack _ (U.symm w)) = _
      have h : 2 - Q.lo ≤ standard.reverse.hi := by norm_num [Q, standard, BiInterval.reverse]
      rw [H.black_incl hQ, ← H.lower_black hQ isLower_standard_reverse h,
        ← H'.lower_black hQ isLower_standard_reverse h]
      exact (hl _ _).trans (congrArg _ (U.apply_symm_apply w))
  refine Eq.trans ?_ (congrArg (fun p => p z (U v)) key)
  exact (congrArg (fun u => U (H.black _ isBlack_gluingBlack z u)) (U.symm_apply_apply v)).symm

include hu hl in
/-- **The white gluing interval follows the halves.** -/
theorem map_white_gluing (hA : A.IsConformal) (z : (A.alg gluingWhite).Elements) (v : H.space) :
    U (H.white _ isWhite_gluingWhite z v) = H'.white _ isWhite_gluingWhite z (U v) := by
  let π : (A.alg gluingWhite).Elements →⋆ₐ[ℂ] (H'.space →L[ℂ] H'.space) :=
    U.conjStarAlgEquiv.toStarAlgHom.comp (H.white _ isWhite_gluingWhite)
  have hπ : IsNormalMap fun z => π z := by
    have h := (H.white_normal _ isWhite_gluingWhite).compress
      (U.symm.toContinuousLinearEquiv : H'.space →L[ℂ] H.space)
      U.symm.toLinearIsometry.norm_toContinuousLinearMap_le
    rwa [U.symm.adjoint_eq_symm] at h
  let P : Interval := ⟨-5 / 3, -1, by norm_num⟩
  let Q : Interval := ⟨-1, -1 / 3, by norm_num⟩
  have hP : P.IsWhite := ⟨by norm_num [P], by norm_num [P]⟩
  have hQ : Q.IsWhite := ⟨by norm_num [Q], by norm_num [Q]⟩
  have h₁ : gluingWhite.lo ≤ P.lo := le_rfl
  have h₂ : P.hi ≤ gluingWhite.hi := by norm_num [P, gluingWhite]
  have h₃ : gluingWhite.lo ≤ Q.lo := by norm_num [Q, gluingWhite]
  have h₄ : Q.hi ≤ gluingWhite.hi := le_rfl
  have key : π = H'.white _ isWhite_gluingWhite := by
    refine hA.rep_ext (Interval.Emb.incl h₁ h₂) (Interval.Emb.incl h₃ h₄) ?_ π _ hπ
      (H'.white_normal _ _) (fun x => ?_) fun x => ?_
    · rw [Interval.Emb.range_incl, Interval.Emb.range_incl]
      exact Icc_union_Icc_eq_Icc (by norm_num [P]) (by norm_num [Q])
    · refine Eq.trans ?_ (H'.white_incl hP isWhite_gluingWhite h₁ h₂ x).symm
      refine ContinuousLinearMap.ext fun w => ?_
      show U (H.white _ isWhite_gluingWhite _ (U.symm w)) = _
      have h : standard.reverse.lo ≤ -2 - P.hi := by norm_num [P, standard, BiInterval.reverse]
      rw [H.white_incl hP, ← H.lower_white hP isLower_standard_reverse h,
        ← H'.lower_white hP isLower_standard_reverse h]
      exact (hl _ _).trans (congrArg _ (U.apply_symm_apply w))
    · refine Eq.trans ?_ (H'.white_incl hQ isWhite_gluingWhite h₃ h₄ x).symm
      refine ContinuousLinearMap.ext fun w => ?_
      show U (H.white _ isWhite_gluingWhite _ (U.symm w)) = _
      rw [H.white_incl hQ, ← H.upper_white hQ isUpper_standard (le_refl (-1 : ℝ)),
        ← H'.upper_white hQ isUpper_standard (le_refl (-1 : ℝ))]
      exact (hu _ _).trans (congrArg _ (U.apply_symm_apply w))
  refine Eq.trans ?_ (congrArg (fun p => p z (U v)) key)
  exact (congrArg (fun u => U (H.white _ isWhite_gluingWhite z u)) (U.symm_apply_apply v)).symm

end ConformalNet.Sector
