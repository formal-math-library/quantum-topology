/-
Right identity sectors as twisted vacuum sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.RightTwist
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Vacuum

/-!
# Twists of right identity sectors

A right identity sector is the vacuum sector of its defect read through a mirrored collapse of the
gap. The unitary between the two respects the gluing interval on the white side, where the
collapse is the identity.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsRightTwist`: unitaries from a vacuum sector to a right identity
  sector.

## Main results

* `FieldTheoryResults.ConformalNets.isRightTwist_of_standard`: from twists of standard spaces.
* `FieldTheoryResults.ConformalNets.commutesSecond_of_collapse`,
  `FieldTheoryResults.ConformalNets.IsRightTwist.comp_left`: the gluing interval on the white side.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard isUpper_standard isLower_standard_reverse)

variable {O : Operations} {A B : FiniteNet} {c : ℝ → ℝ} {hc : IsGapCollapse c} {D : Defect A B}

/-- `b` twists the vacuum sector of `D` into its right identity sector: it reads the upper half
through the mirror of the collapse `c` and the lower one as it is. -/
def IsRightTwist (O : Operations) {A B : FiniteNet} {c : ℝ → ℝ} (hc : IsGapCollapse c)
    {D : Defect A B} (b : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space) : Prop :=
  ∃ α, IsMirroredCollapseHom (O.fusion D (Defect.identity B)) hc α ∧
    (∀ x v, b ((O.vacuum D).sector.upper _ isUpper_standard (α x) v) =
      (O.rightUnit D).sector.upper _ isUpper_standard x (b v)) ∧
    ∀ y v, b ((O.vacuum D).sector.lower _ isLower_standard_reverse y v) =
      (O.rightUnit D).sector.lower _ isLower_standard_reverse y (b v)

/-- **A twist of the standard space gives one of the vacuum sector.** -/
theorem isRightTwist_of_standard
    {α : NormalStarAlgHom ((O.comp D (Defect.identity B)).net.alg standard).alg
      (D.net.alg standard).alg}
    (hα : IsMirroredCollapseHom (O.fusion D (Defect.identity B)) hc α)
    {u : (O.standard D).space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}
    (hu : ∀ x w, u ((O.standard D).rep (α x) w) =
      (O.rightUnit D).sector.toBimodule.left x (u w))
    (hu₁ : ∀ y w, u (((O.standard D).right y).unop w) =
      ((O.rightUnit D).sector.toBimodule.right y).unop (u w)) :
    IsRightTwist O hc ((O.vacuumIso D).symm.trans u) := by
  obtain ⟨hl, hr⟩ := O.isBimoduleUnitary_vacuumIso D
  refine ⟨α, hα, fun x v => ?_, fun y v => ?_⟩ <;> obtain ⟨w, rfl⟩ := (O.vacuumIso D).surjective v
  · show u ((O.vacuumIso D).symm ((O.vacuum D).sector.toBimodule.left (α x) (O.vacuumIso D w))) =
      (O.rightUnit D).sector.toBimodule.left x (u ((O.vacuumIso D).symm (O.vacuumIso D w)))
    rw [(O.vacuumIso D).symm_apply_apply]
    exact (congrArg (fun z => u ((O.vacuumIso D).symm z)) (hl (α x) w).symm).trans
      ((congrArg u ((O.vacuumIso D).symm_apply_apply _)).trans (hu x w))
  · let back : BiInterval.Emb standard.reverse standard :=
      ⟨Interval.Emb.id _, 1, one_pos, fun _ _ => rfl⟩
    have hy : D.net.map standard.flip (D.net.map back y) = y :=
      (D.net.map_comp _ _ y).symm.trans (D.net.map_id _ y)
    rw [← hy]
    show u ((O.vacuumIso D).symm
        (((O.vacuum D).sector.toBimodule.right (D.net.map back y)).unop (O.vacuumIso D w))) =
      ((O.rightUnit D).sector.toBimodule.right (D.net.map back y)).unop
        (u ((O.vacuumIso D).symm (O.vacuumIso D w)))
    rw [(O.vacuumIso D).symm_apply_apply]
    exact (congrArg (fun z => u ((O.vacuumIso D).symm z)) (hr _ w).symm).trans
      ((congrArg u ((O.vacuumIso D).symm_apply_apply _)).trans (hu₁ _ w))

variable {b : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}

/-- **A map that reads the upper half through a mirrored collapse and the lower half as it is
respects the gluing interval on the white side.** -/
theorem commutesSecond_of_collapse {E : Defect A B} {H₀ : DefectSector D E}
    {K₀ : DefectSector (O.comp D (Defect.identity B)) E}
    {α : NormalStarAlgHom ((O.comp D (Defect.identity B)).net.alg standard).alg
      (D.net.alg standard).alg}
    (hα : IsMirroredCollapseHom (O.fusion D (Defect.identity B)) hc α)
    (T : H₀.sector.space →L[ℂ] K₀.sector.space)
    (hu : ∀ x, T ∘L H₀.sector.upper _ isUpper_standard (α x) =
      K₀.sector.upper _ isUpper_standard x ∘L T)
    (hl : ∀ y, T ∘L H₀.sector.lower _ isLower_standard_reverse y =
      K₀.sector.lower _ isLower_standard_reverse y ∘L T)
    (n : (A.net.alg gluingInterval).Elements) :
    T ∘L H₀.sector.secondBimodule.left n = K₀.sector.secondBimodule.left n ∘L T := by
  obtain ⟨η, hη, -, hfix⟩ := hc.2
  let H := H₀.sector
  let K := K₀.sector
  have right : ∀ (P : Interval) (hP : P.IsWhite), -1 ≤ P.lo → ∀ x,
      T ∘L H.white P hP x = K.white P hP x ∘L T := fun P hP hlo x => by
    rw [← H.upper_white hP isUpper_standard hlo, ← K.upper_white hP isUpper_standard hlo]
    have e : α ((O.comp D (Defect.identity B)).net.white (BiInterval.WhiteEmb.incl hlo hP.2) x) =
        D.net.white (BiInterval.WhiteEmb.incl hlo hP.2) x := by
      rw [FusionAxioms.white_eq (O.fusion D (Defect.identity B)), hα.2.1, ← D.net.map_white]
      refine congrArg (fun g => D.net.white g x) (BiInterval.WhiteEmb.ext ?_)
      funext t
      refine Subtype.ext ?_
      show -c (-(t : ℝ)) = (t : ℝ)
      rw [hfix (-(t : ℝ)) (by linarith [hP.2, t.2.2]), neg_neg]
    exact (congrArg (fun z => T ∘L H.upper _ isUpper_standard z) e).symm.trans (hu _)
  have left : ∀ (P : Interval) (hP : P.IsWhite), P.hi ≤ -1 → ∀ x,
      T ∘L H.white P hP x = K.white P hP x ∘L T := fun P hP hhi x => by
    have hlo : standard.reverse.lo ≤ -2 - P.hi := by
      show (-1 : ℝ) ≤ _
      linarith
    rw [← H.lower_white hP isLower_standard_reverse hlo,
      ← K.lower_white hP isLower_standard_reverse hlo]
    exact hl _
  let P : Interval := ⟨-5 / 3, -1, by norm_num⟩
  let Q : Interval := ⟨-1, -1 / 3, by norm_num⟩
  have hP : P.IsWhite := ⟨show (-2 : ℝ) < -5 / 3 by norm_num, show (-1 : ℝ) < 0 by norm_num⟩
  have hQ : Q.IsWhite := ⟨show (-2 : ℝ) < -1 by norm_num, show (-1 / 3 : ℝ) < 0 by norm_num⟩
  show T ∘L H.white _ isWhite_gluingWhite (A.net.map toGluingWhite n) =
    K.white _ isWhite_gluingWhite (A.net.map toGluingWhite n) ∘L T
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
      (left P hP le_rfl x)).trans
        (congrArg (· ∘L T) (K.white_incl hP isWhite_gluingWhite _ _ x)).symm
  · exact ((congrArg (T ∘L ·) (H.white_incl hQ isWhite_gluingWhite _ _ x)).trans
      (right Q hQ le_rfl x)).trans
        (congrArg (· ∘L T) (K.white_incl hQ isWhite_gluingWhite _ _ x)).symm

/-- **A twist respects the gluing interval on the white side.** -/
theorem IsRightTwist.comp_left (hb : IsRightTwist O hc b) (n : (A.net.alg gluingInterval).Elements)
    (v : (O.vacuum D).sector.space) :
    b ((O.vacuum D).sector.secondBimodule.left n v) =
      (O.rightUnit D).sector.secondBimodule.left n (b v) :=
  let ⟨_, hα, hu, hl⟩ := hb
  DFunLike.congr_fun (commutesSecond_of_collapse hα
    b.toContinuousLinearEquiv.toContinuousLinearMap
    (fun x => ContinuousLinearMap.ext (hu x)) (fun y => ContinuousLinearMap.ext (hl y)) n) v

end FieldTheoryResults.ConformalNets

end
