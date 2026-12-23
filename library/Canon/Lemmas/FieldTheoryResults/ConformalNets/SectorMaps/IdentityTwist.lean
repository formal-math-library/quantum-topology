/-
Left identity sectors as twisted vacuum sectors.
-/
import Canon.Lemmas.ConformalNet.Dual.UnitFusion
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Vacuum

/-!
# Twists of left identity sectors

A left identity sector is the vacuum sector of its defect read through a collapse of the gap. The
unitary between the two respects the gluing interval on the black side, where the collapse is the
identity.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsLeftTwist`: unitaries from a vacuum sector to a left identity sector.

## Main results

* `FieldTheoryResults.ConformalNets.isLeftTwist_of_standard`: from twists of standard spaces.
* `FieldTheoryResults.ConformalNets.comp_upper_of_collapse`: intervals around the upper defect point.
* `FieldTheoryResults.ConformalNets.commutesFirst_of_collapse`,
  `FieldTheoryResults.ConformalNets.IsLeftTwist.comp_right`: the gluing interval on the black side.
* `FieldTheoryResults.ConformalNets.twist_comp_vacuumFunctor`: twisted morphisms through vacuum sectors.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard isUpper_standard isLower_standard_reverse)

variable {O : Operations} {A B : FiniteNet} {c : ℝ → ℝ} {hc : IsGapCollapse c} {D : Defect A B}

/-- `a` twists the vacuum sector of `D` into its left identity sector: it reads the upper half
through the collapse `c` and the lower one as it is. -/
def IsLeftTwist (O : Operations) {A B : FiniteNet} {c : ℝ → ℝ} (hc : IsGapCollapse c)
    {D : Defect A B} (a : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space) : Prop :=
  ∃ α, IsCollapseHom (O.fusion (Defect.identity A) D) hc α ∧
    (∀ x v, a ((O.vacuum D).sector.upper _ isUpper_standard (α x) v) =
      (O.leftUnit D).sector.upper _ isUpper_standard x (a v)) ∧
    ∀ y v, a ((O.vacuum D).sector.lower _ isLower_standard_reverse y v) =
      (O.leftUnit D).sector.lower _ isLower_standard_reverse y (a v)

/-- **A twist of the standard space gives one of the vacuum sector.** -/
theorem isLeftTwist_of_standard
    {α : NormalStarAlgHom ((O.comp (Defect.identity A) D).net.alg standard).alg
      (D.net.alg standard).alg}
    (hα : IsCollapseHom (O.fusion (Defect.identity A) D) hc α)
    {u : (O.standard D).space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
    (hu : ∀ x w, u ((O.standard D).rep (α x) w) =
      (O.leftUnit D).sector.toBimodule.left x (u w))
    (hu₁ : ∀ y w, u (((O.standard D).right y).unop w) =
      ((O.leftUnit D).sector.toBimodule.right y).unop (u w)) :
    IsLeftTwist O hc ((O.vacuumIso D).symm.trans u) := by
  obtain ⟨hl, hr⟩ := O.isBimoduleUnitary_vacuumIso D
  refine ⟨α, hα, fun x v => ?_, fun y v => ?_⟩ <;> obtain ⟨w, rfl⟩ := (O.vacuumIso D).surjective v
  · show u ((O.vacuumIso D).symm ((O.vacuum D).sector.toBimodule.left (α x) (O.vacuumIso D w))) =
      (O.leftUnit D).sector.toBimodule.left x (u ((O.vacuumIso D).symm (O.vacuumIso D w)))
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
      ((O.leftUnit D).sector.toBimodule.right (D.net.map back y)).unop
        (u ((O.vacuumIso D).symm (O.vacuumIso D w)))
    rw [(O.vacuumIso D).symm_apply_apply]
    exact (congrArg (fun z => u ((O.vacuumIso D).symm z)) (hr _ w).symm).trans
      ((congrArg u ((O.vacuumIso D).symm_apply_apply _)).trans (hu₁ _ w))

variable {a : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}

/-- **A map that reads the upper half through a collapse and the lower half as it is respects the
gluing interval on the black side.** -/
theorem commutesFirst_of_collapse {E : Defect A B} {H₀ : DefectSector D E}
    {K₀ : DefectSector (O.comp (Defect.identity A) D) E}
    {α : NormalStarAlgHom ((O.comp (Defect.identity A) D).net.alg standard).alg
      (D.net.alg standard).alg}
    (hα : IsCollapseHom (O.fusion (Defect.identity A) D) hc α)
    (T : H₀.sector.space →L[ℂ] K₀.sector.space)
    (hu : ∀ x, T ∘L H₀.sector.upper _ isUpper_standard (α x) =
      K₀.sector.upper _ isUpper_standard x ∘L T)
    (hl : ∀ y, T ∘L H₀.sector.lower _ isLower_standard_reverse y =
      K₀.sector.lower _ isLower_standard_reverse y ∘L T)
    (n : (B.net.alg gluingInterval).Elements) :
    T ∘L (H₀.sector.firstBimodule.right n).unop =
      (K₀.sector.firstBimodule.right n).unop ∘L T := by
  obtain ⟨η, hη, -, hfix⟩ := hc.2
  let H := H₀.sector
  let K := K₀.sector
  have left : ∀ (P : Interval) (hP : P.IsBlack), P.hi ≤ 1 → ∀ x,
      T ∘L H.black P hP x = K.black P hP x ∘L T := fun P hP hhi x => by
    rw [← H.upper_black hP isUpper_standard hhi, ← K.upper_black hP isUpper_standard hhi]
    have e : α ((O.comp (Defect.identity A) D).net.black (BiInterval.BlackEmb.incl hP.1 hhi) x) =
        D.net.black (BiInterval.BlackEmb.incl hP.1 hhi) x := by
      rw [FusionAxioms.black_eq (O.fusion (Defect.identity A) D), hα.2.2, ← D.net.map_black]
      refine congrArg (fun g => D.net.black g x) (BiInterval.BlackEmb.ext ?_)
      funext t
      exact Subtype.ext (hfix t (by linarith [hP.1, t.2.1]))
    exact (congrArg (fun z => T ∘L H.upper _ isUpper_standard z) e).symm.trans (hu _)
  have right : ∀ (P : Interval) (hP : P.IsBlack), 1 ≤ P.lo → ∀ x,
      T ∘L H.black P hP x = K.black P hP x ∘L T := fun P hP hlo x => by
    have hhi : 2 - P.lo ≤ standard.reverse.hi := by
      show _ ≤ (1 : ℝ)
      linarith
    rw [← H.lower_black hP isLower_standard_reverse hhi,
      ← K.lower_black hP isLower_standard_reverse hhi]
    exact hl _
  let P : Interval := ⟨1 / 3, 1, by norm_num⟩
  let Q : Interval := ⟨1, 5 / 3, by norm_num⟩
  have hP : P.IsBlack := ⟨show (0 : ℝ) < 1 / 3 by norm_num, show (1 : ℝ) < 2 by norm_num⟩
  have hQ : Q.IsBlack := ⟨show (0 : ℝ) < 1 by norm_num, show (5 / 3 : ℝ) < 2 by norm_num⟩
  show T ∘L H.black _ isBlack_gluingBlack (B.net.map toGluingBlack n) =
    K.black _ isBlack_gluingBlack (B.net.map toGluingBlack n) ∘L T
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
      (left P hP le_rfl x)).trans
        (congrArg (· ∘L T) (K.black_incl hP isBlack_gluingBlack _ _ x)).symm
  · exact ((congrArg (T ∘L ·) (H.black_incl hQ isBlack_gluingBlack _ _ x)).trans
      (right Q hQ le_rfl x)).trans
        (congrArg (· ∘L T) (K.black_incl hQ isBlack_gluingBlack _ _ x)).symm

/-- **A map that reads the upper half through a collapse and the lower half as it is reads every
interval around the upper defect point through the collapse.** -/
theorem comp_upper_of_collapse {E : Defect A B} {H₀ : DefectSector D E}
    {K₀ : DefectSector (O.comp (Defect.identity A) D) E}
    {α : NormalStarAlgHom ((O.comp (Defect.identity A) D).net.alg standard).alg
      (D.net.alg standard).alg}
    (hα : IsCollapseHom (O.fusion (Defect.identity A) D) hc α)
    (T : H₀.sector.space →L[ℂ] K₀.sector.space)
    (hu : ∀ x, T ∘L H₀.sector.upper _ isUpper_standard (α x) =
      K₀.sector.upper _ isUpper_standard x ∘L T)
    (hl : ∀ y, T ∘L H₀.sector.lower _ isLower_standard_reverse y =
      K₀.sector.lower _ isLower_standard_reverse y ∘L T)
    {I J : BiInterval} (hI : I.IsUpper) (hJ : J.IsUpper) :
    (∀ l : BiInterval.WhiteEmb I.leftPart.oriented J, (∀ t, (l.toFun t : ℝ) = c (t - 2 / 3)) →
      ∀ x, T ∘L H₀.sector.upper J hJ (D.net.white l x) =
        K₀.sector.upper I hI ((O.fusion (Defect.identity A) D).left I x) ∘L T) ∧
      ∀ r : BiInterval.Emb I.rightPart J, (∀ t, (r.toFun t : ℝ) = c t) →
        ∀ y, T ∘L H₀.sector.upper J hJ (D.net.map r y) =
          K₀.sector.upper I hI ((O.fusion (Defect.identity A) D).right I y) ∘L T := by
  let φ := O.fusion (Defect.identity A) D
  let H := H₀.sector
  obtain ⟨κ, hκ₁, hκ₂⟩ := φ.exists_iso A.isConformal
    (BicolouredNet.leftUnitFusion A.isConformal D.isDefect (exists_isVacuum D))
  have e : α = ((D.net.map_oriented hc.1.standardEmb).toNormalStarAlgHom rfl).comp
      (κ.hom standard) := φ.hom_ext
    (fun x => (hα.2.1 x).trans ((D.net.map_white hc.1.standardEmb standard.leftUnit x).trans
      (congrArg (D.net.map hc.1.standardEmb) (hκ₁ standard x)).symm))
    fun y => (hα.2.2 y).trans ((D.net.map_comp hc.1.standardEmb standard.rightIncl y).trans
      (congrArg (D.net.map hc.1.standardEmb) (hκ₂ standard y)).symm)
  obtain ⟨g, hg⟩ := Sector.exists_hom_of_halves (H := (H.collapsed hc.1).congrUpper κ)
    (K := K₀.sector) A.isConformal B.isConformal (O.comp _ D).isDefect E.isDefect T
    (fun x => (congrArg (T ∘L ·) ((H.collapsed_upper hc.1 isUpper_standard isUpper_standard
      hc.1.standardEmb (fun _ => rfl) _).trans
        (congrArg (fun f => H.upper _ _ (f x)) e).symm)).trans (hu x))
    fun y => (congrArg (T ∘L ·) (H.collapsed_lower_standard hc.1 y)).trans (hl y)
  -- an interval that holds `J` and the collapsed `I`
  let I' := hc.1.upperTo I
  have hI' : I'.IsUpper := hc.1.isUpper_upperTo hI
  let K : BiInterval := ⟨⟨min J.lo I'.lo, max J.hi I'.hi,
    (min_le_left _ _).trans_lt (J.lt.trans_le (le_max_left _ _))⟩,
    (min_le_left _ _).trans_lt J.lo_neg, J.hi_pos.trans_le (le_max_left _ _), true⟩
  have hK : K.IsUpper := ⟨rfl, lt_min hJ.2.1 hI'.2.1, max_lt hJ.2.2 hI'.2.2⟩
  let f : BiInterval.Emb (I.pad unitGap 0) K :=
    (BiInterval.Emb.incl (I := I') (J := K) (min_le_right _ _) (le_max_right _ _)).comp
      (hc.1.upperEmb I)
  let j : BiInterval.Emb J K := BiInterval.Emb.incl (min_le_left _ _) (le_max_left _ _)
  have key : ∀ z, T ∘L H.upper K hK (D.net.map f (κ.hom I z)) = K₀.sector.upper I hI z ∘L T :=
    fun z => (congrArg (T ∘L ·) (H.collapsed_upper hc.1 hI hK f (fun _ => rfl) _).symm).trans
      (hg ▸ g.comm_upper I hI z)
  have up {z w} (h : D.net.map j z = D.net.map f w) :
      H.upper J hJ z = H.upper K hK (D.net.map f w) :=
    (H.upper_incl hJ hK _ _ _).symm.trans (congrArg (H.upper K hK) h)
  refine ⟨fun l hl' x => (congrArg (T ∘L ·) (up ?_)).trans (key (φ.left I x)),
    fun r hr y => (congrArg (T ∘L ·) (up ?_)).trans (key (φ.right I y))⟩
  · have e' : j.compWhite l = f.compWhite I.leftUnit := by
      refine BiInterval.WhiteEmb.ext (funext fun t => Subtype.ext ((hl' t).trans (congrArg c ?_)))
      show (t : ℝ) - 2 / 3 = I.leftPart.sign * (t : ℝ) + -(unitGap : ℝ)
      rw [show I.leftPart.sign = 1 from if_pos hI.1, coe_unitGap]
      ring
    exact (D.net.map_white j l x).symm.trans ((congrArg (fun k => D.net.white k x) e').trans
      ((D.net.map_white f I.leftUnit x).trans (congrArg (D.net.map f) (hκ₁ I x).symm)))
  · have e' : j.comp r = f.comp I.rightIncl :=
      BiInterval.Emb.ext (funext fun t => Subtype.ext (hr t))
    exact (D.net.map_comp j r y).symm.trans ((congrArg (fun k => D.net.map k y) e').trans
      ((D.net.map_comp f I.rightIncl y).trans (congrArg (D.net.map f) (hκ₂ I y).symm)))

/-- **A twist respects the gluing interval on the black side.** -/
theorem IsLeftTwist.comp_right (ha : IsLeftTwist O hc a) (n : (B.net.alg gluingInterval).Elements)
    (v : (O.vacuum D).sector.space) :
    a (((O.vacuum D).sector.firstBimodule.right n).unop v) =
      ((O.leftUnit D).sector.firstBimodule.right n).unop (a v) :=
  let ⟨_, hα, hu, hl⟩ := ha
  DFunLike.congr_fun (commutesFirst_of_collapse hα a.toContinuousLinearEquiv.toContinuousLinearMap
    (fun x => ContinuousLinearMap.ext (hu x)) (fun y => ContinuousLinearMap.ext (hl y)) n) v

/-- A map that is the canonical unitary through twists of standard spaces is the map of vacuum
sectors through those of vacuum sectors. -/
theorem twist_comp_vacuumFunctor {A' B' : FiniteNet} {D' : Defect A' B'}
    {d : DefectHom ⟨A, B, D⟩ ⟨A', B', D'⟩} {X X' : Type} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [NormedAddCommGroup X'] [InnerProductSpace ℂ X']
    {u : (O.standard D).space ≃ₗᵢ[ℂ] X} {u' : (O.standard D').space ≃ₗᵢ[ℂ] X'} {k : X →L[ℂ] X'}
    (hk : ∀ {W : (O.standard D).space ≃ₗᵢ[ℂ] (O.standard D').space},
      IsCanonicalUnitary (O.standard D) (O.standard D') (d.iso.hom standard) W →
        ∀ w, k (u w) = u' (W w))
    (v : (O.vacuum D).sector.space) :
    k ((O.vacuumIso D).symm.trans u v) = (O.vacuumIso D').symm.trans u'
      (SectorHom.toCLM (O.vacuumFunctor.map (X := ⟨A, B, D⟩) (Y := ⟨A', B', D'⟩) d) v) := by
  obtain ⟨W, hW, h⟩ :=
    (O.isVacuumMap_vacuumFunctor (X := ⟨A, B, D⟩) (Y := ⟨A', B', D'⟩) d).exists_isCanonicalUnitary
  obtain ⟨w, rfl⟩ := (O.vacuumIso D).surjective v
  refine (congrArg (fun z => k (u z)) ((O.vacuumIso D).symm_apply_apply w)).trans
    ((hk hW w).trans ((congrArg u' ((O.vacuumIso D').symm_apply_apply (W w))).symm.trans ?_))
  exact (congrArg (fun z => u' ((O.vacuumIso D').symm z)) (h w)).symm

end FieldTheoryResults.ConformalNets

end
