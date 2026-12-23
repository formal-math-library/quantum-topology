/-
The quasi-identity of horizontal fusion with the vacuum from the right.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.RightTwist
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.RightUnit

/-!
# The right quasi-identity

Fused on the right with a vacuum sector of the black net through a right gap unit, a sector is the
sector read through the two mirrored collapses of the unit.

## Main results

* `FieldTheoryResults.ConformalNets.upper_black_collapse`, `FieldTheoryResults.ConformalNets.lower_black_collapse`:
  black parts read through mirrored collapses.
* `FieldTheoryResults.ConformalNets.rightQuasiIdentity_intertwines`: what the quasi-identity intertwines.
-/

open VonNeumannAlgebra ConformalNet ConformalNet.BiInterval

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {A B : Net} {D E F G : BicolouredNet A B}

/-- The black part above, read through a mirrored collapse, acts through the gluing interval. -/
theorem upper_black_collapse {H : Sector D E} {c : ℝ → ℝ} (hc : IsGapCollapse c)
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y)
    {k : Interval.Emb standard.rightPart.oriented gluingInterval}
    (hk : ∀ t, (k t : ℝ) = c (-(t : ℝ) - 2 / 3) + 1)
    (x : (B.alg standard.rightPart.oriented).Elements) :
    H.upper _ isUpper_standard
        (D.black (hc.1.mirror.standardEmb.compBlack standard.rightUnit) x) =
      (H.firstBimodule.right (B.map k x)).unop := by
  obtain ⟨hcp, -⟩ := id hc
  have h₀ : c (-1 - 2 / 3) = -1 := by
    rw [hcp.apply_of_le _ (by rw [coe_unitGap]), coe_unitGap]
    ring
  have hderiv : ∀ t, deriv (fun t => -c (-t - 2 / 3)) t = deriv c (-t - 2 / 3) := fun t => by
    have e₀ : HasDerivAt (fun t : ℝ => -t - 2 / 3) (-1) t :=
      ((hasDerivAt_id t).neg).sub_const (2 / 3)
    rw [show deriv (fun t => -c (-t - 2 / 3)) t = _ from
      (((hcp.contDiff.differentiable (by simp)) (-t - 2 / 3)).hasDerivAt.comp t e₀).neg.deriv]
    ring
  let J₀ : Interval := ⟨1 / 3, 1, by norm_num⟩
  have hJ₀ : J₀.IsBlack := ⟨by norm_num [J₀], by norm_num [J₀]⟩
  let q : Interval.Emb standard.rightPart.oriented J₀ := Interval.Emb.ofFun
    (fun t => -c (-t - 2 / 3))
    (hcp.contDiff.comp (contDiff_id.neg.sub contDiff_const)).neg
    (fun t _ => by rw [hderiv]; exact (hcp.deriv_pos _).ne')
    fun t (ht : t ∈ Set.Icc (-(1 / 3) : ℝ) 1) =>
      ⟨show (1 / 3 : ℝ) ≤ -c (-t - 2 / 3) by
          linarith [hcp.strictMono.monotone (show -t - 2 / 3 ≤ -(1 / 3) by linarith [ht.1]),
            hid (-(1 / 3)) (by norm_num)],
        show -c (-t - 2 / 3) ≤ 1 by
          linarith [hcp.strictMono.monotone (show -1 - 2 / 3 ≤ -t - 2 / 3 by linarith [ht.2]), h₀]⟩
  rw [show hc.1.mirror.standardEmb.compBlack standard.rightUnit =
    (BlackEmb.incl (J := J₀) (I := standard) hJ₀.1 (le_refl (1 : ℝ))).comp q from
      BlackEmb.ext (funext fun t => Subtype.ext (by
        show -c (-(standard.rightPart.sign * (t : ℝ) + (unitGap : ℝ))) = -c (-(t : ℝ) - 2 / 3)
        rw [show standard.rightPart.sign = (1 : ℝ) from rfl, coe_unitGap, one_mul, neg_add,
          ← sub_eq_add_neg]))]
  refine (congrArg (H.upper _ isUpper_standard)
    (D.black_comp (BlackEmb.incl hJ₀.1 (le_refl (1 : ℝ))) q x)).trans
    ((H.upper_black hJ₀ isUpper_standard (le_refl (1 : ℝ)) _).trans
      ((H.black_incl hJ₀ isBlack_gluingBlack (show (1 / 3 : ℝ) ≤ 1 / 3 from le_rfl)
        (show (1 : ℝ) ≤ 5 / 3 by norm_num) _).symm.trans
          (congrArg (H.black _ isBlack_gluingBlack) ?_)))
  refine (B.map_comp _ q x).symm.trans
    ((B.map_congr (fun t => ?_) x).trans (B.map_comp toGluingBlack k x))
  show -c (-(t : ℝ) - 2 / 3) = 1 - (k t : ℝ)
  rw [hk]
  ring

/-- The black part below, read through a mirrored collapse, acts through the gluing interval. -/
theorem lower_black_collapse {H : Sector D E} {d : ℝ → ℝ} (hd : IsGapCollapse d)
    (hid : ∀ y, -(2 / 3) ≤ y → d y = y)
    {k : Interval.Emb standard.reverse.rightPart.oriented gluingInterval}
    (hk : ∀ t, (k t : ℝ) = -1 - d ((t : ℝ) - 2 / 3))
    {l : BlackEmb standard.reverse.rightPart.oriented standard.reverse}
    (hl : ∀ t, (l.toFun t : ℝ) = -d ((t : ℝ) - 2 / 3))
    (x : (B.alg standard.reverse.rightPart.oriented).Elements) :
    H.lower _ isLower_standard_reverse (E.black l x) =
      (H.firstBimodule.right (B.map k x)).unop := by
  obtain ⟨hdp, -⟩ := id hd
  have h₀ : d (-1 - 2 / 3) = -1 := by
    rw [hdp.apply_of_le _ (by rw [coe_unitGap]), coe_unitGap]
    ring
  let J₁ : Interval := ⟨1, 5 / 3, by norm_num⟩
  have hJ₁ : J₁.IsBlack := ⟨by norm_num [J₁], by norm_num [J₁]⟩
  let q : Interval.Emb standard.reverse.rightPart.oriented J₁ := Interval.Emb.ofFun
    (fun t => 2 + d (t - 2 / 3))
    (contDiff_const.add (hdp.contDiff.comp (contDiff_id.sub contDiff_const)))
    (fun t _ => by
      rw [deriv_const_add, deriv_comp_sub_const]
      exact (hdp.deriv_pos _).ne')
    fun t ht => by
      obtain ⟨h₁, h₂⟩ : -1 ≤ t ∧ t ≤ 1 / 3 := by
        simpa [BiInterval.oriented, standard, rightPart, reverse, Interval.carrier] using ht
      exact ⟨show (1 : ℝ) ≤ 2 + d (t - 2 / 3) by
          linarith [hdp.strictMono.monotone (show -1 - 2 / 3 ≤ t - 2 / 3 by linarith), h₀],
        show 2 + d (t - 2 / 3) ≤ 5 / 3 by
          linarith [hdp.strictMono.monotone (show t - 2 / 3 ≤ -(1 / 3) by linarith),
            hid (-(1 / 3)) (by norm_num)]⟩
  have hb₁ : 2 - J₁.lo ≤ standard.reverse.hi := show (2 : ℝ) - 1 ≤ 1 by norm_num
  rw [show l = (BlackEmb.below hJ₁.2 hb₁).comp q from
    BlackEmb.ext (funext fun t => Subtype.ext ((hl t).trans
      (show -d ((t : ℝ) - 2 / 3) = 2 - (2 + d ((t : ℝ) - 2 / 3)) by ring)))]
  refine (congrArg (H.lower _ isLower_standard_reverse)
    (E.black_comp (BlackEmb.below hJ₁.2 hb₁) q x)).trans
    ((H.lower_black hJ₁ isLower_standard_reverse hb₁ _).trans
      ((H.black_incl hJ₁ isBlack_gluingBlack (show (1 / 3 : ℝ) ≤ 1 by norm_num)
        (show (5 / 3 : ℝ) ≤ 5 / 3 from le_rfl) _).symm.trans
          (congrArg (H.black _ isBlack_gluingBlack) ?_)))
  refine (B.map_comp _ q x).symm.trans
    ((B.map_congr (fun t => ?_) x).trans (B.map_comp toGluingBlack k x))
  show 2 + d ((t : ℝ) - 2 / 3) = 1 - (k t : ℝ)
  rw [hk]
  ring

/-- **The right quasi-identity reads a sector through the mirrored collapses of its gap unit.** -/
theorem rightQuasiIdentity_intertwines {c d : ℝ → ℝ} (hc : IsGapCollapse c) (hd : IsGapCollapse d)
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hid' : ∀ y, -(2 / 3) ≤ y → d y = y)
    {φ : BicolouredNet.Fusion D (BicolouredNet.identity B) F}
    {ψ : BicolouredNet.Fusion E (BicolouredNet.identity B) G}
    {V : Sector (BicolouredNet.identity B) (BicolouredNet.identity B)}
    {S : StandardForm (B.alg gluingInterval).alg} {U₀ : S.space ≃ₗᵢ[ℂ] V.space}
    (hU₀ : IsGapUnitRight c d S U₀) {H : Sector D E} {W : Sector F G}
    {C : HorizontalFusion S φ ψ H V W} {U : H.space ≃ₗᵢ[ℂ] W.space}
    (hU : IsSecondUnit (X := H.firstBimodule) (Y := V.secondBimodule) U₀ C.product C.iso U)
    {α : NormalStarAlgHom (F.alg standard).alg (D.alg standard).alg}
    {β : NormalStarAlgHom (G.alg standard).alg (E.alg standard).alg}
    (hα : IsMirroredCollapseHom φ hc α) (hβ : IsMirroredCollapseHom ψ hd β) :
    (∀ x v, U (H.toBimodule.left (α x) v) = W.toBimodule.left x (U v)) ∧
      ∀ y v, U ((H.toBimodule.right (β y)).unop v) = (W.toBimodule.right y).unop (U v) := by
  obtain ⟨hR, hk, hk'⟩ := hU₀
  obtain ⟨k₁, k₂, k₃, k₄⟩ := C.isHorizontalFusionUnitary.halves
  obtain ⟨k, hkc⟩ := exists_upperGapEmbRight hc hid
  obtain ⟨k', hkd⟩ := exists_lowerGapEmbRight hd hid'
  have hfix : ∀ {a : ℝ → ℝ}, (∀ y, -(2 / 3) ≤ y → a y = y) → ∀ s : ℝ, s ≤ 1 / 3 → -a (-s) = s :=
    fun ha s hs => by rw [ha _ (by linarith), neg_neg]
  have hφl : ∀ x v, U (H.upper _ isUpper_standard (α (φ.left standard x)) v) =
      W.upper _ isUpper_standard (φ.left standard x) (U v) := fun x v => by
    refine Eq.trans ?_ (hU.apply_first
      (Sector.upper_comp_mem_boundedVectors ⟨S, C.product⟩ x) (k₁ x) v).symm
    have e₀ : H.upper _ isUpper_standard (α (φ.left standard x)) =
        H.upper _ isUpper_leftPart x := by
      rw [hα.2.1]
      refine Eq.trans (congrArg (fun e' => H.upper _ isUpper_standard (D.map e' x))
        (Emb.ext (funext fun t => Subtype.ext ?_))) (H.upper_incl isUpper_leftPart isUpper_standard
          (le_refl (-1 : ℝ)) (show (1 / 3 : ℝ) ≤ 1 by norm_num) x)
      exact hfix hid _ t.2.2
    exact congrArg (fun T : H.space →L[ℂ] H.space => U (T v)) e₀
  have hφr : ∀ y v, U (H.upper _ isUpper_standard (α (φ.right standard y)) v) =
      W.upper _ isUpper_standard (φ.right standard y) (U v) := fun y v => by
    refine Eq.trans ?_ (hU.apply_second (fun w => hk k hkc y w) (k₂ y) v).symm
    rw [hα.2.2]
    exact congrArg (fun T : H.space →L[ℂ] H.space => U (T v)) (upper_black_collapse hc hid hkc y)
  have hψl : ∀ x v, U ((H.toBimodule.right (β (ψ.left standard x))).unop v) =
      (W.toBimodule.right (ψ.left standard x)).unop (U v) := fun x v => by
    let x' := E.map standard.leftPart.flip x
    have e₁ : H.lower _ isLower_standard_reverse (E.map standard.flip (β (ψ.left standard x))) =
        H.lower _ isLower_leftPart x' := by
      refine Eq.trans (congrArg (H.lower _ isLower_standard_reverse) ?_)
        (H.lower_incl isLower_leftPart isLower_standard_reverse
          (le_refl (-1 : ℝ)) (show (1 / 3 : ℝ) ≤ 1 by norm_num) x')
      refine (congrArg (E.map standard.flip) (hβ.2.1 x)).trans
        ((E.map_comp _ _ x).symm.trans (Eq.trans ?_ (E.map_comp _ _ x)))
      exact congrArg (fun e' => E.map e' x) (Emb.ext (funext fun t => Subtype.ext
        (hfix hid' _ t.2.2)))
    have e₂ : W.lower _ isLower_standard_reverse (G.map standard.flip (ψ.left standard x)) =
        W.lower _ isLower_standard_reverse (ψ.left standard.reverse x') :=
      congrArg (W.lower _ isLower_standard_reverse)
        (ψ.left_natural _ _ (BicolouredNet.isLeftContinuation_flip standard) x).symm
    show U (H.lower _ isLower_standard_reverse (E.map standard.flip (β (ψ.left standard x))) v) =
      W.lower _ isLower_standard_reverse (G.map standard.flip (ψ.left standard x)) (U v)
    rw [e₁, e₂]
    exact (hU.apply_first
      (comp_mem_boundedVectors ⟨S, C.product⟩ (lower_leftPart_comp_right H x')) (k₃ x') v).symm
  have hψr : ∀ y v, U ((H.toBimodule.right (β (ψ.right standard y))).unop v) =
      (W.toBimodule.right (ψ.right standard y)).unop (U v) := fun y v => by
    let r₀ : BlackEmb standard.rightPart.oriented standard :=
      hd.1.mirror.standardEmb.compBlack standard.rightUnit
    let back : Emb standard.reverse.rightPart standard.rightPart :=
      ⟨Interval.Emb.id _, 1, one_pos, fun _ _ => rfl⟩
    let r : BlackEmb standard.reverse.rightPart.oriented standard.reverse :=
      (standard.flip.compBlack r₀).comp back.oriented
    let y' := (BicolouredNet.identity B).map standard.rightPart.flip y
    have hy : (BicolouredNet.identity B).map back y' = y :=
      ((BicolouredNet.identity B).map_comp _ _ y).symm.trans ((BicolouredNet.identity B).map_id _ y)
    have hr : ∀ t, (r.toFun t : ℝ) = -d ((t : ℝ) - 2 / 3) := fun t => by
      show -d (-(standard.rightPart.sign * (standard.rightPart.sign *
        (standard.reverse.rightPart.sign * (t : ℝ))) + (unitGap : ℝ))) = _
      rw [show standard.rightPart.sign = (1 : ℝ) from rfl,
        show standard.reverse.rightPart.sign = (-1 : ℝ) from rfl, coe_unitGap]
      ring_nf
    have e₁ : H.lower _ isLower_standard_reverse (E.map standard.flip (β (ψ.right standard y))) =
        H.lower _ isLower_standard_reverse (E.black r y') := by
      refine congrArg (H.lower _ isLower_standard_reverse) ?_
      refine (congrArg (E.map standard.flip) (hβ.2.2 y)).trans ((E.map_black standard.flip r₀ y
        ).symm.trans ((congrArg (E.black (standard.flip.compBlack r₀)) hy.symm).trans
          (E.black_comp (standard.flip.compBlack r₀) back.oriented y').symm))
    have e₂ : W.lower _ isLower_standard_reverse (G.map standard.flip (ψ.right standard y)) =
        W.lower _ isLower_standard_reverse (ψ.right standard.reverse y') :=
      congrArg (W.lower _ isLower_standard_reverse)
        (ψ.right_natural _ _ (BicolouredNet.isRightContinuation_flip standard) y).symm
    show U (H.lower _ isLower_standard_reverse (E.map standard.flip (β (ψ.right standard y))) v) =
      W.lower _ isLower_standard_reverse (G.map standard.flip (ψ.right standard y)) (U v)
    rw [e₁, e₂]
    refine Eq.trans ?_ (hU.apply_second (fun w => hk' k' hkd y' w) (k₄ y') v).symm
    exact congrArg (fun T : H.space →L[ℂ] H.space => U (T v))
      (lower_black_collapse hd hid' hkd hr y')
  obtain ⟨Gu, hGu, hgen, hmem⟩ := Sector.generators_fusion φ standard
  obtain ⟨Gd, hGd, hgen', hmem'⟩ := Sector.generators_fusion ψ standard
  refine ⟨fun x => ?_, fun y => ?_⟩
  · refine DFunLike.congr_fun (IsNormalMap.comp_eq_comp_of_generators (Q := (F.alg standard).alg)
      hgen ((H.upper _ isUpper_standard).comp α.toStarAlgHom) (W.upper _ isUpper_standard)
      (isNormalMap_comp (φ := fun x => α.toStarAlgHom x) α.isNormal (H.upper_normal _ _))
      (W.upper_normal _ _) (U.toContinuousLinearEquiv : H.space →L[ℂ] W.space) ?_ x)
    have onG : ∀ z ∈ Gu, (U.toContinuousLinearEquiv : H.space →L[ℂ] W.space) ∘L
        H.upper _ isUpper_standard (α z) =
          W.upper _ isUpper_standard z ∘L (U.toContinuousLinearEquiv : H.space →L[ℂ] W.space) :=
      fun z hz => ContinuousLinearMap.ext fun v => by
        rcases hmem z hz with ⟨x, rfl⟩ | ⟨y, rfl⟩
        exacts [hφl x v, hφr y v]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, rfl, onG z hz, onG _ (hGu z hz)⟩
  · refine fun v => intertwine_right_of_generators (X := H.toBimodule) (Y := W.toBimodule) β U hGd
      hgen' (fun z hz w => ?_) y v
    rcases hmem' z hz with ⟨x, rfl⟩ | ⟨x, rfl⟩
    exacts [hψl x w, hψr x w]

end FieldTheoryResults.ConformalNets
