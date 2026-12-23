/-
Fusion of a defect with an identity defect.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleCovariance
import Canon.Lemmas.ConformalNet.Dual.StretchedInvertible
import Canon.Lemmas.ConformalNet.Dual.UnitCollapse
import Canon.Lemmas.ConformalNet.FusionActions
import Canon.Lemmas.ConformalNet.OrientedTensor
import Canon.Lemmas.VonNeumann.ConnesFusion.Invertible

/-!
# Fusion with an identity defect

The fusion of the identity defect with a defect `D` is `D` padded by a white segment of length
`2/3`: the identity acts on the white part continued by `1/3`, moved left by `2/3`, and `D` on the
rest. The mirror holds on the right. In both cases a vacuum sector of `D` read through a collapse
is an identity sector.

## Main definitions

* `ConformalNet.BicolouredNet.leftUnitFusion`, `ConformalNet.BicolouredNet.rightUnitFusion`: the two
fusions.

## Main results

* `ConformalNet.BicolouredNet.isLeftIdentity_collapsed`, `isRightIdentity_collapsed`: identity
sectors.
-/

open VonNeumannAlgebra Set
open scoped NNReal ContDiff

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace BiInterval

variable (I : BiInterval) {J : BiInterval}

/-- The part of the identity defect in a fusion from the left. -/
def leftUnit : WhiteEmb I.leftPart.oriented (I.pad unitGap 0) :=
  ⟨(Interval.Emb.shift (I := I.leftPart.toInterval) (J := (I.pad unitGap 0).toInterval)
    (-(unitGap : ℝ))
    (show I.lo - (unitGap : ℝ) ≤ I.lo + -(unitGap : ℝ) by linarith)
    (show 1 / 3 + -(unitGap : ℝ) ≤ I.hi + ((0 : ℝ≥0) : ℝ) by
      rw [coe_unitGap, NNReal.coe_zero]; linarith [I.hi_pos])).comp I.leftPart.ofOriented,
    fun u => by
      show (I.leftPart.ofOriented u : ℝ) + -(unitGap : ℝ) < 0
      have h : (I.leftPart.ofOriented u : ℝ) ≤ 1 / 3 := (I.leftPart.ofOriented u).2.2
      rw [coe_unitGap]
      linarith⟩

/-- The part of the identity defect in a fusion from the right. -/
def rightUnit : BlackEmb I.rightPart.oriented (I.pad 0 unitGap) :=
  ⟨(Interval.Emb.shift (I := I.rightPart.toInterval) (J := (I.pad 0 unitGap).toInterval)
    (unitGap : ℝ)
    (show I.lo - ((0 : ℝ≥0) : ℝ) ≤ -(1 / 3) + (unitGap : ℝ) by
      rw [coe_unitGap, NNReal.coe_zero]; linarith [I.lo_neg])
    (show I.hi + (unitGap : ℝ) ≤ I.hi + (unitGap : ℝ) from le_rfl)).comp I.rightPart.ofOriented,
    fun u => by
      show 0 < (I.rightPart.ofOriented u : ℝ) + (unitGap : ℝ)
      have h : -(1 / 3) ≤ (I.rightPart.ofOriented u : ℝ) := (I.rightPart.ofOriented u).2.1
      rw [coe_unitGap]
      linarith⟩

/-- The left unit part keeps the orientation. -/
theorem isPreserving_leftUnit : I.leftUnit.IsPreserving := by
  show (Interval.Emb.comp _ _).IsPreserving ↔ I.positive = true
  rw [Interval.Emb.isPreserving_comp]
  exact (iff_congr (iff_true_intro (Interval.Emb.isPreserving_shift _ _ _)) Iff.rfl).trans
    (true_iff _ |>.to_iff.trans (isPreserving_ofOriented I.leftPart))

/-- The right unit part keeps the orientation. -/
theorem isPreserving_rightUnit : I.rightUnit.IsPreserving := by
  show (Interval.Emb.comp _ _).IsPreserving ↔ I.positive = true
  rw [Interval.Emb.isPreserving_comp]
  exact (iff_congr (iff_true_intro (Interval.Emb.isPreserving_shift _ _ _)) Iff.rfl).trans
    (true_iff _ |>.to_iff.trans (isPreserving_ofOriented I.rightPart))

/-- The right part inside the interval padded on the white side. -/
def rightIncl : Emb I.rightPart (I.pad unitGap 0) :=
  Emb.incl (show I.lo - (unitGap : ℝ) ≤ -(1 / 3) by rw [coe_unitGap]; linarith [I.lo_neg])
    (show I.hi ≤ I.hi + ((0 : ℝ≥0) : ℝ) by simp)

/-- The left part inside the interval padded on the black side. -/
def leftIncl : Emb I.leftPart (I.pad 0 unitGap) :=
  Emb.incl (show I.lo - ((0 : ℝ≥0) : ℝ) ≤ I.lo by simp)
    (show 1 / 3 ≤ I.hi + (unitGap : ℝ) by rw [coe_unitGap]; linarith [I.hi_pos])

variable {I}

/-- The left unit part is natural. -/
theorem leftUnit_natural {f : Emb I J} {f' : Emb I.leftPart J.leftPart}
    (h : IsLeftContinuation f f') :
    J.leftUnit.comp f'.oriented = (f.pad unitGap 0).compWhite I.leftUnit := by
  refine WhiteEmb.ext (funext fun u => Subtype.ext ?_)
  show ((J.leftPart.ofOriented.comp J.leftPart.toOriented) (f'.toFun (I.leftPart.ofOriented u)) :
      ℝ) + -(unitGap : ℝ) = (f.pad unitGap 0).toFun (I.leftUnit.toFun u)
  rw [ofOriented_comp_toOriented]
  show (f'.toFun (I.leftPart.ofOriented u) : ℝ) + -(unitGap : ℝ) = _
  set v := I.leftPart.ofOriented u with hv
  have hx : (I.leftUnit.toFun u : ℝ) = (v : ℝ) + -(unitGap : ℝ) := rfl
  have hv₁ : (v : ℝ) ≤ 1 / 3 := v.2.2
  rcases le_or_gt (v : ℝ) 0 with h0 | h0
  · rw [(h v).2 ⟨v, v.2.1, h0.trans I.hi_pos.le⟩ rfl h0, Emb.pad_apply_nonpos f _
      ⟨v, v.2.1, h0.trans I.hi_pos.le⟩ h0 (by rw [hx]; exact (sub_eq_add_neg _ _).symm)]
    exact (sub_eq_add_neg _ _).symm
  · rw [(h v).1 h0.le, Emb.pad_apply_mid f _ (by rw [hx]; linarith)
      (by rw [hx, coe_unitGap, NNReal.coe_zero]; linarith), hx]

/-- The right unit part is natural. -/
theorem rightUnit_natural {f : Emb I J} {f' : Emb I.rightPart J.rightPart}
    (h : IsRightContinuation f f') :
    J.rightUnit.comp f'.oriented = (f.pad 0 unitGap).compBlack I.rightUnit := by
  refine BlackEmb.ext (funext fun u => Subtype.ext ?_)
  show ((J.rightPart.ofOriented.comp J.rightPart.toOriented) (f'.toFun (I.rightPart.ofOriented u)) :
      ℝ) + (unitGap : ℝ) = (f.pad 0 unitGap).toFun (I.rightUnit.toFun u)
  rw [ofOriented_comp_toOriented]
  show (f'.toFun (I.rightPart.ofOriented u) : ℝ) + (unitGap : ℝ) = _
  set v := I.rightPart.ofOriented u with hv
  have hx : (I.rightUnit.toFun u : ℝ) = (v : ℝ) + (unitGap : ℝ) := rfl
  have hv₁ : -(1 / 3) ≤ (v : ℝ) := v.2.1
  rcases le_or_gt 0 (v : ℝ) with h0 | h0
  · rw [(h v).2 ⟨v, I.lo_neg.le.trans h0, v.2.2⟩ rfl h0, Emb.pad_apply_nonneg f _
      ⟨v, I.lo_neg.le.trans h0, v.2.2⟩ h0 hx]
  · rw [(h v).1 h0.le, Emb.pad_apply_mid f _
      (by rw [hx, coe_unitGap, NNReal.coe_zero]; linarith) (by rw [hx]; linarith), hx]

/-- The right part is natural in the interval padded on the white side. -/
theorem rightIncl_natural {f : Emb I J} {f' : Emb I.rightPart J.rightPart}
    (h : IsRightContinuation f f') :
    J.rightIncl.comp f' = (f.pad unitGap 0).comp I.rightIncl := by
  refine Emb.ext (funext fun v => Subtype.ext ?_)
  show (f'.toFun v : ℝ) = (f.pad unitGap 0).toFun (I.rightIncl.toFun v)
  have hx : (I.rightIncl.toFun v : ℝ) = v := rfl
  have hv₁ : -(1 / 3) ≤ (v : ℝ) := v.2.1
  rcases le_or_gt 0 (v : ℝ) with h0 | h0
  · rw [(h v).2 ⟨v, I.lo_neg.le.trans h0, v.2.2⟩ rfl h0, Emb.pad_apply_nonneg f _
      ⟨v, I.lo_neg.le.trans h0, v.2.2⟩ h0 (by simp [hx]), NNReal.coe_zero, add_zero]
  · rw [(h v).1 h0.le, Emb.pad_apply_mid f _ (by rw [hx, coe_unitGap]; linarith)
      (by rw [hx, NNReal.coe_zero]; linarith), hx]

/-- The left part is natural in the interval padded on the black side. -/
theorem leftIncl_natural {f : Emb I J} {f' : Emb I.leftPart J.leftPart}
    (h : IsLeftContinuation f f') :
    J.leftIncl.comp f' = (f.pad 0 unitGap).comp I.leftIncl := by
  refine Emb.ext (funext fun v => Subtype.ext ?_)
  show (f'.toFun v : ℝ) = (f.pad 0 unitGap).toFun (I.leftIncl.toFun v)
  have hx : (I.leftIncl.toFun v : ℝ) = v := rfl
  have hv₁ : (v : ℝ) ≤ 1 / 3 := v.2.2
  rcases le_or_gt (v : ℝ) 0 with h0 | h0
  · rw [(h v).2 ⟨v, v.2.1, h0.trans I.hi_pos.le⟩ rfl h0, Emb.pad_apply_nonpos f _
      ⟨v, v.2.1, h0.trans I.hi_pos.le⟩ h0 (by simp [hx]), NNReal.coe_zero, sub_zero]
  · rw [(h v).1 h0.le, Emb.pad_apply_mid f _ (by rw [hx, NNReal.coe_zero]; linarith)
      (by rw [hx, coe_unitGap]; linarith), hx]

/-- The two parts cover the interval padded on the white side. -/
theorem range_rightIncl_union_leftUnit (I : BiInterval) :
    I.rightIncl.toEmb.range ∪ I.leftUnit.toEmb.range = (I.pad unitGap 0).toInterval.carrier := by
  refine Subset.antisymm (union_subset ?_ ?_) fun t ht => ?_
  · rintro _ ⟨u, rfl⟩
    exact (I.rightIncl.toFun u).2
  · rintro _ ⟨u, rfl⟩
    exact (I.leftUnit.toFun u).2
  obtain ⟨h₁, h₂⟩ : I.lo - (unitGap : ℝ) ≤ t ∧ t ≤ I.hi + ((0 : ℝ≥0) : ℝ) := ht
  rw [coe_unitGap] at h₁
  rw [NNReal.coe_zero, add_zero] at h₂
  rcases le_or_gt (-(1 / 3)) t with h | h
  · exact Or.inl ⟨⟨t, h, h₂⟩, rfl⟩
  · refine Or.inr ⟨I.leftPart.toOriented ⟨t + 2 / 3, show I.lo ≤ t + 2 / 3 by linarith,
      show t + 2 / 3 ≤ 1 / 3 by linarith⟩, ?_⟩
    show ((I.leftPart.ofOriented.comp I.leftPart.toOriented) _ : ℝ) + -(unitGap : ℝ) = t
    rw [ofOriented_comp_toOriented]
    show t + 2 / 3 + -(unitGap : ℝ) = t
    rw [coe_unitGap]
    ring

/-- The two parts cover the interval padded on the black side. -/
theorem range_leftIncl_union_rightUnit (I : BiInterval) :
    I.leftIncl.toEmb.range ∪ I.rightUnit.toEmb.range = (I.pad 0 unitGap).toInterval.carrier := by
  refine Subset.antisymm (union_subset ?_ ?_) fun t ht => ?_
  · rintro _ ⟨u, rfl⟩
    exact (I.leftIncl.toFun u).2
  · rintro _ ⟨u, rfl⟩
    exact (I.rightUnit.toFun u).2
  obtain ⟨h₁, h₂⟩ : I.lo - ((0 : ℝ≥0) : ℝ) ≤ t ∧ t ≤ I.hi + (unitGap : ℝ) := ht
  rw [coe_unitGap] at h₂
  rw [NNReal.coe_zero, sub_zero] at h₁
  rcases le_or_gt t (1 / 3) with h | h
  · exact Or.inl ⟨⟨t, h₁, h⟩, rfl⟩
  · refine Or.inr ⟨I.rightPart.toOriented ⟨t - 2 / 3, show -(1 / 3) ≤ t - 2 / 3 by linarith,
      show t - 2 / 3 ≤ I.hi by linarith⟩, ?_⟩
    show ((I.rightPart.ofOriented.comp I.rightPart.toOriented) _ : ℝ) + (unitGap : ℝ) = t
    rw [ofOriented_comp_toOriented]
    show t - 2 / 3 + (unitGap : ℝ) = t
    rw [coe_unitGap]
    ring

end BiInterval

open BiInterval Net

variable {A B : Net}

namespace Sector

variable {D : BicolouredNet A B}

/-- **Realisation on the left.** A circle of the vacuum glued to a vacuum sector of `D` is that
sector, and the padded standard interval acts through a collapse. -/
theorem exists_realised_leftUnit (hA : A.IsConformal) {C : Net.CircleRep A} (hC : C.IsVacuum)
    {H : Sector (BicolouredNet.identity A) (BicolouredNet.identity A)} (W : C.space ≃ₗᵢ[ℂ] H.space)
    (hup : ∀ hJ x v, W (C.act standard.leftPart.oriented hJ x v) =
      H.upper _ isUpper_leftPart x (W v))
    (hbl : ∀ hJ x v, W (C.act gluingBlack hJ x v) = H.black _ isBlack_gluingBlack x (W v))
    {K : Sector D D} (hK : K.IsVacuum) :
    ∃ (G : Gluing H K)
      (π : ((D.padded unitGap 0).alg standard).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space)),
      Function.Injective π ∧ IsNormalMap (fun x => π x) ∧
        (∀ x, G.ActsOnFirst (H.upper _ isUpper_leftPart x)
          (π (D.white standard.leftUnit x))) ∧
        ∀ y, G.ActsOnSecond (K.upper _ isUpper_rightPart y)
          (π (D.map standard.rightIncl y)) := by
  obtain ⟨Φ, c, hΦ, hc, hid, hlin, hinv⟩ := exists_gluing_collapse
  obtain ⟨S, U₀, hl, hr⟩ := hC.exists_unitary_reflected hA hΦ
  let β : Interval.Emb gluingInterval upperHalf := Interval.affine gluingInterval upperHalf
  have hβ : β.IsPreserving := Interval.isPreserving_affine _ _
  have hβv : ∀ t, (β t : ℝ) = 3 / 2 * t := fun t => by
    rw [show (β t : ℝ) = _ from Interval.coe_affine_apply gluingInterval upperHalf t]
    norm_num [gluingInterval, upperHalf]
    ring
  have hb : Function.Bijective (A.normalMapHom β hβ).toStarAlgHom := by
    refine ⟨A.map_injective β, fun y => ⟨A.map (Interval.affine upperHalf gluingInterval) y, ?_⟩⟩
    show A.map β (A.map _ y) = y
    rw [← A.map_comp, Interval.affine_comp_affine_self, A.map_id]
  let S' : StandardForm (A.alg gluingInterval).alg := S.pullback (A.normalMapHom β hβ) hb
  let U : S'.space ≃ₗᵢ[ℂ] H.space := U₀.trans W
  -- the black arc, from the right
  let f : Interval.Emb upperHalf gluingBlack := Interval.Emb.ofFun (fun t => Φ (2 - t))
    (hΦ.contDiff.comp (contDiff_const.sub contDiff_id))
    (fun t _ => by rw [deriv_comp_const_sub]; exact (neg_lt_zero.2 (hΦ.deriv_pos _)).ne)
    fun t ht => by
      obtain ⟨h₁, h₂⟩ : -1 ≤ t ∧ t ≤ 1 := ht
      rw [hlin _ ⟨by linarith, by linarith⟩]
      exact ⟨show (1 / 3 : ℝ) ≤ (2 * (2 - t) - 1) / 3 by linarith,
        show (2 * (2 - t) - 1) / 3 ≤ (5 / 3 : ℝ) by linarith⟩
  have hgB : gluingBlack.hi - gluingBlack.lo < 4 := by norm_num [gluingBlack]
  have hU : ∀ y v, U ((S'.right y).unop v) = (H.firstBimodule.right y).unop (U v) := fun y v => by
    show W (U₀ ((S.right (A.map β y)).unop v)) =
      H.black _ isBlack_gluingBlack (A.map toGluingBlack y) (W (U₀ v))
    refine (congrArg W (hr hgB f (fun _ => rfl) (A.map β y) v)).trans ((hbl hgB _ _).trans ?_)
    rw [← A.map_comp, A.map_congr (g := toGluingBlack) fun t => ?_]
    show Φ (2 - (β t : ℝ)) = 1 - (t : ℝ)
    obtain ⟨h₁, h₂⟩ : -2 / 3 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2 / 3 := t.2
    rw [hβv, hlin _ ⟨by linarith, by linarith⟩]
    ring
  -- the rest of the circle, from the left
  let J : Interval := ⟨Φ (-1), Φ 1, hΦ.strictMono (by norm_num)⟩
  have hJ : J.hi - J.lo < 4 := by
    show Φ 1 - Φ (-1) < 4
    linarith [hΦ.strictMono (show (1 : ℝ) < -1 + 4 by norm_num), hΦ.map_add_four (-1)]
  let e : Interval.Emb upperHalf J := Interval.Emb.ofFun Φ hΦ.contDiff
    (fun t _ => (hΦ.deriv_pos t).ne')
    fun t ht => ⟨hΦ.strictMono.monotone ht.1, hΦ.strictMono.monotone ht.2⟩
  have hlo : c (-1 - 2 / 3) = -1 := by
    rw [hc.apply_of_le _ (by rw [coe_unitGap]), coe_unitGap]
    ring
  have hrange : ∀ t ∈ Icc (-1 : ℝ) (1 / 3), c (t - 2 / 3) ∈ Icc (-1 : ℝ) (-(1 / 3)) :=
    fun t ht => ⟨hlo ▸ hc.strictMono.monotone (by linarith [ht.1]),
      (hc.strictMono.monotone (show t - 2 / 3 ≤ -(1 / 3) by linarith [ht.2])).trans_eq
        (hid _ (by norm_num))⟩
  let k : Interval.Emb standard.leftPart.oriented gluingInterval := Interval.Emb.ofFun
    (fun t => c (t - 2 / 3) + 1) ((hc.contDiff.comp (contDiff_id.sub contDiff_const)).add
      contDiff_const)
    (fun t _ => by rw [deriv_add_const, deriv_comp_sub_const]; exact (hc.deriv_pos _).ne')
    fun t ht => ⟨show (-2 / 3 : ℝ) ≤ c (t - 2 / 3) + 1 by linarith [(hrange t ht).1],
      show c (t - 2 / 3) + 1 ≤ (2 / 3 : ℝ) by linarith [(hrange t ht).2]⟩
  have hL : standard.leftPart.oriented.hi - standard.leftPart.oriented.lo < 4 := by
    norm_num [BiInterval.oriented, standard, leftPart]
  have hk : ∀ x, S'.unitaryHom (X := H.firstBimodule) U hU x = A.map k x := fun x => by
    refine S'.unitaryElt_eq (X := H.firstBimodule) U hU fun v => ?_
    show W (U₀ (S.rep (A.map β (A.map k x)) v)) = H.upper _ isUpper_leftPart x (W (U₀ v))
    refine (congrArg W (hl hJ e (fun _ => rfl) (A.map β (A.map k x)) v)).trans ?_
    rw [← A.map_comp]
    refine Eq.trans ?_ (hup hL x (U₀ v))
    refine congrArg (fun T : C.space →L[ℂ] C.space => W (T (U₀ v))) ?_
    refine (congrArg (C.act J hJ) (A.map_comp (e.comp β) k x)).symm.trans
      (C.act_incl hL hJ _ (fun t => ?_) x)
    show Φ (β (k t) : ℝ) = (t : ℝ)
    rw [hβv]
    exact hinv _ t.2
  let G : Gluing H K :=
    ⟨S', RelativeTensorProduct.ofUnitaryFirst (X := H.firstBimodule) U hU K.secondBimodule⟩
  refine ⟨G, compHom (K.upper _ isUpper_standard) (D.map hc.standardEmb) (D.map_oriented _) rfl,
    hK.left_injective.comp (D.map_injective _),
    isNormalMap_comp (φ := fun z => D.map hc.standardEmb z)
      (π := fun z => K.upper _ isUpper_standard z) (D.map_oriented _).normal (K.upper_normal _ _),
    fun x ξ ξ' η hξ => ?_, fun y ξ η => ?_⟩
  · rw [← G.product.left_tmul x ξ ξ' η hξ]
    refine congrArg (fun T : G.space →L[ℂ] G.space => T (G.product.tmul ξ η)) ?_
    show K.upper _ isUpper_standard (D.map hc.standardEmb (D.white standard.leftUnit x)) =
      K.white _ isWhite_gluingWhite
        (A.map toGluingWhite (S'.unitaryHom (X := H.firstBimodule) U hU x))
    rw [hk]
    refine (congrArg (K.upper _ isUpper_standard)
      (D.map_white hc.standardEmb standard.leftUnit x)).symm.trans ?_
    let J₀ : Interval := ⟨-1, -(1 / 3), by norm_num⟩
    have hJ₀ : J₀.IsWhite := ⟨by norm_num [J₀], by norm_num [J₀]⟩
    let q : Interval.Emb standard.leftPart.oriented J₀ := Interval.Emb.ofFun
      (fun t => c (t - 2 / 3)) (hc.contDiff.comp (contDiff_id.sub contDiff_const))
      (fun t _ => by rw [deriv_comp_sub_const]; exact (hc.deriv_pos _).ne')
      fun t ht => hrange t ht
    have e₁ : hc.standardEmb.compWhite standard.leftUnit =
        (WhiteEmb.incl (J := J₀) (I := standard) (le_refl (-1 : ℝ)) hJ₀.2).comp q :=
      WhiteEmb.ext (funext fun t => Subtype.ext (show c _ = c _ from congrArg c (by
        show standard.leftPart.sign * (t : ℝ) + -(unitGap : ℝ) = (t : ℝ) - 2 / 3
        rw [show standard.leftPart.sign = (1 : ℝ) from rfl, coe_unitGap, one_mul, sub_eq_add_neg])))
    rw [e₁]
    refine (congrArg (K.upper _ isUpper_standard)
      (D.white_comp (WhiteEmb.incl (le_refl (-1 : ℝ)) hJ₀.2) q x)).trans
      ((K.upper_white hJ₀ isUpper_standard (le_refl (-1 : ℝ)) _).trans
        ((K.white_incl hJ₀ isWhite_gluingWhite (show (-5 / 3 : ℝ) ≤ -1 by norm_num)
          (show (-(1 / 3) : ℝ) ≤ -1 / 3 by norm_num) _).symm.trans
            (congrArg (K.white _ isWhite_gluingWhite) ?_)))
    refine (A.map_comp _ q x).symm.trans
      ((A.map_congr (fun t => ?_) x).trans (A.map_comp toGluingWhite k x))
    show c ((t : ℝ) - 2 / 3) = c ((t : ℝ) - 2 / 3) + 1 + -1
    ring
  · show K.upper _ isUpper_standard (D.map hc.standardEmb (D.map standard.rightIncl y))
        (K.secondBimodule.left (S'.coord (X := H.firstBimodule) U hU ξ) η) =
      K.secondBimodule.left (S'.coord (X := H.firstBimodule) U hU ξ)
        (K.upper _ isUpper_rightPart y η)
    have e₁ : K.upper _ isUpper_standard (D.map hc.standardEmb (D.map standard.rightIncl y)) =
        K.upper _ isUpper_rightPart y := by
      rw [← D.map_comp]
      refine (K.upper_map_congr isUpper_rightPart isUpper_standard
        (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) (le_refl (1 : ℝ)) (Emb.id _) _ (fun t => ?_) y).trans
        (by rw [D.map_id])
      show c (t : ℝ) = t
      exact hid _ (by linarith [show -(1 / 3) ≤ (t : ℝ) from t.2.1])
    rw [e₁]
    exact congrArg (fun T : K.space →L[ℂ] K.space => T η)
      (K.white_upper_comm isWhite_gluingWhite isUpper_rightPart
        (show (-1 / 3 : ℝ) ≤ -(1 / 3) by norm_num) _ y).symm

variable {D' : BicolouredNet B A}

/-- **Realisation on the right.** A vacuum sector of `D'` glued to a circle of the vacuum is that
sector, and the interval padded on the black side acts through a collapse. -/
theorem exists_realised_rightUnit (hA : A.IsConformal) {C : Net.CircleRep A} (hC : C.IsVacuum)
    {H : Sector D' D'} (hH : H.IsVacuum)
    {K : Sector (BicolouredNet.identity A) (BicolouredNet.identity A)} (W : C.space ≃ₗᵢ[ℂ] K.space)
    (hup : ∀ hJ x v, W (C.act standard.rightPart.oriented hJ x v) =
      K.upper _ isUpper_rightPart x (W v))
    (hwh : ∀ hJ x v, W (C.act gluingWhite hJ x v) = K.white _ isWhite_gluingWhite x (W v)) :
    ∃ (G : Gluing H K)
      (π : ((D'.padded 0 unitGap).alg standard).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space)),
      Function.Injective π ∧ IsNormalMap (fun x => π x) ∧
        (∀ x, G.ActsOnFirst (H.upper _ isUpper_leftPart x)
          (π (D'.map standard.leftIncl x))) ∧
        ∀ y, G.ActsOnSecond (K.upper _ isUpper_rightPart y)
          (π (D'.black standard.rightUnit y)) := by
  obtain ⟨Φ, c, hΦ, hc, hid, hlin, hinv⟩ := exists_gluing_collapse
  have hΨ : IsCircleDiffeo fun v => -Φ (2 - v) := by
    refine ⟨(hΦ.contDiff.comp (contDiff_const.sub contDiff_id)).neg, fun v => ?_, fun v => ?_⟩
    · rw [deriv.fun_neg, deriv_comp_const_sub, neg_neg]
      exact hΦ.deriv_pos _
    · have h := hΦ.map_add_four (2 - (v + 4))
      rw [show 2 - (v + 4) + 4 = 2 - v by ring] at h
      linarith
  obtain ⟨S, U₀, hl, hr⟩ := hC.exists_unitary_reflected hA hΨ
  let β : Interval.Emb gluingInterval upperHalf := Interval.affine gluingInterval upperHalf
  have hβ : β.IsPreserving := Interval.isPreserving_affine _ _
  have hβv : ∀ t, (β t : ℝ) = 3 / 2 * t := fun t => by
    rw [show (β t : ℝ) = _ from Interval.coe_affine_apply gluingInterval upperHalf t]
    norm_num [gluingInterval, upperHalf]
    ring
  have hb : Function.Bijective (A.normalMapHom β hβ).toStarAlgHom := by
    refine ⟨A.map_injective β, fun y => ⟨A.map (Interval.affine upperHalf gluingInterval) y, ?_⟩⟩
    show A.map β (A.map _ y) = y
    rw [← A.map_comp, Interval.affine_comp_affine_self, A.map_id]
  let S' : StandardForm (A.alg gluingInterval).alg := S.pullback (A.normalMapHom β hβ) hb
  let U : S'.space ≃ₗᵢ[ℂ] K.space := U₀.trans W
  -- the white arc, from the left
  let f : Interval.Emb upperHalf gluingWhite := Interval.Emb.ofFun (fun t => -Φ (2 - t))
    hΨ.contDiff (fun t _ => (hΨ.deriv_pos t).ne') fun t ht => by
      obtain ⟨h₁, h₂⟩ : -1 ≤ t ∧ t ≤ 1 := ht
      show -Φ (2 - t) ∈ Icc (-5 / 3 : ℝ) (-1 / 3)
      rw [hlin _ ⟨by linarith, by linarith⟩]
      constructor <;> linarith
  have hgW : gluingWhite.hi - gluingWhite.lo < 4 := by norm_num [gluingWhite]
  have hU : ∀ n v, U (S'.rep n v) = K.secondBimodule.left n (U v) := fun n v => by
    show W (U₀ (S.rep (A.map β n) v)) =
      K.white _ isWhite_gluingWhite (A.map toGluingWhite n) (W (U₀ v))
    refine (congrArg W (hl hgW f (fun _ => rfl) (A.map β n) v)).trans ((hwh hgW _ _).trans ?_)
    rw [← A.map_comp, A.map_congr (g := toGluingWhite) fun t => ?_]
    show -Φ (2 - (β t : ℝ)) = (t : ℝ) + -1
    obtain ⟨h₁, h₂⟩ : -2 / 3 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2 / 3 := t.2
    rw [hβv, hlin _ ⟨by linarith, by linarith⟩]
    ring
  -- the rest of the circle, from the right
  let J : Interval := ⟨-Φ 1, -Φ (-1), neg_lt_neg (hΦ.strictMono (by norm_num))⟩
  have hJ : J.hi - J.lo < 4 := by
    show -Φ (-1) - -Φ 1 < 4
    linarith [hΦ.strictMono (show (1 : ℝ) < -1 + 4 by norm_num), hΦ.map_add_four (-1)]
  let e : Interval.Emb upperHalf J := Interval.Emb.ofFun (fun t => -Φ t) hΦ.contDiff.neg
    (fun t _ => by rw [deriv.fun_neg]; exact (neg_lt_zero.2 (hΦ.deriv_pos t)).ne)
    fun t ht => ⟨neg_le_neg (hΦ.strictMono.monotone ht.2),
      neg_le_neg (hΦ.strictMono.monotone ht.1)⟩
  have hlo : c (-1 - 2 / 3) = -1 := by
    rw [hc.apply_of_le _ (by rw [coe_unitGap]), coe_unitGap]
    ring
  have hrange : ∀ t ∈ Icc (-(1 / 3) : ℝ) 1, c (-t - 2 / 3) ∈ Icc (-1 : ℝ) (-(1 / 3)) :=
    fun t ht => ⟨hlo ▸ hc.strictMono.monotone (by linarith [ht.2]),
      (hc.strictMono.monotone (show -t - 2 / 3 ≤ -(1 / 3) by linarith [ht.1])).trans_eq
        (hid _ (by norm_num))⟩
  have hs : ContDiff ℝ ∞ fun t : ℝ => c (-t - 2 / 3) :=
    hc.contDiff.comp (contDiff_neg.sub contDiff_const)
  have hd : ∀ t : ℝ, deriv (fun t : ℝ => c (-t - 2 / 3)) t < 0 := fun t => by
    rw [show (fun t : ℝ => c (-t - 2 / 3)) = fun t => c (-(2 / 3) - t) from
      funext fun t => congrArg c (by ring), deriv_comp_const_sub]
    exact neg_lt_zero.2 (hc.deriv_pos _)
  let k : Interval.Emb standard.rightPart.oriented gluingInterval := Interval.Emb.ofFun
    (fun t => c (-t - 2 / 3) + 1) (hs.add contDiff_const)
    (fun t _ => by rw [deriv_add_const]; exact (hd t).ne)
    fun t ht => ⟨show (-2 / 3 : ℝ) ≤ c (-t - 2 / 3) + 1 by linarith [(hrange t ht).1],
      show c (-t - 2 / 3) + 1 ≤ (2 / 3 : ℝ) by linarith [(hrange t ht).2]⟩
  have hR : standard.rightPart.oriented.hi - standard.rightPart.oriented.lo < 4 := by
    norm_num [BiInterval.oriented, standard, rightPart]
  have hk : ∀ y v, U ((S'.right (A.map k y)).unop v) = K.upper _ isUpper_rightPart y (U v) :=
    fun y v => by
    show W (U₀ ((S.right (A.map β (A.map k y))).unop v)) = _
    refine (congrArg W (hr hJ e (fun t => congrArg Neg.neg (congrArg Φ
      (sub_sub_cancel (2 : ℝ) (t : ℝ)).symm)) (A.map β (A.map k y)) v)).trans ?_
    rw [← A.map_comp]
    refine Eq.trans ?_ (hup hR y (U₀ v))
    refine congrArg (fun T : C.space →L[ℂ] C.space => W (T (U₀ v))) ?_
    refine (congrArg (C.act J hJ) (A.map_comp (e.comp β) k y)).symm.trans
      (C.act_incl hR hJ _ (fun t => ?_) y)
    show -Φ (β (k t) : ℝ) = (t : ℝ)
    rw [hβv]
    show -Φ (3 / 2 * (c (-(t : ℝ) - 2 / 3) + 1)) = (t : ℝ)
    obtain ⟨h₁, h₂⟩ : -(1 / 3) ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 := t.2
    rw [hinv (-(t : ℝ)) ⟨by linarith, by linarith⟩, neg_neg]
  have hm := hc.mirror
  let G : Gluing H K :=
    ⟨S', RelativeTensorProduct.ofUnitarySecond H.firstBimodule (Y := K.secondBimodule) U hU⟩
  refine ⟨G, compHom (H.upper _ isUpper_standard) (D'.map hm.standardEmb) (D'.map_oriented _) rfl,
    hH.left_injective.comp (D'.map_injective _),
    isNormalMap_comp (φ := fun z => D'.map hm.standardEmb z)
      (π := fun z => H.upper _ isUpper_standard z) (D'.map_oriented _).normal (H.upper_normal _ _),
    fun x ξ ξ' η hξ => ?_, fun y ξ η => ?_⟩
  · show H.upper _ isUpper_standard (D'.map hm.standardEmb (D'.map standard.leftIncl x))
      (ξ.1 (U.symm η)) = ξ'.1 (U.symm η)
    have e₁ : H.upper _ isUpper_standard (D'.map hm.standardEmb (D'.map standard.leftIncl x)) =
        H.upper _ isUpper_leftPart x := by
      rw [← D'.map_comp]
      refine (H.upper_map_congr isUpper_leftPart isUpper_standard
        (le_refl (-1 : ℝ)) (show (1 / 3 : ℝ) ≤ 1 by norm_num) (Emb.id _) _ (fun t => ?_) x).trans
        (by rw [D'.map_id])
      show -c (-(t : ℝ)) = t
      rw [hid _ (by linarith [show (t : ℝ) ≤ 1 / 3 from t.2.2]), neg_neg]
    rw [e₁]
    exact (congrArg (fun T : S'.space →L[ℂ] H.space => T (U.symm η)) hξ).symm
  · show H.upper _ isUpper_standard (D'.map hm.standardEmb (D'.black standard.rightUnit y))
      (ξ.1 (U.symm η)) =
        ξ.1 (U.symm (K.upper _ isUpper_rightPart y η))
    have e₂ : U.symm (K.upper _ isUpper_rightPart y η) =
        (S'.right (A.map k y)).unop (U.symm η) := by
      refine U.injective ?_
      rw [U.apply_symm_apply]
      exact ((hk y (U.symm η)).trans
        (congrArg (K.upper _ isUpper_rightPart y) (U.apply_symm_apply η))).symm
    rw [e₂]
    refine Eq.trans ?_ (congrArg (fun T : S'.space →L[ℂ] H.space => T (U.symm η))
      (StandardForm.mem_boundedVectors.1 ξ.2 (A.map k y))).symm
    refine congrArg (fun T : H.space →L[ℂ] H.space =>
      T (ξ.1 (U.symm η))) ?_
    show H.upper _ isUpper_standard (D'.map hm.standardEmb (D'.black standard.rightUnit y)) =
      H.black _ isBlack_gluingBlack (A.map toGluingBlack (A.map k y))
    refine (congrArg (H.upper _ isUpper_standard)
      (D'.map_black hm.standardEmb standard.rightUnit y)).symm.trans ?_
    let J₀ : Interval := ⟨1 / 3, 1, by norm_num⟩
    have hJ₀ : J₀.IsBlack := ⟨by norm_num [J₀], by norm_num [J₀]⟩
    let q : Interval.Emb standard.rightPart.oriented J₀ := Interval.Emb.ofFun
      (fun t => -c (-t - 2 / 3)) hs.neg
      (fun t _ => by rw [deriv.fun_neg, ne_eq, neg_eq_zero]; exact (hd t).ne)
      fun t ht => ⟨show (1 / 3 : ℝ) ≤ -c (-t - 2 / 3) by linarith [(hrange t ht).2],
        show -c (-t - 2 / 3) ≤ (1 : ℝ) by linarith [(hrange t ht).1]⟩
    have e₁ : hm.standardEmb.compBlack standard.rightUnit =
        (BlackEmb.incl (J := J₀) (I := standard) hJ₀.1 (le_refl (1 : ℝ))).comp q :=
      BlackEmb.ext (funext fun t => Subtype.ext (show -c (-_) = -c _ from
        congrArg Neg.neg (congrArg c (by
          show -(standard.rightPart.sign * (t : ℝ) + (unitGap : ℝ)) = -(t : ℝ) - 2 / 3
          rw [show standard.rightPart.sign = (1 : ℝ) from rfl, coe_unitGap, one_mul, neg_add']))))
    rw [e₁]
    refine (congrArg (H.upper _ isUpper_standard)
      (D'.black_comp (BlackEmb.incl hJ₀.1 (le_refl (1 : ℝ))) q y)).trans
      ((H.upper_black hJ₀ isUpper_standard (le_refl (1 : ℝ)) _).trans
        ((H.black_incl hJ₀ isBlack_gluingBlack (show (1 / 3 : ℝ) ≤ 1 / 3 from le_rfl)
          (show (1 : ℝ) ≤ 5 / 3 by norm_num) _).symm.trans
            (congrArg (H.black _ isBlack_gluingBlack) ?_)))
    refine (A.map_comp _ q y).symm.trans
      ((A.map_congr (fun t => ?_) y).trans (A.map_comp toGluingBlack k y))
    show -c (-(t : ℝ) - 2 / 3) = 1 - (c (-(t : ℝ) - 2 / 3) + 1)
    ring

end Sector

namespace BicolouredNet

variable {D : BicolouredNet A B}

/-- **Fusion with the identity defect from the left.** It is the defect padded on the white
side. -/
def leftUnitFusion (hA : A.IsConformal) (hD : D.IsDefect)
    (hV : ∃ K : Sector D D, K.IsVacuum) :
    BicolouredNet.Fusion (BicolouredNet.identity A) D (D.padded unitGap 0) where
  left I := (D.white_oriented I.leftUnit).toNormalStarAlgHom I.isPreserving_leftUnit
  right I := (D.map_oriented I.rightIncl).toNormalStarAlgHom rfl
  left_natural {I J} f f' h x :=
    (D.white_comp J.leftUnit f'.oriented x).symm.trans
      ((congrArg (fun g => D.white g x) (leftUnit_natural h)).trans
        (D.map_white (f.pad unitGap 0) I.leftUnit x))
  right_natural {I J} f f' h x :=
    (D.map_comp J.rightIncl f' x).symm.trans
      ((congrArg (fun g => D.map g x) (rightIncl_natural h)).trans
        (D.map_comp (f.pad unitGap 0) I.rightIncl x))
  left_white {J I} g g' h x := by
    show D.white I.leftUnit (A.map (I.leftPart.toOriented.comp g'.toEmb) x) =
      D.white (g.pad unitGap 0) x
    refine (D.white_comp I.leftUnit _ x).symm.trans
      (congrArg (fun k => D.white k x) (WhiteEmb.ext (funext fun t => Subtype.ext ?_)))
    show ((I.leftPart.ofOriented.comp I.leftPart.toOriented) (g'.toFun t) : ℝ) +
      -(unitGap : ℝ) = (g.toFun t : ℝ) - (unitGap : ℝ)
    rw [ofOriented_comp_toOriented]
    show (g'.toFun t : ℝ) + -(unitGap : ℝ) = _
    rw [h, ← sub_eq_add_neg]
  right_black {J I} g g' h x := by
    show D.map I.rightIncl (D.black g' x) = D.black (g.pad unitGap 0) x
    refine (D.map_black I.rightIncl g' x).symm.trans
      (congrArg (fun k => D.black k x) (BlackEmb.ext (funext fun t => Subtype.ext ?_)))
    show (g'.toFun t : ℝ) = (g.toFun t : ℝ) + ((0 : ℝ≥0) : ℝ)
    rw [h, NNReal.coe_zero, add_zero]
  generate I := by
    rw [Set.union_comm]
    exact hD.additivity_white I.rightIncl I.leftUnit (range_rightIncl_union_leftUnit I)
  realised := by
    obtain ⟨S₀, -⟩ := hA.vacuumSectorLo upperHalf (m := 0) (by norm_num [upperHalf])
      (by norm_num [upperHalf])
    obtain ⟨C, hC⟩ := hA.exists_vacuum S₀
    obtain ⟨K, hK⟩ := hV
    exact ⟨C.identitySector, K, hC.isVacuum_identitySector hA, hK,
      Sector.exists_realised_leftUnit (H := C.identitySector) hA hC
        (LinearIsometryEquiv.refl ℂ C.space)
        (fun hJ x v => (congrArg (fun T : C.space →L[ℂ] C.space => T v)
          (C.identitySector_upper standard.leftPart isUpper_leftPart hJ x)).symm)
        (fun hJ x v => (congrArg (fun T : C.space →L[ℂ] C.space => T v)
          (C.identitySector_black gluingBlack isBlack_gluingBlack hJ x)).symm) hK⟩

/-- **Fusion with the identity defect from the right.** It is the defect padded on the black
side. -/
def rightUnitFusion {D : BicolouredNet B A} (hA : A.IsConformal) (hD : D.IsDefect)
    (hV : ∃ H : Sector D D, H.IsVacuum) :
    BicolouredNet.Fusion D (BicolouredNet.identity A) (D.padded 0 unitGap) where
  left I := (D.map_oriented I.leftIncl).toNormalStarAlgHom rfl
  right I := (D.black_oriented I.rightUnit).toNormalStarAlgHom I.isPreserving_rightUnit
  left_natural {I J} f f' h x :=
    (D.map_comp J.leftIncl f' x).symm.trans
      ((congrArg (fun g => D.map g x) (leftIncl_natural h)).trans
        (D.map_comp (f.pad 0 unitGap) I.leftIncl x))
  right_natural {I J} f f' h x :=
    (D.black_comp J.rightUnit f'.oriented x).symm.trans
      ((congrArg (fun g => D.black g x) (rightUnit_natural h)).trans
        (D.map_black (f.pad 0 unitGap) I.rightUnit x))
  left_white {J I} g g' h x := by
    show D.map I.leftIncl (D.white g' x) = D.white (g.pad 0 unitGap) x
    refine (D.map_white I.leftIncl g' x).symm.trans
      (congrArg (fun k => D.white k x) (WhiteEmb.ext (funext fun t => Subtype.ext ?_)))
    show (g'.toFun t : ℝ) = (g.toFun t : ℝ) - ((0 : ℝ≥0) : ℝ)
    rw [h, NNReal.coe_zero, sub_zero]
  right_black {J I} g g' h x := by
    show D.black I.rightUnit (A.map (I.rightPart.toOriented.comp g'.toEmb) x) =
      D.black (g.pad 0 unitGap) x
    refine (D.black_comp I.rightUnit _ x).symm.trans
      (congrArg (fun k => D.black k x) (BlackEmb.ext (funext fun t => Subtype.ext ?_)))
    show ((I.rightPart.ofOriented.comp I.rightPart.toOriented) (g'.toFun t) : ℝ) +
      (unitGap : ℝ) = (g.toFun t : ℝ) + (unitGap : ℝ)
    rw [ofOriented_comp_toOriented]
    show (g'.toFun t : ℝ) + (unitGap : ℝ) = _
    rw [h]
  generate I := hD.additivity_black I.leftIncl I.rightUnit (range_leftIncl_union_rightUnit I)
  realised := by
    obtain ⟨S₀, -⟩ := hA.vacuumSectorLo upperHalf (m := 0) (by norm_num [upperHalf])
      (by norm_num [upperHalf])
    obtain ⟨C, hC⟩ := hA.exists_vacuum S₀
    obtain ⟨H, hH⟩ := hV
    exact ⟨H, C.identitySector, hH, hC.isVacuum_identitySector hA,
      Sector.exists_realised_rightUnit (K := C.identitySector) hA hC hH
        (LinearIsometryEquiv.refl ℂ C.space)
        (fun hJ x v => (congrArg (fun T : C.space →L[ℂ] C.space => T v)
          (C.identitySector_upper standard.rightPart isUpper_rightPart hJ x)).symm)
        (fun hJ x v => (congrArg (fun T : C.space →L[ℂ] C.space => T v)
          (C.identitySector_white gluingWhite isWhite_gluingWhite hJ x)).symm)⟩

/-- **The identity sector on the left.** A vacuum sector read through a left collapse. -/
theorem isLeftIdentity_collapsed (hA : A.IsConformal) (hD : D.IsDefect)
    (hV : ∃ K : Sector D D, K.IsVacuum) {H : Sector D D} (hH : H.IsVacuum) {Φ : ℝ → ℝ}
    (hΦ : Sector.IsLeftCollapse Φ) :
    (H.collapsed (isPadCollapse_of_isLeftCollapse hΦ)).IsLeftIdentity
      (leftUnitFusion hA hD hV) := by
  let hc := isPadCollapse_of_isLeftCollapse hΦ
  refine ⟨Φ, hΦ, H, LinearIsometryEquiv.refl ℂ H.space, hc.standardEmb.compWhite standard.leftUnit,
    hc.standardEmb.comp standard.rightIncl, hH, fun u => congrArg Φ ?_, fun u => rfl,
    fun x v => ?_, fun y v => ?_, fun x v => ?_⟩
  · show standard.leftPart.sign * (u : ℝ) + -(unitGap : ℝ) + 1 / 3 = (u : ℝ) - 1 / 3
    rw [show standard.leftPart.sign = (1 : ℝ) from rfl, coe_unitGap]
    ring
  · refine congrArg (fun T : H.space →L[ℂ] H.space => T v) (Eq.trans ?_
      (H.collapsed_upper hc isUpper_standard isUpper_standard hc.standardEmb (fun _ => rfl)
        (D.white standard.leftUnit x)).symm)
    exact congrArg (H.upper _ isUpper_standard) (D.map_white hc.standardEmb standard.leftUnit x)
  · refine congrArg (fun T : H.space →L[ℂ] H.space => T v) (Eq.trans ?_
      (H.collapsed_upper hc isUpper_standard isUpper_standard hc.standardEmb (fun _ => rfl)
        (D.map standard.rightIncl y)).symm)
    exact congrArg (H.upper _ isUpper_standard) (D.map_comp hc.standardEmb standard.rightIncl y)
  · exact congrArg (fun T : H.space →L[ℂ] H.space => T v) (H.collapsed_lower_standard hc x).symm

/-- **The identity sector on the right.** A vacuum sector read through a right collapse. -/
theorem isRightIdentity_collapsed {D : BicolouredNet B A} (hA : A.IsConformal) (hD : D.IsDefect)
    (hV : ∃ H : Sector D D, H.IsVacuum) {H : Sector D D} (hH : H.IsVacuum) {Φ : ℝ → ℝ}
    (hΦ : Sector.IsRightCollapse Φ) :
    (H.collapsed (isPadCollapse_of_isRightCollapse hΦ)).IsRightIdentity
      (rightUnitFusion hA hD hV) := by
  let hc := isPadCollapse_of_isRightCollapse hΦ
  refine ⟨Φ, hΦ, H, LinearIsometryEquiv.refl ℂ H.space, hc.standardEmb.comp standard.leftIncl,
    hc.standardEmb.compBlack standard.rightUnit, hH, fun u => rfl, fun u => congrArg Φ ?_,
    fun x v => ?_, fun y v => ?_, fun x v => ?_⟩
  · show standard.rightPart.sign * (u : ℝ) + (unitGap : ℝ) - 1 / 3 = (u : ℝ) + 1 / 3
    rw [show standard.rightPart.sign = (1 : ℝ) from rfl, coe_unitGap]
    ring
  · refine congrArg (fun T : H.space →L[ℂ] H.space => T v) (Eq.trans ?_
      (H.collapsed_upper hc isUpper_standard isUpper_standard hc.standardEmb (fun _ => rfl)
        (D.map standard.leftIncl x)).symm)
    exact congrArg (H.upper _ isUpper_standard) (D.map_comp hc.standardEmb standard.leftIncl x)
  · refine congrArg (fun T : H.space →L[ℂ] H.space => T v) (Eq.trans ?_
      (H.collapsed_upper hc isUpper_standard isUpper_standard hc.standardEmb (fun _ => rfl)
        (D.black standard.rightUnit y)).symm)
    exact congrArg (H.upper _ isUpper_standard) (D.map_black hc.standardEmb standard.rightUnit y)
  · exact congrArg (fun T : H.space →L[ℂ] H.space => T v) (H.collapsed_lower_standard hc x).symm

end BicolouredNet

end ConformalNet
