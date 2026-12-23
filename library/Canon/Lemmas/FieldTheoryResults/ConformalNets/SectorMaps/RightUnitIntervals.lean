/-
Right identity sectors of nets: the action of every interval.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityTwist
import Canon.FieldTheoryResults.ConformalNets.Functors

/-!
# Intervals on right identity sectors

A functor of right identity sectors comes with identifications of the vacuum sectors with the right
identity sectors, which twist the upper half circle by a collapse and keep the lower one. By strong
additivity the actions of all intervals follow: those around the upper defect point and the black
ones are twisted by the same collapse, and the white ones are kept.

## Main results

* `FieldTheoryResults.ConformalNets.IsRightUnitFunctor.twist`: the actions of all these intervals.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard isUpper_standard isLower_standard_reverse)

variable {O : Operations} {A B : FiniteNet} {Φ : ℝ → ℝ}
  {v : ∀ ⦃A B : FiniteNet⦄ (D : Defect A B),
    (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space} {F : DefectObj ⥤ SectorObj}

/-- **Every interval acts on right identity sectors through the collapse**, not only the upper half
circle: the intervals around the upper defect point, the white ones, which the collapse keeps, and
the black ones. -/
theorem IsRightUnitFunctor.twist (hF : IsRightUnitFunctor O Φ v F) (D : Defect A B) :
    (∀ {I J : BiInterval} (hI : I.IsUpper) (hJ : J.IsUpper) (l : BiInterval.Emb I.leftPart J),
      (∀ t, (l.toFun t : ℝ) = Φ (t - 1 / 3)) → ∀ x w,
        v D ((O.vacuum D).sector.upper J hJ (D.net.map l x) w) =
          (O.rightUnit D).sector.upper I hI ((O.fusion D (Defect.identity B)).left I x) (v D w)) ∧
    (∀ {I J : BiInterval} (hI : I.IsUpper) (hJ : J.IsUpper)
      (r : BiInterval.BlackEmb I.rightPart.oriented J),
      (∀ t, (r.toFun t : ℝ) = Φ (t + 1 / 3)) → ∀ y w,
        v D ((O.vacuum D).sector.upper J hJ (D.net.black r y) w) =
          (O.rightUnit D).sector.upper I hI ((O.fusion D (Defect.identity B)).right I y) (v D w)) ∧
    (∀ {K : Interval} (hK : K.IsWhite) x w,
      v D ((O.vacuum D).sector.white K hK x w) = (O.rightUnit D).sector.white K hK x (v D w)) ∧
    ∀ {K K' : Interval} (hK : K.IsBlack) (hK' : K'.IsBlack) (k : Interval.Emb K K'),
      (∀ t, (k t : ℝ) = Φ (t + 1 / 3)) → ∀ y w,
        v D ((O.vacuum D).sector.black K' hK' (B.net.map k y) w) =
          (O.rightUnit D).sector.black K hK y (v D w) := by
  obtain ⟨l₀, r₀, ⟨hΦ, hl₀, hr₀⟩, hv, -⟩ := hF.exists_twist
  obtain ⟨hv₁, hv₂, hv₃⟩ := hv D
  let φ := O.fusion D (Defect.identity B)
  let H := (O.vacuum D).sector
  let R := (O.rightUnit D).sector
  let T : H.space →L[ℂ] R.space := (v D).toContinuousLinearEquiv
  have hm := isPadCollapse_of_isRightCollapse hΦ
  obtain ⟨κ, hκ₁, hκ₂⟩ := φ.exists_iso B.isConformal
    (BicolouredNet.rightUnitFusion B.isConformal D.isDefect (exists_isVacuum D))
  have eL {I K : BiInterval} (f : BiInterval.Emb (I.pad 0 unitGap) K)
      (hf : ∀ t, (f.toFun t : ℝ) = Φ (t - 1 / 3)) (l : BiInterval.Emb I.leftPart K)
      (hl : ∀ t, (l.toFun t : ℝ) = Φ (t - 1 / 3)) (x) :
      D.net.map f (κ.hom I (φ.left I x)) = D.net.map l x := by
    have e : l = f.comp I.leftIncl := BiInterval.Emb.ext (funext fun t =>
      Subtype.ext ((hl t).trans (hf (I.leftIncl.toFun t)).symm))
    rw [e]
    exact (congrArg (D.net.map f) (hκ₁ I x)).trans (D.net.map_comp f I.leftIncl x).symm
  have eR {I K : BiInterval} (hI : I.IsUpper) (f : BiInterval.Emb (I.pad 0 unitGap) K)
      (hf : ∀ t, (f.toFun t : ℝ) = Φ (t - 1 / 3)) (r : BiInterval.BlackEmb I.rightPart.oriented K)
      (hr : ∀ t, (r.toFun t : ℝ) = Φ (t + 1 / 3)) (y) :
      D.net.map f (κ.hom I (φ.right I y)) = D.net.black r y := by
    have e : r = f.compBlack I.rightUnit := by
      refine BiInterval.BlackEmb.ext (funext fun t => Subtype.ext ((hr t).trans ?_))
      refine Eq.trans (congrArg Φ ?_) (hf (I.rightUnit.toFun t)).symm
      show (t : ℝ) + 1 / 3 = I.rightPart.sign * (t : ℝ) + (unitGap : ℝ) - 1 / 3
      rw [show I.rightPart.sign = 1 from if_pos hI.1, coe_unitGap]
      ring
    rw [e]
    exact (congrArg (D.net.map f) (hκ₂ I y)).trans (D.net.map_black f I.rightUnit y).symm
  let L := (H.collapsed hm).congrUpper κ
  have hL {I K : BiInterval} (hI : I.IsUpper) (hK : K.IsUpper)
      (f : BiInterval.Emb (I.pad 0 unitGap) K) (hf : ∀ t, (f.toFun t : ℝ) = Φ (t - 1 / 3)) (z) :
      L.upper I hI z = H.upper K hK (D.net.map f (κ.hom I z)) :=
    H.collapsed_upper hm hI hK f hf _
  have hu (z) : T ∘L L.upper _ isUpper_standard z = R.upper _ isUpper_standard z ∘L T := by
    refine Sector.comp_eq_of_generated
      (f₁ := (φ.left standard).toStarAlgHom.toAlgHom.toLinearMap)
      (f₂ := (φ.right standard).toStarAlgHom.toAlgHom.toLinearMap)
      (L.upper_normal _ _) (R.upper_normal _ _)
      (map_star (φ.left _).toStarAlgHom) (map_star (φ.right _).toStarAlgHom) (φ.generate standard) T
      (fun x => ?_) (fun y => ?_) z
    · refine (congrArg (T ∘L ·) (hL isUpper_standard isUpper_standard hm.standardEmb
        (fun _ => rfl) _)).trans ?_
      refine ContinuousLinearMap.ext fun w => ?_
      refine Eq.trans ?_ (hv₁ x w)
      exact congrArg (fun z => v D (H.upper _ isUpper_standard z w))
        (eL hm.standardEmb (fun _ => rfl) l₀ hl₀ x)
    · refine (congrArg (T ∘L ·) (hL isUpper_standard isUpper_standard hm.standardEmb
        (fun _ => rfl) _)).trans ?_
      refine ContinuousLinearMap.ext fun w => ?_
      refine Eq.trans ?_ (hv₂ y w)
      exact congrArg (fun z => v D (H.upper _ isUpper_standard z w))
        (eR isUpper_standard hm.standardEmb (fun _ => rfl) r₀ hr₀ y)
  obtain ⟨g, hg⟩ := Sector.exists_hom_of_halves (H := L) (K := R) A.isConformal B.isConformal
    (O.comp D _).isDefect D.isDefect T hu
    fun y => (congrArg (T ∘L ·) (H.collapsed_lower_standard hm y)).trans
      (ContinuousLinearMap.ext (hv₃ y))
  have hc {t : ℝ} (ht : t < 0) : Φ (t - 1 / 3) = t := by
    obtain ⟨-, -, ε, hε, -, hhi⟩ := hΦ
    have h : -Φ (-(-t + 1 / 3)) = _ := hhi (-t + 1 / 3) (by linarith)
    rw [neg_add, neg_neg, ← sub_eq_add_neg] at h
    linarith
  -- an interval that holds `J` and the collapsed `I`
  have up {I J : BiInterval} (hI : I.IsUpper) (hJ : J.IsUpper) {z : (D.net.alg J).Elements}
      {w : ((O.comp D (Defect.identity B)).net.alg I).Elements}
      (h : ∀ (K : BiInterval) (f : BiInterval.Emb (I.pad 0 unitGap) K) (j : BiInterval.Emb J K),
        (∀ t, (f.toFun t : ℝ) = Φ (t - 1 / 3)) → (∀ t, (j.toFun t : ℝ) = t) →
          D.net.map f (κ.hom I w) = D.net.map j z) (y : H.space) :
      v D (H.upper J hJ z y) = R.upper I hI w (v D y) := by
    let I' := hm.upperTo I
    have hI' : I'.IsUpper := hm.isUpper_upperTo hI
    let K : BiInterval := ⟨⟨min J.lo I'.lo, max J.hi I'.hi,
      (min_le_left _ _).trans_lt (J.lt.trans_le (le_max_left _ _))⟩,
      (min_le_left _ _).trans_lt J.lo_neg, J.hi_pos.trans_le (le_max_left _ _), true⟩
    have hK : K.IsUpper := ⟨rfl, lt_min hJ.2.1 hI'.2.1, max_lt hJ.2.2 hI'.2.2⟩
    let f : BiInterval.Emb (I.pad 0 unitGap) K :=
      (BiInterval.Emb.incl (I := I') (J := K) (min_le_right _ _) (le_max_right _ _)).comp
        (hm.upperEmb I)
    have e := g.comm_upper I hI w
    rw [hL hI hK f (fun _ => rfl) w, h K f (BiInterval.Emb.incl (min_le_left _ _) (le_max_left _ _))
      (fun _ => rfl) fun _ => rfl, H.upper_incl hJ hK, hg] at e
    exact DFunLike.congr_fun e y
  refine ⟨fun {I J} hI hJ l hl x w => up hI hJ (fun K f j hf hj => ?_) w,
    fun {I J} hI hJ r hr x w => up hI hJ (fun K f j hf hj => ?_) w, fun {K} hK x w => ?_,
    fun {K K'} hK hK' k hk y w => ?_⟩
  · exact (eL f hf (j.comp l) (fun t => (hj _).trans (hl t)) x).trans (D.net.map_comp j l x)
  · exact (eR hI f hf (j.compBlack r) (fun t => (hj _).trans (hr t)) x).trans
      (D.net.map_black j r x)
  · let M : Interval := ⟨min K.lo (hm.whiteTo K).lo, max K.hi (hm.whiteTo K).hi,
      (min_le_left _ _).trans_lt (K.lt.trans_le (le_max_left _ _))⟩
    have hK' := hm.isWhite_whiteTo hK
    have hM : M.IsWhite := ⟨lt_min hK.1 hK'.1, max_lt hK.2 hK'.2⟩
    have e := g.comm_white K hK x
    have e' : L.white K hK x = H.white K hK x := by
      refine Eq.trans (H.white_incl hK' hM (min_le_right _ _) (le_max_right _ _) _).symm
        (Eq.trans (congrArg (H.white M hM) ?_)
          (H.white_incl hK hM (min_le_left _ _) (le_max_left _ _) _))
      refine (A.net.map_comp _ _ x).symm.trans (congrArg (fun k => A.net.map k x) ?_)
      refine Interval.Emb.ext (funext fun t => Subtype.ext ?_)
      show Φ ((t : ℝ) - ((0 : NNReal) : ℝ) - 1 / 3) = t
      rw [NNReal.coe_zero, sub_zero, hc (t.2.2.trans_lt hK.2)]
    rw [e', hg] at e
    exact DFunLike.congr_fun e w
  · let M : Interval := ⟨min K'.lo (hm.blackTo K).lo, max K'.hi (hm.blackTo K).hi,
      (min_le_left _ _).trans_lt (K'.lt.trans_le (le_max_left _ _))⟩
    have hKt := hm.isBlack_blackTo hK
    have hM : M.IsBlack := ⟨lt_min hK'.1 hKt.1, max_lt hK'.2 hKt.2⟩
    have e := g.comm_black K hK y
    have e' : L.black K hK y = H.black K' hK' (B.net.map k y) := by
      refine Eq.trans (H.black_incl hKt hM (min_le_right _ _) (le_max_right _ _) _).symm
        (Eq.trans (congrArg (H.black M hM) ?_)
          (H.black_incl hK' hM (min_le_left _ _) (le_max_left _ _) _))
      refine (B.net.map_comp _ _ y).symm.trans (Eq.trans (congrArg (fun k => B.net.map k y) ?_)
        (B.net.map_comp _ k y))
      refine Interval.Emb.ext (funext fun t => Subtype.ext (Eq.trans ?_ (hk t).symm))
      show Φ ((t : ℝ) + (unitGap : ℝ) - 1 / 3) = _
      rw [coe_unitGap]
      congr 1
      ring
    rw [e', hg] at e
    exact DFunLike.congr_fun e w

end FieldTheoryResults.ConformalNets

end
