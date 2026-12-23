import Canon.Lemmas.ConformalNet.Coercions
import Canon.Lemmas.ConformalNet.Dual.Continuations
import Canon.Lemmas.ConformalNet.Dual.GluingUnique
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionResolution
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorFaithful
import Canon.FieldTheoryResults.ConformalNets.Composition

/-!
# The upper action on a horizontal fusion of sectors

The fused defect is defined on the fusion of two vacuum sectors. Seen from the gluing interval
every sector is cut out of an amplification of a vacuum sector, so the algebra of an interval
around the upper defect point acts on the fusion of any two sectors, the images of the two
defects acting on the two factors.

## Main results

* `FieldTheoryResults.ConformalNets.exists_fused_upper`: this action.
-/

open Set VonNeumannAlgebra ConformalNet
open scoped NNReal

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval

variable {A B C : Net}

/-- A bicoloured interval with its black end moved to `5/3`, past the gluing interval. -/
def toBlackEnd (I : BiInterval) : BiInterval :=
  ⟨⟨I.lo, 5 / 3, by linarith [I.lo_neg]⟩, I.lo_neg, by norm_num, I.positive⟩

/-- A bicoloured interval with its white end moved to `-5/3`, past the gluing interval. -/
def toWhiteEnd (I : BiInterval) : BiInterval :=
  ⟨⟨-(5 / 3), I.hi, by linarith [I.hi_pos]⟩, by norm_num, I.hi_pos, I.positive⟩

/-- An embedding continues by the identity up to `5/3`. -/
theorem exists_toBlackEnd {I J : BiInterval} (f : Emb I J) :
    ∃ f' : Emb (toBlackEnd I) (toBlackEnd J),
      ∀ x : (toBlackEnd I).toInterval.carrier, (0 ≤ (x : ℝ) → (f'.toFun x : ℝ) = x) ∧
        ∀ y : I.toInterval.carrier, (y : ℝ) = x → (y : ℝ) ≤ 0 → (f'.toFun x : ℝ) = f.toFun y := by
  have hb : ((5 / 3 : ℝ≥0) : ℝ) = 5 / 3 := by norm_num
  let e : Emb (toBlackEnd I) (J.pad 0 (5 / 3)) := (f.pad 0 (5 / 3)).comp
    (Emb.incl (show I.lo - ((0 : ℝ≥0) : ℝ) ≤ I.lo by simp)
      (show (5 / 3 : ℝ) ≤ I.hi + ((5 / 3 : ℝ≥0) : ℝ) by linarith [I.hi_pos]))
  have hneg : ∀ (x : (toBlackEnd I).toInterval.carrier) (hx : (x : ℝ) ≤ 0),
      (e.toFun x : ℝ) = f.toFun ⟨x, x.2.1, hx.trans I.hi_pos.le⟩ := fun x hx => by
    refine (Emb.pad_apply_nonpos f _ ⟨x, x.2.1, hx.trans I.hi_pos.le⟩ hx ?_).trans (sub_zero _)
    exact (sub_zero (x : ℝ)).symm
  have hpos : ∀ x : (toBlackEnd I).toInterval.carrier, 0 ≤ (x : ℝ) → (e.toFun x : ℝ) = x :=
    fun x hx => Emb.pad_apply_mid f _ (le_of_eq_of_le neg_zero hx) (x.2.2.trans_eq hb.symm)
  have hm : ∀ x, (e.toFun x : ℝ) ∈ (toBlackEnd J).toInterval.carrier := fun x => by
    refine ⟨(sub_zero J.lo).ge.trans (e.toFun x).2.1, ?_⟩
    rcases lt_or_ge (x : ℝ) 0 with hx | hx
    · exact (e.apply_neg hx).le.trans (show (0 : ℝ) ≤ 5 / 3 by norm_num)
    · exact (hpos x hx).trans_le x.2.2
  refine ⟨⟨⟨fun x => ⟨_, hm x⟩, e.exists_extension⟩, e.eq_self_near⟩, fun x => ⟨hpos x, ?_⟩⟩
  intro y hy h0
  exact (hneg x (hy ▸ h0)).trans (congrArg (fun u => (f.toFun u : ℝ)) (Subtype.ext hy.symm))

/-- An embedding continues by the identity down to `-5/3`. -/
theorem exists_toWhiteEnd {I J : BiInterval} (f : Emb I J) :
    ∃ f' : Emb (toWhiteEnd I) (toWhiteEnd J),
      ∀ x : (toWhiteEnd I).toInterval.carrier, ((x : ℝ) ≤ 0 → (f'.toFun x : ℝ) = x) ∧
        ∀ y : I.toInterval.carrier, (y : ℝ) = x → 0 ≤ (y : ℝ) → (f'.toFun x : ℝ) = f.toFun y := by
  have ha : ((5 / 3 : ℝ≥0) : ℝ) = 5 / 3 := by norm_num
  let e : Emb (toWhiteEnd I) (J.pad (5 / 3) 0) := (f.pad (5 / 3) 0).comp
    (Emb.incl (show I.lo - ((5 / 3 : ℝ≥0) : ℝ) ≤ -(5 / 3) by linarith [I.lo_neg])
      (show I.hi ≤ I.hi + ((0 : ℝ≥0) : ℝ) by simp))
  have hpos : ∀ (x : (toWhiteEnd I).toInterval.carrier) (hx : 0 ≤ (x : ℝ)),
      (e.toFun x : ℝ) = f.toFun ⟨x, I.lo_neg.le.trans hx, x.2.2⟩ := fun x hx => by
    refine (Emb.pad_apply_nonneg f _ ⟨x, I.lo_neg.le.trans hx, x.2.2⟩ hx ?_).trans (add_zero _)
    exact (add_zero (x : ℝ)).symm
  have hneg : ∀ x : (toWhiteEnd I).toInterval.carrier, (x : ℝ) ≤ 0 → (e.toFun x : ℝ) = x :=
    fun x hx => Emb.pad_apply_mid f _ ((congrArg Neg.neg ha).trans_le x.2.1) hx
  have hm : ∀ x, (e.toFun x : ℝ) ∈ (toWhiteEnd J).toInterval.carrier := fun x => by
    refine ⟨?_, (e.toFun x).2.2.trans_eq (add_zero J.hi)⟩
    rcases le_or_gt (x : ℝ) 0 with hx | hx
    · exact x.2.1.trans_eq (hneg x hx).symm
    · exact (show (-(5 / 3) : ℝ) ≤ 0 by norm_num).trans (e.apply_pos hx).le
  refine ⟨⟨⟨fun x => ⟨_, hm x⟩, e.exists_extension⟩, e.eq_self_near⟩, fun x => ⟨hneg x, ?_⟩⟩
  intro y hy h0
  exact (hpos x (hy ▸ h0)).trans (congrArg (fun u => (f.toFun u : ℝ)) (Subtype.ext hy.symm))

variable {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C} {F : BicolouredNet A C}

/-- An upper left part commutes with the gluing interval of the first sector. -/
theorem upper_leftPart_comp_right (H : Sector D₁ E₁) {I : BiInterval} (hI : I.IsUpper)
    (x : (D₁.alg I.leftPart).Elements) (y : (B.alg gluingInterval).Elements) :
    H.upper _ (IsUpper.leftPart hI) x ∘L (H.firstBimodule.right y).unop =
      (H.firstBimodule.right y).unop ∘L H.upper _ (IsUpper.leftPart hI) x :=
  (H.black_upper_comm isBlack_gluingBlack (IsUpper.leftPart hI)
    (show (1 / 3 : ℝ) ≤ 1 / 3 from le_rfl) (B.map toGluingBlack y) x).symm

/-- An upper right part commutes with the gluing interval of the second sector. -/
theorem upper_rightPart_comp_left (K : Sector D₂ E₂) {I : BiInterval} (hI : I.IsUpper)
    (x : (D₂.alg I.rightPart).Elements) (y : (B.alg gluingInterval).Elements) :
    K.upper _ (IsUpper.rightPart hI) x ∘L K.secondBimodule.left y =
      K.secondBimodule.left y ∘L K.upper _ (IsUpper.rightPart hI) x :=
  (K.white_upper_comm isWhite_gluingWhite (IsUpper.rightPart hI)
    (show (-1 / 3 : ℝ) ≤ -(1 / 3) by norm_num) (B.map toGluingWhite y) x).symm

/-- Seen from the gluing interval and an upper left part, a sector is resolved by maps into a
vacuum sector. -/
theorem exists_resolution_first (H : Sector D₁ E₁) {H₀ : Sector D₁ D₁} (hH₀ : H₀.IsVacuum)
    (hB : B.IsConformal) (hD : D₁.IsDefect) {I : BiInterval} (hI : I.IsUpper)
    (f : Emb I standard) (f' : Emb I.leftPart standard.leftPart)
    (hf' : IsLeftContinuation f f') :
    ∃ (κ : Type) (T : κ → (H.space →L[ℂ] H₀.space)), IsResolution T ∧
      (∀ i y, T i ∘L (H.firstBimodule.right y).unop = (H₀.firstBimodule.right y).unop ∘L T i) ∧
      ∀ i x, T i ∘L H.upper _ (IsUpper.leftPart hI) x =
        H₀.upper _ isUpper_leftPart (D₁.map f' x) ∘L T i := by
  obtain ⟨fM, hfM⟩ := exists_toBlackEnd f
  have hM : (toBlackEnd I).IsUpper := ⟨hI.1, hI.2.1, show (5 / 3 : ℝ) < 2 by norm_num⟩
  have hM₀ : (toBlackEnd standard).IsUpper :=
    ⟨rfl, show (-2 : ℝ) < -1 by norm_num, show (5 / 3 : ℝ) < 2 by norm_num⟩
  have hpres : fM.IsPreserving := hI.1
  let π₀ : (D₁.alg (toBlackEnd I)).Elements →⋆ₐ[ℂ] (H₀.space →L[ℂ] H₀.space) :=
    compHom (H₀.upper _ hM₀) (D₁.map fM) (D₁.map_oriented fM) hpres
  have hπ₀ : IsNormalMap fun x => π₀ x :=
    isNormalMap_comp (φ := fun x => D₁.map fM x) (π := fun z => H₀.upper _ hM₀ z)
      (D₁.map_oriented fM).normal (H₀.upper_normal _ _)
  have hinj : Function.Injective π₀ :=
    (injective_upper_of_lo hH₀ hB hD hM₀ le_rfl).comp (D₁.map_injective fM)
  obtain ⟨κ, T, hT, hTπ⟩ :=
    exists_resolution (H.upper _ hM) (H.upper_normal _ hM) π₀ hπ₀ hinj
  refine ⟨κ, T, hT, fun i y => ?_, fun i x => ?_⟩
  · let ι : BlackEmb gluingBlack (toBlackEnd I) :=
      BlackEmb.incl isBlack_gluingBlack.1 (le_refl (5 / 3 : ℝ))
    have h := hTπ i (D₁.black ι (B.map toGluingBlack y))
    show T i ∘L H.black _ isBlack_gluingBlack (B.map toGluingBlack y) =
      H₀.black _ isBlack_gluingBlack (B.map toGluingBlack y) ∘L T i
    rw [← H.upper_black isBlack_gluingBlack hM (le_refl (5 / 3 : ℝ))]
    refine h.trans (congrArg (fun S => S ∘L T i) ?_)
    show H₀.upper _ hM₀ (D₁.map fM (D₁.black ι _)) = _
    rw [← D₁.map_black, show fM.compBlack ι =
      BlackEmb.incl (J := gluingBlack) (I := toBlackEnd standard) isBlack_gluingBlack.1
        (le_refl (5 / 3 : ℝ)) from
      BlackEmb.ext (funext fun t => Subtype.ext
        ((hfM _).1 (isBlack_gluingBlack.1.le.trans t.2.1)))]
    exact H₀.upper_black isBlack_gluingBlack hM₀ _ _
  · let j : Emb I.leftPart (toBlackEnd I) :=
      Emb.incl (le_refl I.lo) (show (1 / 3 : ℝ) ≤ 5 / 3 by norm_num)
    let j₀ : Emb standard.leftPart (toBlackEnd standard) :=
      Emb.incl (le_refl standard.lo) (show (1 / 3 : ℝ) ≤ 5 / 3 by norm_num)
    have h := hTπ i (D₁.map j x)
    refine ((congrArg (fun S => T i ∘L S) (H.upper_incl (IsUpper.leftPart hI) hM _ _ x)).symm.trans
      h).trans (congrArg (fun S => S ∘L T i) ?_)
    show H₀.upper _ hM₀ (D₁.map fM (D₁.map j x)) = _
    rw [← D₁.map_comp, show fM.comp j = j₀.comp f' from Emb.ext (funext fun t => Subtype.ext ?_),
      D₁.map_comp]
    · exact H₀.upper_incl isUpper_leftPart hM₀ _ _ _
    · show (fM.toFun (j.toFun t) : ℝ) = (f'.toFun t : ℝ)
      rcases le_total (t : ℝ) 0 with ht | ht
      · have hy : (t : ℝ) ∈ I.toInterval.carrier := ⟨t.2.1, ht.trans I.hi_pos.le⟩
        rw [(hfM (j.toFun t)).2 ⟨t, hy⟩ rfl ht, (hf' t).2 ⟨t, hy⟩ rfl ht]
      · rw [(hfM (j.toFun t)).1 ht, (hf' t).1 ht]
        rfl

/-- Seen from the gluing interval and an upper right part, a sector is resolved by maps into a
vacuum sector. -/
theorem exists_resolution_second (K : Sector D₂ E₂) {K₀ : Sector D₂ D₂} (hK₀ : K₀.IsVacuum)
    (hB : B.IsConformal) (hD : D₂.IsDefect) {I : BiInterval} (hI : I.IsUpper)
    (f : Emb I standard) (f' : Emb I.rightPart standard.rightPart)
    (hf' : IsRightContinuation f f') :
    ∃ (κ : Type) (T : κ → (K.space →L[ℂ] K₀.space)), IsResolution T ∧
      (∀ i n, T i ∘L K.secondBimodule.left n = K₀.secondBimodule.left n ∘L T i) ∧
      ∀ i x, T i ∘L K.upper _ (IsUpper.rightPart hI) x =
        K₀.upper _ isUpper_rightPart (D₂.map f' x) ∘L T i := by
  obtain ⟨fM, hfM⟩ := exists_toWhiteEnd f
  have hM : (toWhiteEnd I).IsUpper := ⟨hI.1, show (-2 : ℝ) < -(5 / 3) by norm_num, hI.2.2⟩
  have hM₀ : (toWhiteEnd standard).IsUpper :=
    ⟨rfl, show (-2 : ℝ) < -(5 / 3) by norm_num, show (1 : ℝ) < 2 by norm_num⟩
  have hpres : fM.IsPreserving := hI.1
  let π₀ : (D₂.alg (toWhiteEnd I)).Elements →⋆ₐ[ℂ] (K₀.space →L[ℂ] K₀.space) :=
    compHom (K₀.upper _ hM₀) (D₂.map fM) (D₂.map_oriented fM) hpres
  have hπ₀ : IsNormalMap fun x => π₀ x :=
    isNormalMap_comp (φ := fun x => D₂.map fM x) (π := fun z => K₀.upper _ hM₀ z)
      (D₂.map_oriented fM).normal (K₀.upper_normal _ _)
  have hinj : Function.Injective π₀ :=
    (injective_upper_of_hi hK₀ hB hD hM₀ le_rfl).comp (D₂.map_injective fM)
  obtain ⟨κ, T, hT, hTπ⟩ :=
    exists_resolution (K.upper _ hM) (K.upper_normal _ hM) π₀ hπ₀ hinj
  have hlo : (-(5 / 3) : ℝ) ≤ -5 / 3 := by norm_num
  refine ⟨κ, T, hT, fun i n => ?_, fun i x => ?_⟩
  · let ι : WhiteEmb gluingWhite (toWhiteEnd I) := WhiteEmb.incl hlo isWhite_gluingWhite.2
    have h := hTπ i (D₂.white ι (B.map toGluingWhite n))
    show T i ∘L K.white _ isWhite_gluingWhite (B.map toGluingWhite n) =
      K₀.white _ isWhite_gluingWhite (B.map toGluingWhite n) ∘L T i
    rw [← K.upper_white isWhite_gluingWhite hM hlo]
    refine h.trans (congrArg (fun S => S ∘L T i) ?_)
    show K₀.upper _ hM₀ (D₂.map fM (D₂.white ι _)) = _
    rw [← D₂.map_white, show fM.compWhite ι =
      WhiteEmb.incl (J := gluingWhite) (I := toWhiteEnd standard) hlo isWhite_gluingWhite.2 from
      WhiteEmb.ext (funext fun t => Subtype.ext
        ((hfM _).1 (t.2.2.trans isWhite_gluingWhite.2.le)))]
    exact K₀.upper_white isWhite_gluingWhite hM₀ _ _
  · let j : Emb I.rightPart (toWhiteEnd I) :=
      Emb.incl (show (-(5 / 3) : ℝ) ≤ -(1 / 3) by norm_num) (le_refl I.hi)
    let j₀ : Emb standard.rightPart (toWhiteEnd standard) :=
      Emb.incl (show (-(5 / 3) : ℝ) ≤ -(1 / 3) by norm_num) (le_refl standard.hi)
    have h := hTπ i (D₂.map j x)
    refine ((congrArg (fun S => T i ∘L S) (K.upper_incl (IsUpper.rightPart hI) hM _ _ x)).symm.trans
      h).trans (congrArg (fun S => S ∘L T i) ?_)
    show K₀.upper _ hM₀ (D₂.map fM (D₂.map j x)) = _
    rw [← D₂.map_comp, show fM.comp j = j₀.comp f' from Emb.ext (funext fun t => Subtype.ext ?_),
      D₂.map_comp]
    · exact K₀.upper_incl isUpper_rightPart hM₀ _ _ _
    · show (fM.toFun (j.toFun t) : ℝ) = (f'.toFun t : ℝ)
      rcases le_total (t : ℝ) 0 with ht | ht
      · rw [(hfM (j.toFun t)).1 ht, (hf' t).1 ht]
        rfl
      · have hy : (t : ℝ) ∈ I.toInterval.carrier := ⟨I.lo_neg.le.trans ht, t.2.2⟩
        rw [(hfM (j.toFun t)).2 ⟨t, hy⟩ rfl ht, (hf' t).2 ⟨t, hy⟩ rfl ht]

/-- An operator that acts on the first factor is the induced map. -/
theorem eq_mapFirst_of_actsOnFirst {H : Sector D₁ E₁} {K : Sector D₂ E₂} (G : Sector.Gluing H K)
    {a : H.space →L[ℂ] H.space}
    (ha : ∀ y, a ∘L (H.firstBimodule.right y).unop = (H.firstBimodule.right y).unop ∘L a)
    {T : G.space →L[ℂ] G.space} (h : G.ActsOnFirst a T) :
    T = G.product.mapFirst G.product a ha :=
  G.product.ext_tmul fun ξ η => by
    refine Eq.trans ?_ (G.product.mapFirst_tmul G.product a ha ξ η).symm
    exact h ξ _ η rfl

/-- **The fused defect acts around the upper defect point of a fusion of sectors.** -/
theorem exists_fused_upper (φ : BicolouredNet.Fusion D₁ D₂ F) {H : Sector D₁ E₁}
    {K : Sector D₂ E₂} (G : Sector.Gluing H K) (hB : B.IsConformal) (hD₁ : D₁.IsDefect)
    (hD₂ : D₂.IsDefect) {I : BiInterval} (hI : I.IsUpper) :
    ∃ Φ : (F.alg I).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space), IsNormalMap (fun z => Φ z) ∧
      (∀ x, G.ActsOnFirst (H.upper _ (IsUpper.leftPart hI) x) (Φ (φ.left I x))) ∧
        ∀ y, G.ActsOnSecond (K.upper _ (IsUpper.rightPart hI) y) (Φ (φ.right I y)) := by
  obtain ⟨H₀, K₀, hH₀, hK₀, G₀, π, -, hπn, hπ₁, hπ₂⟩ := φ.realised
  -- the realisation over the standard form of `G`
  let R₀ := VonNeumannAlgebra.ConnesFusion.fusion G.std H₀.firstBimodule K₀.secondBimodule
  let G₀' : Sector.Gluing H₀ K₀ := ⟨G.std, R₀⟩
  obtain ⟨e, he₁, he₂⟩ := G₀.exists_transport_both G₀' (LinearIsometryEquiv.refl ℂ _)
    (fun _ _ => rfl) (LinearIsometryEquiv.refl ℂ _) (fun _ _ => rfl)
  obtain ⟨f⟩ := I.nonempty_emb (J := standard) (le_refl (-1 : ℝ)) (le_refl (1 : ℝ))
  have hfp : f.IsPreserving := hI.1
  obtain ⟨f₁, hf₁⟩ := f.exists_isLeftContinuation
  obtain ⟨f₂, hf₂⟩ := f.exists_isRightContinuation
  let π₁ : (F.alg I).Elements →⋆ₐ[ℂ] (G₀'.space →L[ℂ] G₀'.space) :=
    e.conjStarAlgEquiv.toStarAlgHom.comp (compHom π (F.map f) (F.map_oriented f) hfp)
  have hπ₁n : IsNormalMap fun z => π₁ z := by
    have h := (isNormalMap_comp (φ := fun z => F.map f z) (π := fun z => π z)
      (F.map_oriented f).normal hπn).compress
      (e.symm.toContinuousLinearEquiv : G₀'.space →L[ℂ] G₀.space)
      e.symm.toLinearIsometry.norm_toContinuousLinearMap_le
    rwa [e.symm.adjoint_eq_symm] at h
  have hcL : ∀ x y, H₀.upper _ isUpper_leftPart x ∘L (H₀.firstBimodule.right y).unop =
      (H₀.firstBimodule.right y).unop ∘L H₀.upper _ isUpper_leftPart x :=
    fun x y => upper_leftPart_comp_right H₀ isUpper_standard x y
  have hcR : ∀ x n, K₀.upper _ isUpper_rightPart x ∘L K₀.secondBimodule.left n =
      K₀.secondBimodule.left n ∘L K₀.upper _ isUpper_rightPart x :=
    fun x n => upper_rightPart_comp_left K₀ isUpper_standard x n
  have hl₀ : ∀ x, π₁ (φ.left I x) =
      R₀.mapFirst R₀ (H₀.upper _ isUpper_leftPart (D₁.map f₁ x)) (hcL _) := fun x => by
    refine eq_mapFirst_of_actsOnFirst G₀' (hcL _) ?_
    show G₀'.ActsOnFirst _ (e.conjStarAlgEquiv (π (F.map f (φ.left I x))))
    rw [← φ.left_natural f f₁ hf₁]
    exact he₁ _ _ _ (fun v => rfl) (hπ₁ _)
  have hr₀ : ∀ y, π₁ (φ.right I y) =
      R₀.mapSecond R₀ (K₀.upper _ isUpper_rightPart (D₂.map f₂ y)) (hcR _) := fun y => by
    refine G₀'.actsOnSecond_unique (b := K₀.upper _ isUpper_rightPart (D₂.map f₂ y)) ?_
      fun ξ η => R₀.mapSecond_tmul R₀ _ _ ξ η
    show G₀'.ActsOnSecond _ (e.conjStarAlgEquiv (π (F.map f (φ.right I y))))
    rw [← φ.right_natural f f₂ hf₂]
    exact he₂ _ _ _ (fun v => rfl) (hπ₂ _)
  -- first the sector `H`
  obtain ⟨κ, T, hT, hTr, hTa⟩ := exists_resolution_first H hH₀ hB hD₁ hI f f₁ hf₁
  let R₁ := VonNeumannAlgebra.ConnesFusion.fusion G.std H.firstBimodule K₀.secondBimodule
  have hW := hT.mapFirst hTr R₁ R₀
  have hWa : ∀ x i, R₁.mapFirst R₀ (T i) (hTr i) ∘L
      R₁.mapFirst R₁ (H.upper _ (IsUpper.leftPart hI) x) (upper_leftPart_comp_right H hI x) =
        π₁ (φ.left I x) ∘L R₁.mapFirst R₀ (T i) (hTr i) := fun x i => by
    rw [hl₀]
    exact mapFirst_comp_congr (hTa i x)
  have hWb : ∀ y i, R₁.mapFirst R₀ (T i) (hTr i) ∘L
      R₁.mapSecond R₁ (K₀.upper _ isUpper_rightPart (D₂.map f₂ y)) (hcR _) =
        π₁ (φ.right I y) ∘L R₁.mapFirst R₀ (T i) (hTr i) := fun y i => by
    rw [hr₀]
    exact mapFirst_comp_mapSecond
  obtain ⟨π₂', hπ₂'n, hπ₂'⟩ := hW.exists_rep ((φ.generate I).2 (subset_generated _)) π₁ hπ₁n <| by
    rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact ⟨φ.left I x, rfl, _, _, hWa x, fun i => by
        rw [← map_star (φ.left I).toStarAlgHom]; exact hWa (star x) i⟩
    · exact ⟨φ.right I y, rfl, _, _, hWb y, fun i => by
        rw [← map_star (φ.right I).toStarAlgHom]; exact hWb (star y) i⟩
  -- then the sector `K`
  obtain ⟨κ', V, hV, hVl, hVb⟩ := exists_resolution_second K hK₀ hB hD₂ hI f f₂ hf₂
  have hU := hV.mapSecond hVl G.product R₁
  have hUa : ∀ x i, G.product.mapSecond R₁ (V i) (hVl i) ∘L
      G.product.mapFirst G.product (H.upper _ (IsUpper.leftPart hI) x)
        (upper_leftPart_comp_right H hI x) =
        π₂' (φ.left I x) ∘L G.product.mapSecond R₁ (V i) (hVl i) := fun x i => by
    rw [hπ₂' _ _ (hWa x)]
    exact mapFirst_comp_mapSecond.symm
  have hUb : ∀ y i, G.product.mapSecond R₁ (V i) (hVl i) ∘L
      G.product.mapSecond G.product (K.upper _ (IsUpper.rightPart hI) y)
        (upper_rightPart_comp_left K hI y) =
        π₂' (φ.right I y) ∘L G.product.mapSecond R₁ (V i) (hVl i) := fun y i => by
    rw [hπ₂' _ _ (hWb y)]
    exact mapSecond_comp_congr (hVb i y)
  obtain ⟨Φ, hΦn, hΦ⟩ := hU.exists_rep ((φ.generate I).2 (subset_generated _)) π₂' hπ₂'n <| by
    rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact ⟨φ.left I x, rfl, _, _, hUa x, fun i => by
        rw [← map_star (φ.left I).toStarAlgHom]; exact hUa (star x) i⟩
    · exact ⟨φ.right I y, rfl, _, _, hUb y, fun i => by
        rw [← map_star (φ.right I).toStarAlgHom]; exact hUb (star y) i⟩
  refine ⟨Φ, hΦn, fun x => ?_, fun y => ?_⟩
  · rw [hΦ _ _ (hUa x)]
    intro ξ ξ' η hξ
    exact (G.product.mapFirst_tmul G.product _ _ ξ η).trans
      (congrArg (fun ζ => G.product.tmul ζ η) (Subtype.ext hξ.symm))
  · rw [hΦ _ _ (hUb y)]
    exact fun ξ η => G.product.mapSecond_tmul G.product _ _ ξ η

end FieldTheoryResults.ConformalNets
