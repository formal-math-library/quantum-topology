/-
The sector read from the outer circle of a glued annulus.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleCoordinate
import Canon.Lemmas.ConformalNet.Dual.CircleMoves
import Canon.Lemmas.ConformalNet.Dual.CircleSplit
import Canon.Lemmas.ConformalNet.Dual.FoldedVacuum
import Canon.Lemmas.ConformalNet.Dual.Padded
import Canon.Lemmas.ConformalNet.Dual.UnitCollapse
import Canon.Lemmas.ConformalNet.TensorUnit

/-!
# The sector read from an outer circle

Let an algebra `M` commute with a representation of `A` on the circle, and let a coordinate read
that circle with length `4 + 4/3`. Then the space carries a sector from the product of the
evaluation `r` with a constant defect of `M` to `r` padded by the white segment of a fusion with
an identity defect: an interval around the upper point acts by the double of its white part
together with `M`, one around the lower point by the double of the padded white part.

## Main definitions

* `ConformalNet.Net.IsEvaluation.OuterData`: an algebra commuting with a circle read so.
* `ConformalNet.Net.IsEvaluation.OuterData.sector`: the sector.

## Main results

* `ConformalNet.Net.IsEvaluation.OuterData.sector_upper_first`, `sector_upper_second`: its values
  around the upper point.
-/

open Set VonNeumannAlgebra
open scoped NNReal

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace CircleCoordinate

variable (φ : CircleCoordinate) {P Q : Interval}

/-- Separated intervals of the long circle have separated images. -/
theorem separated_image (h₁ : P.hi < Q.lo) (h₂ : Q.hi < P.lo + φ.period) :
    (φ.image P).Separated (φ.image Q) :=
  ⟨φ.strictMono h₁, (φ.strictMono h₂).trans_eq (φ.periodic _)⟩

/-- Intervals of the long circle with disjoint interiors have images apart. -/
theorem apart_image (h : (P.hi ≤ Q.lo ∧ Q.hi ≤ P.lo + φ.period) ∨
    (Q.hi ≤ P.lo ∧ P.hi ≤ Q.lo + φ.period)) : (φ.image P).Apart (φ.image Q) :=
  h.imp (fun h => ⟨φ.strictMono.monotone h.1, φ.le_add_four h.2⟩)
    fun h => ⟨φ.strictMono.monotone h.1, φ.le_add_four h.2⟩

end CircleCoordinate

namespace Net

variable {A T : Net} {τ : TensorProduct A A.reverse T} {r : BicolouredNet T trivial}

namespace IsEvaluation

/-- An algebra commuting with a representation on the circle, the circle read with length
`4 + 4/3`, and the identification of a constant defect with the algebra. -/
structure OuterData (Cg : CircleRep A) (G : BicolouredNet trivial trivial) where
  /-- The coordinate. -/
  coord : CircleCoordinate
  /-- It has the length of the padded circle. -/
  period_eq : coord.period = 16 / 3
  /-- The algebra. -/
  algebra : VonNeumannAlgebra Cg.space
  /-- It commutes with every arc. -/
  commute_act : ∀ m ∈ algebra, ∀ (J : Interval) (hJ : J.hi - J.lo < 4) x,
    Commute m (Cg.act J hJ x)
  /-- The values of the constant defect in the algebra. -/
  value : ∀ I, (G.alg I).Elements →ₗ[ℂ] algebra.toStarSubalgebra
  /-- They are oriented. -/
  value_oriented : ∀ I, IsOrientedHom (N := ⟨Cg.space, algebra⟩) (I.positive = true) (value I)
  /-- They do not move. -/
  value_map : ∀ {I J : BiInterval} (f : BiInterval.Emb I J) x, value J (G.map f x) = value I x

namespace OuterData

variable {Cg : CircleRep A} {G : BicolouredNet trivial trivial} {Q : BicolouredNet T trivial}
  (d : OuterData Cg G) (hr : IsEvaluation τ r) (hA : A.IsConformal) {C : CircleRep A}
  (hC : C.IsVacuum)
  (tpQ : BicolouredNet.TensorProduct (TensorUnit.unitRight T) (TensorUnit.unitLeft trivial) r G Q)

/-- The double of a white part is shorter than the long circle. -/
theorem double_length {I : BiInterval} (h : I.IsUpper) :
    I.mirrorWhite.oriented.hi - I.mirrorWhite.oriented.lo < d.coord.period :=
  (BiInterval.mirrorWhite_oriented_length h.2.1).trans (by rw [d.period_eq]; norm_num)

/-- The double of a padded white part is shorter than the long circle. -/
theorem paddedDouble_length {I : BiInterval} (h : I.IsLower) :
    (I.pad unitGap 0).mirrorWhite.oriented.hi - (I.pad unitGap 0).mirrorWhite.oriented.lo <
      (d.coord.translate (-(8 / 3))).period := by
  show _ < d.coord.period
  rw [BiInterval.mirrorWhite_oriented_hi, BiInterval.mirrorWhite_oriented_lo, d.period_eq]
  show -(I.lo - (unitGap : ℝ)) - (I.lo - (unitGap : ℝ)) < 16 / 3
  rw [coe_unitGap]
  linarith [h.2.1]

/-- The two copies of a white interval are separated. -/
theorem separated_white {J : Interval} (h : J.IsWhite) :
    (d.coord.image J).Separated (d.coord.image J.reverse) :=
  d.coord.separated_image (show J.hi < -J.hi by linarith [h.2])
    (show -J.lo < J.lo + d.coord.period by rw [d.period_eq]; linarith [h.1])

variable (τ) in
/-- The action of a white interval: the pair of its copies. -/
def whiteAct (J : Interval) (h : J.IsWhite) :
    (T.alg J).Elements →⋆ₐ[ℂ] (Cg.space →L[ℂ] Cg.space) :=
  Cg.tensorAct hA τ (d.separated_white h) (A.normalMapHom _ (d.coord.isPreserving_emb J))
    (A.normalMapHom _ (d.coord.isPreserving_emb J.reverse))

include hA hC hr in
/-- An interval around the upper point acts by the double of its white part and the algebra. -/
theorem exists_upperAct (I : BiInterval) (h : I.IsUpper) :
    ∃ π : (Q.alg I).Elements →⋆ₐ[ℂ] (Cg.space →L[ℂ] Cg.space), IsNormalMap (fun z => π z) ∧
      (∀ z x, tpQ.iso I z = leftFactor _ x →
        π z = Cg.readAct d.coord _ (d.double_length h) (hr.fold I x)) ∧
      (∀ z y, tpQ.iso I z = rightFactor _ y → π z = d.value I y) ∧
      ∀ S : Set (Cg.space →L[ℂ] Cg.space), (∀ t ∈ S, star t ∈ S) →
        (∀ u, ∀ t ∈ S, Commute t (Cg.readAct d.coord _ (d.double_length h) u)) →
        (∀ m ∈ d.algebra, ∀ t ∈ S, Commute t m) → ∀ z, ∀ t ∈ S, Commute t (π z) := by
  set J := I.mirrorWhite.oriented with hJ
  let L : Interval := ⟨(I.lo - 2) / 2, -((I.lo - 2) / 2), by linarith [h.2.1, I.lo_neg]⟩
  have hlo : J.lo = I.lo := BiInterval.mirrorWhite_oriented_lo I
  have hhi : J.hi = -I.lo := BiInterval.mirrorWhite_oriented_hi I
  have hL : L.hi - L.lo < d.coord.period := by
    show -((I.lo - 2) / 2) - (I.lo - 2) / 2 < d.coord.period
    rw [d.period_eq]
    linarith [h.2.1]
  obtain ⟨f, hf, hfl, hfr⟩ := CircleRep.exists_rep_tensor_commutant hA hC Cg (M := d.algebra)
    (L := d.coord.image J) (K := d.coord.image L) (d.coord.length_lt (d.double_length h))
    (d.coord.length_lt hL)
    (d.coord.strictMono (show (I.lo - 2) / 2 < J.lo by rw [hlo]; linarith [h.2.1]))
    (d.coord.strictMono (show J.hi < -((I.lo - 2) / 2) by rw [hhi]; linarith [h.2.1]))
    fun m hm x => d.commute_act m hm _ _ x
  obtain ⟨Ψ, hΨl, hΨr⟩ := NormalStarAlgHom.exists_tensor
    ((A.normalMapHom _ (d.coord.isPreserving_emb J)).comp (hr.fold I))
    ((d.value_oriented I).toNormalStarAlgHom (N := ⟨Cg.space, d.algebra⟩) h.1)
  refine ⟨(f.comp Ψ.toStarAlgHom).comp (tpQ.iso I).toStarAlgHom, (hf.comp Ψ).comp (tpQ.iso I),
    fun z x hz => ?_, fun z y hz => ?_, fun S hS hl hr' z => ?_⟩
  · show f (Ψ (tpQ.iso I z)) = _
    rw [hz, hΨl, hfl]
    rfl
  · show f (Ψ (tpQ.iso I z)) = _
    rw [hz, hΨr, hfr]
    rfl
  · refine (mem_ofCommutant_of_star_mem hS).1 (IsNormalMap.apply_mem_of_generators
      (M := spatialTensor (A.alg (d.coord.image J)).alg d.algebra) le_rfl f hf (ofCommutant S) ?_ _)
    rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · refine ⟨leftFactor _ ⟨x, hx⟩, rfl, (mem_ofCommutant_of_star_mem hS).2 fun t ht => ?_⟩
      obtain ⟨u, hu⟩ := hA.map_surjective_of_range (d.coord.emb J) (d.coord.isPreserving_emb J)
        (d.coord.range_embTo (L := d.coord.image J) rfl rfl) ⟨x, hx⟩
      rw [hfl, ← hu]
      exact (hl u t ht).eq
    · refine ⟨rightFactor _ ⟨y, hy⟩, rfl, (mem_ofCommutant_of_star_mem hS).2 fun t ht => ?_⟩
      rw [hfr]
      exact (hr' y hy t ht).eq

/-- The action of an interval around the upper point. -/
def upperAct (I : BiInterval) (h : I.IsUpper) :
    (Q.alg I).Elements →⋆ₐ[ℂ] (Cg.space →L[ℂ] Cg.space) :=
  (d.exists_upperAct hr hA hC tpQ I h).choose

/-- It is normal. -/
theorem upperAct_normal (I : BiInterval) (h : I.IsUpper) :
    IsNormalMap fun z => d.upperAct hr hA hC tpQ I h z :=
  (d.exists_upperAct hr hA hC tpQ I h).choose_spec.1

/-- On the evaluation it is the double. -/
theorem upperAct_left {I : BiInterval} (h : I.IsUpper) {z : (Q.alg I).Elements}
    {x : (r.alg I).Elements} (hz : tpQ.iso I z = leftFactor _ x) :
    d.upperAct hr hA hC tpQ I h z = Cg.readAct d.coord _ (d.double_length h) (hr.fold I x) :=
  (d.exists_upperAct hr hA hC tpQ I h).choose_spec.2.1 z x hz

/-- On the constant defect it is the algebra. -/
theorem upperAct_right {I : BiInterval} (h : I.IsUpper) {z : (Q.alg I).Elements}
    {y : (G.alg I).Elements} (hz : tpQ.iso I z = rightFactor _ y) :
    d.upperAct hr hA hC tpQ I h z = d.value I y :=
  (d.exists_upperAct hr hA hC tpQ I h).choose_spec.2.2.1 z y hz

/-- What commutes with the double and the algebra commutes with this action. -/
theorem commute_upperAct {I : BiInterval} (h : I.IsUpper) {S : Set (Cg.space →L[ℂ] Cg.space)}
    (hS : ∀ t ∈ S, star t ∈ S)
    (hl : ∀ u, ∀ t ∈ S, Commute t (Cg.readAct d.coord _ (d.double_length h) u))
    (hm : ∀ m ∈ d.algebra, ∀ t ∈ S, Commute t m) (z : (Q.alg I).Elements) :
    ∀ t ∈ S, Commute t (d.upperAct hr hA hC tpQ I h z) :=
  (d.exists_upperAct hr hA hC tpQ I h).choose_spec.2.2.2 S hS hl hm z

/-- The action of an interval around the lower point. -/
def lowerAct (I : BiInterval) (h : I.IsLower) :
    ((r.padded unitGap 0).alg I).Elements →⋆ₐ[ℂ] (Cg.space →L[ℂ] Cg.space) :=
  (Cg.readAct (d.coord.translate (-(8 / 3))) _ (d.paddedDouble_length h)).comp
    (hr.fold (I.pad unitGap 0)).toStarAlgHom

/-- Isotony of white intervals. -/
theorem whiteAct_incl {J K : Interval} (hJ : J.IsWhite) (hK : K.IsWhite) (h₁ : K.lo ≤ J.lo)
    (h₂ : J.hi ≤ K.hi) (x : (T.alg J).Elements) :
    d.whiteAct τ hA K hK (T.map (Interval.Emb.incl h₁ h₂) x) =
      d.whiteAct τ hA J hJ x := by
  refine Cg.eq_tensorAct hA τ (d.separated_white hJ) _ _ ((d.whiteAct τ hA K hK).comp
    (T.mapHom (Interval.Emb.incl h₁ h₂) (Interval.Emb.isPreserving_incl _ _)))
    ((Cg.tensorAct_normal hA τ _ _ _).comp
      (T.normalMapHom _ (Interval.Emb.isPreserving_incl h₁ h₂))) (fun u => ?_) (fun u => ?_) x
  · show d.whiteAct τ hA K hK (T.map (Interval.Emb.incl h₁ h₂) (τ.first J u)) = _
    rw [τ.map_first]
    refine (Cg.tensorAct_first hA τ _ _ _ _).trans ?_
    exact Cg.readAct_map_eq (φ := d.coord) (ψ := d.coord)
      (by rw [d.period_eq]; linarith [hJ.1, hJ.2]) (by rw [d.period_eq]; linarith [hK.1, hK.2])
      _ (fun _ => rfl) u
  · show d.whiteAct τ hA K hK (T.map (Interval.Emb.incl h₁ h₂) (τ.second J u)) = _
    rw [τ.map_second]
    refine (Cg.tensorAct_second hA τ _ _ _ _).trans ?_
    exact Cg.readAct_map_eq (φ := d.coord) (ψ := d.coord)
      (show -J.lo - -J.hi < _ by rw [d.period_eq]; linarith [hJ.1, hJ.2])
      (show -K.lo - -K.hi < _ by rw [d.period_eq]; linarith [hK.1, hK.2])
      (Interval.Emb.incl h₁ h₂).reverse (fun v => congrArg d.coord.toFun (neg_neg (v : ℝ))) u

/-- Isotony around the upper point. -/
theorem upperAct_incl {I K : BiInterval} (hI : I.IsUpper) (hK : K.IsUpper) (h₁ : K.lo ≤ I.lo)
    (h₂ : I.hi ≤ K.hi) (z : (Q.alg I).Elements) :
    d.upperAct hr hA hC tpQ K hK (Q.map (BiInterval.Emb.incl h₁ h₂) z) =
      d.upperAct hr hA hC tpQ I hI z := by
  let f : NormalStarAlgHom (Q.alg I).alg (Q.alg K).alg :=
    (Q.map_oriented (BiInterval.Emb.incl h₁ h₂)).toNormalStarAlgHom
      (show I.positive = K.positive from hI.1.trans hK.1.symm)
  have hn : IsNormalMap fun w => ((d.upperAct hr hA hC tpQ K hK).comp f.toStarAlgHom) w :=
    (d.upperAct_normal hr hA hC tpQ K hK).comp f
  refine rep_ext_of_tensor (R := Q.alg I) (M := r.alg I) (N := G.alg I) (tpQ.iso I)
    (tpQ.bijective I) (π := (d.upperAct hr hA hC tpQ K hK).comp f.toStarAlgHom) hn
    (d.upperAct_normal hr hA hC tpQ I hI) (fun w x hw => ?_) (fun w y hw => ?_) z
  · show d.upperAct hr hA hC tpQ K hK (Q.map _ w) = _
    rw [d.upperAct_left hr hA hC tpQ hK (tpQ.map_left _ w x hw),
      d.upperAct_left hr hA hC tpQ hI hw, hr.fold_map]
    refine Cg.readAct_map_eq (φ := d.coord) (ψ := d.coord) _ _ _ (fun t => ?_) _
    show d.coord.toFun (K.mirrorWhite.sign * ((BiInterval.Emb.incl h₁ h₂).whiteDouble.toFun
      (I.mirrorWhite.ofOriented t) : ℝ)) = d.coord.toFun t
    rw [← BiInterval.Emb.eq_whiteDouble (G := BiInterval.Emb.incl (I := I.mirrorWhite)
      (J := K.mirrorWhite) h₁ (neg_le_neg h₁)) fun _ _ _ => ⟨id, id⟩]
    show d.coord.toFun (K.mirrorWhite.sign * (I.mirrorWhite.sign * (t : ℝ))) = _
    rw [BiInterval.sign_of_positive (I := I.mirrorWhite) hI.1,
      BiInterval.sign_of_positive (I := K.mirrorWhite) hK.1, one_mul, one_mul]
  · show d.upperAct hr hA hC tpQ K hK (Q.map _ w) = _
    rw [d.upperAct_right hr hA hC tpQ hK (tpQ.map_right _ w y hw),
      d.upperAct_right hr hA hC tpQ hI hw, d.value_map]

/-- Isotony around the lower point. -/
theorem lowerAct_incl {I K : BiInterval} (hI : I.IsLower) (hK : K.IsLower) (h₁ : K.lo ≤ I.lo)
    (h₂ : I.hi ≤ K.hi) (x : ((r.padded unitGap 0).alg I).Elements) :
    d.lowerAct hr K hK ((r.padded unitGap 0).map (BiInterval.Emb.incl h₁ h₂) x) =
      d.lowerAct hr I hI x := by
  show Cg.readAct _ _ (d.paddedDouble_length hK)
      (hr.fold _ (r.map ((BiInterval.Emb.incl h₁ h₂).pad unitGap 0) x)) =
    Cg.readAct _ _ (d.paddedDouble_length hI) (hr.fold _ x)
  have k₁ : (K.pad unitGap 0).lo ≤ (I.pad unitGap 0).lo := sub_le_sub_right h₁ _
  have k₂ : (I.pad unitGap 0).hi ≤ (K.pad unitGap 0).hi := (add_le_add_iff_right _).2 h₂
  have e : (BiInterval.Emb.incl h₁ h₂).pad unitGap 0 =
      BiInterval.Emb.incl (I := I.pad unitGap 0) (J := K.pad unitGap 0) k₁ k₂ := by
    refine BiInterval.Emb.ext (funext fun t => Subtype.ext ?_)
    show ite _ _ _ = (t : ℝ)
    change (if (t : ℝ) ≤ -(unitGap : ℝ) then BiInterval.unpad unitGap 0 t - unitGap
      else if (t : ℝ) ≤ ((0 : ℝ≥0) : ℝ) then (t : ℝ)
        else BiInterval.unpad unitGap 0 t + ((0 : ℝ≥0) : ℝ)) = t
    unfold BiInterval.unpad
    split_ifs <;> ring
  rw [e]
  refine (congrArg (Cg.readAct _ _ (d.paddedDouble_length hK)) (hr.fold_map _ _)).trans ?_
  refine Cg.readAct_map_eq (φ := d.coord.translate _) (ψ := d.coord.translate _) _ _ _
    (fun t => ?_) _
  refine congrArg (d.coord.translate (-(8 / 3))).toFun ?_
  show (K.pad unitGap 0).mirrorWhite.sign * ((BiInterval.Emb.incl k₁ k₂).whiteDouble.toFun
    ((I.pad unitGap 0).mirrorWhite.ofOriented t) :
      ℝ) = t
  rw [← BiInterval.Emb.eq_whiteDouble (G := BiInterval.Emb.incl (I := (I.pad unitGap 0).mirrorWhite)
    (J := (K.pad unitGap 0).mirrorWhite) k₁ (neg_le_neg k₁)) fun _ _ _ => ⟨id, id⟩]
  show (K.pad unitGap 0).mirrorWhite.sign * ((I.pad unitGap 0).mirrorWhite.sign * (t : ℝ)) = t
  rw [BiInterval.sign_of_negative (I := (I.pad unitGap 0).mirrorWhite) hI.1,
    BiInterval.sign_of_negative (I := (K.pad unitGap 0).mirrorWhite) hK.1]
  ring

/-- A white interval above. -/
theorem upperAct_white {J : Interval} {I : BiInterval} (hJ : J.IsWhite) (hI : I.IsUpper)
    (h : I.lo ≤ J.lo) (z : (T.alg J).Elements) :
    d.upperAct hr hA hC tpQ I hI (Q.white (BiInterval.WhiteEmb.incl h hJ.2) z) =
      d.whiteAct τ hA J hJ z := by
  have hg := hI.isPreserving_inclWhite h hJ.2
  let f : NormalStarAlgHom (T.alg J).alg (Q.alg I).alg :=
    (Q.white_oriented (BiInterval.WhiteEmb.incl h hJ.2)).toNormalStarAlgHom hg
  have hn : IsNormalMap fun w => ((d.upperAct hr hA hC tpQ I hI).comp f.toStarAlgHom) w :=
    (d.upperAct_normal hr hA hC tpQ I hI).comp f
  refine Cg.eq_tensorAct hA τ (d.separated_white hJ) _ _
    ((d.upperAct hr hA hC tpQ I hI).comp f.toStarAlgHom) hn (fun u => ?_) (fun u => ?_) z
  · show d.upperAct hr hA hC tpQ I hI (Q.white _ (τ.first J u)) = _
    rw [d.upperAct_left hr hA hC tpQ hI (tpQ.white_left _ _ _ rfl), hr.fold_white_first]
    refine Cg.readAct_map_eq (φ := d.coord) (ψ := d.coord)
      (by rw [d.period_eq]; linarith [hJ.1, hJ.2]) _ _ (fun t => ?_) u
    show d.coord.toFun (I.mirrorWhite.sign * (t : ℝ)) = _
    rw [BiInterval.sign_of_positive (I := I.mirrorWhite) hI.1, one_mul]
  · show d.upperAct hr hA hC tpQ I hI (Q.white _ (τ.second J u)) = _
    rw [d.upperAct_left hr hA hC tpQ hI (tpQ.white_left _ _ _ rfl)]
    refine (congrArg (Cg.readAct _ _ _) (hr.fold_white_second _ u)).trans ?_
    refine Cg.readAct_map_eq (φ := d.coord) (ψ := d.coord)
      (show -J.lo - -J.hi < _ by rw [d.period_eq]; linarith [hJ.1, hJ.2]) _ _ (fun t => ?_) u
    show d.coord.toFun (I.mirrorWhite.sign * -(-(t : ℝ))) = _
    rw [BiInterval.sign_of_positive (I := I.mirrorWhite) hI.1, one_mul, neg_neg]

/-- A white interval below. -/
theorem lowerAct_white {J : Interval} {I : BiInterval} (hJ : J.IsWhite) (hI : I.IsLower)
    (h : I.lo ≤ -2 - J.hi) (z : (T.alg J).Elements) :
    d.lowerAct hr I hI ((r.padded unitGap 0).white (BiInterval.WhiteEmb.below hJ.1 h) z) =
      d.whiteAct τ hA J hJ z := by
  have hg : ((BiInterval.WhiteEmb.below (I := I) hJ.1 h).pad unitGap 0).IsPreserving :=
    BiInterval.WhiteEmb.isPreserving_pad.2 (hI.isPreserving_belowWhite hJ.1 h)
  let f : NormalStarAlgHom (T.alg J).alg (r.alg (I.pad unitGap 0)).alg :=
    (r.white_oriented
      ((BiInterval.WhiteEmb.below (I := I) hJ.1 h).pad unitGap 0)).toNormalStarAlgHom
      hg
  have hn : IsNormalMap fun w => ((d.lowerAct hr I hI).comp f.toStarAlgHom) w :=
    ((Cg.readAct_normal _ _ (d.paddedDouble_length hI)).comp (hr.fold (I.pad unitGap 0))).comp f
  refine Cg.eq_tensorAct hA τ (d.separated_white hJ) _ _
    ((d.lowerAct hr I hI).comp f.toStarAlgHom) hn (fun u => ?_) (fun u => ?_) z
  · show Cg.readAct _ _ (d.paddedDouble_length hI) (hr.fold _ (r.white _ (τ.first J u))) = _
    rw [hr.fold_white_first]
    refine Cg.readAct_map_eq (φ := d.coord) (ψ := d.coord.translate _)
      (by rw [d.period_eq]; linarith [hJ.1, hJ.2]) _ _ (fun t => ?_) u
    show d.coord.toFun ((I.pad unitGap 0).mirrorWhite.sign * (-2 - (t : ℝ) - (unitGap : ℝ)) +
      -(8 / 3)) = d.coord.toFun t
    rw [BiInterval.sign_of_negative (I := (I.pad unitGap 0).mirrorWhite) hI.1, coe_unitGap]
    congr 1
    ring
  · show Cg.readAct _ _ (d.paddedDouble_length hI) (hr.fold _ (r.white _ (τ.second J u))) = _
    refine (congrArg (Cg.readAct _ _ _) (hr.fold_white_second _ u)).trans ?_
    refine Cg.readAct_map (φ := d.coord) (ψ := d.coord.translate _)
      (show -J.lo - -J.hi < _ by rw [d.period_eq]; linarith [hJ.1, hJ.2]) _ _ (-1) (fun t => ?_) u
    show d.coord.toFun ((I.pad unitGap 0).mirrorWhite.sign * -(-2 - -(t : ℝ) - (unitGap : ℝ)) +
      -(8 / 3)) = d.coord.toFun t + 4 * ((-1 : ℤ) : ℝ)
    rw [BiInterval.sign_of_negative (I := (I.pad unitGap 0).mirrorWhite) hI.1, coe_unitGap]
    have e := d.coord.periodic ((t : ℝ) - 16 / 3)
    rw [d.period_eq, sub_add_cancel] at e
    rw [show -1 * -(-2 - -(t : ℝ) - 2 / 3) + -(8 / 3) = (t : ℝ) - 16 / 3 by ring]
    push_cast
    linarith

/-- Locality of white intervals. -/
theorem commute_whiteAct {J K : Interval} (hJ : J.IsWhite) (hK : K.IsWhite) (h : J.hi ≤ K.lo)
    (x : (T.alg J).Elements) (y : (T.alg K).Elements) :
    Commute (d.whiteAct τ hA J hJ x) (d.whiteAct τ hA K hK y) := by
  have := hJ.1
  have := hJ.2
  have := hK.1
  have := hK.2
  have := J.lt
  have := K.lt
  have := d.period_eq
  refine Cg.commute_pairRep_pairRep hA _ _ _ _ _ _ ?_ ?_ ?_ ?_ _ _ <;> refine d.coord.apart_image ?_
  · exact .inl ⟨h, show K.hi ≤ J.lo + _ by linarith⟩
  · exact .inl ⟨show J.hi ≤ -K.hi by linarith, show -K.lo ≤ J.lo + _ by linarith⟩
  · exact .inr ⟨show K.hi ≤ -J.hi by linarith, show -J.lo ≤ K.lo + _ by linarith⟩
  · exact .inr ⟨show -K.lo ≤ -J.hi by linarith, show -J.lo ≤ -K.hi + _ by linarith⟩

/-- The values of a white action commute with what commutes with its two copies. -/
theorem commute_whiteAct_act {J : Interval} (hJ : J.IsWhite) {P : Interval}
    (hP : P.hi - P.lo < 4) (h₁ : P.Apart (d.coord.image J))
    (h₂ : P.Apart (d.coord.image J.reverse)) (u : (A.alg P).Elements)
    (z : (T.alg J).Elements) : Commute (Cg.act P hP u) (d.whiteAct τ hA J hJ z) :=
  Cg.commute_act_pairRep hA _ _ _ hP h₁ h₂ u _

/-- Locality of a white interval and one around the upper point. -/
theorem commute_whiteAct_upperAct {J : Interval} {I : BiInterval} (hJ : J.IsWhite)
    (hI : I.IsUpper) (h : J.hi ≤ I.lo) (x : (T.alg J).Elements) (y : (Q.alg I).Elements) :
    Commute (d.whiteAct τ hA J hJ x) (d.upperAct hr hA hC tpQ I hI y) := by
  have := hJ.1
  have := hJ.2
  have := hI.2.1
  have := I.lo_neg
  have := J.lt
  have := d.period_eq
  have hlo := BiInterval.mirrorWhite_oriented_lo I
  have hhi := BiInterval.mirrorWhite_oriented_hi I
  refine d.commute_upperAct hr hA hC tpQ hI (S := Set.range (d.whiteAct τ hA J hJ))
    (by rintro _ ⟨v, rfl⟩; exact ⟨star v, StarHomClass.map_star _ _⟩) ?_ ?_ y _ ⟨x, rfl⟩
  · rintro u _ ⟨v, rfl⟩
    refine (d.commute_whiteAct_act hA hJ _ (d.coord.apart_image ?_) (d.coord.apart_image ?_)
      _ v).symm
    · exact .inr ⟨show J.hi ≤ _ by linarith, show _ ≤ J.lo + _ by linarith⟩
    · exact .inl ⟨show _ ≤ -J.hi by linarith, show -J.lo ≤ _ by linarith⟩
  · rintro m hm _ ⟨v, rfl⟩
    exact (Cg.commute_pairRep hA _ _ _ (S := (d.algebra : Set (Cg.space →L[ℂ] Cg.space)))
      (fun t ht => star_mem ht) (fun w t ht => d.commute_act t ht _ _ w)
      (fun w t ht => d.commute_act t ht _ _ w) _ m hm).symm

/-- Locality of a white interval and one around the lower point. -/
theorem commute_whiteAct_lowerAct {J : Interval} {I : BiInterval} (hJ : J.IsWhite)
    (hI : I.IsLower) (h : -2 - J.lo ≤ I.lo) (x : (T.alg J).Elements)
    (y : ((r.padded unitGap 0).alg I).Elements) :
    Commute (d.whiteAct τ hA J hJ x) (d.lowerAct hr I hI y) := by
  have := hJ.1
  have := hJ.2
  have := hI.2.1
  have := I.lo_neg
  have := J.lt
  have := d.period_eq
  have hlo : (I.pad unitGap 0).mirrorWhite.oriented.lo = I.lo - 2 / 3 := by
    rw [BiInterval.mirrorWhite_oriented_lo]; rfl
  have hhi : (I.pad unitGap 0).mirrorWhite.oriented.hi = -(I.lo - 2 / 3) := by
    rw [BiInterval.mirrorWhite_oriented_hi]; rfl
  refine (d.commute_whiteAct_act hA hJ _ ?_ ?_ _ x).symm
  · refine Or.inl ⟨d.coord.strictMono.monotone
      (show _ + -(8 / 3) ≤ J.lo by linarith), d.coord.le_add_four ?_⟩
    show J.hi ≤ _ + -(8 / 3) + d.coord.period
    linarith
  · refine Or.inl ⟨d.coord.strictMono.monotone
      (show _ + -(8 / 3) ≤ -J.hi by linarith), d.coord.le_add_four ?_⟩
    show -J.lo ≤ _ + -(8 / 3) + d.coord.period
    linarith

/-- Locality of intervals around the two points. -/
theorem commute_upperAct_lowerAct {I K : BiInterval} (hI : I.IsUpper) (hK : K.IsLower)
    (h : -2 ≤ I.lo + K.lo) (x : (Q.alg I).Elements)
    (y : ((r.padded unitGap 0).alg K).Elements) :
    Commute (d.upperAct hr hA hC tpQ I hI x) (d.lowerAct hr K hK y) := by
  have := hI.2.1
  have := hK.2.1
  have := I.lo_neg
  have := K.lo_neg
  have := d.period_eq
  have hlo := BiInterval.mirrorWhite_oriented_lo I
  have hhi := BiInterval.mirrorWhite_oriented_hi I
  have hlo' : (K.pad unitGap 0).mirrorWhite.oriented.lo = K.lo - 2 / 3 := by
    rw [BiInterval.mirrorWhite_oriented_lo]; rfl
  have hhi' : (K.pad unitGap 0).mirrorWhite.oriented.hi = -(K.lo - 2 / 3) := by
    rw [BiInterval.mirrorWhite_oriented_hi]; rfl
  refine (d.commute_upperAct hr hA hC tpQ hI (S := Set.range (d.lowerAct hr K hK))
    (by rintro _ ⟨v, rfl⟩; exact ⟨star v, StarHomClass.map_star _ _⟩) ?_ ?_ x _ ⟨y, rfl⟩).symm
  · rintro u _ ⟨v, rfl⟩
    refine Cg.act_comm_of_apart _ _ (Or.inl ⟨d.coord.strictMono.monotone
      (show _ + -(8 / 3) ≤ _ by linarith), d.coord.le_add_four ?_⟩) _ _
    show _ ≤ _ + -(8 / 3) + d.coord.period
    linarith
  · rintro m hm _ ⟨v, rfl⟩
    exact (d.commute_act m hm _ _ _).symm

/-- **The sector of an outer circle.** -/
def sector : Sector Q (r.padded unitGap 0) where
  space := Cg.space
  white J h := d.whiteAct τ hA J h
  black _ _ := ScalarBimodule.act Cg.space
  upper := d.upperAct hr hA hC tpQ
  lower := d.lowerAct hr
  white_normal _ _ := Cg.tensorAct_normal hA _ _ _ _
  black_normal _ _ := ScalarBimodule.isNormalMap_act _
  upper_normal := d.upperAct_normal hr hA hC tpQ
  lower_normal I h := (Cg.readAct_normal _ _ (d.paddedDouble_length h)).comp
    (hr.fold (I.pad unitGap 0))
  white_incl hJ hK h₁ h₂ x := d.whiteAct_incl hA hJ hK h₁ h₂ x
  black_incl _ _ _ _ _ := rfl
  upper_incl hI hK h₁ h₂ x := d.upperAct_incl hr hA hC tpQ hI hK h₁ h₂ x
  lower_incl hI hK h₁ h₂ x := d.lowerAct_incl hr hI hK h₁ h₂ x
  upper_white hJ hI h x := d.upperAct_white hr hA hC tpQ hJ hI h x
  upper_black _ _ _ x := rep_scalar _ (Q.black _) (Q.black_oriented _).map_one x
  lower_white hJ hI h x := d.lowerAct_white hr hA hJ hI h x
  lower_black _ _ _ x := rep_scalar _ ((r.padded unitGap 0).black _)
    ((r.padded unitGap 0).black_oriented _).map_one x
  white_white_comm hJ hK h x y := (d.commute_whiteAct hA hJ hK h x y).eq
  black_black_comm _ _ _ x _ := (commute_scalarAct x _).eq
  white_black_comm _ _ _ y := (commute_scalarAct y _).symm.eq
  white_upper_comm hJ hI h x y := (d.commute_whiteAct_upperAct hr hA hC tpQ hJ hI h x y).eq
  black_upper_comm _ _ _ x _ := (commute_scalarAct x _).eq
  white_lower_comm hJ hI h x y := (d.commute_whiteAct_lowerAct hr hA hJ hI h x y).eq
  black_lower_comm _ _ _ x _ := (commute_scalarAct x _).eq
  upper_lower_comm hI hK _ h x y := (d.commute_upperAct_lowerAct hr hA hC tpQ hI hK h x y).eq

/-- The upper action on the value of the evaluation. -/
theorem sector_upper_first {I : BiInterval} (h : I.IsUpper) {z : (Q.alg I).Elements}
    {x : (r.alg I).Elements} (hz : tpQ.iso I z = leftFactor _ x) :
    (d.sector hr hA hC tpQ).upper I h z =
      Cg.readAct d.coord _ (d.double_length h) (hr.fold I x) :=
  d.upperAct_left hr hA hC tpQ h hz

/-- The upper action on the constant defect. -/
theorem sector_upper_second {I : BiInterval} (h : I.IsUpper) {z : (Q.alg I).Elements}
    {y : (G.alg I).Elements} (hz : tpQ.iso I z = rightFactor _ y) :
    (d.sector hr hA hC tpQ).upper I h z = ((d.value I y).1 : Cg.space →L[ℂ] Cg.space) :=
  d.upperAct_right hr hA hC tpQ h hz

/-- The lower action is the double of the padded white part. -/
theorem sector_lower {I : BiInterval} (h : I.IsLower)
    (x : ((r.padded unitGap 0).alg I).Elements) :
    (d.sector hr hA hC tpQ).lower I h x =
      Cg.readAct (d.coord.translate (-(8 / 3))) _ (d.paddedDouble_length h)
        (hr.fold (I.pad unitGap 0) x) :=
  rfl

end OuterData

end IsEvaluation

end Net

end ConformalNet
