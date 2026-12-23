/-
The counit of the adjunction of evaluation and coevaluation.
-/
import Canon.Lemmas.ConformalNet.Dual.FoldedVacuumCoevaluation
import Canon.Lemmas.ConformalNet.Dual.Swap

/-!
# The counit sector

For `T = A ⊗ Aᵒᵖ` the evaluation `r` and the coevaluation `s` of the exchanged product have the
product `r ⊗ s` over the trivial net as composite. Halving coordinates puts both on one vacuum
circle of `A`: the arc around `0` carries `r`, that around `2` carries `s`, and the two arcs
between them carry the two copies of a lower interval of the identity defect of `T`. So the
circle is a sector from `r ⊗ s` to that identity defect.

## Main definitions

* `ConformalNet.Net.CircleRep.halvedAct`: two copies of an interval, halved, on the circle.
* `ConformalNet.Net.IsEvaluation.counitSector`: the sector.

## Main results

* `ConformalNet.Net.IsEvaluation.counitSector_upper_first`, `counitSector_upper_second`,
  `counitSector_lower_first`, `counitSector_lower_second`: its values on the factors.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace Interval

/-- An interval with its length halved, moved by `c`. -/
def halved (J : Interval) (c : ℝ) : Interval :=
  ⟨J.lo / 2 + c, J.hi / 2 + c, by linarith [J.lt]⟩

/-- The left end of a halved interval. -/
theorem halved_lo (J : Interval) (c : ℝ) : (J.halved c).lo = J.lo / 2 + c := rfl

/-- The right end of a halved interval. -/
theorem halved_hi (J : Interval) (c : ℝ) : (J.halved c).hi = J.hi / 2 + c := rfl

/-- The map onto the halved interval. -/
def toHalved (J : Interval) (c : ℝ) : Emb J (J.halved c) :=
  Emb.ofFun (fun t => t / 2 + c) ((contDiff_id.div_const 2).add contDiff_const)
    (fun t _ => by simp) fun t ht =>
      ⟨show J.lo / 2 + c ≤ t / 2 + c by linarith [ht.1],
        show t / 2 + c ≤ J.hi / 2 + c by linarith [ht.2]⟩

/-- The map onto the halved interval preserves the orientation. -/
theorem isPreserving_toHalved (J : Interval) (c : ℝ) : (J.toHalved c).IsPreserving :=
  fun a b h => show (a : ℝ) / 2 + c < b / 2 + c by linarith [show (a : ℝ) < b from h]

/-- Its image is the halved interval. -/
theorem range_toHalved (J : Interval) (c : ℝ) :
    (J.toHalved c).range = (J.halved c).carrier := by
  refine Subset.antisymm ?_ fun t ht => ?_
  · rintro _ ⟨u, rfl⟩
    exact (J.toHalved c u).2
  · have h₁ : J.lo / 2 + c ≤ t := ht.1
    have h₂ : t ≤ J.hi / 2 + c := ht.2
    exact ⟨⟨2 * (t - c), show J.lo ≤ 2 * (t - c) by linarith,
      show 2 * (t - c) ≤ J.hi by linarith⟩, show 2 * (t - c) / 2 + c = t by ring⟩

/-- A halved interval and its halved mirror image have gaps on both sides. -/
theorem separated_halved {J : Interval} {c d : ℝ} (h₁ : d - c - 4 < J.lo) (h₂ : J.hi < d - c) :
    (J.halved c).Separated (J.reverse.halved d) :=
  ⟨show J.hi / 2 + c < -J.hi / 2 + d by linarith,
    show -J.lo / 2 + d < J.lo / 2 + c + 4 by linarith⟩

/-- A white interval, halved in place, and its mirror image. -/
theorem IsWhite.separated_halved {J : Interval} (h : J.IsWhite) :
    (J.halved 0).Separated (J.reverse.halved 0) :=
  Interval.separated_halved (by linarith [h.1]) (by linarith [h.2])

/-- A black interval, halved on both sides of `2`, and its mirror image. -/
theorem IsBlack.separated_halved {J : Interval} (h : J.IsBlack) :
    (J.halved (-2)).Separated (J.reverse.halved 2) :=
  Interval.separated_halved (by linarith [h.1]) (by linarith [h.2])

end Interval

namespace BiInterval

variable {I : BiInterval}

/-- The left end of a lower interval in the oriented coordinate. -/
theorem IsLower.oriented_lo (h : I.IsLower) : I.oriented.lo = -I.hi := by
  simp [oriented, h.1]

/-- The right end of a lower interval in the oriented coordinate. -/
theorem IsLower.oriented_hi (h : I.IsLower) : I.oriented.hi = -I.lo := by
  simp [oriented, h.1]

/-- The two halved copies of a lower interval have gaps on both sides. -/
theorem IsLower.separated_halved (h : I.IsLower) :
    (I.oriented.halved (-1)).Separated (I.oriented.reverse.halved 1) :=
  Interval.separated_halved (by rw [h.oriented_lo]; linarith [h.2.2])
    (by rw [h.oriented_hi]; linarith [h.2.1])

/-- The halved doubles of the two parts of an upper interval have gaps on both sides. -/
theorem IsUpper.separated_halved (h : I.IsUpper) :
    (I.mirrorWhite.oriented.halved 0).Separated (I.mirrorBlack.oriented.halved 2) :=
  ⟨by rw [Interval.halved_hi, Interval.halved_lo, mirrorWhite_oriented_hi, mirrorBlack_oriented_lo]
      linarith [h.2.1, h.2.2],
    by rw [Interval.halved_hi, Interval.halved_lo, mirrorWhite_oriented_lo, mirrorBlack_oriented_hi]
       linarith [h.2.1, h.2.2]⟩

end BiInterval

namespace Net

variable {A T : Net}

namespace TensorProduct

variable {B : Net} (τ : TensorProduct A B T) (K : Interval)

/-- The first factor of the exchanged product. -/
theorem swap_first (y : (B.alg K).Elements) : τ.swap.first K y = τ.second K y :=
  (τ.swap.bijective K).1 ((τ.swap.iso_first K y).trans
    (τ.swap_iso_eq_leftFactor_iff.2 (τ.iso_second K y)).symm)

/-- The second factor of the exchanged product. -/
theorem swap_second (x : (A.alg K).Elements) : τ.swap.second K x = τ.first K x :=
  (τ.swap.bijective K).1 ((τ.swap.iso_second K x).trans
    (τ.swap_iso_eq_rightFactor_iff.2 (τ.iso_first K x)).symm)

end TensorProduct

namespace CircleRep

variable (C : CircleRep A) (hA : A.IsConformal) (τ : TensorProduct A A.reverse T)

/-- The two copies of an interval, halved and moved by `c` and `d`. -/
def halvedAct (K : Interval) (c d : ℝ) (h : (K.halved c).Separated (K.reverse.halved d)) :
    (T.alg K).Elements →⋆ₐ[ℂ] (C.space →L[ℂ] C.space) :=
  C.tensorAct hA τ h (A.normalMapHom _ (K.isPreserving_toHalved c))
    (A.normalMapHom _ (K.reverse.isPreserving_toHalved d))

variable {K L : Interval} {c d c' d' : ℝ}
  (h : (K.halved c).Separated (K.reverse.halved d))

/-- These actions are normal. -/
theorem halvedAct_normal : IsNormalMap fun z => C.halvedAct hA τ K c d h z :=
  C.tensorAct_normal hA τ _ _ _

/-- On the first factor. -/
theorem halvedAct_first (x : (A.alg K).Elements) :
    C.halvedAct hA τ K c d h (τ.first K x) =
      C.act (K.halved c) h.left_length (A.map (K.toHalved c) x) :=
  C.tensorAct_first hA τ _ _ _ x

/-- On the second factor. -/
theorem halvedAct_second (y : (A.alg K.reverse).Elements) :
    C.halvedAct hA τ K c d h (τ.second K y) =
      C.act (K.reverse.halved d) h.right_length (A.map (K.reverse.toHalved d) y) :=
  C.tensorAct_second hA τ _ _ _ y

/-- Representations with these values on the factors are this action. -/
theorem eq_halvedAct (π : (T.alg K).Elements →⋆ₐ[ℂ] (C.space →L[ℂ] C.space))
    (hπ : IsNormalMap fun z => π z)
    (h₁ : ∀ x, π (τ.first K x) = C.act (K.halved c) h.left_length (A.map (K.toHalved c) x))
    (h₂ : ∀ y, π (τ.second K y) =
      C.act (K.reverse.halved d) h.right_length (A.map (K.reverse.toHalved d) y))
    (z : (T.alg K).Elements) : π z = C.halvedAct hA τ K c d h z :=
  C.eq_tensorAct hA τ _ _ _ π hπ h₁ h₂ z

/-- An embedding that keeps the points on the circle keeps the action. -/
theorem halvedAct_map (h' : (L.halved c').Separated (L.reverse.halved d'))
    (f : Interval.Emb K L) (hf : f.IsPreserving)
    (e₁ : ∀ t, (f t : ℝ) / 2 + c' = t / 2 + c)
    (e₂ : ∀ t, (f.reverse t : ℝ) / 2 + d' = t / 2 + d) (z : (T.alg K).Elements) :
    C.halvedAct hA τ L c' d' h' (T.map f z) = C.halvedAct hA τ K c d h z := by
  refine C.eq_halvedAct hA τ h ((C.halvedAct hA τ L c' d' h').comp (T.mapHom f hf))
    ((C.halvedAct_normal hA τ h').comp (T.normalMapHom f hf)) (fun x => ?_) (fun y => ?_) z
  · show C.halvedAct hA τ L c' d' h' (T.map f (τ.first K x)) = _
    rw [τ.map_first, C.halvedAct_first, ← A.map_comp]
    exact C.act_map_eq _ _ _ _ e₁ x
  · show C.halvedAct hA τ L c' d' h' (T.map f (τ.second K y)) = _
    rw [τ.map_second]
    refine (C.halvedAct_second hA τ h' _).trans ?_
    refine (congrArg (C.act _ _) (A.map_comp _ _ y).symm).trans ?_
    exact C.act_map_eq _ _ _ _ e₂ y

/-- Two such actions on arcs that are apart commute. -/
theorem commute_halvedAct (h' : (L.halved c').Separated (L.reverse.halved d'))
    (h₁ : (K.halved c).Apart (L.halved c')) (h₂ : (K.halved c).Apart (L.reverse.halved d'))
    (h₃ : (K.reverse.halved d).Apart (L.halved c'))
    (h₄ : (K.reverse.halved d).Apart (L.reverse.halved d'))
    (z : (T.alg K).Elements) (w : (T.alg L).Elements) :
    Commute (C.halvedAct hA τ K c d h z) (C.halvedAct hA τ L c' d' h' w) :=
  C.commute_pairRep_pairRep hA h' _ _ h _ _ h₁ h₂ h₃ h₄ _ _

end CircleRep

namespace IsEvaluation

variable {τ : TensorProduct A A.reverse T} {r : BicolouredNet T trivial}
    {s : BicolouredNet trivial T}
  (hr : IsEvaluation τ r) (hs : IsCoevaluation τ.swap s)
  {ρ : TensorProduct T trivial T} {κ : TensorProduct trivial T T} {F : BicolouredNet T T}
  (tp : BicolouredNet.TensorProduct ρ κ r s F)
  (hA : A.IsConformal) (C : CircleRep A)

/-- The action around the upper point: the two doubles, halved. -/
def counitUpper (I : BiInterval) (h : I.IsUpper) :
    (F.alg I).Elements →⋆ₐ[ℂ] (C.space →L[ℂ] C.space) :=
  (C.pairRep hA h.separated_halved (M := r.alg I) (N := s.alg I)
    ((A.normalMapHom _ (I.mirrorWhite.oriented.isPreserving_toHalved 0)).comp (hr.fold I))
    ((A.normalMapHom _ (I.mirrorBlack.oriented.isPreserving_toHalved 2)).comp (hs.fold I))).comp
    (tp.iso I).toStarAlgHom

/-- It is normal. -/
theorem counitUpper_normal (I : BiInterval) (h : I.IsUpper) :
    IsNormalMap fun z => counitUpper hr hs tp hA C I h z :=
  (C.pairRep_normal hA _ _ _).comp (tp.iso I)

/-- Its values on the first factor. -/
theorem counitUpper_left {I : BiInterval} (h : I.IsUpper) {z : (F.alg I).Elements}
    {x : (r.alg I).Elements} (hz : tp.iso I z = leftFactor _ x) :
    counitUpper hr hs tp hA C I h z = C.act _ h.separated_halved.left_length
      (A.map (I.mirrorWhite.oriented.toHalved 0) (hr.fold I x)) :=
  (congrArg (C.pairRep hA _ _ _) hz).trans (C.pairRep_left hA _ _ _ x)

/-- Its values on the second factor. -/
theorem counitUpper_right {I : BiInterval} (h : I.IsUpper) {z : (F.alg I).Elements}
    {y : (s.alg I).Elements} (hz : tp.iso I z = rightFactor _ y) :
    counitUpper hr hs tp hA C I h z = C.act _ h.separated_halved.right_length
      (A.map (I.mirrorBlack.oriented.toHalved 2) (hs.fold I y)) :=
  (congrArg (C.pairRep hA _ _ _) hz).trans (C.pairRep_right hA _ _ _ y)

/-- The units are `x ↦ x ⊗ 1` and `y ↦ 1 ⊗ y`. -/
def UnitsStandard (ρ : TensorProduct T trivial T) (κ : TensorProduct trivial T T) : Prop :=
  (∀ I x, ρ.iso I x = leftFactor _ x) ∧ ∀ I y, κ.iso I y = rightFactor _ y

variable (hu : UnitsStandard ρ κ)

/-- Isotony of the actions around the upper point. -/
theorem counitUpper_incl {I K : BiInterval} (hI : I.IsUpper) (hK : K.IsUpper)
    (h₁ : K.lo ≤ I.lo) (h₂ : I.hi ≤ K.hi) (z : (F.alg I).Elements) :
    counitUpper hr hs tp hA C K hK (F.map (BiInterval.Emb.incl h₁ h₂) z) =
      counitUpper hr hs tp hA C I hI z := by
  let f : NormalStarAlgHom (F.alg I).alg (F.alg K).alg :=
    (F.map_oriented (BiInterval.Emb.incl h₁ h₂)).toNormalStarAlgHom
      (show I.positive = K.positive from hI.1.trans hK.1.symm)
  have hn : IsNormalMap fun w => ((counitUpper hr hs tp hA C K hK).comp f.toStarAlgHom) w :=
    (counitUpper_normal hr hs tp hA C K hK).comp f
  refine rep_ext_of_tensor (R := F.alg I) (M := r.alg I) (N := s.alg I) (tp.iso I) (tp.bijective I)
    (π := (counitUpper hr hs tp hA C K hK).comp f.toStarAlgHom) hn
    (counitUpper_normal hr hs tp hA C I hI)
    (fun w x hw => ?_) (fun w y hw => ?_) z
  · show counitUpper hr hs tp hA C K hK (F.map _ w) = _
    rw [counitUpper_left hr hs tp hA C hK (tp.map_left _ w x hw),
      counitUpper_left hr hs tp hA C hI hw, hr.fold_map, ← A.map_comp]
    refine C.act_map_eq _ _ _ _ (fun t => ?_) _
    show K.mirrorWhite.sign * ((BiInterval.Emb.incl h₁ h₂).whiteDouble.toFun
      (I.mirrorWhite.ofOriented t) : ℝ) / 2 + 0 = t / 2 + 0
    rw [← BiInterval.Emb.eq_whiteDouble (G := BiInterval.Emb.incl (I := I.mirrorWhite)
      (J := K.mirrorWhite) h₁ (neg_le_neg h₁)) fun _ _ _ => ⟨id, id⟩]
    show K.mirrorWhite.sign * (I.mirrorWhite.sign * (t : ℝ)) / 2 + 0 = t / 2 + 0
    rw [BiInterval.sign_of_positive (I := I.mirrorWhite) hI.1,
      BiInterval.sign_of_positive (I := K.mirrorWhite) hK.1, one_mul, one_mul]
  · show counitUpper hr hs tp hA C K hK (F.map _ w) = _
    rw [counitUpper_right hr hs tp hA C hK (tp.map_right _ w y hw),
      counitUpper_right hr hs tp hA C hI hw, hs.fold_map, ← A.map_comp]
    refine C.act_map_eq _ _ _ _ (fun t => ?_) _
    show K.mirrorBlack.sign * ((BiInterval.Emb.incl h₁ h₂).blackDouble.toFun
      (I.mirrorBlack.ofOriented t) : ℝ) / 2 + 2 = t / 2 + 2
    rw [← BiInterval.Emb.eq_blackDouble (G := BiInterval.Emb.incl (I := I.mirrorBlack)
      (J := K.mirrorBlack) (neg_le_neg h₂) h₂) fun _ _ _ => ⟨id, id⟩]
    show K.mirrorBlack.sign * (I.mirrorBlack.sign * (t : ℝ)) / 2 + 2 = t / 2 + 2
    rw [BiInterval.sign_of_positive (I := I.mirrorBlack) hI.1,
      BiInterval.sign_of_positive (I := K.mirrorBlack) hK.1, one_mul, one_mul]

include hu in
/-- A white interval above. -/
theorem counitUpper_white {J : Interval} {I : BiInterval} (hJ : J.IsWhite) (hI : I.IsUpper)
    (h : I.lo ≤ J.lo) (z : (T.alg J).Elements) :
    counitUpper hr hs tp hA C I hI (F.white (BiInterval.WhiteEmb.incl h hJ.2) z) =
      C.halvedAct hA τ J 0 0 hJ.separated_halved z := by
  have hg := hI.isPreserving_inclWhite h hJ.2
  let f : NormalStarAlgHom (T.alg J).alg (F.alg I).alg :=
    (F.white_oriented (BiInterval.WhiteEmb.incl h hJ.2)).toNormalStarAlgHom hg
  have hn : IsNormalMap fun w => ((counitUpper hr hs tp hA C I hI).comp f.toStarAlgHom) w :=
    (counitUpper_normal hr hs tp hA C I hI).comp f
  refine C.eq_halvedAct hA τ hJ.separated_halved
    ((counitUpper hr hs tp hA C I hI).comp f.toStarAlgHom) hn (fun x => ?_) (fun y => ?_) z
  · show counitUpper hr hs tp hA C I hI (F.white _ (τ.first J x)) = _
    rw [counitUpper_left hr hs tp hA C hI (tp.white_left _ _ _ (hu.1 J _)),
      hr.fold_white_first, ← A.map_comp]
    refine C.act_map_eq _ _ _ _ (fun t => ?_) x
    show I.mirrorWhite.sign * (t : ℝ) / 2 + 0 = t / 2 + 0
    rw [BiInterval.sign_of_positive (I := I.mirrorWhite) hI.1, one_mul]
  · show counitUpper hr hs tp hA C I hI (F.white _ (τ.second J y)) = _
    rw [counitUpper_left hr hs tp hA C hI (tp.white_left _ _ _ (hu.1 J _))]
    refine (congrArg (fun w => C.act _ _ (A.map (Interval.toHalved _ 0) w))
      (hr.fold_white_second _ y)).trans ?_
    refine (congrArg (C.act _ _) (A.map_comp _ _ y).symm).trans ?_
    refine C.act_map_eq _ _ _ _ (fun t => ?_) y
    show I.mirrorWhite.sign * -(-(t : ℝ)) / 2 + 0 = t / 2 + 0
    rw [BiInterval.sign_of_positive (I := I.mirrorWhite) hI.1, one_mul, neg_neg]

include hu in
/-- A black interval above. -/
theorem counitUpper_black {J : Interval} {I : BiInterval} (hJ : J.IsBlack) (hI : I.IsUpper)
    (h : J.hi ≤ I.hi) (z : (T.alg J).Elements) :
    counitUpper hr hs tp hA C I hI (F.black (BiInterval.BlackEmb.incl hJ.1 h) z) =
      C.halvedAct hA τ J (-2) 2 hJ.separated_halved z := by
  have hg := hI.isPreserving_inclBlack hJ.1 h
  let f : NormalStarAlgHom (T.alg J).alg (F.alg I).alg :=
    (F.black_oriented (BiInterval.BlackEmb.incl hJ.1 h)).toNormalStarAlgHom hg
  have hn : IsNormalMap fun w => ((counitUpper hr hs tp hA C I hI).comp f.toStarAlgHom) w :=
    (counitUpper_normal hr hs tp hA C I hI).comp f
  refine C.eq_halvedAct hA τ hJ.separated_halved
    ((counitUpper hr hs tp hA C I hI).comp f.toStarAlgHom) hn (fun x => ?_) (fun y => ?_) z
  · show counitUpper hr hs tp hA C I hI (F.black _ (τ.first J x)) = _
    rw [counitUpper_right hr hs tp hA C hI (tp.black_right _ _ _ (hu.2 J _)),
      ← τ.swap_second, hs.fold_black_second, ← A.map_comp]
    refine C.act_map_eq_add_four _ _ _ _ (fun t => ?_) x
    show I.mirrorBlack.sign * (t : ℝ) / 2 + 2 = t / 2 + -2 + 4
    rw [BiInterval.sign_of_positive (I := I.mirrorBlack) hI.1]
    ring
  · show counitUpper hr hs tp hA C I hI (F.black _ (τ.second J y)) = _
    rw [counitUpper_right hr hs tp hA C hI (tp.black_right _ _ _ (hu.2 J _)), ← τ.swap_first]
    refine (congrArg (fun w => C.act _ _ (A.map (Interval.toHalved _ 2) w))
      (hs.fold_black_first _ y)).trans ?_
    refine (congrArg (C.act _ _) (A.map_comp _ _ y).symm).trans ?_
    refine C.act_map_eq _ _ _ _ (fun t => ?_) y
    show I.mirrorBlack.sign * -(-(t : ℝ)) / 2 + 2 = t / 2 + 2
    rw [BiInterval.sign_of_positive (I := I.mirrorBlack) hI.1, one_mul, neg_neg]

/-- Locality of white intervals. -/
theorem commute_halved_white_white {J K : Interval} (hJ : J.IsWhite) (hK : K.IsWhite)
    (h : J.hi ≤ K.lo) (x : (T.alg J).Elements) (y : (T.alg K).Elements) :
    Commute (C.halvedAct hA τ J 0 0 hJ.separated_halved x)
      (C.halvedAct hA τ K 0 0 hK.separated_halved y) := by
  have := hJ.1
  have := hJ.2
  have := hK.1
  have := hK.2
  have := J.lt
  have := K.lt
  refine (C.commute_halvedAct hA τ _ _ ?_ ?_ ?_ ?_ x y)
  · exact .inl ⟨show J.hi / 2 + 0 ≤ K.lo / 2 + 0 by linarith,
      show K.hi / 2 + 0 ≤ J.lo / 2 + 0 + 4 by linarith⟩
  · exact .inl ⟨show J.hi / 2 + 0 ≤ -K.hi / 2 + 0 by linarith,
      show -K.lo / 2 + 0 ≤ J.lo / 2 + 0 + 4 by linarith⟩
  · exact .inr ⟨show K.hi / 2 + 0 ≤ -J.hi / 2 + 0 by linarith,
      show -J.lo / 2 + 0 ≤ K.lo / 2 + 0 + 4 by linarith⟩
  · exact .inr ⟨show -K.lo / 2 + 0 ≤ -J.hi / 2 + 0 by linarith,
      show -J.lo / 2 + 0 ≤ -K.hi / 2 + 0 + 4 by linarith⟩

/-- Locality of black intervals. -/
theorem commute_halved_black_black {J K : Interval} (hJ : J.IsBlack) (hK : K.IsBlack)
    (h : J.hi ≤ K.lo) (x : (T.alg J).Elements) (y : (T.alg K).Elements) :
    Commute (C.halvedAct hA τ J (-2) 2 hJ.separated_halved x)
      (C.halvedAct hA τ K (-2) 2 hK.separated_halved y) := by
  have := hJ.1
  have := hJ.2
  have := hK.1
  have := hK.2
  have := J.lt
  have := K.lt
  refine (C.commute_halvedAct hA τ _ _ ?_ ?_ ?_ ?_ x y)
  · exact .inl ⟨show J.hi / 2 + -2 ≤ K.lo / 2 + -2 by linarith,
      show K.hi / 2 + -2 ≤ J.lo / 2 + -2 + 4 by linarith⟩
  · exact .inl ⟨show J.hi / 2 + -2 ≤ -K.hi / 2 + 2 by linarith,
      show -K.lo / 2 + 2 ≤ J.lo / 2 + -2 + 4 by linarith⟩
  · exact .inr ⟨show K.hi / 2 + -2 ≤ -J.hi / 2 + 2 by linarith,
      show -J.lo / 2 + 2 ≤ K.lo / 2 + -2 + 4 by linarith⟩
  · exact .inr ⟨show -K.lo / 2 + 2 ≤ -J.hi / 2 + 2 by linarith,
      show -J.lo / 2 + 2 ≤ -K.hi / 2 + 2 + 4 by linarith⟩

/-- Locality of a white and a black interval. -/
theorem commute_halved_white_black {J K : Interval} (hJ : J.IsWhite) (hK : K.IsBlack)
    (x : (T.alg J).Elements) (y : (T.alg K).Elements) :
    Commute (C.halvedAct hA τ J 0 0 hJ.separated_halved x)
      (C.halvedAct hA τ K (-2) 2 hK.separated_halved y) := by
  have := hJ.1
  have := hJ.2
  have := hK.1
  have := hK.2
  have := J.lt
  have := K.lt
  refine (C.commute_halvedAct hA τ _ _ ?_ ?_ ?_ ?_ x y)
  · exact .inr ⟨show K.hi / 2 + -2 ≤ J.lo / 2 + 0 by linarith,
      show J.hi / 2 + 0 ≤ K.lo / 2 + -2 + 4 by linarith⟩
  · exact .inl ⟨show J.hi / 2 + 0 ≤ -K.hi / 2 + 2 by linarith,
      show -K.lo / 2 + 2 ≤ J.lo / 2 + 0 + 4 by linarith⟩
  · exact .inr ⟨show K.hi / 2 + -2 ≤ -J.hi / 2 + 0 by linarith,
      show -J.lo / 2 + 0 ≤ K.lo / 2 + -2 + 4 by linarith⟩
  · exact .inl ⟨show -J.lo / 2 + 0 ≤ -K.hi / 2 + 2 by linarith,
      show -K.lo / 2 + 2 ≤ -J.hi / 2 + 0 + 4 by linarith⟩

/-- Locality of a white interval and one around the upper point. -/
theorem commute_white_counitUpper {J : Interval} {I : BiInterval} (hJ : J.IsWhite)
    (hI : I.IsUpper) (h : J.hi ≤ I.lo) (x : (T.alg J).Elements) (y : (F.alg I).Elements) :
    Commute (C.halvedAct hA τ J 0 0 hJ.separated_halved x)
      (counitUpper hr hs tp hA C I hI y) := by
  have := hJ.1
  have := hJ.2
  have := hI.2.1
  have := hI.2.2
  have := I.lo_neg
  have := I.hi_pos
  have := J.lt
  have := I.mirrorWhite_oriented_lo
  have := I.mirrorWhite_oriented_hi
  have := I.mirrorBlack_oriented_lo
  have := I.mirrorBlack_oriented_hi
  refine (C.commute_pairRep_pairRep hA _ _ _ _ _ _ ?_ ?_ ?_ ?_ _ _)
  · exact .inl ⟨show J.hi / 2 + 0 ≤ I.mirrorWhite.oriented.lo / 2 + 0 by linarith,
      show I.mirrorWhite.oriented.hi / 2 + 0 ≤ J.lo / 2 + 0 + 4 by linarith⟩
  · exact .inl ⟨show J.hi / 2 + 0 ≤ I.mirrorBlack.oriented.lo / 2 + 2 by linarith,
      show I.mirrorBlack.oriented.hi / 2 + 2 ≤ J.lo / 2 + 0 + 4 by linarith⟩
  · exact .inr ⟨show I.mirrorWhite.oriented.hi / 2 + 0 ≤ -J.hi / 2 + 0 by linarith,
      show -J.lo / 2 + 0 ≤ I.mirrorWhite.oriented.lo / 2 + 0 + 4 by linarith⟩
  · exact .inl ⟨show -J.lo / 2 + 0 ≤ I.mirrorBlack.oriented.lo / 2 + 2 by linarith,
      show I.mirrorBlack.oriented.hi / 2 + 2 ≤ -J.hi / 2 + 0 + 4 by linarith⟩

/-- Locality of a black interval and one around the upper point. -/
theorem commute_black_counitUpper {J : Interval} {I : BiInterval} (hJ : J.IsBlack)
    (hI : I.IsUpper) (h : I.hi ≤ J.lo) (x : (T.alg J).Elements) (y : (F.alg I).Elements) :
    Commute (C.halvedAct hA τ J (-2) 2 hJ.separated_halved x)
      (counitUpper hr hs tp hA C I hI y) := by
  have := hJ.1
  have := hJ.2
  have := hI.2.1
  have := hI.2.2
  have := I.lo_neg
  have := I.hi_pos
  have := J.lt
  have := I.mirrorWhite_oriented_lo
  have := I.mirrorWhite_oriented_hi
  have := I.mirrorBlack_oriented_lo
  have := I.mirrorBlack_oriented_hi
  refine (C.commute_pairRep_pairRep hA _ _ _ _ _ _ ?_ ?_ ?_ ?_ _ _)
  · exact .inl ⟨show J.hi / 2 + -2 ≤ I.mirrorWhite.oriented.lo / 2 + 0 by linarith,
      show I.mirrorWhite.oriented.hi / 2 + 0 ≤ J.lo / 2 + -2 + 4 by linarith⟩
  · exact .inl ⟨show J.hi / 2 + -2 ≤ I.mirrorBlack.oriented.lo / 2 + 2 by linarith,
      show I.mirrorBlack.oriented.hi / 2 + 2 ≤ J.lo / 2 + -2 + 4 by linarith⟩
  · exact .inr ⟨show I.mirrorWhite.oriented.hi / 2 + 0 ≤ -J.hi / 2 + 2 by linarith,
      show -J.lo / 2 + 2 ≤ I.mirrorWhite.oriented.lo / 2 + 0 + 4 by linarith⟩
  · exact .inl ⟨show -J.lo / 2 + 2 ≤ I.mirrorBlack.oriented.lo / 2 + 2 by linarith,
      show I.mirrorBlack.oriented.hi / 2 + 2 ≤ -J.hi / 2 + 2 + 4 by linarith⟩

/-- Locality of a white interval and one around the lower point. -/
theorem commute_halved_white_lower {J : Interval} {I : BiInterval} (hJ : J.IsWhite)
    (hI : I.IsLower) (h : -2 - J.lo ≤ I.lo) (x : (T.alg J).Elements)
    (y : (T.alg I.oriented).Elements) :
    Commute (C.halvedAct hA τ J 0 0 hJ.separated_halved x)
      (C.halvedAct hA τ I.oriented (-1) 1 hI.separated_halved y) := by
  have := hJ.1
  have := hJ.2
  have := hI.2.1
  have := hI.2.2
  have := I.lo_neg
  have := I.hi_pos
  have := J.lt
  have := hI.oriented_lo
  have := hI.oriented_hi
  refine (C.commute_halvedAct hA τ _ _ ?_ ?_ ?_ ?_ x y)
  · exact .inr ⟨show I.oriented.hi / 2 + -1 ≤ J.lo / 2 + 0 by linarith,
      show J.hi / 2 + 0 ≤ I.oriented.lo / 2 + -1 + 4 by linarith⟩
  · exact .inl ⟨show J.hi / 2 + 0 ≤ -I.oriented.hi / 2 + 1 by linarith,
      show -I.oriented.lo / 2 + 1 ≤ J.lo / 2 + 0 + 4 by linarith⟩
  · exact .inr ⟨show I.oriented.hi / 2 + -1 ≤ -J.hi / 2 + 0 by linarith,
      show -J.lo / 2 + 0 ≤ I.oriented.lo / 2 + -1 + 4 by linarith⟩
  · exact .inl ⟨show -J.lo / 2 + 0 ≤ -I.oriented.hi / 2 + 1 by linarith,
      show -I.oriented.lo / 2 + 1 ≤ -J.hi / 2 + 0 + 4 by linarith⟩

/-- Locality of a black interval and one around the lower point. -/
theorem commute_halved_black_lower {J : Interval} {I : BiInterval} (hJ : J.IsBlack)
    (hI : I.IsLower) (h : I.hi ≤ 2 - J.hi) (x : (T.alg J).Elements)
    (y : (T.alg I.oriented).Elements) :
    Commute (C.halvedAct hA τ J (-2) 2 hJ.separated_halved x)
      (C.halvedAct hA τ I.oriented (-1) 1 hI.separated_halved y) := by
  have := hJ.1
  have := hJ.2
  have := hI.2.1
  have := hI.2.2
  have := I.lo_neg
  have := I.hi_pos
  have := J.lt
  have := hI.oriented_lo
  have := hI.oriented_hi
  refine (C.commute_halvedAct hA τ _ _ ?_ ?_ ?_ ?_ x y)
  · exact .inl ⟨show J.hi / 2 + -2 ≤ I.oriented.lo / 2 + -1 by linarith,
      show I.oriented.hi / 2 + -1 ≤ J.lo / 2 + -2 + 4 by linarith⟩
  · exact .inl ⟨show J.hi / 2 + -2 ≤ -I.oriented.hi / 2 + 1 by linarith,
      show -I.oriented.lo / 2 + 1 ≤ J.lo / 2 + -2 + 4 by linarith⟩
  · exact .inr ⟨show I.oriented.hi / 2 + -1 ≤ -J.hi / 2 + 2 by linarith,
      show -J.lo / 2 + 2 ≤ I.oriented.lo / 2 + -1 + 4 by linarith⟩
  · exact .inr ⟨show -I.oriented.lo / 2 + 1 ≤ -J.hi / 2 + 2 by linarith,
      show -J.lo / 2 + 2 ≤ -I.oriented.hi / 2 + 1 + 4 by linarith⟩

/-- Locality of intervals around the two points. -/
theorem commute_counitUpper_lower {I K : BiInterval} (hI : I.IsUpper) (hK : K.IsLower)
    (h₁ : I.hi + K.hi ≤ 2) (h₂ : -2 ≤ I.lo + K.lo) (x : (F.alg I).Elements)
    (y : (T.alg K.oriented).Elements) :
    Commute (counitUpper hr hs tp hA C I hI x)
      (C.halvedAct hA τ K.oriented (-1) 1 hK.separated_halved y) := by
  have := hI.2.1
  have := hI.2.2
  have := hK.2.1
  have := hK.2.2
  have := I.lo_neg
  have := I.hi_pos
  have := K.lo_neg
  have := K.hi_pos
  have := I.mirrorWhite_oriented_lo
  have := I.mirrorWhite_oriented_hi
  have := I.mirrorBlack_oriented_lo
  have := I.mirrorBlack_oriented_hi
  have := hK.oriented_lo
  have := hK.oriented_hi
  refine (C.commute_pairRep_pairRep hA _ _ _ _ _ _ ?_ ?_ ?_ ?_ _ _)
  · exact .inr ⟨show K.oriented.hi / 2 + -1 ≤ I.mirrorWhite.oriented.lo / 2 + 0 by linarith,
      show I.mirrorWhite.oriented.hi / 2 + 0 ≤ K.oriented.lo / 2 + -1 + 4 by linarith⟩
  · exact .inl ⟨show I.mirrorWhite.oriented.hi / 2 + 0 ≤ -K.oriented.hi / 2 + 1 by linarith,
      show -K.oriented.lo / 2 + 1 ≤ I.mirrorWhite.oriented.lo / 2 + 0 + 4 by linarith⟩
  · exact .inr ⟨show K.oriented.hi / 2 + -1 ≤ I.mirrorBlack.oriented.lo / 2 + 2 by linarith,
      show I.mirrorBlack.oriented.hi / 2 + 2 ≤ K.oriented.lo / 2 + -1 + 4 by linarith⟩
  · exact .inr ⟨show -K.oriented.lo / 2 + 1 ≤ I.mirrorBlack.oriented.lo / 2 + 2 by linarith,
      show I.mirrorBlack.oriented.hi / 2 + 2 ≤ -K.oriented.hi / 2 + 1 + 4 by linarith⟩

/-- **The counit sector.** -/
def counitSector : Sector F (BicolouredNet.identity T) where
  space := C.space
  white J h := C.halvedAct hA τ J 0 0 h.separated_halved
  black J h := C.halvedAct hA τ J (-2) 2 h.separated_halved
  upper := counitUpper hr hs tp hA C
  lower I h := C.halvedAct hA τ I.oriented (-1) 1 h.separated_halved
  white_normal _ _ := C.halvedAct_normal hA τ _
  black_normal _ _ := C.halvedAct_normal hA τ _
  upper_normal := counitUpper_normal hr hs tp hA C
  lower_normal _ _ := C.halvedAct_normal hA τ _
  white_incl {J K} hJ hK h₁ h₂ z := C.halvedAct_map hA τ hJ.separated_halved hK.separated_halved
    (Interval.Emb.incl h₁ h₂) (Interval.Emb.isPreserving_incl _ _) (fun _ => rfl) (fun t => by
      show - -(t : ℝ) / 2 + 0 = t / 2 + 0
      rw [neg_neg]) z
  black_incl {J K} hJ hK h₁ h₂ z := C.halvedAct_map hA τ hJ.separated_halved hK.separated_halved
    (Interval.Emb.incl h₁ h₂) (Interval.Emb.isPreserving_incl _ _) (fun _ => rfl) (fun t => by
      show - -(t : ℝ) / 2 + 2 = t / 2 + 2
      rw [neg_neg]) z
  upper_incl {I K} hI hK h₁ h₂ :=
    counitUpper_incl hr hs tp hA C hI hK h₁ h₂
  lower_incl {I K} hI hK h₁ h₂ z := by
    refine C.halvedAct_map hA τ _ _ (BiInterval.Emb.incl h₁ h₂).oriented
      ((BiInterval.Emb.isPreserving_oriented _).2 (hI.1.trans hK.1.symm))
      (fun t => ?_) (fun t => ?_) z
    · show K.sign * (I.sign * (t : ℝ)) / 2 + -1 = t / 2 + -1
      rw [BiInterval.sign_of_negative hI.1, BiInterval.sign_of_negative hK.1]
      ring
    · show -(K.sign * (I.sign * -(t : ℝ))) / 2 + 1 = t / 2 + 1
      rw [BiInterval.sign_of_negative hI.1, BiInterval.sign_of_negative hK.1]
      ring
  upper_white {J I} hJ hI h :=
    counitUpper_white hr hs tp hA C hu hJ hI h
  upper_black {J I} hJ hI h :=
    counitUpper_black hr hs tp hA C hu hJ hI h
  lower_white {J I} hJ hI h z := by
    refine C.halvedAct_map hA τ _ _
      (I.toOriented.comp (BiInterval.WhiteEmb.below hJ.1 h).toEmb)
      ((BiInterval.isPreserving_toOriented_comp _).2 (hI.isPreserving_belowWhite hJ.1 h))
      (fun t => ?_) (fun t => ?_) z
    · show I.sign * (-2 - (t : ℝ)) / 2 + -1 = t / 2 + 0
      rw [BiInterval.sign_of_negative hI.1]
      ring
    · show -(I.sign * (-2 - -(t : ℝ))) / 2 + 1 = t / 2 + 0
      rw [BiInterval.sign_of_negative hI.1]
      ring
  lower_black {J I} hJ hI h z := by
    refine C.halvedAct_map hA τ _ _
      (I.toOriented.comp (BiInterval.BlackEmb.below hJ.2 h).toEmb)
      ((BiInterval.isPreserving_toOriented_comp _).2 (hI.isPreserving_belowBlack hJ.2 h))
      (fun t => ?_) (fun t => ?_) z
    · show I.sign * (2 - (t : ℝ)) / 2 + -1 = t / 2 + -2
      rw [BiInterval.sign_of_negative hI.1]
      ring
    · show -(I.sign * (2 - -(t : ℝ))) / 2 + 1 = t / 2 + 2
      rw [BiInterval.sign_of_negative hI.1]
      ring
  white_white_comm {J K} hJ hK h x y :=
    (commute_halved_white_white hA C hJ hK h x y).eq
  black_black_comm {J K} hJ hK h x y :=
    (commute_halved_black_black hA C hJ hK h x y).eq
  white_black_comm {J K} hJ hK x y :=
    (commute_halved_white_black hA C hJ hK x y).eq
  white_upper_comm {J I} hJ hI h x y :=
    (commute_white_counitUpper hr hs tp hA C hJ hI h x y).eq
  black_upper_comm {J I} hJ hI h x y :=
    (commute_black_counitUpper hr hs tp hA C hJ hI h x y).eq
  white_lower_comm {J I} hJ hI h x y :=
    (commute_halved_white_lower hA C hJ hI h x y).eq
  black_lower_comm {J I} hJ hI h x y :=
    (commute_halved_black_lower hA C hJ hI h x y).eq
  upper_lower_comm {I K} hI hK h₁ h₂ x y :=
    (commute_counitUpper_lower hr hs tp hA C hI hK h₁ h₂ x y).eq

/-- The upper action on the value of the evaluation. -/
theorem counitSector_upper_first {I : BiInterval} (h : I.IsUpper) {z : (F.alg I).Elements}
    {x : (r.alg I).Elements} (hz : tp.iso I z = leftFactor _ x) :
    (counitSector hr hs tp hA C hu).upper I h z = C.act _ h.separated_halved.left_length
      (A.map (I.mirrorWhite.oriented.toHalved 0) (hr.fold I x)) :=
  counitUpper_left hr hs tp hA C h hz

/-- The upper action on the value of the coevaluation. -/
theorem counitSector_upper_second {I : BiInterval} (h : I.IsUpper) {z : (F.alg I).Elements}
    {y : (s.alg I).Elements} (hz : tp.iso I z = rightFactor _ y) :
    (counitSector hr hs tp hA C hu).upper I h z = C.act _ h.separated_halved.right_length
      (A.map (I.mirrorBlack.oriented.toHalved 2) (hs.fold I y)) :=
  counitUpper_right hr hs tp hA C h hz

/-- The lower action on the first factor. -/
theorem counitSector_lower_first {I : BiInterval} (h : I.IsLower)
    (x : (A.alg I.oriented).Elements) :
    (counitSector hr hs tp hA C hu).lower I h (τ.first I.oriented x) =
      C.act _ h.separated_halved.left_length (A.map (I.oriented.toHalved (-1)) x) :=
  C.halvedAct_first hA τ _ x

/-- The lower action on the second factor. -/
theorem counitSector_lower_second {I : BiInterval} (h : I.IsLower)
    (y : (A.alg I.oriented.reverse).Elements) :
    (counitSector hr hs tp hA C hu).lower I h (τ.second I.oriented y) =
      C.act _ h.separated_halved.right_length (A.map (I.oriented.reverse.toHalved 1) y) :=
  C.halvedAct_second hA τ _ y

end IsEvaluation

end Net

end ConformalNet
