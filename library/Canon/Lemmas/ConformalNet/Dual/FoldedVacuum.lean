/-
Vacuum sectors of the evaluation defect.
-/
import Canon.Lemmas.ConformalNet.Dual.CirclePairs
import Canon.Lemmas.ConformalNet.Dual.Double

/-!
# Vacuum sectors of the evaluation

The evaluation has a vacuum sector on a vacuum representation of the net on the circle. An
interval around the upper point acts as the arc that doubles its white part at `0`; one around the
lower point as the double, read in the oriented coordinate and moved by `2`. A white interval acts
as the pair of its two copies and a black one by scalars.

## Main definitions

* `ConformalNet.Net.IsEvaluation.fold`: the identification with the doubles.
* `ConformalNet.Net.IsEvaluation.vacuumSector`: the sector.

## Main results

* `ConformalNet.Net.IsEvaluation.isVacuum_vacuumSector`: on a vacuum representation it is a vacuum
  sector.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace BiInterval

variable {I : BiInterval}

/-- The double of a short white part is shorter than the circle. -/
theorem mirrorWhite_oriented_length (h : -2 < I.lo) :
    I.mirrorWhite.oriented.hi - I.mirrorWhite.oriented.lo < 4 := by
  rw [mirrorWhite_oriented_lo, mirrorWhite_oriented_hi]
  linarith

/-- The double of a short black part is shorter than the circle. -/
theorem mirrorBlack_oriented_length (h : I.hi < 2) :
    I.mirrorBlack.oriented.hi - I.mirrorBlack.oriented.lo < 4 := by
  rw [mirrorBlack_oriented_lo, mirrorBlack_oriented_hi]
  linarith

/-- The sign of a positive interval. -/
theorem sign_of_positive (h : I.positive = true) : I.sign = 1 := by simp [sign, h]

/-- The sign of a negative interval. -/
theorem sign_of_negative (h : I.positive = false) : I.sign = -1 := by simp [sign, h]

/-- An inclusion above preserves the orientation. -/
theorem IsUpper.isPreserving_inclWhite (hI : I.IsUpper) {J : Interval} (h₁ : I.lo ≤ J.lo)
    (h₂ : J.hi < 0) : (WhiteEmb.incl (I := I) h₁ h₂).IsPreserving :=
  iff_of_true (fun _ _ h => h) hI.1

/-- An inclusion above preserves the orientation. -/
theorem IsUpper.isPreserving_inclBlack (hI : I.IsUpper) {J : Interval} (h₁ : 0 < J.lo)
    (h₂ : J.hi ≤ I.hi) : (BlackEmb.incl (I := I) h₁ h₂).IsPreserving :=
  iff_of_true (fun _ _ h => h) hI.1

/-- A white interval seen from below keeps the orientation of the circle. -/
theorem IsLower.isPreserving_belowWhite (hI : I.IsLower) {J : Interval} (h₁ : -2 < J.lo)
    (h₂ : I.lo ≤ -2 - J.hi) : (WhiteEmb.below (I := I) h₁ h₂).IsPreserving :=
  iff_of_false (fun h => lt_asymm (sub_lt_sub_left J.lt _) (h (Interval.Emb.lo_lt_hi J)))
    (by simp [hI.1])

/-- A black interval seen from below keeps the orientation of the circle. -/
theorem IsLower.isPreserving_belowBlack (hI : I.IsLower) {J : Interval} (h₁ : J.hi < 2)
    (h₂ : 2 - J.lo ≤ I.hi) : (BlackEmb.below (I := I) h₁ h₂).IsPreserving :=
  iff_of_false (fun h => lt_asymm (sub_lt_sub_left J.lt _) (h (Interval.Emb.lo_lt_hi J)))
    (by simp [hI.1])

end BiInterval

namespace Interval

variable {J : Interval}

/-- A white interval and its mirror image have gaps on both sides. -/
theorem IsWhite.separated (h : J.IsWhite) : J.Separated J.reverse :=
  ⟨by show J.hi < -J.hi; linarith [h.2], by show -J.lo < J.lo + 4; linarith [h.1]⟩

/-- A black interval and its mirror image have gaps on both sides. -/
theorem IsBlack.separated (h : J.IsBlack) : J.reverse.Separated J :=
  ⟨by show -J.lo < J.lo; linarith [h.1], by show J.hi < -J.hi + 4; linarith [h.2]⟩

end Interval

namespace Net

variable {A T : Net}

namespace IsEvaluation

variable {τ : TensorProduct A A.reverse T} {r : BicolouredNet T trivial}

section Fold

variable (hr : IsEvaluation τ r) {I I' : BiInterval} {K : Interval}

/-- The identification of the value of the evaluation with the value on the double. -/
def fold (I : BiInterval) :
    NormalStarAlgHom (r.alg I).alg (A.alg I.mirrorWhite.oriented).alg := hr.choose I

/-- It is bijective. -/
theorem fold_bijective (I : BiInterval) : Function.Bijective (hr.fold I).toStarAlgHom :=
  hr.choose_spec.1 I

/-- It is natural. -/
theorem fold_map (f : BiInterval.Emb I I') (x : (r.alg I).Elements) :
    hr.fold I' (r.map f x) = A.map f.whiteDouble.oriented (hr.fold I x) :=
  hr.choose_spec.2.1 f _ (BiInterval.Emb.isWhiteDouble_whiteDouble f) x

/-- The first factor of a white interval is the copy in place. -/
theorem fold_white_first (g : BiInterval.WhiteEmb K I) (x : (A.alg K).Elements) :
    hr.fold I (r.white g (τ.first K x)) =
      A.map (I.mirrorWhite.toOriented.comp (BiInterval.whiteInPlace g).toEmb) x :=
  hr.choose_spec.2.2.1 g _ (fun _ => rfl) _ x (τ.iso_first K x)

/-- The second factor of a white interval is the mirror image. -/
theorem fold_white_second (g : BiInterval.WhiteEmb K I) (y : (A.alg K.reverse).Elements) :
    hr.fold I (r.white g (τ.second K y)) =
      A.map (I.mirrorWhite.toOriented.comp (BiInterval.whiteMirror g).toEmb) y :=
  hr.choose_spec.2.2.2 g _ (fun _ => rfl) _ y (τ.iso_second K y)

end Fold

variable (hr : IsEvaluation τ r) (hA : A.IsConformal) (C : CircleRep A)

variable (τ) in
/-- The action of a white interval: the pair of its copies. -/
def whiteAct (J : Interval) (h : J.IsWhite) :
    (T.alg J).Elements →⋆ₐ[ℂ] (C.space →L[ℂ] C.space) :=
  C.tensorAct hA τ h.separated (NormalStarAlgHom.id (A.alg J).alg)
    (NormalStarAlgHom.id (A.alg J.reverse).alg)

/-- **The vacuum sector of the evaluation.** -/
def vacuumSector : Sector r r where
  space := C.space
  white := whiteAct τ hA C
  black _ _ := ScalarBimodule.act C.space
  upper I h := (C.act _ (BiInterval.mirrorWhite_oriented_length h.2.1)).comp
    (hr.fold I).toStarAlgHom
  lower I h := (C.act (I.mirrorWhite.oriented.shifted 2)
      (Interval.shifted_length (BiInterval.mirrorWhite_oriented_length h.2.1))).comp
    ((A.normalMapHom _ (Interval.isPreserving_toShifted _ 2)).comp (hr.fold I)).toStarAlgHom
  white_normal _ _ := C.tensorAct_normal hA _ _ _ _
  black_normal _ _ := ScalarBimodule.isNormalMap_act _
  upper_normal I _ := (C.act_normal _ _).comp (hr.fold I)
  lower_normal I _ := (C.act_normal _ _).comp
    ((A.normalMapHom _ (Interval.isPreserving_toShifted _ 2)).comp (hr.fold I))
  white_incl {J K} hJ hK h₁ h₂ x := by
    refine C.eq_tensorAct hA τ _ _ _ ((whiteAct τ hA C K hK).comp
      (T.mapHom (Interval.Emb.incl h₁ h₂) (Interval.Emb.isPreserving_incl _ _)))
      ((C.tensorAct_normal hA _ _ _ _).comp
        (T.normalMapHom _ (Interval.Emb.isPreserving_incl h₁ h₂)))
      (fun u => ?_) (fun u => ?_) x
    · show whiteAct τ hA C K hK (T.map (Interval.Emb.incl h₁ h₂) (τ.first J u)) = _
      rw [τ.map_first]
      exact (C.tensorAct_first hA τ _ _ _ _).trans (C.act_incl _ _ _ (fun _ => rfl) u)
    · show whiteAct τ hA C K hK (T.map (Interval.Emb.incl h₁ h₂) (τ.second J u)) = _
      rw [τ.map_second]
      exact (C.tensorAct_second hA τ _ _ _ _).trans
        (C.act_incl _ _ (Interval.Emb.incl h₁ h₂).reverse (fun v => neg_neg (v : ℝ)) u)
  black_incl _ _ _ _ _ := rfl
  upper_incl {I K} hI hK h₁ h₂ x := by
    show C.act _ _ (hr.fold K (r.map _ x)) = C.act _ _ (hr.fold I x)
    rw [hr.fold_map]
    refine C.act_incl _ _ _ (fun t => ?_) _
    show K.mirrorWhite.sign * ((BiInterval.Emb.incl h₁ h₂).whiteDouble.toFun
      (I.mirrorWhite.ofOriented t) : ℝ) = t
    rw [← BiInterval.Emb.eq_whiteDouble (G := BiInterval.Emb.incl (I := I.mirrorWhite)
      (J := K.mirrorWhite) h₁ (neg_le_neg h₁)) fun _ _ _ => ⟨id, id⟩]
    show K.mirrorWhite.sign * (I.mirrorWhite.sign * (t : ℝ)) = t
    rw [BiInterval.sign_of_positive (I := I.mirrorWhite) hI.1,
      BiInterval.sign_of_positive (I := K.mirrorWhite) hK.1, one_mul, one_mul]
  lower_incl {I K} hI hK h₁ h₂ x := by
    show C.act _ _ (A.map (Interval.toShifted _ 2) (hr.fold K (r.map _ x))) =
      C.act _ _ (A.map (Interval.toShifted _ 2) (hr.fold I x))
    rw [hr.fold_map, ← A.map_comp]
    refine C.act_map_eq _ _ _ _ (fun t => ?_) _
    show K.mirrorWhite.sign * ((BiInterval.Emb.incl h₁ h₂).whiteDouble.toFun
      (I.mirrorWhite.ofOriented t) : ℝ) + 2 = t + 2
    rw [← BiInterval.Emb.eq_whiteDouble (G := BiInterval.Emb.incl (I := I.mirrorWhite)
      (J := K.mirrorWhite) h₁ (neg_le_neg h₁)) fun _ _ _ => ⟨id, id⟩]
    show K.mirrorWhite.sign * (I.mirrorWhite.sign * (t : ℝ)) + 2 = t + 2
    rw [BiInterval.sign_of_negative (I := I.mirrorWhite) hI.1,
      BiInterval.sign_of_negative (I := K.mirrorWhite) hK.1]
    ring
  upper_white {J I} hJ hI h z := by
    have hg := hI.isPreserving_inclWhite h hJ.2
    refine C.eq_tensorAct hA τ _ _ _
      (((C.act _ (BiInterval.mirrorWhite_oriented_length hI.2.1)).comp
        (hr.fold I).toStarAlgHom).comp ((r.white_oriented _).toNormalStarAlgHom hg).toStarAlgHom)
      (((C.act_normal _ _).comp (hr.fold I)).comp ((r.white_oriented _).toNormalStarAlgHom hg))
      (fun u => ?_) (fun u => ?_) z
    · show C.act _ _ (hr.fold I (r.white _ (τ.first J u))) = _
      rw [hr.fold_white_first]
      refine C.act_incl _ _ _ (fun t => ?_) u
      show I.mirrorWhite.sign * (t : ℝ) = t
      rw [BiInterval.sign_of_positive (I := I.mirrorWhite) hI.1, one_mul]
    · show C.act _ _ (hr.fold I (r.white _ (τ.second J u))) = _
      refine (congrArg (C.act _ _) (hr.fold_white_second _ u)).trans ?_
      refine C.act_incl _ _ _ (fun t => ?_) u
      show I.mirrorWhite.sign * -(-(t : ℝ)) = t
      rw [BiInterval.sign_of_positive (I := I.mirrorWhite) hI.1, one_mul, neg_neg]
  upper_black {J I} hJ hI h x := rep_scalar _ (r.black _) (r.black_oriented _).map_one x
  lower_white {J I} hJ hI h z := by
    have hg := hI.isPreserving_belowWhite hJ.1 h
    refine C.eq_tensorAct hA τ _ _ _
      (((C.act (I.mirrorWhite.oriented.shifted 2)
          (Interval.shifted_length (BiInterval.mirrorWhite_oriented_length hI.2.1))).comp
        ((A.normalMapHom _ (Interval.isPreserving_toShifted _ 2)).comp
          (hr.fold I)).toStarAlgHom).comp
        ((r.white_oriented _).toNormalStarAlgHom hg).toStarAlgHom)
      (((C.act_normal _ _).comp ((A.normalMapHom _ (Interval.isPreserving_toShifted _ 2)).comp
        (hr.fold I))).comp ((r.white_oriented _).toNormalStarAlgHom hg))
      (fun u => ?_) (fun u => ?_) z
    · show C.act _ _ (A.map (Interval.toShifted _ 2) (hr.fold I (r.white _ (τ.first J u)))) = _
      rw [hr.fold_white_first, ← A.map_comp]
      refine C.act_translate _ _ _ (fun t => ?_) u
      show I.mirrorWhite.sign * (-2 - (t : ℝ)) + 2 = t + 4
      rw [BiInterval.sign_of_negative (I := I.mirrorWhite) hI.1]
      ring
    · show C.act _ _ (A.map (Interval.toShifted _ 2) (hr.fold I (r.white _ (τ.second J u)))) = _
      refine (congrArg (fun w => C.act _ _ (A.map (Interval.toShifted _ 2) w))
        (hr.fold_white_second _ u)).trans ?_
      refine (congrArg (C.act _ _) (A.map_comp _ _ u).symm).trans ?_
      refine C.act_incl _ _ _ (fun t => ?_) u
      show I.mirrorWhite.sign * -(-2 - -(t : ℝ)) + 2 = t
      rw [BiInterval.sign_of_negative (I := I.mirrorWhite) hI.1]
      ring
  lower_black {J I} hJ hI h x := rep_scalar _ (r.black _) (r.black_oriented _).map_one x
  white_white_comm {J K} hJ hK h x y := by
    have := hJ.1
    have := hJ.2
    have := hK.1
    have := hK.2
    have := J.lt
    have := K.lt
    refine (C.commute_pairRep_pairRep hA hK.separated _ _ hJ.separated _ _ ?_ ?_ ?_ ?_ _ _).eq
    · exact .inl ⟨h, by linarith⟩
    · exact .inl ⟨show J.hi ≤ -K.hi by linarith, show -K.lo ≤ J.lo + 4 by linarith⟩
    · exact .inr ⟨show K.hi ≤ -J.hi by linarith, show -J.lo ≤ K.lo + 4 by linarith⟩
    · exact .inr ⟨show -K.lo ≤ -J.hi by linarith, show -J.lo ≤ -K.hi + 4 by linarith⟩
  black_black_comm _ _ _ x y := (commute_scalarAct x _).eq
  white_black_comm _ _ x y := (commute_scalarAct y _).symm.eq
  white_upper_comm {J I} hJ hI h x y := by
    have := hJ.1
    have := hI.2.1
    have := I.lo_neg
    have := J.lt
    refine (C.commute_act_pairRep hA _ _ _ _ ?_ ?_ _ _).symm.eq
    · refine .inr ⟨?_, ?_⟩
      · rw [BiInterval.mirrorWhite_oriented_lo]; exact h
      · rw [BiInterval.mirrorWhite_oriented_hi]; linarith
    · refine .inl ⟨?_, ?_⟩
      · rw [BiInterval.mirrorWhite_oriented_hi]
        show -I.lo ≤ -J.hi
        linarith
      · rw [BiInterval.mirrorWhite_oriented_lo]
        show -J.lo ≤ I.lo + 4
        linarith
  black_upper_comm _ _ _ x y := (commute_scalarAct x _).eq
  white_lower_comm {J I} hJ hI h x y := by
    have := hJ.1
    have := hJ.2
    have := hI.2.1
    have := I.lo_neg
    have := J.lt
    refine (C.commute_act_pairRep hA _ _ _ _ ?_ ?_ _ _).symm.eq
    · refine .inr ⟨?_, ?_⟩
      · show J.hi ≤ I.mirrorWhite.oriented.lo + 2
        rw [BiInterval.mirrorWhite_oriented_lo]; linarith
      · show I.mirrorWhite.oriented.hi + 2 ≤ J.lo + 4
        rw [BiInterval.mirrorWhite_oriented_hi]; linarith
    · refine .inr ⟨?_, ?_⟩
      · show -J.lo ≤ I.mirrorWhite.oriented.lo + 2
        rw [BiInterval.mirrorWhite_oriented_lo]; linarith
      · show I.mirrorWhite.oriented.hi + 2 ≤ -J.hi + 4
        rw [BiInterval.mirrorWhite_oriented_hi]; linarith
  black_lower_comm _ _ _ x y := (commute_scalarAct x _).eq
  upper_lower_comm {I K} hI hK h₁ h₂ x y := by
    refine (C.act_comm _ _ ?_ ?_ _ _).eq
    · show I.mirrorWhite.oriented.hi ≤ K.mirrorWhite.oriented.lo + 2
      rw [BiInterval.mirrorWhite_oriented_hi, BiInterval.mirrorWhite_oriented_lo]
      linarith
    · show K.mirrorWhite.oriented.hi + 2 ≤ I.mirrorWhite.oriented.lo + 4
      rw [BiInterval.mirrorWhite_oriented_hi, BiInterval.mirrorWhite_oriented_lo]
      linarith

/-- **It is a vacuum sector.** -/
theorem isVacuum_vacuumSector (hC : C.IsVacuum) : (vacuumSector hr hA C).IsVacuum := by
  have hlo : upperHalf.lo = BiInterval.standard.mirrorWhite.oriented.lo :=
    (BiInterval.mirrorWhite_oriented_lo BiInterval.standard).symm
  have hhi : upperHalf.hi = BiInterval.standard.mirrorWhite.oriented.hi := by
    rw [BiInterval.mirrorWhite_oriented_hi]
    norm_num [upperHalf, BiInterval.standard]
  let i : Interval.Emb BiInterval.standard.mirrorWhite.oriented upperHalf :=
    Interval.Emb.incl hlo.le hhi.ge
  have hi : i.IsPreserving := fun _ _ h => h
  have hs : Function.Surjective (A.map i) := hA.map_surjective_of_range i hi (by
    rw [range_eq_Icc_of_forall_eq i fun _ => rfl, ← hlo, ← hhi]
    rfl)
  refine hC.isVacuum_sector _ ((A.normalMapHom i hi).comp (hr.fold _))
    (Function.Bijective.comp (g := A.map i) ⟨A.map_injective i, hs⟩ (hr.fold_bijective _))
    (LinearIsometryEquiv.refl ℂ _) (fun x v => ?_) fun y v => ?_
  · exact congrArg (fun t : C.space →L[ℂ] C.space => t v) (C.act_incl _ _ i (fun _ => rfl) _)
  · refine congrArg (fun t : C.space →L[ℂ] C.space => t v) ?_
    show C.act lowerHalf _ (A.map toLowerHalf (A.map i (hr.fold _ y))) =
      C.act _ _ (A.map (Interval.toShifted _ 2) (hr.fold _ (r.map BiInterval.standard.flip y)))
    rw [hr.fold_map, ← A.map_comp, ← A.map_comp]
    refine C.act_map_eq _ _ _ _ (fun t => ?_) _
    show 2 - (t : ℝ) = BiInterval.standard.reverse.mirrorWhite.sign *
      (BiInterval.standard.flip.whiteDouble.toFun
        (BiInterval.standard.mirrorWhite.ofOriented t) : ℝ) + 2
    rw [← BiInterval.Emb.eq_whiteDouble (G := BiInterval.standard.mirrorWhite.flip)
      fun _ _ _ => ⟨id, id⟩]
    show 2 - (t : ℝ) = BiInterval.standard.reverse.mirrorWhite.sign *
      (BiInterval.standard.mirrorWhite.sign * (t : ℝ)) + 2
    rw [BiInterval.sign_of_positive (I := BiInterval.standard.mirrorWhite) rfl,
      BiInterval.sign_of_negative (I := BiInterval.standard.reverse.mirrorWhite) rfl]
    ring

end IsEvaluation

end Net

end ConformalNet
