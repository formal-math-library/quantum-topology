/-
Vacuum sectors of the coevaluation defect.
-/
import Canon.Lemmas.ConformalNet.Dual.FoldedVacuum

/-!
# Vacuum sectors of the coevaluation

As for the evaluation, with the colours exchanged: an interval around a defect point acts as the
double of its black part, a black interval as the pair of its two copies and a white one by
scalars.

## Main definitions

* `ConformalNet.Net.IsCoevaluation.fold`: the identification with the doubles.
* `ConformalNet.Net.IsCoevaluation.vacuumSector`: the sector.

## Main results

* `ConformalNet.Net.IsCoevaluation.isVacuum_vacuumSector`: on a vacuum representation it is a
  vacuum sector.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace Net

variable {A T : Net}

namespace IsCoevaluation

variable {τ : TensorProduct A.reverse A T} {s : BicolouredNet trivial T}

section Fold

variable (hs : IsCoevaluation τ s) {I I' : BiInterval} {K : Interval}

/-- The identification of the value of the coevaluation with the value on the double. -/
def fold (I : BiInterval) :
    NormalStarAlgHom (s.alg I).alg (A.alg I.mirrorBlack.oriented).alg := hs.choose I

/-- It is bijective. -/
theorem fold_bijective (I : BiInterval) : Function.Bijective (hs.fold I).toStarAlgHom :=
  hs.choose_spec.1 I

/-- It is natural. -/
theorem fold_map (f : BiInterval.Emb I I') (x : (s.alg I).Elements) :
    hs.fold I' (s.map f x) = A.map f.blackDouble.oriented (hs.fold I x) :=
  hs.choose_spec.2.1 f _ (BiInterval.Emb.isBlackDouble_blackDouble f) x

/-- The first factor of a black interval is the mirror image. -/
theorem fold_black_first (g : BiInterval.BlackEmb K I) (x : (A.alg K.reverse).Elements) :
    hs.fold I (s.black g (τ.first K x)) =
      A.map (I.mirrorBlack.toOriented.comp (BiInterval.blackMirror g).toEmb) x :=
  hs.choose_spec.2.2.1 g _ (fun _ => rfl) _ x (τ.iso_first K x)

/-- The second factor of a black interval is the copy in place. -/
theorem fold_black_second (g : BiInterval.BlackEmb K I) (y : (A.alg K).Elements) :
    hs.fold I (s.black g (τ.second K y)) =
      A.map (I.mirrorBlack.toOriented.comp (BiInterval.blackInPlace g).toEmb) y :=
  hs.choose_spec.2.2.2 g _ (fun _ => rfl) _ y (τ.iso_second K y)

end Fold

variable (hs : IsCoevaluation τ s) (hA : A.IsConformal) (C : CircleRep A)

variable (τ) in
/-- The action of a black interval: the pair of its copies. -/
def blackAct (J : Interval) (h : J.IsBlack) :
    (T.alg J).Elements →⋆ₐ[ℂ] (C.space →L[ℂ] C.space) :=
  C.tensorAct hA τ h.separated (NormalStarAlgHom.id (A.alg J.reverse).alg)
    (NormalStarAlgHom.id (A.alg J).alg)

/-- **The vacuum sector of the coevaluation.** -/
def vacuumSector : Sector s s where
  space := C.space
  white _ _ := ScalarBimodule.act C.space
  black := blackAct τ hA C
  upper I h := (C.act _ (BiInterval.mirrorBlack_oriented_length h.2.2)).comp
    (hs.fold I).toStarAlgHom
  lower I h := (C.act (I.mirrorBlack.oriented.shifted 2)
      (Interval.shifted_length (BiInterval.mirrorBlack_oriented_length h.2.2))).comp
    ((A.normalMapHom _ (Interval.isPreserving_toShifted _ 2)).comp (hs.fold I)).toStarAlgHom
  white_normal _ _ := ScalarBimodule.isNormalMap_act _
  black_normal _ _ := C.tensorAct_normal hA _ _ _ _
  upper_normal I _ := (C.act_normal _ _).comp (hs.fold I)
  lower_normal I _ := (C.act_normal _ _).comp
    ((A.normalMapHom _ (Interval.isPreserving_toShifted _ 2)).comp (hs.fold I))
  white_incl _ _ _ _ _ := rfl
  black_incl {J K} hJ hK h₁ h₂ x := by
    refine C.eq_tensorAct hA τ _ _ _ ((blackAct τ hA C K hK).comp
      (T.mapHom (Interval.Emb.incl h₁ h₂) (Interval.Emb.isPreserving_incl _ _)))
      ((C.tensorAct_normal hA _ _ _ _).comp
        (T.normalMapHom _ (Interval.Emb.isPreserving_incl h₁ h₂)))
      (fun u => ?_) (fun u => ?_) x
    · show blackAct τ hA C K hK (T.map (Interval.Emb.incl h₁ h₂) (τ.first J u)) = _
      rw [τ.map_first]
      exact (C.tensorAct_first hA τ _ _ _ _).trans
        (C.act_incl _ _ (Interval.Emb.incl h₁ h₂).reverse (fun v => neg_neg (v : ℝ)) u)
    · show blackAct τ hA C K hK (T.map (Interval.Emb.incl h₁ h₂) (τ.second J u)) = _
      rw [τ.map_second]
      exact (C.tensorAct_second hA τ _ _ _ _).trans (C.act_incl _ _ _ (fun _ => rfl) u)
  upper_incl {I K} hI hK h₁ h₂ x := by
    show C.act _ _ (hs.fold K (s.map _ x)) = C.act _ _ (hs.fold I x)
    rw [hs.fold_map]
    refine C.act_incl _ _ _ (fun t => ?_) _
    show K.mirrorBlack.sign * ((BiInterval.Emb.incl h₁ h₂).blackDouble.toFun
      (I.mirrorBlack.ofOriented t) : ℝ) = t
    rw [← BiInterval.Emb.eq_blackDouble (G := BiInterval.Emb.incl (I := I.mirrorBlack)
      (J := K.mirrorBlack) (neg_le_neg h₂) h₂) fun _ _ _ => ⟨id, id⟩]
    show K.mirrorBlack.sign * (I.mirrorBlack.sign * (t : ℝ)) = t
    rw [BiInterval.sign_of_positive (I := I.mirrorBlack) hI.1,
      BiInterval.sign_of_positive (I := K.mirrorBlack) hK.1, one_mul, one_mul]
  lower_incl {I K} hI hK h₁ h₂ x := by
    show C.act _ _ (A.map (Interval.toShifted _ 2) (hs.fold K (s.map _ x))) =
      C.act _ _ (A.map (Interval.toShifted _ 2) (hs.fold I x))
    rw [hs.fold_map, ← A.map_comp]
    refine C.act_map_eq _ _ _ _ (fun t => ?_) _
    show K.mirrorBlack.sign * ((BiInterval.Emb.incl h₁ h₂).blackDouble.toFun
      (I.mirrorBlack.ofOriented t) : ℝ) + 2 = t + 2
    rw [← BiInterval.Emb.eq_blackDouble (G := BiInterval.Emb.incl (I := I.mirrorBlack)
      (J := K.mirrorBlack) (neg_le_neg h₂) h₂) fun _ _ _ => ⟨id, id⟩]
    show K.mirrorBlack.sign * (I.mirrorBlack.sign * (t : ℝ)) + 2 = t + 2
    rw [BiInterval.sign_of_negative (I := I.mirrorBlack) hI.1,
      BiInterval.sign_of_negative (I := K.mirrorBlack) hK.1]
    ring
  upper_white {J I} hJ hI h x := rep_scalar _ (s.white _) (s.white_oriented _).map_one x
  upper_black {J I} hJ hI h z := by
    have hg := hI.isPreserving_inclBlack hJ.1 h
    refine C.eq_tensorAct hA τ _ _ _
      (((C.act _ (BiInterval.mirrorBlack_oriented_length hI.2.2)).comp
        (hs.fold I).toStarAlgHom).comp ((s.black_oriented _).toNormalStarAlgHom hg).toStarAlgHom)
      (((C.act_normal _ _).comp (hs.fold I)).comp ((s.black_oriented _).toNormalStarAlgHom hg))
      (fun u => ?_) (fun u => ?_) z
    · show C.act _ _ (hs.fold I (s.black _ (τ.first J u))) = _
      refine (congrArg (C.act _ _) (hs.fold_black_first _ u)).trans ?_
      refine C.act_incl _ _ _ (fun t => ?_) u
      show I.mirrorBlack.sign * -(-(t : ℝ)) = t
      rw [BiInterval.sign_of_positive (I := I.mirrorBlack) hI.1, one_mul, neg_neg]
    · show C.act _ _ (hs.fold I (s.black _ (τ.second J u))) = _
      rw [hs.fold_black_second]
      refine C.act_incl _ _ _ (fun t => ?_) u
      show I.mirrorBlack.sign * (t : ℝ) = t
      rw [BiInterval.sign_of_positive (I := I.mirrorBlack) hI.1, one_mul]
  lower_white {J I} hJ hI h x := rep_scalar _ (s.white _) (s.white_oriented _).map_one x
  lower_black {J I} hJ hI h z := by
    have hg := hI.isPreserving_belowBlack hJ.2 h
    refine C.eq_tensorAct hA τ _ _ _
      (((C.act (I.mirrorBlack.oriented.shifted 2)
          (Interval.shifted_length (BiInterval.mirrorBlack_oriented_length hI.2.2))).comp
        ((A.normalMapHom _ (Interval.isPreserving_toShifted _ 2)).comp
          (hs.fold I)).toStarAlgHom).comp
        ((s.black_oriented _).toNormalStarAlgHom hg).toStarAlgHom)
      (((C.act_normal _ _).comp ((A.normalMapHom _ (Interval.isPreserving_toShifted _ 2)).comp
        (hs.fold I))).comp ((s.black_oriented _).toNormalStarAlgHom hg))
      (fun u => ?_) (fun u => ?_) z
    · show C.act _ _ (A.map (Interval.toShifted _ 2) (hs.fold I (s.black _ (τ.first J u)))) = _
      refine (congrArg (fun w => C.act _ _ (A.map (Interval.toShifted _ 2) w))
        (hs.fold_black_first _ u)).trans ?_
      refine (congrArg (C.act _ _) (A.map_comp _ _ u).symm).trans ?_
      refine C.act_translate _ _ _ (fun t => ?_) u
      show I.mirrorBlack.sign * -(2 - -(t : ℝ)) + 2 = t + 4
      rw [BiInterval.sign_of_negative (I := I.mirrorBlack) hI.1]
      ring
    · show C.act _ _ (A.map (Interval.toShifted _ 2) (hs.fold I (s.black _ (τ.second J u)))) = _
      rw [hs.fold_black_second, ← A.map_comp]
      refine C.act_incl _ _ _ (fun t => ?_) u
      show I.mirrorBlack.sign * (2 - (t : ℝ)) + 2 = t
      rw [BiInterval.sign_of_negative (I := I.mirrorBlack) hI.1]
      ring
  white_white_comm _ _ _ x y := (commute_scalarAct x _).eq
  black_black_comm {J K} hJ hK h x y := by
    have := hJ.1
    have := hJ.2
    have := hK.1
    have := hK.2
    have := J.lt
    have := K.lt
    refine (C.commute_pairRep_pairRep hA hK.separated _ _ hJ.separated _ _ ?_ ?_ ?_ ?_ _ _).eq
    · exact .inr ⟨show -K.lo ≤ -J.hi by linarith, show -J.lo ≤ -K.hi + 4 by linarith⟩
    · exact .inl ⟨show -J.lo ≤ K.lo by linarith, show K.hi ≤ -J.hi + 4 by linarith⟩
    · exact .inr ⟨show -K.lo ≤ J.lo by linarith, show J.hi ≤ -K.hi + 4 by linarith⟩
    · exact .inl ⟨h, show K.hi ≤ J.lo + 4 by linarith⟩
  white_black_comm _ _ x y := (commute_scalarAct x _).eq
  white_upper_comm _ _ _ x y := (commute_scalarAct x _).eq
  black_upper_comm {J I} hJ hI h x y := by
    have := hJ.2
    have := hI.2.2
    have := I.hi_pos
    have := J.lt
    refine (C.commute_act_pairRep hA _ _ _ _ ?_ ?_ _ _).symm.eq
    · refine .inr ⟨?_, ?_⟩
      · rw [BiInterval.mirrorBlack_oriented_lo]
        show -J.lo ≤ -I.hi
        linarith
      · rw [BiInterval.mirrorBlack_oriented_hi]
        show I.hi ≤ -J.hi + 4
        linarith
    · refine .inl ⟨?_, ?_⟩
      · rw [BiInterval.mirrorBlack_oriented_hi]; exact h
      · rw [BiInterval.mirrorBlack_oriented_lo]; linarith
  white_lower_comm _ _ _ x y := (commute_scalarAct x _).eq
  black_lower_comm {J I} hJ hI h x y := by
    have := hJ.1
    have := hJ.2
    have := hI.2.2
    have := I.hi_pos
    have := J.lt
    refine (C.commute_act_pairRep hA _ _ _ _ ?_ ?_ _ _).symm.eq
    · refine .inr ⟨?_, ?_⟩
      · show -J.lo ≤ I.mirrorBlack.oriented.lo + 2
        rw [BiInterval.mirrorBlack_oriented_lo]; linarith
      · show I.mirrorBlack.oriented.hi + 2 ≤ -J.hi + 4
        rw [BiInterval.mirrorBlack_oriented_hi]; linarith
    · refine .inr ⟨?_, ?_⟩
      · show J.hi ≤ I.mirrorBlack.oriented.lo + 2
        rw [BiInterval.mirrorBlack_oriented_lo]; linarith
      · show I.mirrorBlack.oriented.hi + 2 ≤ J.lo + 4
        rw [BiInterval.mirrorBlack_oriented_hi]; linarith
  upper_lower_comm {I K} hI hK h₁ h₂ x y := by
    refine (C.act_comm _ _ ?_ ?_ _ _).eq
    · show I.mirrorBlack.oriented.hi ≤ K.mirrorBlack.oriented.lo + 2
      rw [BiInterval.mirrorBlack_oriented_hi, BiInterval.mirrorBlack_oriented_lo]
      linarith
    · show K.mirrorBlack.oriented.hi + 2 ≤ I.mirrorBlack.oriented.lo + 4
      rw [BiInterval.mirrorBlack_oriented_hi, BiInterval.mirrorBlack_oriented_lo]
      linarith

/-- **It is a vacuum sector.** -/
theorem isVacuum_vacuumSector (hC : C.IsVacuum) : (vacuumSector hs hA C).IsVacuum := by
  have hlo : upperHalf.lo = BiInterval.standard.mirrorBlack.oriented.lo := by
    rw [BiInterval.mirrorBlack_oriented_lo]
    norm_num [upperHalf, BiInterval.standard]
  have hhi : upperHalf.hi = BiInterval.standard.mirrorBlack.oriented.hi :=
    (BiInterval.mirrorBlack_oriented_hi BiInterval.standard).symm
  let i : Interval.Emb BiInterval.standard.mirrorBlack.oriented upperHalf :=
    Interval.Emb.incl hlo.le hhi.ge
  have hi : i.IsPreserving := fun _ _ h => h
  have hsurj : Function.Surjective (A.map i) := hA.map_surjective_of_range i hi (by
    rw [range_eq_Icc_of_forall_eq i fun _ => rfl, ← hlo, ← hhi]
    rfl)
  refine hC.isVacuum_sector _ ((A.normalMapHom i hi).comp (hs.fold _))
    (Function.Bijective.comp (g := A.map i) ⟨A.map_injective i, hsurj⟩ (hs.fold_bijective _))
    (LinearIsometryEquiv.refl ℂ _) (fun x v => ?_) fun y v => ?_
  · exact congrArg (fun t : C.space →L[ℂ] C.space => t v) (C.act_incl _ _ i (fun _ => rfl) _)
  · refine congrArg (fun t : C.space →L[ℂ] C.space => t v) ?_
    show C.act lowerHalf _ (A.map toLowerHalf (A.map i (hs.fold _ y))) =
      C.act _ _ (A.map (Interval.toShifted _ 2) (hs.fold _ (s.map BiInterval.standard.flip y)))
    rw [hs.fold_map, ← A.map_comp, ← A.map_comp]
    refine C.act_map_eq _ _ _ _ (fun t => ?_) _
    show 2 - (t : ℝ) = BiInterval.standard.reverse.mirrorBlack.sign *
      (BiInterval.standard.flip.blackDouble.toFun
        (BiInterval.standard.mirrorBlack.ofOriented t) : ℝ) + 2
    rw [← BiInterval.Emb.eq_blackDouble (G := BiInterval.standard.mirrorBlack.flip)
      fun _ _ _ => ⟨id, id⟩]
    show 2 - (t : ℝ) = BiInterval.standard.reverse.mirrorBlack.sign *
      (BiInterval.standard.mirrorBlack.sign * (t : ℝ)) + 2
    rw [BiInterval.sign_of_positive (I := BiInterval.standard.mirrorBlack) rfl,
      BiInterval.sign_of_negative (I := BiInterval.standard.reverse.mirrorBlack) rfl]
    ring

end IsCoevaluation

end Net

end ConformalNet
