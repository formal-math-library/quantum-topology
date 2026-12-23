/-
The counit sector mirrored.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleReflectionBlack
import Canon.Lemmas.ConformalNet.Dual.CounitSector
import Canon.Lemmas.ConformalNet.Dual.FoldedExchanged
import Canon.Lemmas.ConformalNet.Dual.IdentityExchanged
import Canon.Lemmas.ConformalNet.Dual.ScalarHorizontal

/-!
# The counit sector mirrored

The circle of the counit sector carries the evaluation at `0` and the coevaluation at `2`. The
mirror that exchanges the colours exchanges the two defects, and the two copies of a white
interval with those of a black one; on the circle this is the reflection `t ↦ 2 - t`, which a
vacuum representation implements antiunitarily. So the counit sector is its own mirror.

## Main results

* `ConformalNet.Net.CircleRep.transpose_act_map`: a reflected arc.
* `ConformalNet.Net.IsEvaluation.exists_counit_mirrored`: the unitary onto the mirrored sector.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval (standard isUpper_standard isLower_standard_reverse)

namespace BiInterval.Emb

/-- A white double of an inclusion is an inclusion. -/
theorem apply_whiteDouble_incl {I J : BiInterval} (g : Emb I J)
    (hg : ∀ t, (g.toFun t : ℝ) = t) (u : I.mirrorWhite.toInterval.carrier) :
    (g.whiteDouble.toFun u : ℝ) = u := by
  have hlo : J.lo ≤ I.lo := (g.toFun ⟨I.lo, I.lo_mem⟩).2.1.trans_eq (hg _)
  rw [← Emb.eq_whiteDouble (G := Emb.incl (I := I.mirrorWhite)
    (J := J.mirrorWhite) hlo (neg_le_neg hlo)) fun x x' _ =>
      ⟨fun e => e.trans (hg x).symm, fun e => e.trans (congrArg Neg.neg (hg x).symm)⟩]
  rfl

/-- A black double of an inclusion is an inclusion. -/
theorem apply_blackDouble_incl {I J : BiInterval} (g : Emb I J)
    (hg : ∀ t, (g.toFun t : ℝ) = t) (u : I.mirrorBlack.toInterval.carrier) :
    (g.blackDouble.toFun u : ℝ) = u := by
  have hhi : I.hi ≤ J.hi := (hg _).symm.trans_le (g.toFun ⟨I.hi, I.hi_mem⟩).2.2
  rw [← Emb.eq_blackDouble (G := Emb.incl (I := I.mirrorBlack)
    (J := J.mirrorBlack) (neg_le_neg hhi) hhi) fun x x' _ =>
      ⟨fun e => e.trans (hg x).symm, fun e => e.trans (congrArg Neg.neg (hg x).symm)⟩]
  rfl

end BiInterval.Emb

namespace Net

variable {A T : Net}

namespace CircleRep

variable {C : CircleRep A} {Θ : C.space ≃ₗᵢ⋆[ℂ] C.space}

/-- `Θ` is the reflection `t ↦ 2 - t` of the circle. -/
def IsReflectionOne (C : CircleRep A) (Θ : C.space ≃ₗᵢ⋆[ℂ] C.space) : Prop :=
  ∀ {J J' : Interval} (hJ : J.hi - J.lo < 4) (hJ' : J'.hi - J'.lo < 4) (f : Interval.Emb J J'),
    (∀ t, (f t : ℝ) = 2 - t) → ∀ x, transpose Θ (C.act J hJ x) = C.act J' hJ' (A.map f x)

/-- An arc, reflected and moved by whole turns. -/
theorem transpose_act_map (hΘ : C.IsReflectionOne Θ) {J P P' : Interval} (hP : P.hi - P.lo < 4)
    (hP' : P'.hi - P'.lo < 4) (g : Interval.Emb J P) (g' : Interval.Emb J P') (k : ℤ)
    (h : ∀ t, (g' t : ℝ) = 2 - g t + 4 * (k : ℝ)) (x : (A.alg J).Elements) :
    transpose Θ (C.act P hP (A.map g x)) = C.act P' hP' (A.map g' x) := by
  let L : Interval := ⟨2 - P.hi, 2 - P.lo, by linarith [P.lt]⟩
  let M : Interval := ⟨L.lo + 4 * (k : ℝ), L.hi + 4 * (k : ℝ), by linarith [L.lt]⟩
  have hL : L.hi - L.lo < 4 := by show 2 - P.lo - (2 - P.hi) < 4; linarith
  have hM : M.hi - M.lo < 4 := by
    show L.hi + 4 * (k : ℝ) - (L.lo + 4 * (k : ℝ)) < 4; linarith
  let r : Interval.Emb P L := Interval.Emb.reflect 2 le_rfl le_rfl
  let s : Interval.Emb L M := Interval.Emb.shift (4 * (k : ℝ)) le_rfl le_rfl
  rw [hΘ hP hL r (fun _ => rfl), ← A.map_comp,
    ← C.act_translate_int hL hM k s (fun _ => rfl), ← A.map_comp]
  exact (C.act_map_eq hM hP' (s.comp (r.comp g)) g' h x).symm

/-- Two halved copies, reflected. -/
theorem transpose_halvedAct_map (hA : A.IsConformal) (τ : TensorProduct A A.reverse T)
    (hinv : ∀ v, Θ (Θ v) = v) (hΘ : C.IsReflectionOne Θ) {K L : Interval} {c d c' d' : ℝ}
    (h : (K.halved c).Separated (K.reverse.halved d))
    (h' : (L.halved c').Separated (L.reverse.halved d')) (f : Interval.Emb L K)
    (hf : ∀ t, (f t : ℝ) = -t) (k l : ℤ) (e₁ : c' = 2 - c + 4 * (k : ℝ))
    (e₂ : d' = 2 - d + 4 * (l : ℝ)) (z : (T.alg L).Elements) :
    transpose Θ (C.halvedAct hA τ K c d h (T.map f z)) = C.halvedAct hA τ L c' d' h' z := by
  have hp : ¬ f.IsPreserving := fun hp => by
    have h := hp (Interval.Emb.lo_lt_hi L)
    change (f _ : ℝ) < f _ at h
    rw [hf, hf] at h
    linarith [L.lt, show -L.lo < -L.hi from h]
  refine C.eq_halvedAct hA τ h' (transposedHom hinv (C.halvedAct hA τ K c d h) (T.map f)
    (T.isOrientedHom f) hp)
    (isNormalMap_transposedHom hinv _ _ _ hp (C.halvedAct_normal hA τ h)) (fun x => ?_)
    (fun y => ?_) z
  · show transpose Θ (C.halvedAct hA τ K c d h (T.map f (τ.first L x))) = _
    rw [τ.map_first, C.halvedAct_first, ← A.map_comp]
    refine transpose_act_map hΘ _ _ _ _ k (fun t => ?_) x
    show (t : ℝ) / 2 + c' = 2 - ((f t : ℝ) / 2 + c) + 4 * (k : ℝ)
    rw [hf, e₁]
    ring
  · show transpose Θ (C.halvedAct hA τ K c d h (T.map f (τ.second L y))) = _
    rw [τ.map_second]
    refine (congrArg (transpose Θ) ((C.halvedAct_second hA τ h _).trans
      (congrArg (C.act _ _) (A.map_comp _ _ y).symm))).trans ?_
    refine transpose_act_map hΘ _ _ _ _ l (fun t => ?_) y
    show (t : ℝ) / 2 + d' = 2 - (-(f ⟨-(t : ℝ), _⟩ : ℝ) / 2 + d) + 4 * (l : ℝ)
    rw [hf, e₂]
    ring

end CircleRep

namespace IsEvaluation

variable {τ : TensorProduct A A.reverse T} {r : BicolouredNet T trivial}
    {s : BicolouredNet trivial T}
  (hr : IsEvaluation τ r) (hs : IsCoevaluation τ.swap s)
  {ρ : TensorProduct T trivial T} {ρ' : TensorProduct trivial T T} {F : BicolouredNet T T}
  (tp : BicolouredNet.TensorProduct ρ ρ' r s F) (hA : A.IsConformal) (C : CircleRep A)
  (hu : UnitsStandard ρ ρ') (φ : BicolouredNet.Fusion r s F)

/-- **The counit sector is its own mirror.** `β` and `γ` identify each defect with the other one
exchanged, compatibly with the doubles, and `κ` the composite with its exchanged one. -/
theorem exists_counit_mirrored (hC : C.IsVacuum)
    (hφl : ∀ x, tp.iso standard (φ.left standard x) =
      leftFactor _ (r.map (standard.leftPartIncl BiInterval.third_le_standard_hi) x))
    (hφr : ∀ y, tp.iso standard (φ.right standard y) =
      rightFactor _ (s.map (standard.rightPartIncl BiInterval.standard_lo_le_third) y))
    (β : DefectIso r s.exchanged) (γ : DefectIso s r.exchanged)
    (hβ : ∀ I x, A.map (BiInterval.blackDoubleExchanged I) (hs.fold I.exchanged (β.hom I x)) =
      hr.fold I x)
    (hγ : ∀ I y, A.map (BiInterval.whiteDoubleExchanged I) (hr.fold I.exchanged (γ.hom I y)) =
      hs.fold I y)
    (κ : DefectIso F F.exchanged)
    (hκl : ∀ I x, κ.hom I (φ.left I x) = φ.exchanged.left I (β.hom I.leftPart x))
    (hκr : ∀ I y, κ.hom I (φ.right I y) = φ.exchanged.right I (γ.hom I.rightPart y))
    {j : C.space ≃ₗᵢ⋆[ℂ] C.space} (hj : ∀ v, j (j v) = v) :
    let ε := counitSector hr hs tp hA C hu
    let ε' := ((ε.rotated.turned (j := j) hj).congrLower
      (BicolouredNet.identityExchanged T).symm).congrUpper κ
    ∃ V : ε.space ≃ₗᵢ[ℂ] ε'.space,
      (∀ x v, V (ε.upper _ isUpper_standard x v) = ε'.upper _ isUpper_standard x (V v)) ∧
      ∀ x v, V (ε.lower _ isLower_standard_reverse x v) =
        ε'.lower _ isLower_standard_reverse x (V v) := by
  intro ε ε'
  obtain ⟨Θ, hinv, hΘ⟩ := hC.exists_reflection_one hA
  replace hΘ : C.IsReflectionOne Θ := @hΘ
  let V : C.space ≃ₗᵢ[ℂ] C.space := Θ.trans j
  have key : ∀ (a b : C.space →L[ℂ] C.space), transpose Θ b = a →
      ∀ v, V (a v) = transpose j b (V v) := by
    intro a b h v
    rw [← h]
    show j (Θ (transpose Θ b v)) = transpose j b (j (Θ v))
    rw [transpose_apply, transpose_apply, hinv, hj]
  refine ⟨V, fun z v => ?_, fun z v => ?_⟩
  · -- the upper half
    refine Eq.trans ?_ (congrArg (fun a : C.space →L[ℂ] C.space => a (V v))
      (ε.mirrored_upper hj (κ.hom standard z)).symm)
    refine key _ _ ?_ v
    have hp : ¬ BiInterval.standardExchanged.IsPreserving :=
      BiInterval.not_isPreserving_standardExchanged
    let π := (transposedHom hinv (ε.upper standard isUpper_standard)
      (F.map BiInterval.standardExchanged) (F.map_oriented _) hp).comp (κ.hom standard).toStarAlgHom
    have hπ : IsNormalMap fun w => π w :=
      (isNormalMap_transposedHom hinv _ _ (F.map_oriented _) hp (ε.upper_normal _ _)).comp
        (κ.hom standard)
    refine DFunLike.congr_fun (IsNormalMap.eq_of_eqOn_generators
      ((φ.generate standard).2 (subset_generated _)) π (ε.upper standard isUpper_standard) hπ
      (ε.upper_normal _ _) ?_) z
    rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · refine ⟨φ.left standard x, rfl, ?_⟩
      show transpose Θ (ε.upper standard isUpper_standard
        (F.map BiInterval.standardExchanged (κ.hom standard (φ.left standard x)))) = _
      let g : BiInterval.Emb standard.leftPart.exchanged standard :=
        (standard.rightPartIncl BiInterval.standard_lo_le_third).comp
          BiInterval.standardRightExchanged
      have e : F.map BiInterval.standardExchanged (κ.hom standard (φ.left standard x)) =
          φ.right standard (s.map BiInterval.standardRightExchanged
            (β.hom standard.leftPart x)) :=
        (congrArg (F.map BiInterval.standardExchanged) (hκl standard x)).trans
          (φ.right_natural _ _ BiInterval.isRightContinuation_standardRightExchanged _).symm
      refine ((congrArg (transpose Θ) ((congrArg (ε.upper standard isUpper_standard) e).trans
        (counitSector_upper_second hr hs tp hA C hu isUpper_standard (hφr _)))).trans ?_).trans
          (counitSector_upper_first hr hs tp hA C hu isUpper_standard (hφl x)).symm
      let w : (A.alg standard.leftPart.exchanged.mirrorBlack.oriented).Elements :=
        hs.fold standard.leftPart.exchanged (β.hom standard.leftPart x)
      have e₁ : hs.fold standard (s.map (standard.rightPartIncl BiInterval.standard_lo_le_third)
          (s.map BiInterval.standardRightExchanged (β.hom standard.leftPart x))) =
            A.map g.blackDouble.oriented w :=
        (congrArg (hs.fold standard) (s.map_comp _ _ _).symm).trans (hs.fold_map g _)
      have e₂ : hr.fold standard (r.map (standard.leftPartIncl BiInterval.third_le_standard_hi) x) =
          A.map ((standard.leftPartIncl BiInterval.third_le_standard_hi).whiteDouble.oriented.comp
            standard.leftPart.blackDoubleExchanged) w :=
        ((hr.fold_map _ x).trans (congrArg (A.map _) (hβ standard.leftPart x).symm)).trans
          (A.map_comp _ _ w).symm
      rw [e₁, e₂, ← A.map_comp, ← A.map_comp]
      refine CircleRep.transpose_act_map hΘ _ _ _ _ 0 (fun t => ?_) _
      show standard.mirrorWhite.sign * ((standard.leftPartIncl
          BiInterval.third_le_standard_hi).whiteDouble.toFun
          (standard.leftPart.mirrorWhite.ofOriented (standard.leftPart.blackDoubleExchanged t)) : ℝ)
            / 2 + 0 =
        2 - (standard.mirrorBlack.sign * (g.blackDouble.toFun
          (standard.leftPart.exchanged.mirrorBlack.ofOriented t) : ℝ) / 2 + 2) + 4 * ((0 : ℤ) : ℝ)
      rw [BiInterval.Emb.apply_whiteDouble_incl _ fun _ => rfl,
        BiInterval.Emb.apply_blackDouble_incl g fun _ => rfl]
      show (1 : ℝ) * ((1 : ℝ) * (t : ℝ)) / 2 + 0 =
        2 - ((1 : ℝ) * ((-1 : ℝ) * (t : ℝ)) / 2 + 2) + 4 * ((0 : ℤ) : ℝ)
      push_cast
      ring
    · refine ⟨φ.right standard y, rfl, ?_⟩
      show transpose Θ (ε.upper standard isUpper_standard
        (F.map BiInterval.standardExchanged (κ.hom standard (φ.right standard y)))) = _
      let g : BiInterval.Emb standard.rightPart.exchanged standard :=
        (standard.leftPartIncl BiInterval.third_le_standard_hi).comp
          (BiInterval.standardLeftExchanged.comp standard.rightPartExchanged)
      have e : F.map BiInterval.standardExchanged (κ.hom standard (φ.right standard y)) =
          φ.left standard (r.map (BiInterval.standardLeftExchanged.comp
            standard.rightPartExchanged) (γ.hom standard.rightPart y)) :=
        ((congrArg (F.map BiInterval.standardExchanged) (hκr standard y)).trans
          (φ.left_natural _ _ BiInterval.isLeftContinuation_standardLeftExchanged _).symm).trans
          (congrArg (φ.left standard) (r.map_comp _ _ _).symm)
      refine ((congrArg (transpose Θ) ((congrArg (ε.upper standard isUpper_standard) e).trans
        (counitSector_upper_first hr hs tp hA C hu isUpper_standard (hφl _)))).trans ?_).trans
          (counitSector_upper_second hr hs tp hA C hu isUpper_standard (hφr y)).symm
      let w : (A.alg standard.rightPart.exchanged.mirrorWhite.oriented).Elements :=
        hr.fold standard.rightPart.exchanged (γ.hom standard.rightPart y)
      have e₁ : hr.fold standard (r.map (standard.leftPartIncl BiInterval.third_le_standard_hi)
          (r.map (BiInterval.standardLeftExchanged.comp standard.rightPartExchanged)
            (γ.hom standard.rightPart y))) = A.map g.whiteDouble.oriented w :=
        (congrArg (hr.fold standard) (r.map_comp _ _ _).symm).trans (hr.fold_map g _)
      have e₂ : hs.fold standard
          (s.map (standard.rightPartIncl BiInterval.standard_lo_le_third) y) =
          A.map ((standard.rightPartIncl BiInterval.standard_lo_le_third).blackDouble.oriented.comp
            standard.rightPart.whiteDoubleExchanged) w :=
        ((hs.fold_map _ y).trans (congrArg (A.map _) (hγ standard.rightPart y).symm)).trans
          (A.map_comp _ _ w).symm
      rw [e₁, e₂, ← A.map_comp, ← A.map_comp]
      refine CircleRep.transpose_act_map hΘ _ _ _ _ 0 (fun t => ?_) _
      show standard.mirrorBlack.sign * ((standard.rightPartIncl
          BiInterval.standard_lo_le_third).blackDouble.toFun
          (standard.rightPart.mirrorBlack.ofOriented (standard.rightPart.whiteDoubleExchanged t))
            : ℝ) / 2 + 2 =
        2 - (standard.mirrorWhite.sign * (g.whiteDouble.toFun
          (standard.rightPart.exchanged.mirrorWhite.ofOriented t) : ℝ) / 2 + 0) + 4 * ((0 : ℤ) : ℝ)
      rw [BiInterval.Emb.apply_blackDouble_incl _ fun _ => rfl,
        BiInterval.Emb.apply_whiteDouble_incl g fun _ => rfl]
      show (1 : ℝ) * ((1 : ℝ) * (t : ℝ)) / 2 + 2 =
        2 - ((1 : ℝ) * ((-1 : ℝ) * (t : ℝ)) / 2 + 0) + 4 * ((0 : ℤ) : ℝ)
      push_cast
      ring
  · -- the lower half
    let R := standard.reverse
    let m : Interval.Emb R.oriented R.exchanged.oriented :=
      Interval.Emb.incl
        (by norm_num [R, standard, BiInterval.oriented, BiInterval.exchanged, BiInterval.reverse])
        (by norm_num [R, standard, BiInterval.oriented, BiInterval.exchanged, BiInterval.reverse])
    let p : Interval.Emb R.oriented R.reverse.exchanged.oriented :=
      R.flip.exchanged.oriented.comp m
    refine key _ (ε.lower _ isLower_standard_reverse.isUpper_reverse.isLower_exchanged
      (T.map R.flip.exchanged.oriented ((BicolouredNet.identityExchanged T).symm.hom R z))) ?_ v
    rw [BicolouredNet.identityExchanged_symm_apply T R z m fun _ => rfl]
    refine Eq.trans (congrArg (fun u => transpose Θ
      (ε.lower _ isLower_standard_reverse.isUpper_reverse.isLower_exchanged u))
      (T.map_comp _ _ z).symm) ?_
    refine CircleRep.transpose_halvedAct_map hA τ hinv hΘ _ _ p (fun t => ?_) (-1) 0
      (by norm_num) (by norm_num) z
    show R.reverse.exchanged.sign * -((⟨-(R.exchanged.sign * (t : ℝ)), _⟩ :
      R.toInterval.carrier) : ℝ) = -(t : ℝ)
    simp [R, standard, BiInterval.sign, BiInterval.exchanged, BiInterval.reverse]

end IsEvaluation

end Net

end ConformalNet
