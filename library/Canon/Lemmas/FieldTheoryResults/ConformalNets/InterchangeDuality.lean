/-
Haag duality of a vacuum sector across one end of its upper half.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalUpper
import Canon.Lemmas.VonNeumann.StandardForm.Basic

/-!
# Haag duality of a vacuum sector across one end of its upper half

On a vacuum sector the commutant of the algebra of the upper half is that of the lower half. A
diffeomorphism supported in a black interval that moves the end `1` of the upper half to `5/3` is
implemented on the sector by inner covariance, so the commutant of the algebra of `[-1, 5/3]`
around the upper point is that of the interval left over around the lower one. The white end is
the mirror.

## Main results

* `FieldTheoryResults.ConformalNets.exists_lower_of_commute_blackEnd`: the black end.
* `FieldTheoryResults.ConformalNets.exists_lower_of_commute_whiteEnd`: the white end.
-/

open Set VonNeumannAlgebra ConformalNet
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open BiInterval

variable {A B : Net} {D E : BicolouredNet A B}

/-- On a vacuum sector an operator that commutes with the upper half is one of the lower half. -/
theorem exists_lower_of_commute_standard {H : Sector D D} (hH : H.IsVacuum)
    (T : H.space →L[ℂ] H.space)
    (hT : ∀ z, Commute T (H.upper standard isUpper_standard z)) :
    ∃ x, T = H.lower standard.reverse isLower_standard_reverse x := by
  obtain ⟨S, U, hl, hr⟩ := hH
  let U' : S.space ≃ₗᵢ[ℂ] H.space := U
  let T' : S.space →L[ℂ] S.space := (U'.symm.toContinuousLinearEquiv : H.space →L[ℂ] S.space) ∘L
    T ∘L (U'.toContinuousLinearEquiv : S.space →L[ℂ] H.space)
  obtain ⟨y, hy⟩ : ∃ y, (S.right y).unop = T' := by
    refine S.mem_algebra_commutant.1 (mem_commutant_iff.2 fun g hg => ?_)
    obtain ⟨n, rfl⟩ := IsNormalMap.mem_range.1 hg
    refine ContinuousLinearMap.ext fun v => U.injective ?_
    show U (S.rep n (U.symm (T (U v)))) = U (U.symm (T (U (S.rep n v))))
    refine (hl n (U.symm (T (U v)))).trans ?_
    refine (congrArg (H.toBimodule.left n) (U.apply_symm_apply (T (U v)))).trans ?_
    refine ((DFunLike.congr_fun (hT n).eq (U v)).symm.trans ?_).trans
      (U.apply_symm_apply _).symm
    exact congrArg T (hl n v).symm
  refine ⟨D.map standard.flip y, ContinuousLinearMap.ext fun v => ?_⟩
  obtain ⟨w, rfl⟩ := U.surjective v
  refine Eq.trans ?_ (hr y w)
  show T (U w) = U ((S.right y).unop w)
  rw [hy]
  exact (U.apply_symm_apply _).symm

/-- The black end of the upper half is moved to `5/3` by a unitary of the black half, which moves
the black end of the lower half to `1/3`. -/
theorem exists_move_blackEnd (hB : B.IsConformal) (hD : D.IsDefect) (hE : E.IsDefect)
    (H : Sector D E) (hI : (toBlackEnd standard).IsUpper) :
    ∃ (V V' : H.space →L[ℂ] H.space) (f : Emb standard (toBlackEnd standard))
      (f' : Emb standard.reverse standard.reverse.leftPart), V * V' = 1 ∧ V' * V = 1 ∧
      (∀ z, V * H.upper standard isUpper_standard z = H.upper _ hI (D.map f z) * V) ∧
        ∀ z, V * H.lower standard.reverse isLower_standard_reverse z =
          H.lower _ isLower_leftPart (E.map f' z) * V := by
  obtain ⟨G, hG, hGd, hGp, ε, hε, hfix⟩ := Interval.Emb.exists_moving_fun
    (a := 1 / 6) (b := 11 / 6) (p := 1) (q := 5 / 3) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩
  have hmono : StrictMono G := strictMono_of_deriv_pos hGd
  have hlow : ∀ t, t ≤ 1 / 6 → G t = t := fun t ht => hfix t (.inl (by linarith))
  have hhigh : ∀ t, 11 / 6 ≤ t → G t = t := fun t ht => hfix t (.inr (by linarith))
  let h : ℝ → ℝ := fun t => 2 - G (2 - t)
  have hh : ContDiff ℝ ∞ h := contDiff_const.sub (hG.comp (contDiff_const.sub contDiff_id))
  have hhd : ∀ t, 0 < deriv h t := fun t => by
    show 0 < deriv (fun s => (2 : ℝ) - G (2 - s)) t
    rw [deriv_const_sub, deriv_comp_const_sub, neg_neg]
    exact hGd _
  have hhlow : ∀ t, t ≤ 1 / 6 → h t = t := fun t ht =>
    (congrArg (2 - ·) (hhigh _ (by linarith))).trans (sub_sub_cancel 2 t)
  have hhmono : StrictMono h := strictMono_of_deriv_pos hhd
  have hh1 : h 1 = 1 / 3 := by
    show (2 : ℝ) - G (2 - 1) = 1 / 3
    rw [show (2 : ℝ) - 1 = 1 by norm_num, hGp]
    norm_num
  have hm : ∀ t ∈ standard.toInterval.carrier, G t ∈ (toBlackEnd standard).toInterval.carrier :=
    fun t ht => ⟨(hlow (-1) (by norm_num)).ge.trans (hmono.monotone ht.1),
      (hmono.monotone ht.2).trans_eq hGp⟩
  have hm' : ∀ t ∈ standard.reverse.toInterval.carrier,
      h t ∈ standard.reverse.leftPart.toInterval.carrier :=
    fun t ht => ⟨(hhlow (-1) (by norm_num)).ge.trans (hhmono.monotone ht.1),
      (hhmono.monotone ht.2).trans_eq hh1⟩
  let f : Emb standard (toBlackEnd standard) :=
    ⟨Interval.Emb.ofFun G hG (fun t _ => (hGd t).ne') hm, 1 / 6, by norm_num,
      fun x hx => hlow _ (abs_lt.1 hx).2.le⟩
  let f' : Emb standard.reverse standard.reverse.leftPart :=
    ⟨Interval.Emb.ofFun h hh (fun t _ => (hhd t).ne') hm', 1 / 6, by norm_num,
      fun x hx => hhlow _ (abs_lt.1 hx).2.le⟩
  let K : Interval := ⟨1 / 6, 11 / 6, by norm_num⟩
  have hmK : ∀ t ∈ K.carrier, G t ∈ K.carrier := fun t ht =>
    ⟨(hlow (1 / 6) le_rfl).ge.trans (hmono.monotone ht.1),
      (hmono.monotone ht.2).trans_eq (hhigh (11 / 6) le_rfl)⟩
  let g : Interval.Emb K K := Interval.Emb.ofFun G hG (fun t _ => (hGd t).ne') hmK
  have hgr : g.range = K.carrier := by
    refine Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact (g x).2) fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc K.lt.le hG.continuous.continuousOn
      (show y ∈ Icc (G (1 / 6)) (G (11 / 6)) by
        rw [hlow _ le_rfl, hhigh _ le_rfl]; exact hy)
    exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨u, hu, hgu⟩ := hB.innerCovariance g hgr
    ⟨ε, hε, fun x hx => Subtype.ext (hfix x (hx.imp le_of_lt le_of_lt))⟩
  have hK : K.IsBlack := ⟨by norm_num [K], by norm_num [K]⟩
  refine ⟨H.black K hK u, H.black K hK (star u), f, f', by rw [← map_mul, hu.2, map_one],
    by rw [← map_mul, hu.1, map_one], ?_, ?_⟩
  · let J : BiInterval := ⟨⟨-1, 1 / 6, by norm_num⟩, by norm_num, by norm_num, true⟩
    have hJ : J.IsUpper := ⟨rfl, by norm_num [J], by norm_num [J]⟩
    let L : Interval := ⟨1 / 6, 1, by norm_num⟩
    let L' : Interval := ⟨1 / 6, 5 / 3, by norm_num⟩
    have hL : L.IsBlack := ⟨by norm_num [L], by norm_num [L]⟩
    have hL' : L'.IsBlack := ⟨by norm_num [L'], by norm_num [L']⟩
    have hJhi : J.hi ≤ standard.hi := by norm_num [J, standard]
    have hJhi' : J.hi ≤ (toBlackEnd standard).hi := by norm_num [J, toBlackEnd]
    have hJlo : standard.lo ≤ J.lo := le_refl (-1 : ℝ)
    have hJlo' : (toBlackEnd standard).lo ≤ J.lo := le_refl (-1 : ℝ)
    let j : Emb J standard := Emb.incl hJlo hJhi
    let l : BlackEmb L standard := BlackEmb.incl hL.1 le_rfl
    have hgen := hD.additivity_black j l <| by
      rw [show j.toEmb.range = Icc (-1 : ℝ) (1 / 6) from Subtype.range_coe,
        show l.toEmb.range = Icc (1 / 6 : ℝ) 1 from Subtype.range_coe]
      exact Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
    let π : (D.alg standard).Elements →⋆ₐ[ℂ] (H.space →L[ℂ] H.space) :=
      compHom (H.upper _ hI) (D.map f) (D.map_oriented f) rfl
    have hj : ∀ y, H.black K hK u ∘L H.upper standard isUpper_standard (D.map j y) =
        π (D.map j y) ∘L H.black K hK u := fun y => by
      show _ = H.upper _ hI (D.map f (D.map j y)) ∘L _
      rw [← D.map_comp, show f.comp j = Emb.incl (I := J) (J := toBlackEnd standard)
          hJlo' hJhi' from Emb.ext (funext fun t => Subtype.ext (hlow _ t.2.2)),
        H.upper_incl hJ isUpper_standard, H.upper_incl hJ hI]
      exact H.black_upper_comm hK hJ le_rfl u y
    have hl : ∀ a, H.black K hK u ∘L H.upper standard isUpper_standard (D.black l a) =
        π (D.black l a) ∘L H.black K hK u := fun a => by
      have hmL : ∀ t ∈ L.carrier, G t ∈ L'.carrier := fun t ht =>
        ⟨(hlow (1 / 6) le_rfl).ge.trans (hmono.monotone ht.1),
          (hmono.monotone ht.2).trans_eq hGp⟩
      let gL : Interval.Emb L L' := Interval.Emb.ofFun G hG (fun t _ => (hGd t).ne') hmL
      show _ = H.upper _ hI (D.map f (D.black l a)) ∘L _
      rw [← D.map_black, show f.compBlack l =
        (BlackEmb.incl (J := L') (I := toBlackEnd standard) hL'.1 le_rfl).comp gL from
          BlackEmb.ext (funext fun t => Subtype.ext rfl), D.black_comp,
        H.upper_black hL isUpper_standard le_rfl, H.upper_black hL' hI le_rfl,
        ← H.black_incl hL hK (le_refl (1 / 6 : ℝ)) (show (1 : ℝ) ≤ 11 / 6 by norm_num),
        ← H.black_incl hL' hK (le_refl (1 / 6 : ℝ)) (show (5 / 3 : ℝ) ≤ 11 / 6 by norm_num),
        ← B.map_comp, show (Interval.Emb.incl (I := L') (J := K) (le_refl (1 / 6 : ℝ))
            (show (5 / 3 : ℝ) ≤ 11 / 6 by norm_num)).comp gL =
          g.comp (Interval.Emb.incl (I := L) (J := K) (le_refl (1 / 6 : ℝ))
            (show (1 : ℝ) ≤ 11 / 6 by norm_num)) from Interval.Emb.ext rfl, B.map_comp, hgu]
      show H.black K hK u * _ = _ * H.black K hK u
      rw [← map_mul, ← map_mul, mul_assoc, hu.1, mul_one]
    intro z
    refine IsNormalMap.comp_eq_comp_of_generators (Q := (D.alg standard).alg)
      (hgen.2 (subset_generated _)) (H.upper standard isUpper_standard) π (H.upper_normal _ _)
      (isNormalMap_comp (φ := fun x => D.map f x) (π := fun z => H.upper _ hI z)
        (D.map_oriented f).normal (H.upper_normal _ _)) _ ?_ z
    rintro _ (⟨x, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨D.map j x, rfl, hj x, (D.map_oriented j).map_star x ▸ hj (star x)⟩
    · exact ⟨D.black l a, rfl, hl a, (D.black_oriented l).map_star a ▸ hl (star a)⟩
  · let J : BiInterval := ⟨⟨-1, 1 / 6, by norm_num⟩, by norm_num, by norm_num, false⟩
    have hJ : J.IsLower := ⟨rfl, by norm_num [J], by norm_num [J]⟩
    let L : Interval := ⟨1, 11 / 6, by norm_num⟩
    let L' : Interval := ⟨5 / 3, 11 / 6, by norm_num⟩
    have hL : L.IsBlack := ⟨by norm_num [L], by norm_num [L]⟩
    have hL' : L'.IsBlack := ⟨by norm_num [L'], by norm_num [L']⟩
    have hJhi : J.hi ≤ standard.reverse.hi := by norm_num [J, standard, reverse]
    have hJhi' : J.hi ≤ standard.reverse.leftPart.hi := by
      norm_num [J, standard, reverse, BiInterval.leftPart]
    have hLhi : 2 - L.lo ≤ standard.reverse.hi := by norm_num [L, standard, reverse]
    have hLhi' : 2 - L'.lo ≤ standard.reverse.leftPart.hi := by
      norm_num [L', standard, reverse, BiInterval.leftPart]
    have hJlo : standard.reverse.lo ≤ J.lo := le_refl (-1 : ℝ)
    have hJlo' : standard.reverse.leftPart.lo ≤ J.lo := le_refl (-1 : ℝ)
    let j : Emb J standard.reverse := Emb.incl hJlo hJhi
    let l : BlackEmb L standard.reverse := BlackEmb.below hL.2 hLhi
    have hgen := hE.additivity_black j l <| by
      rw [show j.toEmb.range = Icc (-1 : ℝ) (1 / 6) from Subtype.range_coe,
        show l.toEmb.range = Icc (1 / 6 : ℝ) 1 from ?_]
      · exact Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
      · refine Subset.antisymm ?_ fun t ht => ⟨⟨2 - t, ?_⟩, sub_sub_cancel (2 : ℝ) t⟩
        · rintro _ ⟨t, rfl⟩
          have h₁ : (1 : ℝ) ≤ t := t.2.1
          have h₂ : (t : ℝ) ≤ 11 / 6 := t.2.2
          show (1 / 6 : ℝ) ≤ 2 - (t : ℝ) ∧ 2 - (t : ℝ) ≤ 1
          constructor <;> linarith
        · show (1 : ℝ) ≤ 2 - t ∧ 2 - t ≤ 11 / 6
          constructor <;> linarith [ht.1, ht.2]
    let π : (E.alg standard.reverse).Elements →⋆ₐ[ℂ] (H.space →L[ℂ] H.space) :=
      compHom (H.lower _ isLower_leftPart) (E.map f') (E.map_oriented f') rfl
    have hj : ∀ y, H.black K hK u ∘L H.lower standard.reverse isLower_standard_reverse
        (E.map j y) = π (E.map j y) ∘L H.black K hK u := fun y => by
      show _ = H.lower _ isLower_leftPart (E.map f' (E.map j y)) ∘L _
      rw [← E.map_comp, show f'.comp j = Emb.incl (I := J) (J := standard.reverse.leftPart)
          hJlo' hJhi' from Emb.ext (funext fun t => Subtype.ext (hhlow _ t.2.2)),
        H.lower_incl hJ isLower_standard_reverse, H.lower_incl hJ isLower_leftPart]
      exact H.black_lower_comm hK hJ (show (1 / 6 : ℝ) ≤ 2 - 11 / 6 by norm_num) u y
    have hl : ∀ a, H.black K hK u ∘L H.lower standard.reverse isLower_standard_reverse
        (E.black l a) = π (E.black l a) ∘L H.black K hK u := fun a => by
      have hmL : ∀ t ∈ L.carrier, G t ∈ L'.carrier := fun t ht =>
        ⟨hGp.ge.trans (hmono.monotone ht.1),
          (hmono.monotone ht.2).trans_eq (hhigh (11 / 6) le_rfl)⟩
      let gL : Interval.Emb L L' := Interval.Emb.ofFun G hG (fun t _ => (hGd t).ne') hmL
      show _ = H.lower _ isLower_leftPart (E.map f' (E.black l a)) ∘L _
      rw [← E.map_black, show f'.compBlack l =
        (BlackEmb.below (J := L') (I := standard.reverse.leftPart) hL'.2 hLhi').comp gL from
          BlackEmb.ext (funext fun t => Subtype.ext (show 2 - G (2 - (2 - (t : ℝ))) = 2 - G t by
            rw [sub_sub_cancel])), E.black_comp,
        H.lower_black hL isLower_standard_reverse, H.lower_black hL' isLower_leftPart,
        ← H.black_incl hL hK (show (1 / 6 : ℝ) ≤ 1 by norm_num) (le_refl (11 / 6 : ℝ)),
        ← H.black_incl hL' hK (show (1 / 6 : ℝ) ≤ 5 / 3 by norm_num) (le_refl (11 / 6 : ℝ)),
        ← B.map_comp, show (Interval.Emb.incl (I := L') (J := K)
            (show (1 / 6 : ℝ) ≤ 5 / 3 by norm_num) (le_refl (11 / 6 : ℝ))).comp gL =
          g.comp (Interval.Emb.incl (I := L) (J := K) (show (1 / 6 : ℝ) ≤ 1 by norm_num)
            (le_refl (11 / 6 : ℝ))) from Interval.Emb.ext rfl, B.map_comp, hgu]
      show H.black K hK u * _ = _ * H.black K hK u
      rw [← map_mul, ← map_mul, mul_assoc, hu.1, mul_one]
    intro z
    refine IsNormalMap.comp_eq_comp_of_generators (Q := (E.alg standard.reverse).alg)
      (hgen.2 (subset_generated _)) (H.lower standard.reverse isLower_standard_reverse) π
      (H.lower_normal _ _)
      (isNormalMap_comp (φ := fun x => E.map f' x) (π := fun z => H.lower _ isLower_leftPart z)
        (E.map_oriented f').normal (H.lower_normal _ _)) _ ?_ z
    rintro _ (⟨x, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨E.map j x, rfl, hj x, (E.map_oriented j).map_star x ▸ hj (star x)⟩
    · exact ⟨E.black l a, rfl, hl a, (E.black_oriented l).map_star a ▸ hl (star a)⟩

/-- **Haag duality across the black end.** An operator of a vacuum sector that commutes with
`[-1, 5/3]` around the upper point belongs to the interval left over around the lower point. -/
theorem exists_lower_of_commute_blackEnd {H : Sector D D} (hH : H.IsVacuum) (hB : B.IsConformal)
    (hD : D.IsDefect) (hI : (toBlackEnd standard).IsUpper) (T : H.space →L[ℂ] H.space)
    (hT : ∀ z, Commute T (H.upper _ hI z)) :
    ∃ x, T = H.lower _ isLower_leftPart x := by
  obtain ⟨V, V', f, f', hVV', hV'V, hup, hlow⟩ := exists_move_blackEnd hB hD hD H hI
  obtain ⟨y, hy⟩ := exists_lower_of_commute_standard hH (V' * T * V) fun z => by
    have hswap : V' * H.upper _ hI (D.map f z) = H.upper standard isUpper_standard z * V' :=
      calc V' * H.upper _ hI (D.map f z)
          = V' * (H.upper _ hI (D.map f z) * V) * V' := by simp only [mul_assoc, hVV', mul_one]
        _ = H.upper standard isUpper_standard z * V' := by
          rw [← hup z, ← mul_assoc V', hV'V, one_mul]
    show V' * T * V * _ = _ * (V' * T * V)
    rw [mul_assoc (V' * T), hup z, ← mul_assoc, mul_assoc V' T, (hT _).eq, ← mul_assoc, hswap]
    simp only [mul_assoc]
  refine ⟨D.map f' y, ?_⟩
  calc T = V * (V' * T * V) * V' := by
        rw [← mul_assoc, ← mul_assoc, hVV', one_mul, mul_assoc, hVV', mul_one]
    _ = H.lower _ isLower_leftPart (D.map f' y) := by
        rw [hy, hlow, mul_assoc, hVV', mul_one]

/-- The white end of the upper half is moved to `-5/3` by a unitary of the white half, which
moves the white end of the lower half to `-1/3`. -/
theorem exists_move_whiteEnd (hA : A.IsConformal) (hD : D.IsDefect) (hE : E.IsDefect)
    (H : Sector D E) (hI : (toWhiteEnd standard).IsUpper) :
    ∃ (V V' : H.space →L[ℂ] H.space) (f : Emb standard (toWhiteEnd standard))
      (f' : Emb standard.reverse standard.reverse.rightPart), V * V' = 1 ∧ V' * V = 1 ∧
      (∀ z, V * H.upper standard isUpper_standard z = H.upper _ hI (D.map f z) * V) ∧
        ∀ z, V * H.lower standard.reverse isLower_standard_reverse z =
          H.lower _ isLower_rightPart (E.map f' z) * V := by
  obtain ⟨G, hG, hGd, hGp, ε, hε, hfix⟩ := Interval.Emb.exists_moving_fun
    (a := -(11 / 6)) (b := -(1 / 6)) (p := -1) (q := -(5 / 3)) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩
  have hmono : StrictMono G := strictMono_of_deriv_pos hGd
  have hup : ∀ t, -(1 / 6) ≤ t → G t = t := fun t ht => hfix t (.inr (by linarith))
  have hfar : ∀ t, t ≤ -(11 / 6) → G t = t := fun t ht => hfix t (.inl (by linarith))
  let h : ℝ → ℝ := fun t => -2 - G (-2 - t)
  have hh : ContDiff ℝ ∞ h := contDiff_const.sub (hG.comp (contDiff_const.sub contDiff_id))
  have hhd : ∀ t, 0 < deriv h t := fun t => by
    show 0 < deriv (fun s => (-2 : ℝ) - G (-2 - s)) t
    rw [deriv_const_sub, deriv_comp_const_sub, neg_neg]
    exact hGd _
  have hhup : ∀ t, -(1 / 6) ≤ t → h t = t := fun t ht =>
    (congrArg (-2 - ·) (hfar _ (by linarith))).trans (sub_sub_cancel (-2) t)
  have hhmono : StrictMono h := strictMono_of_deriv_pos hhd
  have hh1 : h (-1) = -(1 / 3) := by
    show (-2 : ℝ) - G (-2 - -1) = -(1 / 3)
    rw [show (-2 : ℝ) - -1 = -1 by norm_num, hGp]
    norm_num
  have hm : ∀ t ∈ standard.toInterval.carrier, G t ∈ (toWhiteEnd standard).toInterval.carrier :=
    fun t ht => ⟨hGp.ge.trans (hmono.monotone ht.1),
      (hmono.monotone ht.2).trans_eq (hup 1 (by norm_num))⟩
  have hm' : ∀ t ∈ standard.reverse.toInterval.carrier,
      h t ∈ standard.reverse.rightPart.toInterval.carrier :=
    fun t ht => ⟨hh1.ge.trans (hhmono.monotone ht.1),
      (hhmono.monotone ht.2).trans_eq (hhup 1 (by norm_num))⟩
  let f : Emb standard (toWhiteEnd standard) :=
    ⟨Interval.Emb.ofFun G hG (fun t _ => (hGd t).ne') hm, 1 / 6, by norm_num,
      fun x hx => hup _ (abs_lt.1 hx).1.le⟩
  let f' : Emb standard.reverse standard.reverse.rightPart :=
    ⟨Interval.Emb.ofFun h hh (fun t _ => (hhd t).ne') hm', 1 / 6, by norm_num,
      fun x hx => hhup _ (abs_lt.1 hx).1.le⟩
  let K : Interval := ⟨-(11 / 6), -(1 / 6), by norm_num⟩
  have hmK : ∀ t ∈ K.carrier, G t ∈ K.carrier := fun t ht =>
    ⟨(hfar (-(11 / 6)) le_rfl).ge.trans (hmono.monotone ht.1),
      (hmono.monotone ht.2).trans_eq (hup (-(1 / 6)) le_rfl)⟩
  let g : Interval.Emb K K := Interval.Emb.ofFun G hG (fun t _ => (hGd t).ne') hmK
  have hgr : g.range = K.carrier := by
    refine Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact (g x).2) fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc K.lt.le hG.continuous.continuousOn
      (show y ∈ Icc (G (-(11 / 6))) (G (-(1 / 6))) by
        rw [hfar _ le_rfl, hup _ le_rfl]; exact hy)
    exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨u, hu, hgu⟩ := hA.innerCovariance g hgr
    ⟨ε, hε, fun x hx => Subtype.ext (hfix x (hx.imp le_of_lt le_of_lt))⟩
  have hK : K.IsWhite := ⟨by norm_num [K], by norm_num [K]⟩
  refine ⟨H.white K hK u, H.white K hK (star u), f, f', by rw [← map_mul, hu.2, map_one],
    by rw [← map_mul, hu.1, map_one], ?_, ?_⟩
  · let J : BiInterval := ⟨⟨-(1 / 6), 1, by norm_num⟩, by norm_num, by norm_num, true⟩
    have hJ : J.IsUpper := ⟨rfl, by norm_num [J], by norm_num [J]⟩
    let L : Interval := ⟨-1, -(1 / 6), by norm_num⟩
    let L' : Interval := ⟨-(5 / 3), -(1 / 6), by norm_num⟩
    have hL : L.IsWhite := ⟨by norm_num [L], by norm_num [L]⟩
    have hL' : L'.IsWhite := ⟨by norm_num [L'], by norm_num [L']⟩
    have hJlo : standard.lo ≤ J.lo := by norm_num [J, standard]
    have hJlo' : (toWhiteEnd standard).lo ≤ J.lo := by norm_num [J, toWhiteEnd]
    have hJhi : J.hi ≤ standard.hi := le_refl (1 : ℝ)
    have hJhi' : J.hi ≤ (toWhiteEnd standard).hi := le_refl (1 : ℝ)
    have hLlo : standard.lo ≤ L.lo := le_refl (-1 : ℝ)
    have hLlo' : (toWhiteEnd standard).lo ≤ L'.lo := le_refl (-(5 / 3) : ℝ)
    let j : Emb J standard := Emb.incl hJlo hJhi
    let l : WhiteEmb L standard := WhiteEmb.incl hLlo hL.2
    have hgen := hD.additivity_white j l <| by
      rw [show j.toEmb.range = Icc (-(1 / 6) : ℝ) 1 from Subtype.range_coe,
        show l.toEmb.range = Icc (-1 : ℝ) (-(1 / 6)) from Subtype.range_coe, union_comm]
      exact Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
    let π : (D.alg standard).Elements →⋆ₐ[ℂ] (H.space →L[ℂ] H.space) :=
      compHom (H.upper _ hI) (D.map f) (D.map_oriented f) rfl
    have hj : ∀ y, H.white K hK u ∘L H.upper standard isUpper_standard (D.map j y) =
        π (D.map j y) ∘L H.white K hK u := fun y => by
      show _ = H.upper _ hI (D.map f (D.map j y)) ∘L _
      rw [← D.map_comp, show f.comp j = Emb.incl (I := J) (J := toWhiteEnd standard)
          hJlo' hJhi' from Emb.ext (funext fun t => Subtype.ext (hup _ t.2.1)),
        H.upper_incl hJ isUpper_standard, H.upper_incl hJ hI]
      exact H.white_upper_comm hK hJ le_rfl u y
    have hl : ∀ a, H.white K hK u ∘L H.upper standard isUpper_standard (D.white l a) =
        π (D.white l a) ∘L H.white K hK u := fun a => by
      have hmL : ∀ t ∈ L.carrier, G t ∈ L'.carrier := fun t ht =>
        ⟨hGp.ge.trans (hmono.monotone ht.1),
          (hmono.monotone ht.2).trans_eq (hup (-(1 / 6)) le_rfl)⟩
      let gL : Interval.Emb L L' := Interval.Emb.ofFun G hG (fun t _ => (hGd t).ne') hmL
      show _ = H.upper _ hI (D.map f (D.white l a)) ∘L _
      rw [← D.map_white, show f.compWhite l =
        (WhiteEmb.incl (J := L') (I := toWhiteEnd standard) hLlo' hL'.2).comp gL
          from WhiteEmb.ext (funext fun t => Subtype.ext rfl), D.white_comp,
        H.upper_white hL isUpper_standard, H.upper_white hL' hI,
        ← H.white_incl hL hK (show (-(11 / 6) : ℝ) ≤ -1 by norm_num) (le_refl (-(1 / 6) : ℝ)),
        ← H.white_incl hL' hK (show (-(11 / 6) : ℝ) ≤ -(5 / 3) by norm_num)
          (le_refl (-(1 / 6) : ℝ)),
        ← A.map_comp, show (Interval.Emb.incl (I := L') (J := K)
            (show (-(11 / 6) : ℝ) ≤ -(5 / 3) by norm_num) (le_refl (-(1 / 6) : ℝ))).comp gL =
          g.comp (Interval.Emb.incl (I := L) (J := K) (show (-(11 / 6) : ℝ) ≤ -1 by norm_num)
            (le_refl (-(1 / 6) : ℝ))) from Interval.Emb.ext rfl, A.map_comp, hgu]
      show H.white K hK u * _ = _ * H.white K hK u
      rw [← map_mul, ← map_mul, mul_assoc, hu.1, mul_one]
    intro z
    refine IsNormalMap.comp_eq_comp_of_generators (Q := (D.alg standard).alg)
      (hgen.2 (subset_generated _)) (H.upper standard isUpper_standard) π (H.upper_normal _ _)
      (isNormalMap_comp (φ := fun x => D.map f x) (π := fun z => H.upper _ hI z)
        (D.map_oriented f).normal (H.upper_normal _ _)) _ ?_ z
    rintro _ (⟨x, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨D.map j x, rfl, hj x, (D.map_oriented j).map_star x ▸ hj (star x)⟩
    · exact ⟨D.white l a, rfl, hl a, (D.white_oriented l).map_star a ▸ hl (star a)⟩
  · let J : BiInterval := ⟨⟨-(1 / 6), 1, by norm_num⟩, by norm_num, by norm_num, false⟩
    have hJ : J.IsLower := ⟨rfl, by norm_num [J], by norm_num [J]⟩
    let L : Interval := ⟨-(11 / 6), -1, by norm_num⟩
    let L' : Interval := ⟨-(11 / 6), -(5 / 3), by norm_num⟩
    have hL : L.IsWhite := ⟨by norm_num [L], by norm_num [L]⟩
    have hL' : L'.IsWhite := ⟨by norm_num [L'], by norm_num [L']⟩
    have hJlo : standard.reverse.lo ≤ J.lo := by norm_num [J, standard, reverse]
    have hJlo' : standard.reverse.rightPart.lo ≤ J.lo := by
      norm_num [J, standard, reverse, BiInterval.rightPart]
    have hJhi : J.hi ≤ standard.reverse.hi := le_refl (1 : ℝ)
    have hJhi' : J.hi ≤ standard.reverse.rightPart.hi := le_refl (1 : ℝ)
    have hLlo : standard.reverse.lo ≤ -2 - L.hi := by norm_num [L, standard, reverse]
    have hLlo' : standard.reverse.rightPart.lo ≤ -2 - L'.hi := by
      norm_num [L', standard, reverse, BiInterval.rightPart]
    let j : Emb J standard.reverse := Emb.incl hJlo hJhi
    let l : WhiteEmb L standard.reverse := WhiteEmb.below hL.1 hLlo
    have hgen := hE.additivity_white j l <| by
      rw [show j.toEmb.range = Icc (-(1 / 6) : ℝ) 1 from Subtype.range_coe,
        show l.toEmb.range = Icc (-1 : ℝ) (-(1 / 6)) from ?_, union_comm]
      · exact Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
      · refine Subset.antisymm ?_ fun t ht => ⟨⟨-2 - t, ?_⟩, sub_sub_cancel (-2 : ℝ) t⟩
        · rintro _ ⟨t, rfl⟩
          have h₁ : -(11 / 6) ≤ (t : ℝ) := t.2.1
          have h₂ : (t : ℝ) ≤ -1 := t.2.2
          show (-1 : ℝ) ≤ -2 - (t : ℝ) ∧ -2 - (t : ℝ) ≤ -(1 / 6)
          constructor <;> linarith
        · show (-(11 / 6) : ℝ) ≤ -2 - t ∧ -2 - t ≤ -1
          constructor <;> linarith [ht.1, ht.2]
    let π : (E.alg standard.reverse).Elements →⋆ₐ[ℂ] (H.space →L[ℂ] H.space) :=
      compHom (H.lower _ isLower_rightPart) (E.map f') (E.map_oriented f') rfl
    have hj : ∀ y, H.white K hK u ∘L H.lower standard.reverse isLower_standard_reverse
        (E.map j y) = π (E.map j y) ∘L H.white K hK u := fun y => by
      show _ = H.lower _ isLower_rightPart (E.map f' (E.map j y)) ∘L _
      rw [← E.map_comp, show f'.comp j = Emb.incl (I := J) (J := standard.reverse.rightPart)
          hJlo' hJhi' from Emb.ext (funext fun t => Subtype.ext (hhup _ t.2.1)),
        H.lower_incl hJ isLower_standard_reverse, H.lower_incl hJ isLower_rightPart]
      exact H.white_lower_comm hK hJ (show -2 - -(11 / 6) ≤ (-(1 / 6) : ℝ) by norm_num) u y
    have hl : ∀ a, H.white K hK u ∘L H.lower standard.reverse isLower_standard_reverse
        (E.white l a) = π (E.white l a) ∘L H.white K hK u := fun a => by
      have hmL : ∀ t ∈ L.carrier, G t ∈ L'.carrier := fun t ht =>
        ⟨(hfar (-(11 / 6)) le_rfl).ge.trans (hmono.monotone ht.1),
          (hmono.monotone ht.2).trans_eq hGp⟩
      let gL : Interval.Emb L L' := Interval.Emb.ofFun G hG (fun t _ => (hGd t).ne') hmL
      show _ = H.lower _ isLower_rightPart (E.map f' (E.white l a)) ∘L _
      rw [← E.map_white, show f'.compWhite l =
        (WhiteEmb.below (J := L') (I := standard.reverse.rightPart) hL'.1 hLlo').comp gL from
          WhiteEmb.ext (funext fun t => Subtype.ext (show -2 - G (-2 - (-2 - (t : ℝ))) = -2 - G t
            by rw [sub_sub_cancel])), E.white_comp,
        H.lower_white hL isLower_standard_reverse, H.lower_white hL' isLower_rightPart,
        ← H.white_incl hL hK (le_refl (-(11 / 6) : ℝ)) (show (-1 : ℝ) ≤ -(1 / 6) by norm_num),
        ← H.white_incl hL' hK (le_refl (-(11 / 6) : ℝ))
          (show (-(5 / 3) : ℝ) ≤ -(1 / 6) by norm_num),
        ← A.map_comp, show (Interval.Emb.incl (I := L') (J := K) (le_refl (-(11 / 6) : ℝ))
            (show (-(5 / 3) : ℝ) ≤ -(1 / 6) by norm_num)).comp gL =
          g.comp (Interval.Emb.incl (I := L) (J := K) (le_refl (-(11 / 6) : ℝ))
            (show (-1 : ℝ) ≤ -(1 / 6) by norm_num)) from Interval.Emb.ext rfl, A.map_comp, hgu]
      show H.white K hK u * _ = _ * H.white K hK u
      rw [← map_mul, ← map_mul, mul_assoc, hu.1, mul_one]
    intro z
    refine IsNormalMap.comp_eq_comp_of_generators (Q := (E.alg standard.reverse).alg)
      (hgen.2 (subset_generated _)) (H.lower standard.reverse isLower_standard_reverse) π
      (H.lower_normal _ _)
      (isNormalMap_comp (φ := fun x => E.map f' x) (π := fun z => H.lower _ isLower_rightPart z)
        (E.map_oriented f').normal (H.lower_normal _ _)) _ ?_ z
    rintro _ (⟨x, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨E.map j x, rfl, hj x, (E.map_oriented j).map_star x ▸ hj (star x)⟩
    · exact ⟨E.white l a, rfl, hl a, (E.white_oriented l).map_star a ▸ hl (star a)⟩

/-- **Haag duality across the white end.** An operator of a vacuum sector that commutes with
`[-5/3, 1]` around the upper point belongs to the interval left over around the lower point. -/
theorem exists_lower_of_commute_whiteEnd {H : Sector D D} (hH : H.IsVacuum) (hA : A.IsConformal)
    (hD : D.IsDefect) (hI : (toWhiteEnd standard).IsUpper) (T : H.space →L[ℂ] H.space)
    (hT : ∀ z, Commute T (H.upper _ hI z)) :
    ∃ x, T = H.lower _ isLower_rightPart x := by
  obtain ⟨V, V', f, f', hVV', hV'V, hup, hlow⟩ := exists_move_whiteEnd hA hD hD H hI
  obtain ⟨y, hy⟩ := exists_lower_of_commute_standard hH (V' * T * V) fun z => by
    have hswap : V' * H.upper _ hI (D.map f z) = H.upper standard isUpper_standard z * V' :=
      calc V' * H.upper _ hI (D.map f z)
          = V' * (H.upper _ hI (D.map f z) * V) * V' := by simp only [mul_assoc, hVV', mul_one]
        _ = H.upper standard isUpper_standard z * V' := by
          rw [← hup z, ← mul_assoc V', hV'V, one_mul]
    show V' * T * V * _ = _ * (V' * T * V)
    rw [mul_assoc (V' * T), hup z, ← mul_assoc, mul_assoc V' T, (hT _).eq, ← mul_assoc, hswap]
    simp only [mul_assoc]
  refine ⟨D.map f' y, ?_⟩
  calc T = V * (V' * T * V) * V' := by
        rw [← mul_assoc, ← mul_assoc, hVV', one_mul, mul_assoc, hVV', mul_one]
    _ = H.lower _ isLower_rightPart (D.map f' y) := by
        rw [hy, hlow, mul_assoc, hVV', mul_one]

end FieldTheoryResults.ConformalNets
