/-
The unit of gluing with the vacuum of a net from the right.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.Realisation

/-!
# The unit of gluing with the vacuum of a net from the right

Seen from the gluing interval on the white half, the vacuum circle is a standard space. The rest
of the circle then acts from the right through the algebra of that interval, its two black halves
by mirrored collapses of the gap, the same for all nets.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsGapUnitRight`: the unitaries from a standard space to the vacuum.

## Main results

* `FieldTheoryResults.ConformalNets.isGapUnitRight_of_unitary`: an implementer of a turned gluing
  diffeomorphism gives one.
* `FieldTheoryResults.ConformalNets.exists_isGapUnitRight`: such unitaries for fixed collapses.
-/

open Set VonNeumannAlgebra ConformalNet ConformalNet.BiInterval
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {A : Net}

/-- The arc of the circle under the lower right part. -/
def lowerRightArc : Interval :=
  ⟨1, 7 / 3, by norm_num⟩

/-- The lower right part of the identity sector acts on that arc. -/
theorem identitySector_lower_rightPart (C : Net.CircleRep A)
    (hJ : lowerRightArc.hi - lowerRightArc.lo < 4)
    (g : Interval.Emb standard.reverse.rightPart.oriented lowerRightArc)
    (hg : ∀ t, (g t : ℝ) = (t : ℝ) + 2) (x : (A.alg standard.reverse.rightPart.oriented).Elements) :
    C.identitySector.lower _ isLower_rightPart x = C.act lowerRightArc hJ (A.map g x) := by
  have hI :
      standard.reverse.rightPart.oriented.hi - standard.reverse.rightPart.oriented.lo < 4 := by
    norm_num [BiInterval.oriented, standard, rightPart, reverse]
  refine Eq.trans ?_ (C.act_map_eq_readAct (φ := CircleCoordinate.id.translate 2) hI hJ g
    (fun t => hg t) x).symm
  refine C.readAct_map (φ := CircleCoordinate.id.translate 2)
    (ψ := CircleCoordinate.id.translate (2 + 0)) hI
    (BiInterval.length_lowerArc_lt isLower_rightPart (LowerReading.identity A).width_nonneg
      le_rfl (by norm_num [CircleCoordinate.id, CircleCoordinate.translate,
        LowerReading.identity])) _ 0 (fun t => ?_) x
  show (t : ℝ) + (2 + 0) = (t : ℝ) + 2 + 4 * ((0 : ℤ) : ℝ)
  push_cast
  ring

/-- A collapse, mirrored, carries the black part, continued, into the gluing interval. -/
theorem exists_upperGapEmbRight {c : ℝ → ℝ} (hc : IsGapCollapse c)
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) :
    ∃ k : Interval.Emb standard.rightPart.oriented gluingInterval,
      ∀ t, (k t : ℝ) = c (-(t : ℝ) - 2 / 3) + 1 := by
  obtain ⟨hcp, -⟩ := id hc
  have h₀ : c (-1 - 2 / 3) = -1 := by
    rw [hcp.apply_of_le _ (by rw [coe_unitGap]), coe_unitGap]
    ring
  have hderiv : ∀ t, deriv (fun t => c (-t - 2 / 3)) t = -deriv c (-t - 2 / 3) := fun t => by
    have e₀ : HasDerivAt (fun t : ℝ => -t - 2 / 3) (-1) t :=
      ((hasDerivAt_id t).neg).sub_const (2 / 3)
    rw [show deriv (fun t => c (-t - 2 / 3)) t = _ from
      (((hcp.contDiff.differentiable (by simp)) (-t - 2 / 3)).hasDerivAt.comp t e₀).deriv]
    ring
  refine ⟨Interval.Emb.ofFun (fun t => c (-t - 2 / 3) + 1)
    ((hcp.contDiff.comp (contDiff_id.neg.sub contDiff_const)).add contDiff_const)
    (fun t _ => by
      rw [deriv_add_const, hderiv]
      exact (neg_lt_zero.2 (hcp.deriv_pos _)).ne)
    (fun t (ht : t ∈ Icc (-(1 / 3) : ℝ) 1) =>
      ⟨show (-2 / 3 : ℝ) ≤ c (-t - 2 / 3) + 1 by
        linarith [hcp.strictMono.monotone (show -1 - 2 / 3 ≤ -t - 2 / 3 by linarith [ht.2]), h₀],
      show c (-t - 2 / 3) + 1 ≤ (2 / 3 : ℝ) by
        linarith [hcp.strictMono.monotone (show -t - 2 / 3 ≤ -(1 / 3) by linarith [ht.1]),
          hid (-(1 / 3)) (by norm_num)]⟩), fun _ => rfl⟩

/-- A collapse, mirrored, carries the black part of the other half into the gluing interval. -/
theorem exists_lowerGapEmbRight {d : ℝ → ℝ} (hd : IsGapCollapse d)
    (hid : ∀ y, -(2 / 3) ≤ y → d y = y) :
    ∃ k : Interval.Emb standard.reverse.rightPart.oriented gluingInterval,
      ∀ t, (k t : ℝ) = -1 - d ((t : ℝ) - 2 / 3) := by
  obtain ⟨hdp, -⟩ := id hd
  have h₀ : d (-1 - 2 / 3) = -1 := by
    rw [hdp.apply_of_le _ (by rw [coe_unitGap]), coe_unitGap]
    ring
  refine ⟨Interval.Emb.ofFun (fun t => -1 - d (t - 2 / 3))
    (contDiff_const.sub (hdp.contDiff.comp (contDiff_id.sub contDiff_const)))
    (fun t _ => by
      rw [deriv_const_sub, deriv_comp_sub_const]
      exact (neg_lt_zero.2 (hdp.deriv_pos _)).ne)
    (fun t ht => ?_), fun _ => rfl⟩
  obtain ⟨h₁, h₂⟩ : -1 ≤ t ∧ t ≤ 1 / 3 := by
    simpa [BiInterval.oriented, standard, rightPart, reverse, Interval.carrier] using ht
  exact ⟨show (-2 / 3 : ℝ) ≤ -1 - d (t - 2 / 3) by
      linarith [hdp.strictMono.monotone (show t - 2 / 3 ≤ -(1 / 3) by linarith),
        hid (-(1 / 3)) (by norm_num)],
    show -1 - d (t - 2 / 3) ≤ (2 / 3 : ℝ) by
      linarith [hdp.strictMono.monotone (show -1 - 2 / 3 ≤ t - 2 / 3 by linarith), h₀]⟩

/-- A unitary from a standard space of the gluing interval to the vacuum that respects the left
action and carries the two black halves to the gluing interval by the mirrors of the collapses `c`
and `d`. -/
def IsGapUnitRight (c d : ℝ → ℝ) {V : Sector (BicolouredNet.identity A) (BicolouredNet.identity A)}
    (S : StandardForm (A.alg gluingInterval).alg) (U : S.space ≃ₗᵢ[ℂ] V.space) : Prop :=
  (∀ n v, U (S.rep n v) = V.secondBimodule.left n (U v)) ∧
    (∀ k : Interval.Emb standard.rightPart.oriented gluingInterval,
      (∀ t, (k t : ℝ) = c (-(t : ℝ) - 2 / 3) + 1) → ∀ x v,
        U ((S.right (A.map k x)).unop v) = V.upper _ isUpper_rightPart x (U v)) ∧
    ∀ k : Interval.Emb standard.reverse.rightPart.oriented gluingInterval,
      (∀ t, (k t : ℝ) = -1 - d ((t : ℝ) - 2 / 3)) → ∀ x v,
        U ((S.right (A.map k x)).unop v) = V.lower _ isLower_rightPart x (U v)

/-- The upper half of a vacuum circle in standard form, moved by an implementer of a gluing
diffeomorphism turned by two reflections and carried to a vacuum sector, is a right gluing
unit. -/
theorem isGapUnitRight_of_unitary {Φ c d : ℝ → ℝ} (hΦ : IsCircleDiffeo Φ)
    (hlin : ∀ t ∈ Icc (1 : ℝ) 3, Φ t = (2 * t - 1) / 3)
    (hinv : ∀ x ∈ Icc (-1 : ℝ) (1 / 3), Φ (3 / 2 * (c (x - 2 / 3) + 1)) = x)
    (hinv' : ∀ x ∈ Icc (-(7 / 3) : ℝ) (-1), Φ (3 / 2 * (-1 - d (-x - 8 / 3))) = x)
    {C : Net.CircleRep A} {V : Sector (BicolouredNet.identity A) (BicolouredNet.identity A)}
    (g : Sector.Hom C.identitySector V) {W : C.identitySector.space ≃ₗᵢ[ℂ] V.space}
    (hg : g.toCLM = (W.toContinuousLinearEquiv : C.identitySector.space →L[ℂ] V.space))
    {S : StandardForm (A.alg upperHalf).alg} {U₀ : S.space ≃ₗᵢ[ℂ] C.space}
    (hl : ∀ {J : Interval} (hJ : J.hi - J.lo < 4) (f : Interval.Emb upperHalf J),
      (∀ t, (f t : ℝ) = -Φ (2 - t)) → ∀ x v, U₀ (S.rep x v) = C.act J hJ (A.map f x) (U₀ v))
    (hr : ∀ {J : Interval} (hJ : J.hi - J.lo < 4) (f : Interval.Emb upperHalf J),
      (∀ t, (f t : ℝ) = -Φ (2 - (2 - t))) → ∀ x v,
        U₀ ((S.right x).unop v) = C.act J hJ (A.map f x) (U₀ v))
    {M : StandardForm (A.alg gluingInterval).alg} {Z : M.space ≃ₗᵢ[ℂ] S.space}
    (hZl : ∀ y v, Z (M.rep y v) =
      S.rep (A.map (Interval.affine gluingInterval upperHalf) y) (Z v))
    (hZr : ∀ y v, Z ((M.right y).unop v) =
      (S.right (A.map (Interval.affine gluingInterval upperHalf) y)).unop (Z v)) :
    IsGapUnitRight c d M (Z.trans (U₀.trans W)) := by
  let β : Interval.Emb gluingInterval upperHalf := Interval.affine gluingInterval upperHalf
  have hβv : ∀ t, (β t : ℝ) = 3 / 2 * t := fun t => by
    rw [show (β t : ℝ) = _ from Interval.coe_affine_apply gluingInterval upperHalf t]
    norm_num [gluingInterval, upperHalf]
    ring
  have hfd : ∀ t, deriv (fun t => -Φ t) t ≠ 0 := fun t => by
    rw [deriv.fun_neg]
    exact (neg_lt_zero.2 (hΦ.deriv_pos _)).ne
  let J : Interval := ⟨-Φ 1, -Φ (-1), neg_lt_neg (hΦ.strictMono (by norm_num))⟩
  have hJ : J.hi - J.lo < 4 := by
    show -Φ (-1) - -Φ 1 < 4
    linarith [hΦ.strictMono (show (1 : ℝ) < -1 + 4 by norm_num), hΦ.map_add_four (-1)]
  let e : Interval.Emb upperHalf J := Interval.Emb.ofFun (fun t => -Φ t) hΦ.contDiff.neg
    (fun t _ => hfd t)
    fun t ht => ⟨neg_le_neg (hΦ.strictMono.monotone ht.2), neg_le_neg (hΦ.strictMono.monotone ht.1)⟩
  have he : ∀ t, (e t : ℝ) = -Φ (2 - (2 - (t : ℝ))) := fun t => by
    rw [sub_sub_cancel]
    rfl
  refine ⟨fun n v => ?_, fun k hk x v => ?_, fun k hk x v => ?_⟩
  · let f : Interval.Emb upperHalf gluingWhite := Interval.Emb.ofFun (fun t => -Φ (2 - t))
      ((hΦ.contDiff.comp (contDiff_const.sub contDiff_id)).neg)
      (fun t _ => by rw [deriv.fun_neg, deriv_comp_const_sub, neg_neg]; exact (hΦ.deriv_pos _).ne')
      fun t ht => by
        obtain ⟨h₁, h₂⟩ : -1 ≤ t ∧ t ≤ 1 := ht
        rw [hlin _ ⟨by linarith, by linarith⟩]
        exact ⟨show (-5 / 3 : ℝ) ≤ -((2 * (2 - t) - 1) / 3) by linarith,
          show -((2 * (2 - t) - 1) / 3) ≤ (-1 / 3 : ℝ) by linarith⟩
    have hgW : gluingWhite.hi - gluingWhite.lo < 4 := by norm_num [gluingWhite]
    show W (U₀ (Z (M.rep n v))) =
      V.white _ isWhite_gluingWhite (A.map toGluingWhite n) (W (U₀ (Z v)))
    refine (congrArg (fun w => W (U₀ w)) (hZl n v)).trans ?_
    show W (U₀ (S.rep (A.map β n) (Z v))) = _
    refine (congrArg W (hl hgW f (fun _ => rfl) (A.map β n) (Z v))).trans ((congrArg W
      (congrArg (fun T : C.space →L[ℂ] C.space => T (U₀ (Z v)))
        (C.identitySector_white gluingWhite isWhite_gluingWhite hgW _).symm)).trans
      ((DFunLike.congr_fun (hg ▸ g.comm_white _ isWhite_gluingWhite _) (U₀ (Z v))).trans ?_))
    rw [← A.map_comp, A.map_congr (g := toGluingWhite) fun t => ?_]
    · rfl
    show -Φ (2 - (β t : ℝ)) = (t : ℝ) + -1
    obtain ⟨h₁, h₂⟩ : -2 / 3 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2 / 3 := t.2
    rw [hβv, hlin _ ⟨by linarith, by linarith⟩]
    ring
  · have hL : standard.rightPart.oriented.hi - standard.rightPart.oriented.lo < 4 := by
      norm_num [BiInterval.oriented, standard, rightPart]
    show W (U₀ (Z ((M.right (A.map k x)).unop v))) = V.upper _ isUpper_rightPart x (W (U₀ (Z v)))
    refine (congrArg (fun w => W (U₀ w)) (hZr _ v)).trans ?_
    show W (U₀ ((S.right (A.map β (A.map k x))).unop (Z v))) = _
    refine (congrArg W (hr hJ e he (A.map β (A.map k x)) (Z v))).trans ?_
    refine Eq.trans ?_ (DFunLike.congr_fun (hg ▸ g.comm_upper _ isUpper_rightPart x) (U₀ (Z v)))
    refine congrArg (fun T : C.space →L[ℂ] C.space => W (T (U₀ (Z v)))) ?_
    refine Eq.trans ?_ (C.identitySector_upper standard.rightPart isUpper_rightPart hL x).symm
    rw [← A.map_comp]
    refine (congrArg (C.act J hJ) (A.map_comp (e.comp β) k x)).symm.trans
      (C.act_incl hL hJ _ (fun t => ?_) x)
    show -Φ (β (k t) : ℝ) = (t : ℝ)
    obtain ⟨h₁, h₂⟩ : -(1 / 3) ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 := t.2
    rw [hβv, hk, hinv _ ⟨by linarith, by linarith⟩, neg_neg]
  · have hor : ∀ t ∈ standard.reverse.rightPart.oriented.carrier,
        t ∈ Icc (-1 : ℝ) (1 / 3) := fun t ht => by
      simpa [BiInterval.oriented, standard, rightPart, reverse, Interval.carrier] using ht
    have hL' : lowerRightArc.hi - lowerRightArc.lo < 4 := by norm_num [lowerRightArc]
    let g' : Interval.Emb standard.reverse.rightPart.oriented lowerRightArc :=
      Interval.Emb.shift 2 (show (1 : ℝ) ≤ (_ : ℝ) + 2 by
          linarith [(hor _ standard.reverse.rightPart.oriented.lo_mem).1])
        (show (_ : ℝ) + 2 ≤ 7 / 3 by
          linarith [(hor _ standard.reverse.rightPart.oriented.hi_mem).2])
    show W (U₀ (Z ((M.right (A.map k x)).unop v))) = V.lower _ isLower_rightPart x (W (U₀ (Z v)))
    refine (congrArg (fun w => W (U₀ w)) (hZr _ v)).trans ?_
    show W (U₀ ((S.right (A.map β (A.map k x))).unop (Z v))) = _
    refine (congrArg W (hr hJ e he (A.map β (A.map k x)) (Z v))).trans ?_
    refine Eq.trans ?_ (DFunLike.congr_fun (hg ▸ g.comm_lower _ isLower_rightPart x) (U₀ (Z v)))
    refine congrArg (fun T : C.space →L[ℂ] C.space => W (T (U₀ (Z v)))) ?_
    refine Eq.trans ?_ (identitySector_lower_rightPart C hL' g' (fun _ => rfl) x).symm
    rw [← A.map_comp, ← A.map_comp]
    refine C.act_map_eq hL' hJ g' _ (fun t => ?_) x
    show -Φ (β (k t) : ℝ) = (t : ℝ) + 2
    obtain ⟨h₁, h₂⟩ := hor _ t.2
    rw [hβv, hk, show (t : ℝ) - 2 / 3 = -(-(t : ℝ) - 2) - 8 / 3 by ring,
      hinv' _ ⟨by linarith, by linarith⟩]
    ring

/-- **Right gluing units exist, for collapses that do not depend on the net.** -/
theorem exists_isGapUnitRight :
    ∃ c d : ℝ → ℝ, IsGapCollapse c ∧ IsGapCollapse d ∧ (∀ y, -(2 / 3) ≤ y → c y = y) ∧
      (∀ y, -(2 / 3) ≤ y → d y = y) ∧ ∀ {A : Net}, A.IsConformal →
        ∀ {V : Sector (BicolouredNet.identity A) (BicolouredNet.identity A)}, V.IsVacuum →
          ∀ S : StandardForm (A.alg gluingInterval).alg,
            ∃ U : S.space ≃ₗᵢ[ℂ] V.space, IsGapUnitRight c d S U := by
  obtain ⟨Φ, c, d, hΦ, hc, hd, hid, hid', hlin, hinv, hinv'⟩ := exists_gluing_collapses
  refine ⟨c, d, hc, hd, hid, hid', fun {A} hA {V} hV M => ?_⟩
  obtain ⟨S₀, -⟩ := hA.vacuumSectorLo upperHalf (m := 0) (by norm_num [upperHalf])
    (by norm_num [upperHalf])
  obtain ⟨C, hC⟩ := hA.exists_vacuum S₀
  obtain ⟨W, hW₁, hW₂⟩ := (hC.isVacuum_identitySector hA).exists_unitary_halves hV
  obtain ⟨g, hg⟩ := Sector.exists_hom_of_halves hA hA hA.isDefect_identity hA.isDefect_identity
    (H := C.identitySector) (K := V)
    (W.toContinuousLinearEquiv : C.identitySector.space →L[ℂ] V.space)
    (fun x => ContinuousLinearMap.ext (hW₁ x)) (fun x => ContinuousLinearMap.ext (hW₂ x))
  have hΨ : IsCircleDiffeo fun t => -Φ (2 - t) := by
    refine ⟨(hΦ.contDiff.comp (contDiff_const.sub contDiff_id)).neg, fun t => ?_, fun t => ?_⟩
    · rw [deriv.fun_neg, deriv_comp_const_sub, neg_neg]
      exact hΦ.deriv_pos _
    · show -Φ (2 - (t + 4)) = -Φ (2 - t) + 4
      have h := hΦ.map_add_four (2 - (t + 4))
      rw [show 2 - (t + 4) + 4 = 2 - t by ring] at h
      linarith
  obtain ⟨S, U₀, hl, hr⟩ := hC.exists_unitary_reflected hA
    (Φ := fun t => -Φ (2 - t)) hΨ
  obtain ⟨σ, hσ, hσ'⟩ := exists_gluingHom A
  obtain ⟨Z, hZl, -, hZr, -⟩ := M.exists_unitary (S.pullback σ hσ)
  exact ⟨Z.trans (U₀.trans W), isGapUnitRight_of_unitary (Z := Z) hΦ hlin hinv hinv' g hg hl hr
    (fun y v => (hZl y v).trans (congrArg (fun z => S.rep z (Z v)) (hσ' y)))
    fun y v => (hZr y v).trans (congrArg (fun z => (S.right z).unop (Z v)) (hσ' y))⟩

end FieldTheoryResults.ConformalNets
