/-
The unit of gluing with the vacuum of a net.
-/
import Canon.Lemmas.ConformalNet.Dual.CirclePairs
import Canon.Lemmas.ConformalNet.Intertwiners
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.Collapse

/-!
# The unit of gluing with the vacuum of a net

Seen from the gluing interval the vacuum circle is a standard space. The rest of the circle then
acts through the algebra of that interval, its two white halves by collapses of the gap, one
around each defect point, and the collapses are the same for all nets.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsGapUnit`: the unitaries from a standard space to the vacuum.

## Main results

* `FieldTheoryResults.ConformalNets.identitySector_lower_leftPart`: the lower left part of the vacuum
  circle.
* `FieldTheoryResults.ConformalNets.isGapUnit_of_unitary`: an implementer of a gluing diffeomorphism gives
  one.
* `FieldTheoryResults.ConformalNets.exists_isGapUnit`: such unitaries for fixed collapses.
-/

open Set VonNeumannAlgebra ConformalNet ConformalNet.BiInterval
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {A : Net}

/-- The arc of the circle under the lower left part. -/
def lowerLeftArc : Interval :=
  ⟨-(7 / 3), -1, by norm_num⟩

/-- The lower left part of the identity sector acts on that arc. -/
theorem identitySector_lower_leftPart (C : Net.CircleRep A)
    (hJ : lowerLeftArc.hi - lowerLeftArc.lo < 4)
    (g : Interval.Emb standard.reverse.leftPart.oriented lowerLeftArc)
    (hg : ∀ t, (g t : ℝ) = (t : ℝ) - 2) (x : (A.alg standard.reverse.leftPart.oriented).Elements) :
    C.identitySector.lower _ isLower_leftPart x = C.act lowerLeftArc hJ (A.map g x) := by
  have hI : standard.reverse.leftPart.oriented.hi - standard.reverse.leftPart.oriented.lo < 4 := by
    norm_num [BiInterval.oriented, standard, leftPart, reverse]
  refine Eq.trans ?_ (C.act_map_eq_readAct (φ := CircleCoordinate.id.translate (-2)) hI hJ g
    (fun t => (hg t).trans (sub_eq_add_neg _ _)) x).symm
  refine C.readAct_map (φ := CircleCoordinate.id.translate (-2))
    (ψ := CircleCoordinate.id.translate (2 + 0)) hI
    (BiInterval.length_lowerArc_lt isLower_leftPart (LowerReading.identity A).width_nonneg
      le_rfl (by norm_num [CircleCoordinate.id, CircleCoordinate.translate,
        LowerReading.identity])) _ 1 (fun t => ?_) x
  show (t : ℝ) + (2 + 0) = (t : ℝ) + -2 + 4 * ((1 : ℤ) : ℝ)
  push_cast
  ring

/-- A collapse carries the white part, continued, into the gluing interval. -/
theorem exists_upperGapEmb {c : ℝ → ℝ} (hc : IsGapCollapse c)
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) :
    ∃ k : Interval.Emb standard.leftPart.oriented gluingInterval,
      ∀ t, (k t : ℝ) = c ((t : ℝ) - 2 / 3) + 1 := by
  obtain ⟨hcp, -⟩ := id hc
  have h₀ : c (-1 - 2 / 3) = -1 := by
    rw [hcp.apply_of_le _ (by rw [coe_unitGap]), coe_unitGap]
    ring
  refine ⟨Interval.Emb.ofFun (fun t => c (t - 2 / 3) + 1)
    ((hcp.contDiff.comp (contDiff_id.sub contDiff_const)).add contDiff_const)
    (fun t _ => by rw [deriv_add_const, deriv_comp_sub_const]; exact (hcp.deriv_pos _).ne')
    (fun t (ht : t ∈ Icc (-1 : ℝ) (1 / 3)) =>
      ⟨show (-2 / 3 : ℝ) ≤ c (t - 2 / 3) + 1 by
        linarith [hcp.strictMono.monotone (show -1 - 2 / 3 ≤ t - 2 / 3 by linarith [ht.1]), h₀],
      show c (t - 2 / 3) + 1 ≤ (2 / 3 : ℝ) by
        linarith [hcp.strictMono.monotone (show t - 2 / 3 ≤ -(1 / 3) by linarith [ht.2]),
          hid (-(1 / 3)) (by norm_num)]⟩), fun _ => rfl⟩

/-- A collapse carries the white part of the other half, continued, into the gluing interval. -/
theorem exists_lowerGapEmb {d : ℝ → ℝ} (hd : IsGapCollapse d)
    (hid : ∀ y, -(2 / 3) ≤ y → d y = y) :
    ∃ k : Interval.Emb standard.reverse.leftPart.oriented gluingInterval,
      ∀ t, (k t : ℝ) = -1 - d (-(t : ℝ) - 2 / 3) := by
  obtain ⟨hdp, -⟩ := id hd
  have h₀ : d (-1 - 2 / 3) = -1 := by
    rw [hdp.apply_of_le _ (by rw [coe_unitGap]), coe_unitGap]
    ring
  have hderiv : ∀ t, deriv (fun t => d (-t - 2 / 3)) t = -deriv d (-t - 2 / 3) := fun t => by
    have e₀ : HasDerivAt (fun t : ℝ => -t - 2 / 3) (-1) t :=
      ((hasDerivAt_id t).neg).sub_const (2 / 3)
    rw [show deriv (fun t => d (-t - 2 / 3)) t = _ from
      (((hdp.contDiff.differentiable (by simp)) (-t - 2 / 3)).hasDerivAt.comp t e₀).deriv]
    ring
  refine ⟨Interval.Emb.ofFun (fun t => -1 - d (-t - 2 / 3))
    (contDiff_const.sub (hdp.contDiff.comp (contDiff_id.neg.sub contDiff_const)))
    (fun t _ => by
      rw [deriv_const_sub, hderiv, neg_neg]
      exact (hdp.deriv_pos _).ne')
    (fun t ht => ?_), fun _ => rfl⟩
  obtain ⟨h₁, h₂⟩ : -(1 / 3) ≤ t ∧ t ≤ 1 := by
    simpa [BiInterval.oriented, standard, leftPart, reverse, Interval.carrier] using ht
  exact ⟨show (-2 / 3 : ℝ) ≤ -1 - d (-t - 2 / 3) by
      linarith [hdp.strictMono.monotone (show -t - 2 / 3 ≤ -(1 / 3) by linarith),
        hid (-(1 / 3)) (by norm_num)],
    show -1 - d (-t - 2 / 3) ≤ (2 / 3 : ℝ) by
      linarith [hdp.strictMono.monotone (show -1 - 2 / 3 ≤ -t - 2 / 3 by linarith), h₀]⟩

/-- A unitary from a standard space of the gluing interval to the vacuum that respects the right
action and carries the two white halves to the gluing interval by the collapses `c` and `d`. -/
def IsGapUnit (c d : ℝ → ℝ) {V : Sector (BicolouredNet.identity A) (BicolouredNet.identity A)}
    (S : StandardForm (A.alg gluingInterval).alg) (U : S.space ≃ₗᵢ[ℂ] V.space) : Prop :=
  (∀ y v, U ((S.right y).unop v) = (V.firstBimodule.right y).unop (U v)) ∧
    (∀ k : Interval.Emb standard.leftPart.oriented gluingInterval,
      (∀ t, (k t : ℝ) = c ((t : ℝ) - 2 / 3) + 1) → ∀ x v,
        U (S.rep (A.map k x) v) = V.upper _ isUpper_leftPart x (U v)) ∧
    ∀ k : Interval.Emb standard.reverse.leftPart.oriented gluingInterval,
      (∀ t, (k t : ℝ) = -1 - d (-(t : ℝ) - 2 / 3)) → ∀ x v,
        U (S.rep (A.map k x) v) = V.lower _ isLower_leftPart x (U v)

/-- The affine isomorphism of the algebra of the gluing interval with that of the upper half. -/
theorem exists_gluingHom (A : Net) :
    ∃ σ : NormalStarAlgHom (A.alg gluingInterval).alg (A.alg upperHalf).alg,
      Function.Bijective σ.toStarAlgHom ∧
        ∀ y, σ y = A.map (Interval.affine gluingInterval upperHalf) y :=
  ⟨A.normalMapHom _ (Interval.isPreserving_affine _ _), ⟨A.map_injective _, fun y =>
    ⟨A.map (Interval.affine upperHalf gluingInterval) y, by
      show A.map _ (A.map _ y) = y
      rw [← A.map_comp, Interval.affine_comp_affine_self, A.map_id]⟩⟩, fun _ => rfl⟩

/-- The upper half of a vacuum circle in standard form, moved by an implementer of a gluing
diffeomorphism and carried to a vacuum sector, is a gluing unit. -/
theorem isGapUnit_of_unitary {Φ c d : ℝ → ℝ} (hΦ : IsCircleDiffeo Φ)
    (hlin : ∀ t ∈ Icc (1 : ℝ) 3, Φ t = (2 * t - 1) / 3)
    (hinv : ∀ x ∈ Icc (-1 : ℝ) (1 / 3), Φ (3 / 2 * (c (x - 2 / 3) + 1)) = x)
    (hinv' : ∀ x ∈ Icc (-(7 / 3) : ℝ) (-1), Φ (3 / 2 * (-1 - d (-x - 8 / 3))) = x)
    {C : Net.CircleRep A} {V : Sector (BicolouredNet.identity A) (BicolouredNet.identity A)}
    (g : Sector.Hom C.identitySector V) {W : C.identitySector.space ≃ₗᵢ[ℂ] V.space}
    (hg : g.toCLM = (W.toContinuousLinearEquiv : C.identitySector.space →L[ℂ] V.space))
    {S : StandardForm (A.alg upperHalf).alg} {U₀ : S.space ≃ₗᵢ[ℂ] C.space}
    (hl : ∀ {J : Interval} (hJ : J.hi - J.lo < 4) (f : Interval.Emb upperHalf J),
      (∀ t, (f t : ℝ) = Φ t) → ∀ x v, U₀ (S.rep x v) = C.act J hJ (A.map f x) (U₀ v))
    (hr : ∀ {J : Interval} (hJ : J.hi - J.lo < 4) (f : Interval.Emb upperHalf J),
      (∀ t, (f t : ℝ) = Φ (2 - t)) → ∀ x v,
        U₀ ((S.right x).unop v) = C.act J hJ (A.map f x) (U₀ v))
    {M : StandardForm (A.alg gluingInterval).alg} {Z : M.space ≃ₗᵢ[ℂ] S.space}
    (hZl : ∀ y v, Z (M.rep y v) =
      S.rep (A.map (Interval.affine gluingInterval upperHalf) y) (Z v))
    (hZr : ∀ y v, Z ((M.right y).unop v) =
      (S.right (A.map (Interval.affine gluingInterval upperHalf) y)).unop (Z v)) :
    IsGapUnit c d M (Z.trans (U₀.trans W)) := by
  let β : Interval.Emb gluingInterval upperHalf := Interval.affine gluingInterval upperHalf
  have hβv : ∀ t, (β t : ℝ) = 3 / 2 * t := fun t => by
    rw [show (β t : ℝ) = _ from Interval.coe_affine_apply gluingInterval upperHalf t]
    norm_num [gluingInterval, upperHalf]
    ring
  refine ⟨fun y v => ?_, fun k hk x v => ?_, fun k hk x v => ?_⟩
  · let f : Interval.Emb upperHalf gluingBlack := Interval.Emb.ofFun (fun t => Φ (2 - t))
      (hΦ.contDiff.comp (contDiff_const.sub contDiff_id))
      (fun t _ => by rw [deriv_comp_const_sub]; exact (neg_lt_zero.2 (hΦ.deriv_pos _)).ne)
      fun t ht => by
        obtain ⟨h₁, h₂⟩ : -1 ≤ t ∧ t ≤ 1 := ht
        rw [hlin _ ⟨by linarith, by linarith⟩]
        exact ⟨show (1 / 3 : ℝ) ≤ (2 * (2 - t) - 1) / 3 by linarith,
          show (2 * (2 - t) - 1) / 3 ≤ (5 / 3 : ℝ) by linarith⟩
    have hgB : gluingBlack.hi - gluingBlack.lo < 4 := by norm_num [gluingBlack]
    show W (U₀ (Z ((M.right y).unop v))) =
      V.black _ isBlack_gluingBlack (A.map toGluingBlack y) (W (U₀ (Z v)))
    refine (congrArg (fun w => W (U₀ w)) (hZr y v)).trans ?_
    show W (U₀ ((S.right (A.map β y)).unop (Z v))) = _
    refine (congrArg W (hr hgB f (fun _ => rfl) (A.map β y) (Z v))).trans ((congrArg W
      (congrArg (fun T : C.space →L[ℂ] C.space => T (U₀ (Z v)))
        (C.identitySector_black gluingBlack isBlack_gluingBlack hgB _).symm)).trans
      ((DFunLike.congr_fun (hg ▸ g.comm_black _ isBlack_gluingBlack _) (U₀ (Z v))).trans ?_))
    rw [← A.map_comp, A.map_congr (g := toGluingBlack) fun t => ?_]
    · rfl
    show Φ (2 - (β t : ℝ)) = 1 - (t : ℝ)
    obtain ⟨h₁, h₂⟩ : -2 / 3 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2 / 3 := t.2
    rw [hβv, hlin _ ⟨by linarith, by linarith⟩]
    ring
  · let J : Interval := ⟨Φ (-1), Φ 1, hΦ.strictMono (by norm_num)⟩
    have hJ : J.hi - J.lo < 4 := by
      show Φ 1 - Φ (-1) < 4
      linarith [hΦ.strictMono (show (1 : ℝ) < -1 + 4 by norm_num), hΦ.map_add_four (-1)]
    let e : Interval.Emb upperHalf J := Interval.Emb.ofFun Φ hΦ.contDiff
      (fun t _ => (hΦ.deriv_pos t).ne')
      fun t ht => ⟨hΦ.strictMono.monotone ht.1, hΦ.strictMono.monotone ht.2⟩
    have hL : standard.leftPart.oriented.hi - standard.leftPart.oriented.lo < 4 := by
      norm_num [BiInterval.oriented, standard, leftPart]
    show W (U₀ (Z (M.rep (A.map k x) v))) = V.upper _ isUpper_leftPart x (W (U₀ (Z v)))
    refine (congrArg (fun w => W (U₀ w)) (hZl _ v)).trans ?_
    show W (U₀ (S.rep (A.map β (A.map k x)) (Z v))) = _
    refine (congrArg W (hl hJ e (fun _ => rfl) (A.map β (A.map k x)) (Z v))).trans ?_
    refine Eq.trans ?_ (DFunLike.congr_fun (hg ▸ g.comm_upper _ isUpper_leftPart x) (U₀ (Z v)))
    refine congrArg (fun T : C.space →L[ℂ] C.space => W (T (U₀ (Z v)))) ?_
    refine Eq.trans ?_ (C.identitySector_upper standard.leftPart isUpper_leftPart hL x).symm
    rw [← A.map_comp]
    refine (congrArg (C.act J hJ) (A.map_comp (e.comp β) k x)).symm.trans
      (C.act_incl hL hJ _ (fun t => ?_) x)
    show Φ (β (k t) : ℝ) = (t : ℝ)
    rw [hβv, hk]
    exact hinv _ t.2
  · let J : Interval := ⟨Φ (-1), Φ 1, hΦ.strictMono (by norm_num)⟩
    have hJ : J.hi - J.lo < 4 := by
      show Φ 1 - Φ (-1) < 4
      linarith [hΦ.strictMono (show (1 : ℝ) < -1 + 4 by norm_num), hΦ.map_add_four (-1)]
    let e : Interval.Emb upperHalf J := Interval.Emb.ofFun Φ hΦ.contDiff
      (fun t _ => (hΦ.deriv_pos t).ne')
      fun t ht => ⟨hΦ.strictMono.monotone ht.1, hΦ.strictMono.monotone ht.2⟩
    have hor : ∀ t ∈ standard.reverse.leftPart.oriented.carrier,
        t ∈ Icc (-(1 / 3) : ℝ) 1 := fun t ht => by
      simpa [BiInterval.oriented, standard, leftPart, reverse, Interval.carrier] using ht
    have hL' : lowerLeftArc.hi - lowerLeftArc.lo < 4 := by norm_num [lowerLeftArc]
    let g' : Interval.Emb standard.reverse.leftPart.oriented lowerLeftArc :=
      Interval.Emb.shift (-2) (show -(7 / 3) ≤ (_ : ℝ) + -2 by
          linarith [(hor _ standard.reverse.leftPart.oriented.lo_mem).1])
        (show (_ : ℝ) + -2 ≤ -1 by
          linarith [(hor _ standard.reverse.leftPart.oriented.hi_mem).2])
    show W (U₀ (Z (M.rep (A.map k x) v))) = V.lower _ isLower_leftPart x (W (U₀ (Z v)))
    refine (congrArg (fun w => W (U₀ w)) (hZl _ v)).trans ?_
    show W (U₀ (S.rep (A.map β (A.map k x)) (Z v))) = _
    refine (congrArg W (hl hJ e (fun _ => rfl) (A.map β (A.map k x)) (Z v))).trans ?_
    refine Eq.trans ?_ (DFunLike.congr_fun (hg ▸ g.comm_lower _ isLower_leftPart x) (U₀ (Z v)))
    refine congrArg (fun T : C.space →L[ℂ] C.space => W (T (U₀ (Z v)))) ?_
    refine Eq.trans ?_ (identitySector_lower_leftPart C hL' g'
      (fun _ => (sub_eq_add_neg _ _).symm) x).symm
    rw [← A.map_comp, ← A.map_comp]
    refine C.act_map_eq hL' hJ g' _ (fun t => ?_) x
    show Φ (β (k t) : ℝ) = (t : ℝ) + -2
    rw [hβv, hk]
    obtain ⟨h₁, h₂⟩ := hor _ t.2
    refine Eq.trans (congrArg (fun y => Φ (3 / 2 * (-1 - d y))) ?_)
      (hinv' _ ⟨by linarith, by linarith⟩)
    ring

/-- **Gluing units exist, for collapses that do not depend on the net.** -/
theorem exists_isGapUnit :
    ∃ c d : ℝ → ℝ, IsGapCollapse c ∧ IsGapCollapse d ∧ (∀ y, -(2 / 3) ≤ y → c y = y) ∧
      (∀ y, -(2 / 3) ≤ y → d y = y) ∧ ∀ {A : Net}, A.IsConformal →
        ∀ {V : Sector (BicolouredNet.identity A) (BicolouredNet.identity A)}, V.IsVacuum →
          ∀ S : StandardForm (A.alg gluingInterval).alg,
            ∃ U : S.space ≃ₗᵢ[ℂ] V.space, IsGapUnit c d S U := by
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
  obtain ⟨S, U₀, hl, hr⟩ := hC.exists_unitary_reflected hA hΦ
  obtain ⟨σ, hσ, hσ'⟩ := exists_gluingHom A
  obtain ⟨Z, hZl, -, hZr, -⟩ := M.exists_unitary (S.pullback σ hσ)
  exact ⟨Z.trans (U₀.trans W), isGapUnit_of_unitary (Z := Z) hΦ hlin hinv hinv' g hg hl hr
    (fun y v => (hZl y v).trans (congrArg (fun z => S.rep z (Z v)) (hσ' y)))
    fun y v => (hZr y v).trans (congrArg (fun z => (S.right z).unop (Z v)) (hσ' y))⟩

end FieldTheoryResults.ConformalNets
