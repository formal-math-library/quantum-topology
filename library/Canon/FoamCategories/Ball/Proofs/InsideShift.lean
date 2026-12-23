/-
General position inside a column by a small shift supported there.
-/
import Canon.Other.Proofs.Lemmas.Analysis.CountableAvoidance
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.StableColumn
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Shifted
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.SliceAvoidance
import Canon.FoamCategories.Ball.Proofs.LocalPosition
import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.GeneralPosition

/-!
# General position inside a column

Where the picture is in general position outside a smaller disc during the time of a column, a
small horizontal shift supported inside the column puts its moving slices in general position: at
every inner time the slice is generic or has one cusp, tangency or triple point. Outside the
column the surface is as before.

## Main results

* `FloerLinks.InsideShift.position_of_isGenericOver`: the slices over a set of general
  position;
* `FloerLinks.InsideShift.exists_insideShift`.
-/

noncomputable section

open Set Filter Topology Function Module
open scoped ContDiff

namespace FloerLinks.InsideShift

open Canon Canon.LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ} {F : CurveFamily}

/-- Over a set of general position the projected slices are immersed, cross transversally and
have no triple point. -/
theorem position_of_isGenericOver (hF : T.IsSliceFamily a b F) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {U : Set (ℝ × ℝ)} (hgen : T.IsGenericOver (a + s * (b - a)) U) :
    (∀ i u, F.plane i (s, u) ∈ U → partialParam (F.plane i) (s, u) ≠ 0) ∧
    (∀ p q, F.IsMeeting s p q → F.plane p.1 (s, p.2) ∈ U → F.cross s p q ≠ 0) ∧
    ∀ p q r : Fin F.numComponents × ℝ, F.plane p.1 (s, p.2) = F.plane q.1 (s, q.2) →
      F.plane p.1 (s, p.2) = F.plane r.1 (s, r.2) → F.plane p.1 (s, p.2) ∈ U →
      SameParam p q ∨ SameParam p r ∨ SameParam q r := by
  obtain ⟨hone, htwo, hthree⟩ := hgen
  have hat := hF.2 s hs
  set L := F.link hs
  have hX : ∀ (i : Fin F.numComponents) u, F.plane i (s, u) ∈ U →
      ((L.curve i u, a + s * (b - a)) : SpaceTime) ∈
        {p ∈ T.carrier | p.2 = a + s * (b - a) ∧ shadowPoint p ∈ U} := fun i u hu =>
    ⟨hat.1.ge (mem_iUnion.2 ⟨i, u, rfl⟩), rfl, F.shadowPoint_spaceTimePoint a b i (s, u) ▸ hu⟩
  have htan : ∀ (i : Fin F.numComponents) u, ((deriv (L.curve i) u, (0 : ℝ)) : SpaceTime) ∈
      tangentSpan T.carrier (L.curve i u, a + s * (b - a)) := fun i u =>
    let ⟨_, _, hw⟩ := hat.2 i u
    (mem_tangentSpan_of_isPositiveFrame T hw).2
  have hne : ∀ (i : Fin F.numComponents) u,
      ((deriv (L.curve i) u, (0 : ℝ)) : SpaceTime) ≠ 0 := fun i u h0 =>
    L.deriv_ne_zero i u (congrArg Prod.fst h0)
  have hds : ∀ (i : Fin F.numComponents) u, shadowPoint (deriv (L.curve i) u, 0) =
      partialParam (F.plane i) (s, u) := fun i u => by
    rw [← CurveFamily.deriv_link_shadow hs i u]
    have hd := ((L.smooth i).differentiable (by simp) u).hasDerivAt
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt u hd).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt u hd)).deriv.symm
  have hsame : ∀ p q : Fin F.numComponents × ℝ,
      ((L.curve p.1 p.2, a + s * (b - a)) : SpaceTime) = (L.curve q.1 q.2, a + s * (b - a)) →
        SameParam p q := fun p q he => L.eq_imp _ _ _ _ (congrArg Prod.fst he)
  refine ⟨fun i u hu h0 => hne i u ((hone _ (hX i u hu)).2 _ (htan i u) rfl ((hds i u).trans h0)),
    fun p q hm hu hc => ?_, fun p q r h₁ h₂ hu => ?_⟩
  · rcases htwo _ (hX p.1 p.2 hu) _ (hX q.1 q.2 (hm.1 ▸ hu)) hm.1
      (fun e => hm.2 (hsame p q e)) _ (htan p.1 p.2) _ (htan q.1 q.2) rfl rfl
      (by rw [hds, hds]; exact hc) with e | e
    exacts [hne _ _ e, hne _ _ e]
  · rcases hthree _ (hX p.1 p.2 hu) _ (hX q.1 q.2 (h₁ ▸ hu)) _ (hX r.1 r.2 (h₂ ▸ hu)) h₁ h₂ with
      e | e | e
    exacts [.inl (hsame p q e), .inr (.inl (hsame p r e)), .inr (.inr (hsame q r e))]

/-- General position over a closed set during a stretch of time is kept by small shifts. -/
theorem exists_stable_generic {U : Set (ℝ × ℝ)} (hU : IsClosed U)
    (h : ∀ τ ∈ Icc a b, T.IsGenericOver τ U) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → ∀ τ ∈ Icc a b, S.IsGenericOver τ U := by
  choose e he hmid using fun t : Icc a b => (h t t.2).exists_stable hU
  obtain ⟨J, hJ⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Icc a b => Metric.ball (t : ℝ) (e t)) (fun _ => Metric.isOpen_ball)
    fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, Metric.mem_ball_self (he _)⟩
  filter_upwards [(Finset.eventually_all J).2 fun t _ => Ioo_mem_nhdsGT (he t)] with ε hε w hw S hS
    τ hτ
  obtain ⟨t, htJ, hτt⟩ := mem_iUnion₂.1 (hJ hτ)
  exact hmid t w (hw.mono (hε t htJ).2.le) S hS τ (Real.dist_eq τ t ▸ (Metric.mem_ball.1 hτt).le)

/-- **General position inside a column.** If during a column the picture is in general position
outside a smaller disc, an arbitrarily small horizontal shift supported inside the column gives a
surface with the same column whose moving slices are at every inner time generic or have one
event. -/
theorem exists_insideShift {c : ℝ × ℝ} {r r₀ : ℝ} (hcol : T.IsColumn c r a b)
    (hr₀ : 0 ≤ r₀) (hr : r₀ < r)
    (hout : ∀ τ ∈ Icc a b, T.IsGenericOver τ (openRoundDisc c r₀)ᶜ)
    (hF : T.IsSliceFamily a b F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : SpaceTime → SpaceTime) (T' : LinkCobordism L₀ L₁) (e : SpaceTime ≃ SpaceTime)
      (he : ContDiff ℝ ∞ e) (he' : Differentiable ℝ e.symm) (hsnd : ∀ p, (e p).2 = p.2),
      IsSmallShift ε v ∧ (∀ p, e p = p + v p) ∧ T.IsIsotopicRelBoundary T' ∧ T.IsShifted v T' ∧
      T'.IsColumn c r a b ∧
      (∀ p u w, p.2 ∉ Ioo a b ∨ shadowPoint p ∉ openRoundDisc c r →
        (T.IsPositiveFrame p u w ↔ T'.IsPositiveFrame p u w)) ∧
      T'.IsSliceFamily a b (F.image a b he he' hsnd) ∧
      ∀ s, ∀ hs : s ∈ Ioo (0 : ℝ) 1,
        ((F.image a b he he' hsnd).link (Ioo_subset_Icc_self hs)).IsGeneric ∨
          (∃ x, (F.image a b he he' hsnd).IsCuspAt s x) ∨
          (∃ x y, (F.image a b he he' hsnd).IsTangencyAt s x y) ∨
          ∃ x y z, (F.image a b he he' hsnd).IsTripleAt s x y z := by
  set sq : ℝ × ℝ → ℝ := fun P => (P.1 - c.1) ^ 2 + (P.2 - c.2) ^ 2 with hsq
  have hsqc : ContDiff ℝ ∞ sq :=
    ((contDiff_fst.sub contDiff_const).pow 2).add ((contDiff_snd.sub contDiff_const).pow 2)
  have h0r : r₀ ^ 2 < r ^ 2 := pow_lt_pow_left₀ hr hr₀ two_ne_zero
  obtain ⟨B, hB₀, hBr⟩ := exists_between h0r
  obtain ⟨A, hA₀, hAB⟩ := exists_between hB₀
  set χ : ℝ × ℝ → ℝ := fun P => Real.smoothTransition ((B - sq P) / (B - A)) with hχ
  have hχc : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub hsqc).div_const _)
  have hχ1 : ∀ P, sq P ≤ A → χ P = 1 := fun P hP => Real.smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (sub_pos.2 hAB)]; linarith)
  have hχ0 : ∀ P, B ≤ sq P → χ P = 0 := fun P hP =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith))
  obtain ⟨R, hR⟩ := T.isCompact.isBounded.exists_norm_le
  let bump : ContDiffBump (0 : SpaceTime) :=
    ⟨max R 1, max R 1 + 1, lt_max_of_lt_right one_pos, lt_add_one _⟩
  set w₀ : SpaceTime → ℝ := fun p => expNegInvGlue (p.2 - a) * expNegInvGlue (b - p.2) * bump p
    with hw₀
  have hw₀c : ContDiff ℝ ∞ w₀ :=
    ((expNegInvGlue.contDiff.comp (contDiff_snd.sub contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_snd))).mul bump.contDiff
  have hw₀ne : ∀ p ∈ T.carrier, p.2 ∈ Ioo a b → w₀ p ≠ 0 := fun p hp hpt => by
    have h₁ : bump p = 1 := bump.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]; exact (hR p hp).trans (le_max_left R 1))
    have h₂ := expNegInvGlue.pos_of_pos (sub_pos.2 hpt.1)
    have h₃ := expNegInvGlue.pos_of_pos (sub_pos.2 hpt.2)
    simp only [hw₀, h₁, mul_one]
    positivity
  have hw₀0 : ∀ p : SpaceTime, p.2 ≤ a ∨ b ≤ p.2 → w₀ p = 0 := fun p hp => by
    rcases hp with h | h
    · simp [hw₀, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h)]
    · simp [hw₀, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h)]
  set w : SpaceTime → ℝ := fun p => χ (shadowPoint p) * w₀ p with hw
  have hshc : ContDiff ℝ ∞ shadowPoint :=
    (show ContDiff ℝ ∞ fun p : SpaceTime => (p.1 0, p.1 1) from
      ((contDiff_piLp_apply 2).comp contDiff_fst).prodMk
        ((contDiff_piLp_apply 2).comp contDiff_fst))
  have hwc : ContDiff ℝ ∞ w := (hχc.comp hshc).mul hw₀c
  have hwK : HasCompactSupport w := (bump.hasCompactSupport.mul_left).mul_left
  -- how small
  obtain ⟨ε₁, hε₁, hcol'⟩ := hcol.exists_stable
  have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ ε ∧ η ≤ ε₁ ∧ η ≤ 1 / 2 ∧ 0 < η ∧
      4 * r * η + 2 * η ^ 2 < A - r₀ ^ 2 ∧ 4 * r * η + 2 * η ^ 2 < r ^ 2 - B := by
    have hlim : ∀ {d : ℝ}, 0 < d → ∀ᶠ η in 𝓝[>] (0 : ℝ), 4 * r * η + 2 * η ^ 2 < d := fun {d} hd =>
      eventually_nhdsWithin_of_eventually_nhds ((by fun_prop : Continuous fun η : ℝ =>
        4 * r * η + 2 * η ^ 2).continuousAt.eventually (gt_mem_nhds (by simpa using hd)))
    filter_upwards [Ioo_mem_nhdsGT (lt_min hε (lt_min hε₁ one_half_pos)),
      hlim (sub_pos.2 hA₀), hlim (sub_pos.2 hBr)] with η hη h₁ h₂
    obtain ⟨h₃, h₄, h₅⟩ := by simpa only [lt_min_iff] using hη.2
    exact ⟨h₃.le, h₄.le, h₅.le, hη.1, h₁, h₂⟩
  obtain ⟨η, ⟨hηε, hη₁, hη2, hη0, hηA, hηB⟩, hgen⟩ := (hsmall.and (exists_stable_generic
    (isOpen_lt (by fun_prop) continuous_const : IsOpen (openRoundDisc c r₀)).isClosed_compl
    hout)).exists
  -- the coefficients
  have hHends : ∀ (β : JetCoefficients SpaceTime 6) x,
      horizontalField w β (x, 0) = 0 ∧ horizontalField w β (x, 1) = 0 := fun β x => by
    have h₁ := hw₀0 (x, (0 : ℝ)) (.inl (hcol.subset ⟨le_rfl, hcol.lt.le⟩).1)
    have h₂ := hw₀0 (x, (1 : ℝ)) (.inr (hcol.subset ⟨hcol.lt.le, le_rfl⟩).2)
    simp [horizontalField, hw, h₁, h₂]
  have hev := eventually_isSmallShift (contDiff_horizontalField hwc 6)
    (funext fun p => by simp [horizontalField, polyField]) hwK
    (fun β q hq => by simp [horizontalField, image_eq_zero_of_notMem_tsupport hq]) hHends hη0
  obtain ⟨β, hβbad, hβ⟩ := (dense_compl_iUnion_of_dimH_lt (ι := Unit) fun _ =>
    hF.dimH_setOf_not_isNondegenerate_lt hw₀c hw₀ne (le_refl 6)).exists_mem_open isOpen_interior
    ⟨0, mem_interior_iff_mem_nhds.2 hev⟩
  replace hβ : IsSmallShift η (horizontalField w β) :=
    (interior_subset hβ : β ∈ {β | IsSmallShift η (horizontalField w β)})
  set v := horizontalField w β with hv
  obtain ⟨e, he, hes, hes'⟩ := hβ.exists_equiv hη2
  have hsnd : ∀ p, (e p).2 = p.2 := fun p => by simp [he, hv, horizontalField]
  obtain ⟨T', hiso, hcar, hfr⟩ := T.exists_shifted hβ hη2
  have hG : T.IsShifted v T' := ⟨hcar, hfr⟩
  have hD : ∀ p z, fderiv ℝ e p z = z + fderiv ℝ v p z := fun p z => by
    rw [he, (hβ.hasFDerivAt p).fderiv]
    simp
  have hF' := hF.image hes (hes'.differentiable (by simp)) hsnd (T' := T') (by rw [he, hcar])
    fun p c d h => by
      rw [hD, hD, he]
      exact hfr p c d h
  -- a moved point over the smaller disc was over the middle one, one off the column was not moved
  have hmove : ∀ q : SpaceTime, sq (shadowPoint q) ≤ r ^ 2 ∨ sq (shadowPoint (q + v q)) ≤ r ^ 2 →
      |sq (shadowPoint (q + v q)) - sq (shadowPoint q)| ≤ 4 * r * η + 2 * η ^ 2 := fun q hq => by
    have hb : ∀ k, |(v q).1 k| ≤ η := fun k =>
      ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (v q).1 k)).trans
        ((norm_fst_le (v q)).trans (hβ.norm_le q))
    have h0 := abs_le.1 (hb 0)
    have h1 := abs_le.1 (hb 1)
    have hbox : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ r ^ 2 → |x| ≤ r ∧ |y| ≤ r := fun x y hxy =>
      ⟨abs_le_of_sq_le_sq (by linarith [sq_nonneg y]) (hr₀.trans hr.le),
        abs_le_of_sq_le_sq (by linarith [sq_nonneg x]) (hr₀.trans hr.le)⟩
    simp only [hsq, shadowPoint, Prod.fst_add, PiLp.add_apply] at hq ⊢
    rw [abs_le]
    rcases hq with hq | hq <;> obtain ⟨hx, hy⟩ := hbox _ _ hq <;> rw [abs_le] at hx hy <;>
      constructor <;> nlinarith
  have hzero : ∀ p : SpaceTime, B ≤ sq (shadowPoint p) ∨ p.2 ≤ a ∨ b ≤ p.2 → v p = 0 :=
    fun p hp => by
      have h0 : w p = 0 := by
        rcases hp with h | h
        · simp [hw, hχ0 _ h]
        · simp [hw, hw₀0 p h]
      simp [hv, horizontalField, h0]
  have hfix : ∀ p : SpaceTime, r ^ 2 ≤ sq (shadowPoint (p + v p)) ∨ p.2 ∉ Ioo a b →
      v p = 0 ∧ fderiv ℝ v p = 0 := by
    intro p hp
    have hfar : r ^ 2 ≤ sq (shadowPoint (p + v p)) → B < sq (shadowPoint p) := fun h => by
      by_contra hle
      have := abs_le.1 (hmove p (.inl (by linarith)))
      linarith
    have hO : IsOpen {q : SpaceTime | B < sq (shadowPoint q) ∨ q.2 < a ∨ b < q.2} :=
      (isOpen_lt continuous_const (hsqc.continuous.comp hshc.continuous)).union
        ((isOpen_lt continuous_snd continuous_const).union
          (isOpen_lt continuous_const continuous_snd))
    have hd : EqOn (fderiv ℝ v) (fun _ => 0)
        {q : SpaceTime | B < sq (shadowPoint q) ∨ q.2 < a ∨ b < q.2} := fun q hq => by
      have heq : v =ᶠ[𝓝 q] fun _ => 0 := eventually_of_mem (hO.mem_nhds hq) fun z hz =>
        hzero z (hz.imp le_of_lt (Or.imp le_of_lt le_of_lt))
      rw [heq.fderiv_eq]
      simp
    have hcl : p ∈ closure {q : SpaceTime | B < sq (shadowPoint q) ∨ q.2 < a ∨ b < q.2} := by
      rcases hp with h | h
      · exact subset_closure (.inl (hfar h))
      · rcases not_and_or.1 h with h | h <;> rw [not_lt] at h
        · refine mem_closure_of_tendsto (f := fun d : ℝ => ((p.1, p.2 - d) : SpaceTime))
            (b := 𝓝[>] 0) (((continuous_const.prodMk (continuous_const.sub continuous_id)).tendsto'
              0 p (by simp)).mono_left nhdsWithin_le_nhds) ?_
          filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
          exact .inr (.inl (show p.2 - d < a by linarith))
        · refine mem_closure_of_tendsto (f := fun d : ℝ => ((p.1, p.2 + d) : SpaceTime))
            (b := 𝓝[>] 0) (((continuous_const.prodMk (continuous_const.add continuous_id)).tendsto'
              0 p (by simp)).mono_left nhdsWithin_le_nhds) ?_
          filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
          exact .inr (.inr (show b < p.2 + d by linarith))
    refine ⟨hzero p ?_, (hd.closure (hβ.contDiff.continuous_fderiv (by simp)) continuous_const) hcl⟩
    rcases hp with h | h
    · exact .inl (hfar h).le
    · exact .inr ((not_and_or.1 h).imp not_lt.1 not_lt.1)
  have hframes : ∀ q u z, (r ^ 2 ≤ sq (shadowPoint q) ∨ q.2 ∉ Ioo a b) →
      (T.IsPositiveFrame q u z ↔ T'.IsPositiveFrame q u z) := fun q u z hq => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h₀ : v q = 0 := hzero q (hq.imp (fun h => hBr.le.trans h) fun h =>
        (not_and_or.1 h).imp not_lt.1 not_lt.1)
      obtain ⟨-, h₁⟩ := hfix q (by rwa [h₀, add_zero])
      simpa [h₀, h₁] using hfr q u z h
    · obtain ⟨p, x, y, hT, rfl, rfl, rfl⟩ := hG.exists_of_isPositiveFrame hβ hη2 h
      have htime : (p + v p).2 = p.2 := by simp [hv, horizontalField]
      obtain ⟨h₀, h₁⟩ := hfix p (by rwa [htime] at hq)
      simpa [h₀, h₁] using hT
  refine ⟨v, T', e, hes, hes'.differentiable (by simp), hsnd, hβ.mono hηε, fun p => by rw [he],
    hiso, hG, hcol' v (hβ.mono hη₁) T' hcar,
    fun p u z hp => hframes p u z (hp.symm.imp_left fun h => le_of_not_gt h), hF', fun s hs => ?_⟩
  -- no degeneration is left
  set F' := F.image a b hes (hes'.differentiable (by simp)) hsnd
  have hnd := not_not.1 fun h => hβbad (mem_iUnion.2 ⟨(), h⟩)
  have hpos : ∀ τ ∈ Ioo (0 : ℝ) 1, _ := fun τ hτ =>
    position_of_isGenericOver hF' (Ioo_subset_Icc_self hτ) (hgen v hβ T' hcar (a + τ * (b - a))
      ⟨by nlinarith [hτ.1, hcol.lt], by nlinarith [hτ.2, hcol.lt]⟩)
  refine CurveFamily.IsNondegenerate.isGeneric_or_event (G := F')
    (isNondegenerate_of_eqOn (V := openRoundDisc c r₀) hnd (fun i τ t hτ hV => ?_)
      (fun i τ t hτ hV => (hpos τ hτ).1 i t hV)
      (fun p q τ hτ hne heq hV => (hpos τ hτ).2.1 p q ⟨heq, hne⟩ hV)
      fun p q u τ hτ n₁ n₂ n₃ e₁ e₂ => by_contra fun hV => ?_) hs
  · have hnear : ∀ᶠ z in 𝓝 (τ, t), sq (shadowPoint (F.spaceTimePoint a b i z)) < A := by
      refine ((hsqc.continuous.comp (hshc.continuous.comp
        (F.contDiff_spaceTimePoint a b i).continuous)).continuousAt).eventually (gt_mem_nhds ?_)
      show sq (shadowPoint (F.spaceTimePoint a b i (τ, t))) < A
      set q := F.spaceTimePoint a b i (τ, t)
      replace hV : sq (shadowPoint (q + v q)) < r₀ ^ 2 := by
        simpa [F', CurveFamily.image, he, q, openRoundDisc, hsq] using hV
      have := abs_le.1 (hmove q (.inr (hV.le.trans h0r.le)))
      linarith
    refine planeJet_congr (hnear.mono fun z hz => ?_)
    simp [F', CurveFamily.image, he, hv, horizontalField, hw, hχ1 _ hz.le]
  · rcases (hpos τ hτ).2.2 p q u e₁ e₂ hV with h | h | h
    exacts [n₁ h, n₂ h, n₃ h]

end FloerLinks.InsideShift
