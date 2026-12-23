import Canon.HigherFusion.Ribbon.Proofs.BeadFamilies
import Canon.HigherFusion.Ribbon.Proofs.BeadHeightFunction

/-!
# Changing the intervals, the times and the heights of tangles with beads

Families of tangles with beads pull back, glue, and stay such under changes of intervals that
avoid the beads, increasing affine changes of time, and changes of heights that keep the sides of
the middles.  A height given by a function of the times rising along the upward vectors at the
beads passes the middles upwards.

## Main definitions

* `HigherFusion.Bead.withHeight`: a member with other heights.

## Main results

* `HigherFusion.Bead.IsBeadFamily.congr_part`, `IsBeadFamily.affineTime`
* `HigherFusion.Bead.IsBeadFamily.withHeight_sameSides`
* `HigherFusion.Bead.isBeadFamily_of_isHeight`
-/

open Set Filter Canon.Bordism HigherBord
open CobordismLow (totalSet)
open TangleGeneral TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace)
open scoped Topology ContDiff unitInterval RealInnerProductSpace

noncomputable section

namespace HigherFusion.Bead

variable {S : Type} [TopologicalSpace S] {K : Fin (2 + 1) → ℕ} {c : ℕ} {P P' : Type}
  [TopologicalSpace P] [TopologicalSpace P'] {v : P → TangMember (beadPlane S) K}

/-- Families with beads pull back along continuous maps. -/
theorem IsBeadFamily.comp (h : IsBeadFamily c v) (φ : C(P', P)) : IsBeadFamily c (v ∘ φ) :=
  ⟨h.isTangFamily.comp φ, fun s ↦ h.passingUp (φ s), h.isMemberFamily.comp φ⟩

/-- Shrinking keeps families with beads. -/
theorem IsBeadFamily.shrink (h : IsBeadFamily c v) (θ : C(P, ℝ)) :
    IsBeadFamily c fun s ↦ (v s).shrink (θ s) :=
  ⟨h.isTangFamily.shrink θ, fun s e z hz hm w hw ↦ h.passingUp s e z hz hm w hw,
    h.isMemberFamily.shrink θ⟩

/-- Other intervals avoiding the beads keep families with beads. -/
theorem IsBeadFamily.congr_part (h : IsBeadFamily c v) {b : P → FamilyMember (2 + 1) 1 K}
    (hb : IsMemberFamily 1 b) (hpart : ∀ s, (b s).part = (v s).base.part)
    (ha : ∀ s, AvoidsIntervals c (⟨b s, (v s).label⟩ : TangMember (beadPlane S) K)) :
    IsBeadFamily c fun s ↦ (⟨b s, (v s).label⟩ : TangMember (beadPlane S) K) :=
  isBeadFamily_of_avoidsIntervals (h.isTangFamily.congr_part hb hpart)
    (fun s e z hz hm w hw ↦ by
      have hu : (b s).union = (v s).base.union := by simp only [FamilyMember.union, hpart]
      change ∀ᶠ e' in 𝓝[(b s).union] e, _
      rw [hu]
      exact h.passingUp s e z hz hm w hw) ha

/-- Upward vectors of a rescaled label. -/
theorem IsUpwardVector.scaleLabel {z : PathSpace (beadPlane S)} {w : TimeSpace}
    (h : IsUpwardVector z.1.2 w) {a : Fin (2 + 1) → ℝ} (ha : ∀ i, 0 < a i) :
    IsUpwardVector (Continuous.scaleLabel a z).1.2 (scaleEuclid a w) := by
  have hA : ∀ τ x, scaleEuclid (scaleFactors a τ) x = 0 → x = 0 := fun τ _ ↦
    eq_zero_of_scaleEuclid_eq_zero (scaleFactors_ne_zero ha τ)
  let A : C(I, TimeSpace →L[ℝ] TimeSpace) := ⟨fun τ ↦ scaleEuclid (scaleFactors a τ),
    continuous_scaleEuclid.comp (continuous_pi fun i ↦ ((continuous_const.sub
      continuous_subtype_val).mul continuous_const).add continuous_subtype_val)⟩
  have h₁ : A 1 = 1 := ContinuousLinearMap.ext fun x ↦ by
    change scaleEuclid (scaleFactors a 1) x = x
    rw [show scaleFactors a 1 = 1 from funext fun i ↦ by simp [scaleFactors]]
    exact scaleEuclid_one x
  have h' := h.push (A := A) (hA := hA) h₁
  rw [show A 0 w = scaleEuclid a w by
    change scaleEuclid (scaleFactors a 0) w = _
    rw [show scaleFactors a 0 = a from funext fun i ↦ by simp [scaleFactors]]] at h'
  rwa [show (Continuous.scaleLabel a z).1.2 = pushPath A hA z.1.2 from
    ContinuousMap.ext fun τ ↦ scalePath_apply ha z.1.2 τ]

/-- **Affine changes of time keep families with beads.** -/
theorem IsBeadFamily.affineTime (h : IsBeadFamily c v) (a b : C(P, Fin (2 + 1) → ℝ))
    (ha : ∀ s i, 0 < a s i) : IsBeadFamily c fun s ↦ (v s).affineTime (a s) (b s) := by
  have hv := h.isTangFamily
  refine isBeadFamily_of_avoidsIntervals (hv.affineTime a b ha) (fun s e z hz hm w' hw' ↦ ?_)
    fun s e z hz hm i j hij ↦ ?_
  · obtain ⟨z₀, hz₀, rfl⟩ := Option.map_eq_some_iff.1 hz
    obtain ⟨w, hw⟩ := exists_isUpwardVector z₀
    let φ : TimeSpace →L[ℝ] ℝ := (innerSL ℝ w').comp (scaleEuclid (a s))
    have hφ : 0 < φ w := hw'.inner_pos (hw.scaleLabel (ha s))
    let g := affinePointTime (a s)⁻¹ (-(b s / a s))
    have hg : Tendsto g (𝓝[((v s).affineTime (a s) (b s)).base.union] e)
        (𝓝[(v s).base.union] (g e)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hc : Continuous g := continuous_fst.prodMk (continuous_pi fun i ↦
          (continuous_const.mul ((continuous_apply i).comp continuous_snd)).add continuous_const)
        exact hc.continuousWithinAt
      · refine eventually_nhdsWithin_of_forall fun e' he' ↦ ?_
        obtain ⟨_, ⟨β, rfl⟩, x, hx, rfl⟩ := he'
        exact mem_iUnion.2 ⟨β, by
          simpa only [g, affinePointTime_inv fun i ↦ (ha s i).ne'] using hx⟩
    filter_upwards [hg.eventually (IsPassingUp.eventually_of_pos h.passingUp hv hz₀ hm hw hφ)]
      with e' he' z' hz'
    obtain ⟨z₀', hz₀', rfl⟩ := Option.map_eq_some_iff.1 hz'
    have heq : scaleEuclid (a s) (toEuclid (2 + 1) (g e' - g e)) = toEuclid (2 + 1) (e' - e) := by
      ext (i | i)
      · exact i.elim0
      · rw [scaleEuclid_apply_inr]
        change a s i * (((a s i)⁻¹ * e'.2 i + -(b s i / a s i)) -
          ((a s i)⁻¹ * e.2 i + -(b s i / a s i))) = e'.2 i - e.2 i
        field_simp [(ha s i).ne']
        ring
    have hi : φ (toEuclid (2 + 1) (g e')) - φ (toEuclid (2 + 1) (g e)) =
        ⟪toEuclid (2 + 1) (e' - e), w'⟫ := by
      rw [← map_sub, ← map_sub, real_inner_comm, ← heq]
      rfl
    obtain ⟨hl, hr⟩ := he' z₀' hz₀'
    exact ⟨fun hlt ↦ hl (sub_neg.1 (hi ▸ hlt)), fun hlt ↦ hr (sub_pos.1 (hi ▸ hlt))⟩
  · obtain ⟨z₀, hz₀, rfl⟩ := Option.map_eq_some_iff.1 hz
    refine h.avoidsIntervals s _ z₀ hz₀ hm i j ?_
    change (a s i)⁻¹ * e.2 i + -(b s i / a s i) ∈ _
    have hij' : e.2 i ∈ Icc (a s i * (v s).base.lo i j + b s i)
      (a s i * (v s).base.hi i j + b s i) := hij
    rw [show (a s i)⁻¹ * e.2 i + -(b s i / a s i) = (e.2 i - b s i) / a s i by
      field_simp [(ha s i).ne']; ring]
    exact ⟨(le_div_iff₀ (ha s i)).2 (by linarith [hij'.1]),
      (div_le_iff₀ (ha s i)).2 (by linarith [hij'.2])⟩

/-- **Germs of heights follow affine changes of time.** -/
theorem HasHeightGerms.affineTime (hv : HasHeightGerms c v) (a b : C(P, Fin (2 + 1) → ℝ))
    (ha : ∀ s i, 0 < a s i) :
    HasHeightGerms c fun s ↦ (v s).affineTime (a s) (b s) := by
  intro p hp
  let u : C(P, (Fin (2 + 1) → ℝ) × (Fin (2 + 1) → ℝ)) :=
    ⟨fun s ↦ ((a s)⁻¹, -(b s / a s)), (continuous_pi fun i ↦
      ((continuous_apply i).comp a.continuous).inv₀ fun s ↦ (ha s i).ne').prodMk
        (continuous_pi fun i ↦ (((continuous_apply i).comp b.continuous).div
          ((continuous_apply i).comp a.continuous) fun s ↦ (ha s i).ne').neg)⟩
  let back : Times × P → Times := fun q ↦
    (q.1.1, fun i ↦ (u q.2).1 i * q.1.2 i + (u q.2).2 i)
  have hback : IsSmoothAlongFibres back univ :=
    IsSmoothAlongFibres.of_contDiff_param
      (g := fun x : Times × ((Fin (2 + 1) → ℝ) × (Fin (2 + 1) → ℝ)) ↦
        ((x.1.1, fun i ↦ x.2.1 i * x.1.2 i + x.2.2 i) : Times))
      (contDiff_fst.fst.prodMk (contDiff_pi.2 fun i ↦
        (((contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp contDiff_snd)).mul
          ((contDiff_apply ℝ ℝ i).comp (contDiff_snd.comp contDiff_fst))).add
          ((contDiff_apply ℝ ℝ i).comp (contDiff_snd.comp contDiff_snd))))
      u.continuous univ
  have hincl : ∀ q : Times × P, inclLinear (2 + 1) 0 (back q) =
      affinePointTime (a q.2)⁻¹ (-(b q.2 / a q.2)) (inclLinear (2 + 1) 0 q.1) := fun q ↦
    Prod.ext (funext fun j ↦ rfl) rfl
  have hp' : (back p, p.2) ∈ timesTotal v := by
    change inclLinear (2 + 1) 0 (back p) ∈ (v p.2).base.union
    rw [hincl]
    obtain ⟨_, ⟨β, rfl⟩, x, hx, hxe⟩ := hp
    refine mem_iUnion.2 ⟨β, ?_⟩
    rw [← hxe, affinePointTime_inv fun i ↦ (ha p.2 i).ne']
    exact hx
  obtain ⟨W, H, hW, hpW, hH, hHv⟩ := hv _ hp'
  have hW' : IsOpen {q : Times × P | (back q, q.2) ∈ W} :=
    hW.preimage (((continuousOn_univ.1 hback.continuousOn)).prodMk continuous_snd)
  refine ⟨{q | (back q, q.2) ∈ W}, fun q ↦ H (back q, q.2), hW', hpW,
    hH.comp (hback.mono (subset_univ _)) hW' hW fun q hq ↦ hq, fun q hq z hz ↦ ?_⟩
  obtain ⟨z₀, hz₀, rfl⟩ := Option.map_eq_some_iff.1 hz
  obtain ⟨h₁, h₂⟩ := hHv (back q, q.2) hq z₀ (by rw [hincl]; exact hz₀)
  refine ⟨h₁, fun hm w' hw' ↦ ?_⟩
  obtain ⟨w, hw⟩ := exists_isUpwardVector z₀
  obtain ⟨r, hr, rfl⟩ := (hw.scaleLabel (ha q.2)).exists_pos_smul hw'
  have hB : HasFDerivAt (fun e ↦ back (e, q.2)) (fibreDeriv back q) q.1 :=
    hback.hasFDerivAt (mem_univ q)
  have hlin : fibreDeriv back q (timesDirection (scaleEuclid (a q.2) w)) = timesDirection w := by
    let L : Times →L[ℝ] Times := (ContinuousLinearMap.fst ℝ _ _).prod
      (ContinuousLinearMap.pi fun i ↦
        (u q.2).1 i • (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _))
    have hL : HasFDerivAt (fun e ↦ back (e, q.2)) L q.1 := by
      have h := L.hasFDerivAt.add_const (x := q.1) ((0, (u q.2).2) : Times)
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun e ↦
        Prod.ext (add_zero e.1).symm rfl)
    rw [hB.unique hL]
    refine Prod.ext (Subsingleton.elim _ _) (funext fun i ↦ ?_)
    change (a q.2 i)⁻¹ * (scaleEuclid (a q.2) w (.inr i)) = w (.inr i)
    rw [scaleEuclid_apply_inr, inv_mul_cancel_left₀ (ha q.2 i).ne']
  change 0 < fderiv ℝ (fun e ↦ H (back (e, q.2), q.2)) q.1 _
  have hd : HasFDerivAt (fun e ↦ H (back (e, q.2), q.2))
      ((fibreDeriv H (back q, q.2)).comp (fibreDeriv back q)) q.1 :=
    HasFDerivAt.comp (g := fun e ↦ H (e, q.2)) q.1 (hH.hasFDerivAt hq) hB
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, map_smul, map_smul, map_smul, hlin, smul_eq_mul]
  exact mul_pos hr (h₂ hm w hw)

/-- A label with another height. -/
def setHeight (r : ℝ) (z : PathSpace (beadPlane S)) : PathSpace (beadPlane S) :=
  ⟨((z.1.1.1, r), z.1.2), z.2⟩

/-- A member with the heights given by a function. -/
def withHeight (h : Canon.Bordism.Ambient (2 + 1) → ℝ) (μ : TangMember (beadPlane S) K) :
    TangMember (beadPlane S) K :=
  ⟨μ.base, fun e ↦ (μ.label e).map (setHeight (h e))⟩

/-- The heights of a member given by its own function. -/
theorem withHeight_eq_self {h : Canon.Bordism.Ambient (2 + 1) → ℝ}
    {μ : TangMember (beadPlane S) K} (hh : ∀ e z, μ.label e = some z → z.1.1.2 = h e) :
    withHeight h μ = μ := by
  refine TangMember.ext rfl (funext fun e ↦ ?_)
  cases hz : μ.label e with
  | none => simp [withHeight, hz]
  | some z =>
    simp only [withHeight, hz, Option.map_some, ← hh e z hz]
    rfl

/-- Continuous heights give families with labels. -/
theorem isTangFamily_withHeight (hv : IsTangFamily v)
    {h : P → Canon.Bordism.Ambient (2 + 1) → ℝ}
    (hh : Continuous fun x : totalSet fun s ↦ (v s).base ↦ h x.1.2 x.1.1) :
    IsTangFamily fun s ↦ withHeight (h s) (v s) where
  isMemberFamily := hv.isMemberFamily
  fst_eq_zero := hv.fst_eq_zero
  label_eq_none s e he := by
    change ((v s).label e).map _ = none
    rw [hv.label_eq_none s e he]
    rfl
  exists_label := by
    obtain ⟨w, hw, hwv⟩ := hv.exists_label
    refine ⟨fun x ↦ setHeight (h x.1.2 x.1.1) (w x), ?_, fun x ↦ ⟨?_, (hwv x).2⟩⟩
    · exact ((((continuous_fst.comp (continuous_fst.comp (continuous_subtype_val.comp hw)))).prodMk
        hh).prodMk (continuous_snd.comp (continuous_subtype_val.comp hw))).subtype_mk _
    · change ((v _).label _).map _ = some _
      rw [(hwv x).1]
      rfl

/-- **Heights on the same sides of the middles** keep families with beads. -/
theorem IsBeadFamily.withHeight_sameSides (hb : IsBeadFamily c v)
    {h : P → Canon.Bordism.Ambient (2 + 1) → ℝ}
    (hh : Continuous fun x : totalSet fun s ↦ (v s).base ↦ h x.1.2 x.1.1)
    (hside : ∀ s e z, (v s).label e = some z → IsOnSameSides c z.1.1.2 (h s e)) :
    IsBeadFamily c fun s ↦ withHeight (h s) (v s) := by
  have hmid : ∀ s e z, (v s).label e = some z → IsMiddle c (h s e) →
      IsMiddle c z.1.1.2 ∧ h s e = z.1.1.2 := fun s e z hz hm ↦ by
    have hyx : z.1.1.2 = h s e := le_antisymm
      (not_lt.1 fun hlt ↦ lt_irrefl _ ((hside s e z hz _ hm).2.2 hlt))
      (not_lt.1 fun hlt ↦ lt_irrefl _ ((hside s e z hz _ hm).1.2 hlt))
    exact ⟨hyx ▸ hm, hyx.symm⟩
  refine isBeadFamily_of_avoidsIntervals (isTangFamily_withHeight hb.isTangFamily hh)
    (fun s e z hz hm w hw ↦ ?_) fun s e z hz hm ↦ ?_
  · obtain ⟨z₀, hz₀, rfl⟩ := Option.map_eq_some_iff.1 hz
    obtain ⟨hm₀, he⟩ := hmid s e z₀ hz₀ hm
    filter_upwards [hb.passingUp s e z₀ hz₀ hm₀ w hw] with e' he' z' hz'
    obtain ⟨z₀', hz₀', rfl⟩ := Option.map_eq_some_iff.1 hz'
    change (_ → h s e' < h s e) ∧ (_ → h s e < h s e')
    rw [he]
    obtain ⟨hl, hr⟩ := he' z₀' hz₀'
    exact ⟨fun hlt ↦ (hside s e' z₀' hz₀' _ hm₀).1.2 (hl hlt),
      fun hlt ↦ (hside s e' z₀' hz₀' _ hm₀).2.2 (hr hlt)⟩
  · obtain ⟨z₀, hz₀, rfl⟩ := Option.map_eq_some_iff.1 hz
    exact hb.avoidsIntervals s e z₀ hz₀ (hmid s e z₀ hz₀ hm).1

/-- **Heights rising at the beads pass the middles upwards.** -/
theorem isBeadFamily_of_isHeight (hv : IsTangFamily v) {M : Set (Times × P)}
    (hsub : timesTotal v ⊆ M) {H : Times × P → ℝ} (hH : IsSmoothAlongFibres H M)
    (hHv : ∀ q ∈ timesTotal v, IsHeight c v H q) (ha : ∀ s, AvoidsIntervals c (v s)) :
    IsBeadFamily c v := by
  refine isBeadFamily_of_avoidsIntervals hv (fun s e z hz hm w hw ↦ ?_) ha
  have hincl : ∀ {e'}, e' ∈ (v s).base.union →
      inclLinear (2 + 1) 0 (projLinear (2 + 1) 0 e') = e' := fun {e'} he' ↦
    (congrArg Prod.fst ((paramIncl_eq _).symm.trans
      (paramIncl_projLinear (p := (e', s)) fun j _ ↦ by simp [hv.fst_eq_zero s e' he'])) :)
  have hin : ∀ {e'}, e' ∈ (v s).base.union → (projLinear (2 + 1) 0 e', s) ∈ timesTotal v :=
    fun {e'} he' ↦ by
      change inclLinear (2 + 1) 0 (projLinear (2 + 1) 0 e') ∈ (v s).base.union
      rw [hincl he']
      exact he'
  have he := hv.mem_union hz
  have hdir : ∀ e', timesDirection (toEuclid (2 + 1) e') = projLinear (2 + 1) 0 e' := fun e' ↦
    Prod.ext (Subsingleton.elim _ _) (funext fun i ↦ rfl)
  have h₂ : HasFDerivAt (fun x ↦ H (timesDirection x, s))
      ((fibreDeriv H (projLinear (2 + 1) 0 e, s)).comp timesDirection) (toEuclid (2 + 1) e) := by
    refine HasFDerivAt.comp (g := fun x ↦ H (x, s)) _ ?_ timesDirection.hasFDerivAt
    rw [hdir]
    exact hH.hasFDerivAt (hsub (hin he))
  have hw₂ : 0 < fibreDeriv H (projLinear (2 + 1) 0 e, s) (timesDirection w) :=
    (hHv _ (hin he) z (by rw [hincl he]; exact hz)).2 hm w hw
  have hψ : 0 < (innerSL ℝ w) w := by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 hw.ne_zero.1) 2
  filter_upwards [eventually_mul_pos hv hz hw h₂ (innerSL ℝ w).hasFDerivAt (mul_pos hw₂ hψ),
    self_mem_nhdsWithin] with e' hsign he' z' hz'
  have hi : (innerSL ℝ w) (toEuclid (2 + 1) e') - (innerSL ℝ w) (toEuclid (2 + 1) e) =
      ⟪toEuclid (2 + 1) (e' - e), w⟫ := by
    rw [← map_sub, ← map_sub, innerSL_apply_apply, real_inner_comm]
  rw [hi, hdir, hdir, ← (hHv _ (hin he') z' (by rw [hincl he']; exact hz')).1,
    ← (hHv _ (hin he) z (by rw [hincl he]; exact hz)).1] at hsign
  constructor <;> intro hlt
  · have := hsign fun h ↦ by simp [h] at hlt
    exact sub_neg.1 ((neg_iff_neg_of_mul_pos this).2 hlt)
  · have := hsign fun h ↦ by simp [h] at hlt
    exact sub_pos.1 ((pos_iff_pos_of_mul_pos this).2 hlt)

end HigherFusion.Bead

end
