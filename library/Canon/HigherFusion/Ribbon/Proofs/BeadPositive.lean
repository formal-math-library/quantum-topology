import Canon.HigherFusion.Ribbon.Proofs.BeadConfined
import Canon.HigherFusion.Ribbon.Proofs.BeadHeights

/-!
# Rising at the beads along paths

When along a path of tangles with beads outside the intervals the derivative of the height does
not vanish on the tangents at the beads, beads are neither born nor lost and none turns over: if
the height rises along all upward vectors at the start, it does so throughout.

## Main results

* `HigherFusion.Bead.forall_pos_upward_of_path`
-/

open Set Filter Canon.Bordism HigherBord
open CobordismLow (totalSet)
open TangleGeneral TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace)
open scoped Topology unitInterval

noncomputable section

namespace HigherFusion.Bead

variable {S : Type} [TopologicalSpace S] {K : Fin (2 + 1) → ℕ} {c : ℕ}

/-- The times of a point are its Euclidean direction of times. -/
theorem timesDirection_toEuclid (e : Canon.Bordism.Ambient (2 + 1)) :
    timesDirection (toEuclid (2 + 1) e) = projLinear (2 + 1) 0 e :=
  Prod.ext (Subsingleton.elim _ _) (funext fun _ ↦ rfl)

/-- **Rising along a path.** -/
theorem forall_pos_upward_of_path {v : I → TangMember (beadPlane S) K} (hv : IsTangFamily v)
    {M : Set (Times × I)} (hM : IsOpen M) {H : Times × I → ℝ} (hH : IsSmoothAlongFibres H M)
    (hsub : ∀ τ, ∀ e ∈ (v τ).base.union, (projLinear (2 + 1) 0 e, τ) ∈ M)
    (hval : ∀ τ e z, (v τ).label e = some z → z.1.1.2 = H (projLinear (2 + 1) 0 e, τ))
    (ha : ∀ τ, AvoidsIntervals c (v τ))
    (hnd : ∀ τ e z, (v τ).label e = some z → IsMiddle c z.1.1.2 → ∀ w, IsUpwardVector z.1.2 w →
      fibreDeriv H (projLinear (2 + 1) 0 e, τ) (timesDirection w) ≠ 0)
    (h0 : ∀ e z, (v 0).label e = some z → IsMiddle c z.1.1.2 → ∀ w, IsUpwardVector z.1.2 w →
      0 < fibreDeriv H (projLinear (2 + 1) 0 e, 0) (timesDirection w)) :
    ∀ τ e z, (v τ).label e = some z → IsMiddle c z.1.1.2 → ∀ w, IsUpwardVector z.1.2 w →
      0 < fibreDeriv H (projLinear (2 + 1) 0 e, τ) (timesDirection w) := by
  obtain ⟨lab, hlab, hlabv⟩ := hv.exists_label
  obtain ⟨up, hup⟩ := exists_continuous_upward S
  let pos : totalSet (fun τ ↦ (v τ).base) → Times × I :=
    fun x ↦ (projLinear (2 + 1) 0 x.1.1, x.1.2)
  have hpos : Continuous pos := (((projLinear (2 + 1) 0).continuous.comp continuous_fst).prodMk
    continuous_snd).comp continuous_subtype_val
  have hmem : ∀ x, pos x ∈ M := fun x ↦ hsub _ _ x.2
  let der : totalSet (fun τ ↦ (v τ).base) → ℝ := fun x ↦
    fibreDeriv H (pos x) (timesDirection (up (lab x)))
  have hder : Continuous der :=
    ((hH.fibreDeriv hM).continuousOn.comp_continuous hpos hmem).clm_apply
      (timesDirection.continuous.comp (up.continuous.comp hlab))
  let Neg : Set I := {τ | ∃ x ∈ {x | der x ≤ 0}, x.1.2 = τ ∧
    ∃ z, (v τ).label x.1.1 = some z ∧ IsMiddle c z.1.1.2}
  have hclosed : IsClosed Neg :=
    isClosed_setOf_exists_bead hv ha (isClosed_le hder continuous_const)
  have hopen : IsOpen Neg := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro τ₀ ⟨⟨⟨e₀, t⟩, he₀⟩, hder₀, rfl, z₀, hz₀, hm⟩
    have hzl : lab ⟨(e₀, t), he₀⟩ = z₀ := Option.some_injective _ ((hlabv _).1.symm.trans hz₀)
    obtain ⟨hw, -⟩ := hup z₀
    have hlt : der ⟨(e₀, t), he₀⟩ < 0 := lt_of_le_of_ne hder₀ (by
      change fibreDeriv H _ (timesDirection (up (lab _))) ≠ 0
      rw [hzl]
      exact hnd t e₀ z₀ hz₀ hm _ hw)
    let φ : TimeSpace →L[ℝ] ℝ := (fibreDeriv H (projLinear (2 + 1) 0 e₀, t)).comp timesDirection
    have hφ : φ (up z₀) ≠ 0 := hnd t e₀ z₀ hz₀ hm _ hw
    obtain ⟨O, W, sec, hO, hW, hpW, hsec, hvals, huniq⟩ := exists_formGraph hv hz₀ hw φ hφ
    obtain ⟨ht₀, hsec₀⟩ := huniq (e₀, t) hpW he₀
    set t₀ := φ (toEuclid (2 + 1) e₀)
    let sx : O → totalSet (fun τ ↦ (v τ).base) := fun q ↦ ⟨(sec q, q.1.2), (hvals q q.2).1⟩
    have hsx : Continuous sx := (((continuousOn_iff_continuous_domRestrict.1 hsec)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
    let g : ℝ × I → ℝ := fun q ↦ H (projLinear (2 + 1) 0 (sec q), q.2)
    have hg : ContinuousOn g O := hH.continuousOn.comp
      (((projLinear (2 + 1) 0).continuous.comp_continuousOn hsec).prodMk
        continuous_snd.continuousOn)
      fun q hq ↦ hsub _ _ (hvals q hq).1
    -- near the bead the graph stays negative
    have hnear : ∀ᶠ q in 𝓝 (t₀, t), ∃ hq : q ∈ O, der (sx ⟨q, hq⟩) < 0 := by
      have h : {q : O | der (sx q) < 0} ∈ 𝓝 (⟨(t₀, t), ht₀⟩ : O) := by
        refine (isOpen_lt (hder.comp hsx) continuous_const).mem_nhds ?_
        change der (sx ⟨(t₀, t), ht₀⟩) < 0
        rwa [show sx ⟨(t₀, t), ht₀⟩ = ⟨(e₀, t), he₀⟩ from Subtype.ext (Prod.ext hsec₀ rfl)]
      rw [mem_nhds_subtype_iff_nhdsWithin, hO.nhdsWithin_eq ht₀] at h
      filter_upwards [h] with q ⟨⟨q', hq'⟩, hq, hqq⟩
      obtain rfl : q' = q := hqq
      exact ⟨hq', hq⟩
    -- the height crosses the middle on the graph
    have hcross : ∀ᶠ t' in 𝓝 t₀, (t', t) ∈ O ∧
        (t' ≠ t₀ → 0 < (t' - t₀) * (g (t', t) - z₀.1.1.2)) := by
      have hd : HasFDerivAt (fun x ↦ H (timesDirection x, t)) φ (toEuclid (2 + 1) e₀) := by
        refine HasFDerivAt.comp (g := fun x ↦ H (x, t)) _ ?_ timesDirection.hasFDerivAt
        rw [timesDirection_toEuclid]
        exact hH.hasFDerivAt (hsub _ _ he₀)
      have hc : ContinuousAt (fun t' ↦ sec (t', t)) t₀ :=
        ContinuousAt.comp (g := sec) (hsec.continuousAt (hO.mem_nhds ht₀))
          (continuous_id.prodMk continuous_const).continuousAt
      have hto : ∀ᶠ t' in 𝓝 t₀, (t', t) ∈ O :=
        ((continuous_id.prodMk continuous_const).continuousAt (x := t₀)).eventually
          (hO.mem_nhds ht₀)
      have hin : Tendsto (fun t' ↦ sec (t', t)) (𝓝 t₀) (𝓝[(v t).base.union] e₀) :=
        tendsto_nhdsWithin_iff.2 ⟨by
          have h := hc.tendsto
          rwa [show sec (t₀, t) = e₀ from hsec₀] at h, hto.mono fun t' h ↦ (hvals _ h).1⟩
      filter_upwards [hto, hin.eventually
        (eventually_mul_pos hv hz₀ hw φ.hasFDerivAt hd (mul_self_pos.2 hφ))] with t' ht' hmul
      refine ⟨ht', fun hne ↦ ?_⟩
      have hφt : φ (toEuclid (2 + 1) (sec (t', t))) = t' := (hvals _ ht').2
      have h := hmul fun h ↦ hne (hφt.symm.trans (by rw [h]))
      simp only [timesDirection_toEuclid] at h
      rwa [hφt, ← hval t e₀ z₀ hz₀] at h
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hnear
    obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hA hcross)
    rw [Real.closedBall_eq_Icc] at hball
    have hl : t₀ - δ ∈ Icc (t₀ - δ) (t₀ + δ) := left_mem_Icc.2 (by linarith)
    have hr : t₀ + δ ∈ Icc (t₀ - δ) (t₀ + δ) := right_mem_Icc.2 (by linarith)
    have hgl : g (t₀ - δ, t) < z₀.1.1.2 := by
      have h := (hball hl).2.2 (by linarith)
      nlinarith
    have hgr : z₀.1.1.2 < g (t₀ + δ, t) := by
      have h := (hball hr).2.2 (by linarith)
      nlinarith
    have hat : ∀ {u}, u ∈ Icc (t₀ - δ) (t₀ + δ) → ContinuousAt (fun τ ↦ g (u, τ)) t := fun hu ↦
      ContinuousAt.comp (g := g) (hg.continuousAt (hO.mem_nhds (hball hu).2.1))
        (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [hB, (hat hl).eventually_lt continuousAt_const hgl,
      continuousAt_const.eventually_lt (hat hr) hgr] with τ hτ hτl hτr
    have hin : ∀ u ∈ Icc (t₀ - δ) (t₀ + δ), ∃ hq : (u, τ) ∈ O, der (sx ⟨(u, τ), hq⟩) < 0 :=
      fun u hu ↦ hAB (mk_mem_prod (hball hu).1 hτ)
    obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc (by linarith : t₀ - δ ≤ t₀ + δ)
      (hg.comp (continuous_id.prodMk continuous_const).continuousOn fun u hu ↦ (hin u hu).1)
      ⟨hτl.le, hτr.le⟩
    obtain ⟨hq, hneg⟩ := hin u hu
    refine ⟨sx ⟨(u, τ), hq⟩, hneg.le, rfl, _, (hlabv (sx ⟨(u, τ), hq⟩)).1, ?_⟩
    rw [hval τ _ _ (hlabv (sx ⟨(u, τ), hq⟩)).1]
    change IsMiddle c (g (u, τ))
    rw [show g (u, τ) = z₀.1.1.2 from hgu]
    exact hm
  have hempty : Neg = ∅ := by
    refine (isClopen_iff.1 ⟨hclosed, hopen⟩).resolve_right fun h ↦ ?_
    obtain ⟨⟨⟨e, t⟩, het⟩, hdere, rfl, z, hz, hzm⟩ :=
      (h ▸ mem_univ (0 : I) : (0 : I) ∈ Neg)
    have hzl : lab ⟨(e, (0 : I)), het⟩ = z := Option.some_injective _ ((hlabv _).1.symm.trans hz)
    refine (h0 e z hz hzm _ (hup z).1).not_ge ?_
    have := hdere
    simp only [der, mem_ofPred_eq, hzl] at this
    exact this
  intro τ e z hz hm w hw
  have hx := hv.mem_union hz
  have hzl : lab ⟨(e, τ), hx⟩ = z := Option.some_injective _ ((hlabv _).1.symm.trans hz)
  obtain ⟨r, hr, rfl⟩ := (hup z).1.exists_pos_smul hw
  rw [map_smul, map_smul, smul_eq_mul]
  refine mul_pos hr (not_le.1 fun hle ↦ ?_)
  have : τ ∈ Neg := ⟨⟨(e, τ), hx⟩, by
    change der _ ≤ 0
    simp only [der]
    rw [hzl]
    exact hle, rfl, z, hz, hm⟩
  simp [hempty] at this

end HigherFusion.Bead

end
