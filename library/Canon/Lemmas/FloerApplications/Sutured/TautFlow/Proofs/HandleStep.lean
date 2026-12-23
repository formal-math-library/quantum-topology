/-
An embedding in the sphere passes back along a disc cut.
-/
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.Compress
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.ConnectedEdges
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.Joining

/-!
# Embeddings along a disc cut

If the cut side embeds in the three-sphere and its components have connected edges, the outside of
its image is connected.  So the axis of the handle is carried there, off the image, and the side,
compressed onto the cut side and the axis, embeds too.

## Main results

* `FarFloer.Sutured.TautFlow.EmbedsInSphereThree.of_cut`
-/

noncomputable section

open Set Metric Filter Function Topology
open Canon Canon.Chartwise
open scoped Manifold ContDiff

namespace FarFloer.Sutured.TautFlow

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Space as plane times line, the third axis being the line. -/
def axisCoord : E3 ≃L[ℝ] ℂ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (⟨x 0, x 1⟩, x 2)
      invFun := fun p => !₂[p.1.re, p.1.im, p.2]
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun p => by simp
      map_add' := fun x y => by simp [Prod.ext_iff, Complex.ext_iff]
      map_smul' := fun c x => by simp [Prod.ext_iff, Complex.ext_iff] }

theorem axisCoord_apply (x : E3) : axisCoord x = (⟨x 0, x 1⟩, x 2) := rfl

theorem axisCoord_axisPoint (t : ℝ) : axisCoord (axisPoint t) = ((0 : ℂ), t) := by
  simp [axisCoord_apply, axisPoint, Complex.ext_iff]

theorem axisPoint_apply_two (t : ℝ) : axisPoint t 2 = t := by simp [axisPoint]

variable {N : Type*} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [PreconnectedSpace N]
  {o : ManifoldOrientation (𝓡 3) N} {e : OpenPartialHomeomorph (ℂ × ℝ) N} {k h₁ : N → ℝ} {τ : ℝ}

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] [PreconnectedSpace N] in
/-- In the axis coordinates a meridian chart and its inverse are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_axisCoord_chart (he : IsMeridianChart k e) {u : E3}
    (hu : axisCoord u ∈ e.source) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (e ∘ axisCoord) u ∧
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (axisCoord.symm ∘ e.symm) (e (axisCoord u)) := by
  let P : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (ℂ × ℝ) N ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := he.contMDiffOn
      contMDiffOn_invFun := he.contMDiffOn_symm }
  exact ⟨((axisCoord.toDiffeomorph).isLocalDiffeomorph u).comp (g := e)
      (hg := ⟨P, hu, fun _ _ => rfl⟩),
    (show IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm (e (axisCoord u)) from
      ⟨P.symm, e.map_source hu, fun _ _ => rfl⟩).comp (g := axisCoord.symm)
      (hg := axisCoord.symm.toDiffeomorph.isLocalDiffeomorph _)⟩

/-- The side embeds when the cut side does and the chart preserves the orientation on the axis. -/
private theorem of_cut_of_preserves (H : EmbedsInSphereThree o {x | 0 ≤ h₁ x})
    (hE : HasConnectedEdges h₁) (hc : IsHandleCut k e τ h₁) (he : IsMeridianChart k e)
    (hk : IsCompactSide k)
    (hqo : ∀ t, |t| ≤ τ → PreservesOrientationAt (standardOrientation 3) o (e ∘ axisCoord)
      (axisPoint t)) : EmbedsInSphereThree o {x | 0 ≤ k x} := by
  classical
  obtain ⟨o', F, U, hU, hsub, hinj, hd⟩ := H
  have hτ := hc.pos
  have hh₁ : IsCompactSide h₁ := hc.isCompactSide he hk
  set X₁ := {x | 0 ≤ h₁ x}
  set q : E3 → N := e ∘ axisCoord
  set Dq : Set E3 := axisCoord ⁻¹' e.source
  have hDq : IsOpen Dq := e.open_source.preimage axisCoord.continuous
  have hq : ∀ u ∈ Dq, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ q u := fun u hu =>
    (isLocalDiffeomorphAt_axisCoord_chart he hu).1
  have hqc : ContinuousOn q Dq := fun u hu =>
    (hq u hu).contMDiffAt.continuousAt.continuousWithinAt
  have hqinj : InjOn q Dq := fun u hu v hv huv => axisCoord.injective (e.injOn hu hv huv)
  have hqmap : ∀ u ∈ Dq, map q (𝓝 u) = 𝓝 (q u) := fun u hu => by
    show map (e ∘ axisCoord) (𝓝 u) = _
    rw [← map_map, show map axisCoord (𝓝 u) = 𝓝 (axisCoord u) from
      axisCoord.toHomeomorph.map_nhds_eq u]
    exact e.map_nhds_eq hu
  set θ := handleHeight τ 0
  obtain ⟨hθ0, hθ1⟩ : 0 < θ ∧ θ ≤ τ := handleHeight_mem hτ (by simp)
  have haxis : ∀ t, |t| ≤ τ → axisPoint t ∈ Dq := fun t ht => by
    show axisCoord (axisPoint t) ∈ e.source
    rw [axisCoord_axisPoint]
    exact closedBall_prod_subset_source hc ⟨mem_closedBall_self zero_le_one, abs_le.1 ht⟩
  have hside : ∀ t, |t| ≤ τ → (0 ≤ h₁ (q (axisPoint t)) ↔ θ ≤ |t|) := fun t ht => by
    show 0 ≤ h₁ (e (axisCoord (axisPoint t))) ↔ _
    have := haxis t ht
    rw [axisCoord_axisPoint]
    exact nonneg_cut_iff_height hc (by simpa [Dq, axisCoord_axisPoint] using this) (by simp)
  -- the ends of the arc lie just off the cut side
  set D := Dq ∩ q ⁻¹' U
  have hD : IsOpen D := hqc.isOpen_inter_preimage hDq hU
  obtain ⟨δ, hδ, hδθ, hnear⟩ : ∃ δ > 0, δ < θ ∧ ∀ t, |(|t| - θ)| ≤ δ → axisPoint t ∈ D := by
    have hmem : ∀ t, |t| = θ → axisPoint ⁻¹' D ∈ 𝓝 t := fun t ht =>
      (hD.preimage contDiff_axisPoint.continuous).mem_nhds
        ⟨haxis t (ht.trans_le hθ1), hsub ((hside t (ht.trans_le hθ1)).2 ht.ge)⟩
    obtain ⟨ρ₁, hρ₁, h1⟩ := nhds_basis_closedBall.mem_iff.1 (hmem θ (abs_of_pos hθ0))
    obtain ⟨ρ₂, hρ₂, h2⟩ :=
      nhds_basis_closedBall.mem_iff.1 (hmem (-θ) (by rw [abs_neg, abs_of_pos hθ0]))
    refine ⟨min (min ρ₁ ρ₂) (θ / 2), lt_min (lt_min hρ₁ hρ₂) (half_pos hθ0),
      (min_le_right _ _).trans_lt (half_lt_self hθ0), fun t ht => ?_⟩
    rcases le_total 0 t with h | h
    · refine h1 (mem_closedBall.2 ?_)
      rw [abs_of_nonneg h] at ht
      rw [Real.dist_eq]
      exact ht.trans ((min_le_left _ _).trans (min_le_left _ _))
    · refine h2 (mem_closedBall.2 ?_)
      rw [abs_of_nonpos h, ← abs_neg, neg_sub, sub_neg_eq_add, add_comm] at ht
      rw [Real.dist_eq, sub_neg_eq_add]
      exact ht.trans ((min_le_left _ _).trans (min_le_right _ _))
  set a := θ - δ
  have ha0 : 0 < a := sub_pos.2 hδθ
  have haθ : a < θ := sub_lt_self θ hδ
  have hseg : ∀ t, a ≤ |t| → |t| ≤ θ → axisPoint t ∈ D := fun t h1 h2 =>
    hnear t (abs_le.2 ⟨by linarith, by linarith⟩)
  have hGd : ∀ u ∈ D, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (F ∘ q) u := fun u hu =>
    (hq u hu.1).comp (g := F) (hg := (hd _ hu.2).1)
  have hGi : InjOn (F ∘ q) D := fun u hu v hv h => hqinj hu.1 hv.1 (hinj hu.2 hv.2 h)
  set O := (F '' X₁)ᶜ
  have hFc : ContinuousOn F U := fun x hx =>
    (hd x hx).1.contMDiffAt.continuousAt.continuousWithinAt
  have hO : IsOpen O :=
    (hh₁.isCompact.image_of_continuousOn (hFc.mono hsub)).isClosed.isOpen_compl
  have hOc : IsPreconnected O :=
    hE.isPreconnected_compl_image hh₁ hU hsub hinj fun x hx => (hd x hx).1
  have hends : ∀ t, |t| = a → F (q (axisPoint t)) ∈ O := fun t ht ⟨x, hx, hxe⟩ => by
    have hm := hseg t ht.ge (ht.trans_le haθ.le)
    obtain rfl := hinj (hsub hx) hm.2 hxe
    exact absurd ((hside t (by linarith)).1 hx) (by linarith)
  have hGo : ∀ t, |t| = a →
      PreservesOrientationAt (standardOrientation 3) o' (F ∘ q) (axisPoint t) := fun t ht => by
    have hm := hseg t ht.ge (ht.trans_le haθ.le)
    exact (hd _ hm.2).2.comp (hqo t (by linarith))
      ((hd _ hm.2).1.contMDiffAt.mdifferentiableAt (by simp))
      ((hq _ hm.1).contMDiffAt.mdifferentiableAt (by simp))
  obtain ⟨J, hJ, hJi, hJO, hJo, hJag, hJne⟩ :=
    exists_joining_arc hO hOc hD hGd hGi ha0 haθ.le hseg hends hGo
  -- the arc replaces the map on a thin tube round the middle of the axis
  set D₀ := Dq ∩ q ⁻¹' X₁ᶜ
  have hD₀ : IsOpen D₀ := hqc.isOpen_inter_preimage hDq hh₁.isCompact.isClosed.isOpen_compl
  have hmid : ∀ t, |t| ≤ a → axisPoint t ∈ D₀ := fun t ht =>
    ⟨haxis t (by linarith), fun hx => by linarith [(hside t (by linarith)).1 hx]⟩
  obtain ⟨C₀, hC₀, hMC, hCD⟩ := exists_compact_between
    ((isCompact_Icc (a := -a) (b := a)).image contDiff_axisPoint.continuous) hD₀
    (image_subset_iff.2 fun t ht => hmid t (abs_le.2 ht))
  set T := C₀ ∩ {u : E3 | |u 2| ≤ a}
  have hT : IsCompact T := hC₀.inter_right (isClosed_le
    ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).continuous.abs) continuous_const)
  have hTD : T ⊆ Dq := fun u hu => (hCD hu.1).1
  have hqT : IsClosed (q '' T) := (hT.image_of_continuousOn (hqc.mono hTD)).isClosed
  set F' : N → SphereThree :=
    fun x => if x ∈ q '' T then J (axisCoord.symm (e.symm x)) else F x
  have hinv : ∀ u ∈ Dq, axisCoord.symm (e.symm (q u)) = u := fun u hu => by
    show axisCoord.symm (e.symm (e (axisCoord u))) = u
    rw [e.left_inv hu, axisCoord.symm_apply_apply]
  have hoffT : ∀ x, x ∉ q '' T → F' =ᶠ[𝓝 x] F := fun x hx =>
    eventually_of_mem (hqT.isOpen_compl.mem_nhds hx) fun y hy => if_neg hy
  have hinT : ∀ t, |t| ≤ a → q (axisPoint t) ∈ q '' T := fun t ht =>
    mem_image_of_mem q ⟨interior_subset (hMC (mem_image_of_mem _ (abs_le.1 ht))), by
      rw [mem_ofPred_eq, axisPoint_apply_two]; exact ht⟩
  have hX₁T : ∀ x ∈ X₁, x ∉ q '' T := fun x hx ⟨u, hu, hux⟩ => (hCD hu.1).2 (hux ▸ hx : q u ∈ X₁)
  have hstub : ∀ t, a < |t| → |t| ≤ θ → q (axisPoint t) ∉ q '' T := fun t h1 h2 ⟨u, hu, hue⟩ => by
    have h2a : |u 2| ≤ a := hu.2
    rw [hqinj (hTD hu) (haxis t (h2.trans hθ1)) hue, axisPoint_apply_two] at h2a
    linarith
  have hend : ∀ t, |t| = a → F' =ᶠ[𝓝 (q (axisPoint t))] F := fun t ht => by
    have hu := haxis t (by linarith)
    rw [← hqmap _ hu]
    refine eventually_map.2 ?_
    filter_upwards [hJag t ht, hDq.mem_nhds hu] with u hJu huD
    by_cases h : q u ∈ q '' T
    · simp only [F', if_pos h, hinv u huD]
      exact hJu
    · exact if_neg h
  set A := q '' (axisPoint '' Icc (-θ) θ)
  have hcls : ∀ x ∈ X₁ ∪ A, (x ∈ U ∧ F' =ᶠ[𝓝 x] F ∧
      (x ∈ X₁ ∨ ∃ t, x = q (axisPoint t) ∧ a < |t| ∧ |t| ≤ θ)) ∨
      ∃ t, x = q (axisPoint t) ∧ |t| ≤ a := by
    rintro x (hx | ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
    · exact .inl ⟨hsub hx, hoffT x (hX₁T x hx), .inl hx⟩
    rcases le_or_gt |t| a with h | h
    · exact .inr ⟨t, rfl, h⟩
    · exact .inl ⟨(hseg t h.le (abs_le.2 ht)).2, hoffT _ (hstub t h (abs_le.2 ht)),
        .inr ⟨t, rfl, h, abs_le.2 ht⟩⟩
  have hF'mid : ∀ t, |t| ≤ a → F' (q (axisPoint t)) = J (axisPoint t) := fun t ht => by
    simp only [F', if_pos (hinT t ht), hinv _ (haxis t (by linarith))]
  have hAc : IsCompact A := ((isCompact_Icc.image contDiff_axisPoint.continuous)
    ).image_of_continuousOn (hqc.mono (image_subset_iff.2 fun t ht =>
      haxis t ((abs_le.2 ht).trans hθ1)))
  have hinjK : InjOn F' (X₁ ∪ A) := fun x hx y hy hxy => by
    have hmix : ∀ x, (x ∈ U ∧ F' =ᶠ[𝓝 x] F ∧
        (x ∈ X₁ ∨ ∃ t, x = q (axisPoint t) ∧ a < |t| ∧ |t| ≤ θ)) → ∀ s, |s| ≤ a →
        F' x ≠ J (axisPoint s) := by
      rintro x ⟨-, heq, hx⟩ s hs h
      rw [heq.self_of_nhds] at h
      rcases hx with hx | ⟨t, rfl, ht1, ht2⟩
      · exact hJO ⟨_, rfl⟩ ⟨x, hx, h⟩
      · exact hJne s t hs ht1 ht2 h.symm
    rcases hcls x hx with hxo | ⟨t, rfl, ht⟩ <;> rcases hcls y hy with hyo | ⟨s, rfl, hs⟩
    · rw [hxo.2.1.self_of_nhds, hyo.2.1.self_of_nhds] at hxy
      exact hinj hxo.1 hyo.1 hxy
    · exact absurd (hxy.trans (hF'mid s hs)) (hmix x hxo s hs)
    · exact absurd (hxy.symm.trans (hF'mid t ht)) (hmix y hyo t ht)
    · rw [hF'mid t ht, hF'mid s hs] at hxy
      rw [hJi hxy]
  have hdK : ∀ x ∈ X₁ ∪ A, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F' x ∧
      PreservesOrientationAt o o' F' x := fun x hx => by
    rcases hcls x hx with ⟨hxU, heq, -⟩ | ⟨t, rfl, ht⟩
    · exact ⟨IsLocalDiffeomorphAt.congr_of_eventuallyEq (hd x hxU).1 heq,
        (hd x hxU).2.congr heq⟩
    rcases ht.lt_or_eq with ht | ht
    swap
    · have hm := hseg t ht.ge (ht.trans_le haθ.le)
      exact ⟨IsLocalDiffeomorphAt.congr_of_eventuallyEq (hd _ hm.2).1 (hend t ht),
        (hd _ hm.2).2.congr (hend t ht)⟩
    have hu := haxis t (by linarith)
    have hTn : T ∈ 𝓝 (axisPoint t) := inter_mem
      (mem_interior_iff_mem_nhds.1 (hMC (mem_image_of_mem _ (abs_le.1 ht.le))))
      (((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).continuous.abs.continuousAt
        (x := axisPoint t)).preimage_mem_nhds (Iic_mem_nhds (show |axisPoint t 2| < a by
          rwa [axisPoint_apply_two])))
    have heq : F' =ᶠ[𝓝 (q (axisPoint t))] J ∘ (axisCoord.symm ∘ e.symm) :=
      eventually_of_mem (hqmap _ hu ▸ image_mem_map hTn) fun y hy => if_pos hy
    have hsymm := (isLocalDiffeomorphAt_axisCoord_chart he hu).2
    have hd' : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F' (q (axisPoint t)) :=
      IsLocalDiffeomorphAt.congr_of_eventuallyEq (hsymm.comp (g := J) (hg := hJ _)) heq
    refine ⟨hd', (hqo t (by linarith)).of_comp_right ?_
      (hd'.contMDiffAt.mdifferentiableAt (by simp))
      ((hq _ hu).contMDiffAt.mdifferentiableAt (by simp))⟩
    refine (hJo _).congr ?_
    filter_upwards [hTn] with u hu'
    show F' (q u) = J u
    simp only [F', if_pos (mem_image_of_mem q hu'), hinv u (hTD hu')]
  obtain ⟨o'', F'', U', hU', hKU', hF'', hd''⟩ := embedsInSphereThree_of_forall
    (hh₁.isCompact.union hAc) hinjK (fun x hx => (hdK x hx).1) fun x hx => (hdK x hx).2
  -- the side is compressed into the new neighbourhood
  obtain ⟨r, hr, hrU⟩ : ∃ r > 0, e '' (closedBall (0 : ℂ) r ×ˢ Icc (-τ) τ) ⊆ U' := by
    have hopen : IsOpen (e.source ∩ e ⁻¹' U') :=
      e.continuousOn.isOpen_inter_preimage e.open_source hU'
    have hax : ({(0 : ℂ)} : Set ℂ) ×ˢ Icc (-τ) τ ⊆ e.source ∩ e ⁻¹' U' := by
      rintro ⟨w, t⟩ ⟨rfl, ht⟩
      have ht' := abs_le.2 ht
      have hm : q (axisPoint t) = e ((0 : ℂ), t) := congrArg e (axisCoord_axisPoint t)
      refine ⟨closedBall_prod_subset_source hc ⟨mem_closedBall_self zero_le_one, ht⟩, ?_⟩
      show e ((0 : ℂ), t) ∈ U'
      rw [← hm]
      rcases le_or_gt θ |t| with h | h
      · exact hKU' (.inl ((hside t ht').2 h))
      · exact hKU' (.inr (mem_image_of_mem q (mem_image_of_mem _ (abs_le.1 h.le))))
    obtain ⟨ρ, hρ, hρs⟩ :=
      (isCompact_singleton.prod isCompact_Icc).exists_thickening_subset_open hopen hax
    refine ⟨ρ / 2, half_pos hρ, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    refine (hρs (mem_thickening_iff.2 ⟨((0 : ℂ), p.2), ⟨rfl, hp.2⟩, ?_⟩)).2
    rw [Prod.dist_eq, dist_self, dist_zero_right]
    exact max_lt ((mem_closedBall_zero_iff.1 hp.1).trans_lt (half_lt_self hρ)) hρ
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_compress hc he hr
  exact EmbedsInSphereThree.comap ⟨o'', F'', U', hU', subset_rfl, hF'', hd''⟩ Φ fun x hx =>
    (hΦ x hx).elim (fun h => hKU' (.inl h)) fun h => hrU h

/-- If the cut side, with connected edges in its components, embeds in the three-sphere, so does
the side. -/
theorem EmbedsInSphereThree.of_cut (H : EmbedsInSphereThree o {x | 0 ≤ h₁ x})
    (hE : HasConnectedEdges h₁) (hc : IsHandleCut k e τ h₁) (he : IsMeridianChart k e)
    (hk : IsCompactSide k) : EmbedsInSphereThree o {x | 0 ≤ k x} := by
  set S := axisPoint '' Icc (-τ) τ
  have hS : IsPreconnected S :=
    isPreconnected_Icc.image _ contDiff_axisPoint.continuous.continuousOn
  have hd : ∀ u ∈ S, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (e ∘ axisCoord) u := by
    rintro _ ⟨t, ht, rfl⟩
    exact (isLocalDiffeomorphAt_axisCoord_chart he (by
      rw [axisCoord_axisPoint]
      exact closedBall_prod_subset_source hc ⟨mem_closedBall_self zero_le_one, ht⟩)).1
  have h0 : axisPoint 0 ∈ S := mem_image_of_mem _ ⟨by linarith [hc.pos], hc.pos.le⟩
  have hall : ∀ o₁ : ManifoldOrientation (𝓡 3) N,
      PreservesOrientationAt (standardOrientation 3) o₁ (e ∘ axisCoord) (axisPoint 0) →
      ∀ t, |t| ≤ τ →
        PreservesOrientationAt (standardOrientation 3) o₁ (e ∘ axisCoord) (axisPoint t) :=
    fun o₁ h t ht => PreservesOrientationAt.of_isPreconnected (f := e ∘ axisCoord) hS
      (fun y hy => (hd y hy).contMDiffAt.of_le (by simp))
      (fun y hy => bijective_differential (hd y hy) (by simp)) h0 h
      (mem_image_of_mem _ (abs_le.1 ht))
  rcases preservesOrientationAt_or_neg (o := standardOrientation 3) (o' := o)
      (bijective_differential (hd _ h0) (by simp)) with hp | hp
  · exact of_cut_of_preserves H hE hc he hk (hall o hp)
  · have := (of_cut_of_preserves H.neg hE hc he hk (hall (-o) hp)).neg
    rwa [neg_neg] at this

end FarFloer.Sutured.TautFlow

end
