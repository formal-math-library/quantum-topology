import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.AxisBox
import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.Setting

/-!
# The stage along the first axis

At a critical point the first level of the flag is in position exactly when the derivatives along
the first variable and the label on it form a good jet.  A change in a box makes this so on a
smaller box, so finitely many of them make it so near the critical points over a compact set of
parameters.  The changes are made so small that no critical point appears on a compact set away
from these boxes, and so the stage along the first axis holds in every dimension.

## Main definitions

* `CobordismGeneral.FramedFunctions.Euclidean.IsFirstValidAt`: validity along the first variable.
* `CobordismGeneral.FramedFunctions.Euclidean.axisChart`: the first variable split off, at a
  centre.

## Main results

* `CobordismGeneral.FramedFunctions.Euclidean.isPositionedAt_one_iff`: the first level.
* `CobordismGeneral.FramedFunctions.Euclidean.exists_firstValid`: validity on a compact set.
* `CobordismGeneral.FramedFunctions.Euclidean.axisStage`: the stage.
-/

open Set Filter Metric Canon.Bordism
open CobordismLow.DimensionTwo (IsGoodJet isOpen_setOf_isGoodJet)
open scoped Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions.Euclidean

variable {n l : ℕ} {f : Point (n + 1) l → ℝ} {ω : Label (n + 1) l} {U : Set (Point (n + 1) l)}
  {q : Point (n + 1) l}

/-- The derivative along the first variable. -/
def firstDeriv (f : Point (n + 1) l → ℝ) (q : Point (n + 1) l) : ℝ :=
  fibreDeriv f q (Pi.single 0 1)

/-- The derivatives along the first variable and the label on it form a good jet. -/
def IsFirstValidAt (f : Point (n + 1) l → ℝ) (ω : Label (n + 1) l) (q : Point (n + 1) l) : Prop :=
  IsGoodJet (firstDeriv f q) (firstDeriv (firstDeriv f) q)
    (firstDeriv (firstDeriv (firstDeriv f)) q) (ω q (Pi.single 0 1))

/-- The derivative along the first variable of a smooth family is smooth. -/
theorem isSmoothAlongFibres_firstDeriv (hU : IsOpen U) (hf : IsSmoothAlongFibres f U) :
    IsSmoothAlongFibres (firstDeriv f) U :=
  (hf.fibreDeriv hU).comp_left (ContinuousLinearMap.apply ℝ ℝ (Pi.single 0 1 : Fin (n + 1) → ℝ))

/-- Validity along the first variable is open. -/
theorem isOpen_setOf_isFirstValidAt (hU : IsOpen U) (hf : IsSmoothAlongFibres f U)
    (hω : ContinuousOn ω U) : IsOpen {q | q ∈ U ∧ IsFirstValidAt f ω q} := by
  have h₁ := isSmoothAlongFibres_firstDeriv hU hf
  have h₂ := isSmoothAlongFibres_firstDeriv hU h₁
  exact (h₁.continuousOn.prodMk (h₂.continuousOn.prodMk
    ((isSmoothAlongFibres_firstDeriv hU h₂).continuousOn.prodMk
      (hω.clm_apply continuousOn_const)))).isOpen_inter_preimage hU isOpen_setOf_isGoodJet

set_option maxSynthPendingDepth 3 in
/-- **The first level.** At a critical point the first level is in position exactly when the
family is valid along the first variable. -/
theorem isPositionedAt_one_iff (hU : IsOpen U) (hf : IsSmoothAlongFibres f U) (hq : q ∈ U)
    (hcrit : fibreDeriv f q = 0) : IsPositionedAt f ω 1 q ↔ IsFirstValidAt f ω q := by
  let e : Fin (n + 1) → ℝ := Pi.single 0 1
  have h₂ : EqOn (firstDeriv (firstDeriv f)) (fun q ↦ fibreDeriv (fibreDeriv f) q e e) U :=
    fun p hp ↦ DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp p.1
      ((hf.fibreDeriv hU).hasFDerivAt hp)).fderiv e
  have h₃ : firstDeriv (firstDeriv (firstDeriv f)) q =
      fibreDeriv (fibreDeriv (fibreDeriv f)) q e e e :=
    (DFunLike.congr_fun (eventuallyEq_slice_of_eqOn hU h₂ hq).fderiv_eq e).trans
      (DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ ℝ e).comp
        (ContinuousLinearMap.apply ℝ ((Fin (n + 1) → ℝ) →L[ℝ] ℝ) e)).hasFDerivAt.comp q.1
          (((hf.fibreDeriv hU).fibreDeriv hU).hasFDerivAt hq)).fderiv e)
  rw [isPositionedAt_one_iff_isGoodJet, IsFirstValidAt, h₂ hq, h₃,
    show firstDeriv f q = 0 by simp [firstDeriv, hcrit]]

/-- The first variable split off, at a centre. -/
def axisChart (l : ℕ) (x₀ : Fin (n + 1) → ℝ) :
    ((ℝ × (Fin n → ℝ)) × stdSimplex ℝ (Fin (l + 1))) ≃ₜ Point (n + 1) l :=
  ((Fin.consEquivL ℝ (fun _ : Fin (n + 1) ↦ ℝ)).toHomeomorph.trans
    (Homeomorph.addRight x₀)).prodCongr (.refl _)

/-- The derivative along the axis in a chart is the derivative along the first variable. -/
theorem axisDeriv_comp_axisChart (x₀ : Fin (n + 1) → ℝ) (f : Point (n + 1) l → ℝ) :
    axisDeriv (fun p ↦ f (axisChart l x₀ p)) = fun p ↦ firstDeriv f (axisChart l x₀ p) := by
  funext p
  let L := Fin.consEquivL ℝ (fun _ : Fin (n + 1) ↦ ℝ)
  change fderiv ℝ ((fun x ↦ f (x + x₀, p.2)) ∘ L) p.1 (1, 0) = _
  rw [L.comp_right_fderiv, fderiv_comp_add_right (f := fun x ↦ f (x, p.2))]
  change fderiv ℝ _ _ (L (1, 0)) = _
  rw [show L (1, 0) = Pi.single 0 1 by
    funext i
    cases i using Fin.cases <;> simp [L]]
  rfl

/-- Validity along the axis in a chart is validity along the first variable. -/
theorem isAxisValid_comp_axisChart (x₀ : Fin (n + 1) → ℝ) (f : Point (n + 1) l → ℝ)
    (ω : Label (n + 1) l) (p : (ℝ × (Fin n → ℝ)) × stdSimplex ℝ (Fin (l + 1))) :
    IsAxisValid (fun p ↦ f (axisChart l x₀ p)) (fun p ↦ ω (axisChart l x₀ p) (Pi.single 0 1)) p ↔
      IsFirstValidAt f ω (axisChart l x₀ p) := by
  simp only [IsAxisValid, IsFirstValidAt, axisDeriv_comp_axisChart]

/-- **Validity near a point.** Each point of an open set has a compact neighbourhood on which
any smooth family gets valid along the first variable by a small change in the open set, keeping
a compact set of valid points. -/
theorem exists_firstValid_nhds (hU : IsOpen U) {U' : Set (Point (n + 1) l)} (hU' : IsOpen U')
    (hU'U : U' ⊆ U) {O : Set (stdSimplex ℝ (Fin (l + 1)))} (hO : IsOpen O)
    {x : Point (n + 1) l} (hx : x ∈ U') (hxO : x.2 ∈ O) :
    ∃ t ∈ 𝓝 x, IsCompact t ∧ t ⊆ U ∧ ∀ (f : Point (n + 1) l → ℝ) (ω : Label (n + 1) l),
      IsSmoothAlongFibres f U → ContinuousOn ω U → ∀ V : Set (Point (n + 1) l), IsCompact V →
      V ⊆ U → (∀ q ∈ V, IsFirstValidAt f ω q) → ∀ ε > 0,
      ∃ (h : Point (n + 1) l → ℝ) (dω : Label (n + 1) l), IsSmallChange U' O h dω ε ∧
        ∀ q ∈ V ∪ t, IsFirstValidAt (f + h) (ω + dω) q := by
  let χ := axisChart l x.1
  let W := χ ⁻¹' (U' ∩ Prod.snd ⁻¹' O)
  have hχ : χ (0, x.2) = x := Prod.ext (by
    change Fin.consEquivL ℝ (fun _ : Fin (n + 1) ↦ ℝ) 0 + x.1 = x.1
    rw [map_zero, zero_add]) rfl
  obtain ⟨A, B, hA, hB, hxA, hxB, hAB⟩ := isOpen_prod_iff.1
    ((hU'.inter (hO.preimage continuous_snd)).preimage χ.continuous) 0 x.2
      (show (0, x.2) ∈ W by simpa [W, hχ] using And.intro hx hxO)
  obtain ⟨δ, hδ, hδA⟩ := Metric.isOpen_iff.1 hA 0 hxA
  obtain ⟨η, hη, hηB⟩ := Metric.isOpen_iff.1 hB x.2 hxB
  have hbox : closedBall (0 : ℝ × (Fin n → ℝ)) (δ / 2) ×ˢ B ⊆ W :=
    (Set.prod_mono ((closedBall_subset_ball (by linarith)).trans hδA) le_rfl).trans hAB
  have hP₁ : closedBall x.2 (η / 2) ⊆ B := (closedBall_subset_ball (by linarith)).trans hηB
  have hK₀ : closedBall x.2 (η / 4) ⊆ interior (closedBall x.2 (η / 2)) :=
    (closedBall_subset_ball (by linarith)).trans
      (interior_maximal ball_subset_closedBall isOpen_ball)
  let c : Set ((ℝ × (Fin n → ℝ)) × stdSimplex ℝ (Fin (l + 1))) :=
    closedBall 0 (δ / 8) ×ˢ closedBall x.2 (η / 4)
  have hc : c ⊆ W := (Set.prod_mono (closedBall_subset_closedBall (by linarith))
    ((hK₀.trans interior_subset).trans hP₁)).trans hbox
  refine ⟨χ '' c, ?_, ((isCompact_closedBall _ _).prod isClosed_closedBall.isCompact).image
    χ.continuous, (image_subset_iff.2 fun p hp ↦ hU'U (hc hp).1),
    fun f ω hf hω V hV hVU hv ε hε ↦ ?_⟩
  · rw [show 𝓝 x = 𝓝 (χ (0, x.2)) from congrArg 𝓝 hχ.symm]
    exact χ.isOpenMap.image_mem_nhds
      (prod_mem_nhds (closedBall_mem_nhds _ (by linarith)) (closedBall_mem_nhds _ (by linarith)))
  let L := Fin.consEquivL ℝ (fun _ : Fin (n + 1) ↦ ℝ)
  have hχU : IsOpen (χ ⁻¹' U) := hU.preimage χ.continuous
  have hfχ : IsSmoothAlongFibres (fun p ↦ f (χ p)) (χ ⁻¹' U) :=
    IsSmoothAlongFibres.comp (f := fun p ↦ L p.1 + x.1) hf
      (IsSmoothAlongFibres.of_contDiff (L.contDiff.add contDiff_const)) hχU hU fun _ hp ↦ hp
  obtain ⟨h', dg, Z, hh', hdg, hZ, hZW, hoff, hsmall, hval⟩ := exists_axisBox hχU hfχ
    (g := fun p ↦ ω (χ p) (Pi.single 0 1))
    ((hω.clm_apply continuousOn_const).comp χ.continuous.continuousOn fun _ hp ↦ hp)
    (χ.isCompact_preimage.2 hV) (preimage_mono hVU)
    (fun p hp ↦ (isAxisValid_comp_axisChart x.1 f ω p).2 (hv _ hp))
    (r := δ / 8) (R := δ / 4) (R' := δ / 2) (by linarith) (by linarith) (by linarith)
    hB isClosed_closedBall.isCompact hP₁ isClosed_closedBall.isCompact hK₀
    (hbox.trans fun p hp ↦ hU'U hp.1)
    (ε := ε / (‖(L.symm : (Fin (n + 1) → ℝ) →L[ℝ] ℝ × (Fin n → ℝ))‖ + 1)) (by positivity)
  have hε' : ε / (‖(L.symm : (Fin (n + 1) → ℝ) →L[ℝ] ℝ × (Fin n → ℝ))‖ + 1) ≤ ε :=
    div_le_self hε.le (le_add_of_nonneg_left (norm_nonneg _))
  have hsymm : ∀ q, χ.symm q = (L.symm (q.1 - x.1), q.2) := fun q ↦ by
    rw [Homeomorph.symm_apply_eq]
    exact Prod.ext (by change q.1 = L (L.symm (q.1 - x.1)) + x.1; simp) rfl
  have hd : ∀ q, fibreDeriv (fun q ↦ h' (χ.symm q)) q =
      (fibreDeriv h' (χ.symm q)).comp (L.symm : (Fin (n + 1) → ℝ) →L[ℝ] ℝ × (Fin n → ℝ)) :=
    fun q ↦ by
      simp only [hsymm, Canon.Bordism.fibreDeriv, sub_eq_add_neg]
      change fderiv ℝ (fun e ↦ ((fun y ↦ h' (y, q.2)) ∘ L.symm) (e + -x.1)) q.1 = _
      rw [fderiv_comp_add_right, L.symm.comp_right_fderiv]
  refine ⟨fun q ↦ h' (χ.symm q), fun q ↦ dg (χ.symm q) • ContinuousLinearMap.proj 0,
    ⟨?_, ?_, ⟨χ '' Z, hZ.image χ.continuous, ?_, fun q hq ↦ ?_⟩, fun q ↦ ⟨?_, ?_⟩⟩, ?_⟩
  · simp only [hsymm]
    exact IsSmoothAlongFibres.comp (f := fun q : Point (n + 1) l ↦ L.symm (q.1 - x.1)) hh'
      (IsSmoothAlongFibres.of_contDiff (L.symm.contDiff.comp (contDiff_id.sub contDiff_const)))
      isOpen_univ isOpen_univ fun _ _ ↦ trivial
  · exact (hdg.comp χ.symm.continuous).smul continuous_const
  · exact image_subset_iff.2 fun p hp ↦ hbox (hZW hp)
  · obtain ⟨e₁, e₂⟩ := hoff _ fun h ↦ hq ⟨_, h, χ.apply_symm_apply q⟩
    simp [e₁, e₂]
  · exact (hsmall _).1.trans hε'
  · rw [hd]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hsmall _).2 le_rfl (norm_nonneg _) (by positivity)).trans ?_)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le
  · intro q hq
    obtain ⟨p, rfl⟩ := χ.surjective q
    refine (isAxisValid_comp_axisChart x.1 _ _ p).1 ?_
    convert hval p (hq.imp id fun h ↦ (χ.injective.mem_set_image).1 h) using 1
    · funext p
      simp [χ]
    · funext p
      simp [χ]

/-- **Validity on a compact set.** A family gets valid along the first variable on a compact set
by a small change in an open set around it, keeping a compact set of valid points. -/
theorem exists_firstValid (hU : IsOpen U) {U' : Set (Point (n + 1) l)} (hU' : IsOpen U')
    (hU'U : U' ⊆ U) {O : Set (stdSimplex ℝ (Fin (l + 1)))} (hO : IsOpen O)
    {N : Set (Point (n + 1) l)} (hN : IsCompact N) (hNU : N ⊆ U' ∩ Prod.snd ⁻¹' O)
    (hf : IsSmoothAlongFibres f U) (hω : ContinuousOn ω U) {V : Set (Point (n + 1) l)}
    (hV : IsCompact V) (hVU : V ⊆ U) (hv : ∀ q ∈ V, IsFirstValidAt f ω q) {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : Point (n + 1) l → ℝ) (dω : Label (n + 1) l), IsSmallChange U' O h dω ε ∧
      ∀ q ∈ V ∪ N, IsFirstValidAt (f + h) (ω + dω) q := by
  suffices H : ∀ (f : Point (n + 1) l → ℝ) (ω : Label (n + 1) l), IsSmoothAlongFibres f U →
      ContinuousOn ω U → ∀ V : Set (Point (n + 1) l), IsCompact V → V ⊆ U →
      (∀ q ∈ V, IsFirstValidAt f ω q) → ∀ ε > 0,
      ∃ (h : Point (n + 1) l → ℝ) (dω : Label (n + 1) l), IsSmallChange U' O h dω ε ∧
        ∃ V' : Set (Point (n + 1) l), IsCompact V' ∧ V' ⊆ U ∧ V ∪ N ⊆ V' ∧
          ∀ q ∈ V', IsFirstValidAt (f + h) (ω + dω) q by
    obtain ⟨h, dω, hc, V', -, -, hVV', hval⟩ := H f ω hf hω V hV hVU hv ε hε
    exact ⟨h, dω, hc, fun q hq ↦ hval q (hVV' hq)⟩
  clear hf hω hV hVU hv hε
  refine hN.induction_on (fun f ω _ _ V hV hVU hv ε hε ↦
      ⟨0, 0, .zero hε.le, V, hV, hVU, by simp, by simpa using hv⟩)
    (fun S₁ S₂ h₁₂ h₂ ↦ ?_) (fun S₁ S₂ h₁ h₂ ↦ ?_) fun x hx ↦ ?_
  · intro f ω hf hω V hV hVU hv ε hε
    obtain ⟨h, dω, hc, V', hV', hV'U, hsub, hval⟩ := h₂ f ω hf hω V hV hVU hv ε hε
    exact ⟨h, dω, hc, V', hV', hV'U, (union_subset_union_right _ h₁₂).trans hsub, hval⟩
  · intro f ω hf hω V hV hVU hv ε hε
    obtain ⟨h, dω, hc, V', hV', hV'U, hsub, hval⟩ := h₁ f ω hf hω V hV hVU hv _ (half_pos hε)
    obtain ⟨h', dω', hc', V'', hV'', hV''U, hsub', hval'⟩ := h₂ (f + h) (ω + dω)
      (hf.add (hc.smooth.mono (subset_univ _))) (hω.add hc.continuous_label.continuousOn)
      V' hV' hV'U hval _ (half_pos hε)
    refine ⟨h + h', dω + dω', add_halves ε ▸ hc.trans hc', V'', hV'', hV''U, ?_, ?_⟩
    · intro q hq
      rcases hq with hq | hq | hq
      exacts [hsub' (.inl (hsub (.inl hq))), hsub' (.inl (hsub (.inr hq))), hsub' (.inr hq)]
    · simpa only [add_assoc] using hval'
  · obtain ⟨t, ht, htc, htU, H⟩ := exists_firstValid_nhds hU hU' hU'U hO (hNU hx).1 (hNU hx).2
    refine ⟨t, mem_nhdsWithin_of_mem_nhds ht, fun f ω hf hω V hV hVU hv ε hε ↦ ?_⟩
    obtain ⟨h, dω, hc, hval⟩ := H f ω hf hω V hV hVU hv ε hε
    exact ⟨h, dω, hc, V ∪ t, hV.union htc, union_subset hVU htU, subset_rfl, hval⟩

/-- **The stage along the first axis holds.** -/
theorem axisStage (n : ℕ) : AxisStage n := by
  intro l f ω U O hs T hT hpos K hK hKO ε hε
  have hd : ContinuousOn (fibreDeriv f) U := (hs.smooth.fibreDeriv hs.isOpen).continuousOn
  obtain ⟨M, hM, hCM, hMU⟩ := exists_compact_between (hs.proper K hKO hK)
    (hs.isOpen.inter (hs.isOpen_params.preimage continuous_snd))
    fun q hq ↦ ⟨hq.1.1, hKO hq.2⟩
  obtain ⟨N, hN, hCN, hNM⟩ := exists_compact_between (hs.proper K hKO hK) isOpen_interior hCM
  have hTM : IsCompact (M ∩ fibreDeriv f ⁻¹' {0} ∩ T) :=
    ((hM.of_isClosed_subset ((hd.mono fun q hq ↦ (hMU hq).1).preimage_isClosed_of_isClosed
      hM.isClosed isClosed_singleton) inter_subset_left).inter_right hT)
  obtain ⟨V, hV, hTV, hVv⟩ := exists_compact_between hTM
    (isOpen_setOf_isFirstValidAt hs.isOpen hs.smooth hs.continuous_label)
    fun q hq ↦ ⟨(hMU hq.1.1).1, (isPositionedAt_one_iff hs.isOpen hs.smooth (hMU hq.1.1).1 hq.1.2).1
      (hpos q ⟨(hMU hq.1.1).1, hq.1.2⟩ hq.2)⟩
  let bad := (M ∩ (T ∪ Prod.snd ⁻¹' K)) \ (interior V ∪ interior N)
  have hbad : IsCompact bad :=
    (hM.inter_right (hT.union (hK.isClosed.preimage continuous_snd))).diff
      (isOpen_interior.union isOpen_interior)
  obtain ⟨η, hη, hηd⟩ := hbad.exists_forall_le'
    ((hd.mono fun q hq ↦ (hMU hq.1.1).1).norm) (a := 0) fun q hq ↦ norm_pos_iff.2 fun h0 ↦
      hq.2 (hq.1.2.imp (fun hqT ↦ hTV ⟨⟨hq.1.1, h0⟩, hqT⟩)
        fun hqK ↦ hCN ⟨⟨(hMU hq.1.1).1, h0⟩, hqK⟩)
  obtain ⟨h, dω, hc, hval⟩ := exists_firstValid hs.isOpen isOpen_interior
    (interior_subset.trans fun q hq ↦ (hMU hq).1) hs.isOpen_params hN
    (fun q hq ↦ ⟨hNM hq, (hMU (interior_subset (hNM hq))).2⟩) hs.smooth hs.continuous_label hV
    (fun q hq ↦ (hVv hq).1) (fun q hq ↦ (hVv hq).2) (lt_min hε (half_pos hη))
  have hMI : interior M ∩ Prod.snd ⁻¹' O ⊆ U :=
    fun q hq ↦ (hMU (interior_subset hq.1)).1
  refine ⟨h, dω, hc.mono hMI subset_rfl (min_le_left _ _), fun q hq hqTK ↦ ?_⟩
  have hf' : IsSmoothAlongFibres (f + h) U := hs.smooth.add (hc.smooth.mono (subset_univ _))
  have key : ∀ {q}, q ∈ interior V ∪ interior N → q ∈ V ∪ N :=
    fun h ↦ h.imp (fun h ↦ interior_subset h) fun h ↦ interior_subset h
  obtain ⟨Z, hZ, hZM, hZ0⟩ := hc.exists_support
  by_cases hqV : q ∈ interior V ∪ interior N
  · exact (isPositionedAt_one_iff hs.isOpen hf' hq.1 hq.2).2 (hval q (key hqV))
  have hqZ : q ∉ Z := fun hqZ ↦ by
    have hle := hηd q ⟨⟨interior_subset (hZM hqZ).1, hqTK⟩, hqV⟩
    have he : fibreDeriv (f + h) q = fibreDeriv f q + fibreDeriv h q :=
      ((hs.smooth.hasFDerivAt hq.1).add (hc.smooth.hasFDerivAt (mem_univ q))).fderiv
    have hsum : fibreDeriv f q = -fibreDeriv h q := eq_neg_of_add_eq_zero_left (he ▸ hq.2)
    rw [hsum, norm_neg] at hle
    linarith [(hc.small q).2.trans (min_le_right _ _)]
  obtain ⟨hq₀, hj⟩ := mem_criticalOn_and_jetAt_of_notMem (ω := ω) hZ.isClosed
    (fun p hp ↦ (hZ0 p hp).1) (hZ0 q hqZ).2 hq hqZ
  have hqT : q ∈ T := hqTK.resolve_right fun hqK ↦ hqV (.inr (hCN ⟨hq₀, hqK⟩))
  simp only [jetAt, Prod.mk.injEq] at hj
  unfold IsPositionedAt
  rw [hj.1, hj.2.1, hj.2.2]
  exact hpos q hq₀ hqT

end CobordismGeneral.FramedFunctions.Euclidean
