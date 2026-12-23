/-
Framings of the linearised operators of paths, transported along curves of paths.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.ArbitraryStart
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.EndOrientation

/-!
# Orientations along curves of paths

A switchable path has a framing with the sign one, and its sign changes with the framing of its late
end by the relative sign.  Along a curve of paths which start at an arbitrary connection and end at
one with an injective Hessian the linearised operators are framed continuously.  So framings at the
two ends of the curve differ, after transport along it, by the product of their signs.

## Main results

* `FarTopology.InstantonClosed.IsSwitchable.exists_isPathSign_one`: a framing with the sign one.
* `FarTopology.InstantonClosed.IsSwitchable.isPathSign_mul_relSign_late`: the late end.
* `FarTopology.InstantonClosed.transportSign_linearized`: transport along a curve.
-/

open Set Filter Topology InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder UniformSpace
open SingularInstanton (Border TransportSign relSign relSign_self)
open FloerAnalysis.Orientation (stabilise stabilise_level isFraming_stabilise)
open scoped Manifold ContDiff BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {α β : Form M}
  {fα fβ fβ' b b' : Border (PairPath M) (PairPath M)} {L : ℝ → Pair M → Pair M}
  {Dm Dp : PairPath M → PairPath M}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- **Some framing has the sign one.** -/
theorem IsSwitchable.exists_isPathSign_one (h : IsSwitchable e L fα fβ) :
    ∃ b, IsPathFraming e L b ∧ IsPathSign e L b fα fβ 1 := by
  obtain ⟨b, he, hb⟩ := h.exists_framing
  have h1 := isFraming_stabilise (Q0 := evalForms M)
    ⟨(0, Classical.arbitrary M), 0, funext fun u => by simp⟩ hb 2
  obtain ⟨hm, hn⟩ := stabilise_level b 2
  have h1' : IsPathFraming e L (stabilise b 2) := ⟨hm ▸ he.add even_two, h1⟩
  let i : Fin (stabilise b 2).n := ⟨0, by omega⟩
  have hQ : ∀ q ∈ evalForms M, (fun u => -q u) ∈ evalForms M := fun q ⟨p, w, hq⟩ =>
    ⟨p, -w, hq ▸ funext fun u => by simp [Finset.sum_neg_distrib, add_comm]⟩
  have h2 : IsPathFraming e L ((stabilise b 2).negRow i) := ⟨h1'.1, h1.negRow hQ i⟩
  obtain ⟨s, hs, hsg⟩ := h.exists_isPathSign h1'
  obtain ⟨s', -, hsg'⟩ := h.exists_isPathSign h2
  rcases Int.isUnit_iff.1 hs with rfl | rfl
  · exact ⟨_, h1', hsg⟩
  · have h3 := h.eq_relSign_mul h1' h2 hsg hsg'
    rw [SingularInstanton.relSign_negRow h1 hQ (Submodule.zero_mem _) (Submodule.zero_mem _)
      (by simpa using h.linear.map_zero)] at h3
    obtain rfl : s' = 1 := by simpa using h3
    exact ⟨_, h2, hsg'⟩

/-- **The sign changes with the framing of the late end** by its relative sign. -/
theorem IsSwitchable.isPathSign_mul_relSign_late (h : IsSwitchable e L fα fβ)
    (h' : IsSwitchable e L fα fβ') (hm : HasSwitchModels e L Dm Dp)
    (hfβ : fβ.IsFraming Dp (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    (hfβ' : fβ'.IsFraming Dp (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    (hb : IsPathFraming e L b) {s : ℤ} (hs : IsPathSign e L b fα fβ s) :
    IsPathSign e L b fα fβ' (s * relSign Dp (orientationSubmodule e : Set (PairPath M))
      (orientationSubmodule e) (evalForms M) fβ fβ') := by
  obtain ⟨c, hc, R, hk⟩ := hs
  obtain ⟨S, hE, hT⟩ := h.exists_glued b c hb hc
  obtain ⟨S', hE', hT'⟩ := h'.exists_glued b c hb hc
  obtain ⟨s', -, hk'⟩ := exists_switchSign h'.framed hE' hT'
  have ht : Tendsto (fun T : ℝ => T - -T) atTop atTop := by
    simpa only [sub_neg_eq_add, id_eq] using tendsto_id.atTop_add_atTop (l := atTop) tendsto_id
  obtain ⟨T, h1, hR⟩ := ((ht.eventually (eventually_relSign_late_end hm hc hfβ hfβ')).and
    (eventually_ge_atTop ((|R| + |S| + |S'|) / 2))).exists
  rw [← GaugeAnalysis.relSign_gluedBorder_centred _ _ _ _ _ (-T, T)] at h1
  have mE : ∀ x : ℝ, |x| ≤ |R| + |S| + |S'| → (T, -T) ∈ switchEarly x := fun x hx =>
    show -T + x ≤ T by linarith [le_abs_self x]
  have mL : ∀ x : ℝ, |x| ≤ |R| + |S| + |S'| → (-T, T) ∈ switchLate x := fun x hx =>
    show -T + x ≤ T by linarith [le_abs_self x]
  have a₁ := abs_nonneg R
  have a₂ := abs_nonneg S
  have a₃ := abs_nonneg S'
  have k := hk _ (mE R (by linarith)) _ (mL R (by linarith))
  have k' := hk' _ (mE S' (by linarith)) _ (mL S' (by linarith))
  have fE : (gluedBorder b fα (T, -T)).IsFraming (switchOperator L (T, -T))
      (orientationSubmodule e) (orientationSubmodule e) (evalForms M) :=
    hE.isFraming (mE S (by linarith))
  have hch := transportSign_change_ends k (by simpa using fE) (by simpa using fE)
    (by simpa using hT.isFraming (mL S (by linarith)))
    (by simpa using hT'.isFraming (mL S' (by linarith)))
  simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add, h1,
    relSign_self fE (Submodule.zero_mem _) (Submodule.zero_mem _) (h.framed _).1.map_zero,
    one_mul] at hch
  obtain rfl := hch.eq_sign k'
  exact ⟨c, hc, S', hk'⟩

/-- **Along curves of paths** framings of the linearised operators stay framings, with continuous
solutions. -/
theorem exists_isContinuousFraming_linearized (hα : IsConnection α) (hβ : IsConnection β)
    (hinj : Function.Injective (hessianEnd P π hβ)) {B : ℝ → ℝ → Form M}
    (hB : IsEndCurve e α β B) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hb : b.IsFraming (pathOperator (fun t => hessian P π (B σ t)) fun _ => 0)
      (orientationSubmodule e) (orientationSubmodule e) (evalForms M)) :
    ∃ V ∈ 𝓝[Icc (0 : ℝ) 1] σ, IsContinuousFraming
      (fun τ => pathOperator (fun t => hessian P π (B τ t)) fun _ => 0)
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) V b := by
  obtain ⟨H, hf, hc⟩ := exists_constantData P π
  have hop : ∀ τ, pathOperator (fun t => hessian P π (B τ t)) (fun _ => 0) =
      H.linearizedOperator (B τ) := fun τ => by
    rw [← pathOperator_operatorAt_zero]
    simp only [operatorAt_constantData hf hc]
  simp only [hop] at hb ⊢
  choose K C κ hκ hK hm hp _ _ using fun z : Icc (0 : ℝ) 1 =>
    exists_homotopyPath_of_ends H α β (hB.1 z z.2).1 (hB.1 z z.2).2.1 (hB.1 z z.2).2.2.1
      (hB.1 z z.2).2.2.2 hα hβ
  obtain ⟨μ, -, hgp⟩ := exists_isEndGap_hessian isConnection_trivial hβ hinj (endTerm_coe hβ)
  obtain ⟨d, hd⟩ := (eventually_hasMovedGap (e := e) P π hα).exists
  have hlift : ∀ n, 2 ≤ n → ∃ Bn : Icc (0 : ℝ) 1 →
      ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
        Continuous Bn ∧ ∀ z t x, ((trivialScale e).inclusion ^ n) (Bn z t x) =
          K z t (((trivialScale e).inclusion ^ n) x) := fun n hn => by
    obtain ⟨Bn, hBn, hBl⟩ := exists_curveLifts H hB hα hβ hn
    refine ⟨Bn, hBn, fun z t x => ?_⟩
    have h := SpectralFlow.SolvableOperator.ext_embed (hT := trivialScale e) (m := n)
      (f := ((trivialScale e).inclusion ^ n) ∘L Bn z t)
      (f' := K z t ∘L ((trivialScale e).inclusion ^ n)) fun u => by
        simp only [ContinuousLinearMap.comp_apply]
        rw [hBl, inclusion_pow_embed_self, inclusion_pow_embed_self, (hK z).apply_coe]
    exact congr($h x)
  obtain ⟨V, hV, hgV⟩ := exists_mem_nhds_isContinuousFraming_shift (Z := Icc (0 : ℝ) 1)
    (D := fun z => H.linearizedOperator (B z)) (K := fun z t => homotopyTerm H t ((hB.1 z z.2).1 t))
    (x₀ := ((0 : ℝ), (⟨σ, hσ⟩ : Icc (0 : ℝ) 1))) (g := b) H.smooth_frame (a := 1)
    (fun t _ => by rw [hf, hf]) (fun t _ => by rw [hf, hf])
    (isEndGap_movingHessian e e isConnection_trivial (hf 1) hgp)
    (hd 0 (.inl rfl) H.frame (-1) (hf _) _ fun u => by
      rw [endTerm_coe_eq_movedEndMap, zero_smul, add_zero]) zero_le_one
    (fun z => isMovingOperator_linearizedOperator H (hB.1 z z.2).1) hK hlift
    (fun z => ⟨κ z, hκ z, C z, hp z, hm z⟩) (by simpa using hb)
  · set γ : ℝ → ℝ × Icc (0 : ℝ) 1 := fun τ => (0, projIcc 0 1 zero_le_one τ)
    have hγ : Continuous γ := continuous_const.prodMk (continuous_projIcc (h := zero_le_one))
    have hγ₀ : γ σ = (0, ⟨σ, hσ⟩) := Prod.ext rfl (projIcc_of_mem zero_le_one hσ)
    have hcomp := hgV.comp (γ := γ) (R := γ ⁻¹' V ∩ Icc (0 : ℝ) 1) hγ.continuousOn
      fun z hz => hz.1
    have heq : ∀ τ ∈ Icc (0 : ℝ) 1, (fun u => shift (γ τ).1
        (H.linearizedOperator (B (γ τ).2) (shift (-(γ τ).1) u))) = H.linearizedOperator (B τ) :=
      fun τ hτ => funext fun u => by simp [γ, projIcc_of_mem zero_le_one hτ]
    refine ⟨γ ⁻¹' V ∩ Icc (0 : ℝ) 1, inter_mem (mem_nhdsWithin_of_mem_nhds
      (hγ.continuousAt.preimage_mem_nhds (hγ₀ ▸ hV))) self_mem_nhdsWithin, fun τ hτ => ?_,
      fun f hf y => ⟨((hcomp.2 f hf y).1).congr fun τ hτ => ?_,
        fun q hq => ((hcomp.2 f hf y).2 q hq).congr fun τ hτ => ?_⟩⟩
    · exact (congrArg (fun D => b.IsFraming D _ _ _) (heq τ hτ.2)).mp (hcomp.1 τ hτ)
    · simp only [heq τ hτ.2]
    · simp only [heq τ hτ.2]

/-- **Along a curve of paths** framings of the linearised operators at its two ends differ after
transport by the product of their signs. -/
theorem transportSign_linearized (hα : IsConnection α) (hβ : IsConnection β)
    (hinj : Function.Injective (hessianEnd P π hβ)) {B : ℝ → ℝ → Form M}
    (hB : IsEndCurve e α β B)
    (hfα : fα.IsFraming (endOperator P π α) (orientationSubmodule e) (orientationSubmodule e)
      (evalForms M))
    (hfβ : fβ.IsFraming (endOperator P π β) (orientationSubmodule e) (orientationSubmodule e)
      (evalForms M))
    (hb : IsPathFraming e (fun t => hessian P π (B 0 t)) b)
    (hb' : IsPathFraming e (fun t => hessian P π (B 1 t)) b') {s s' : ℤ}
    (hs : IsPathSign e (fun t => hessian P π (B 0 t)) b fα fβ s)
    (hs' : IsPathSign e (fun t => hessian P π (B 1 t)) b' fα fβ s') :
    TransportSign (fun r => pathOperator (fun t => hessian P π (B r t)) fun _ => 0)
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) b b'
      (s * s') := by
  have h := isSwitchableFamily_hessian hα hβ hinj hB hfα hfβ
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have : Nonempty (Border (PairPath M) (PairPath M)) := ⟨b⟩
  choose! f hf hf1 using fun σ (hσ : σ ∈ Icc (0 : ℝ) 1) =>
    (h.switchable σ hσ).exists_isPathSign_one
  have hlin : ∀ σ ∈ Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : orientationSubmodule e =>
      pathOperator (fun t => hessian P π (B σ t)) (fun _ => 0) u := fun σ hσ =>
    (h.switchable σ hσ).linear
  have key := transportSign_one_of_locallyConstant hlin (fun σ hσ => ⟨f σ,
      exists_isContinuousFraming_linearized hα hβ hinj hB hσ (hf σ hσ).2⟩) f fun σ hσ => by
    obtain ⟨V, hV, hc⟩ := exists_isContinuousFraming_linearized hα hβ hinj hB hσ (hf σ hσ).2
    refine ⟨f σ, _, inter_mem hV (inter_mem
      (h.eventually_isPathSign hσ (hf σ hσ) (hf1 σ hσ)) self_mem_nhdsWithin),
      hc.comp (γ := id) continuousOn_id fun τ hτ => hτ.1, fun τ hτ => ⟨(hf τ hτ.2.2).2, ?_⟩⟩
    have h2 := (h.switchable τ hτ.2.2).eq_relSign_mul hτ.2.1.1 (hf τ hτ.2.2) hτ.2.1.2
      (hf1 τ hτ.2.2)
    rw [mul_one] at h2
    rw [← h2, relSign_self (hf σ hσ).2 (Submodule.zero_mem _) (Submodule.zero_mem _)
      (by simpa using (hlin σ hσ).map_zero)]
  have h2 := transportSign_change_ends key (hf 0 h0).2 hb.2 (hf 1 h1).2 hb'.2
  have h3 := (h.switchable 0 h0).eq_relSign_mul (hf 0 h0) hb (hf1 0 h0) hs
  have h4 := (h.switchable 1 h1).eq_relSign_mul hb' (hf 1 h1) hs' (hf1 1 h1)
  have h5 := Int.isUnit_mul_self ((h.switchable 1 h1).isUnit_of_isPathSign hb' hs')
  rw [mul_one] at h3
  rwa [← h3, mul_one, show relSign _ _ _ _ (f 1) b' = s' by
    rw [← mul_one (relSign _ _ _ _ (f 1) b'), ← h5, ← mul_assoc, ← h4, one_mul]] at h2

end FarTopology.InstantonClosed

end
