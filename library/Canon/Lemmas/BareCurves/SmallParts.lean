/-
Parts of tame maps with small area and small frontier.
-/
import Canon.Lemmas.BareCurves.Components

/-!
# Small parts of tame maps

A part of a tame map with small area, whose frontier goes near finitely many points, goes near these
points: by monotonicity, at first up to the size that the area permits.  There is one primitive for
all of the part then, and by Stokes' theorem the area outside balls about the points decays in
proportion to a power of the size of the balls.  So the bound for the area does not depend on how
near the part is to go.

## Main results

* `BareCurves.exists_forall_exists_norm_le`: a part is near its frontier, up to its area.
* `BareCurves.exists_forall_measure_le`: the decay of the area.
* `BareCurves.exists_forall_norm_sub_le`: parts with small area and small frontier are small.
-/

open Filter Manifold MeasureTheory Set SkeinCount Topology
open FurtherProofs.OoguriVafa
open scoped ContDiff

noncomputable section

namespace BareCurves

section Space

variable {V : Type} [NormedAddCommGroup V]

/-- A connected set that is covered by `m` balls of radius `s` has diameter at most `2 m s`. -/
theorem norm_sub_le_of_isPreconnected {T : Set V} (hT : IsPreconnected T) {m : ℕ} {y : Fin m → V}
    {s : ℝ} (h : ∀ x ∈ T, ∃ i, ‖x - y i‖ ≤ s) {x x' : V} (hx : x ∈ T) (hx' : x' ∈ T) :
    ‖x - x'‖ ≤ 2 * m * s := by
  have h1 : IsPreconnected ((fun z => ‖z - x'‖) '' T) :=
    hT.image _ (continuous_id.sub continuous_const).norm.continuousOn
  have h2 : Icc 0 ‖x - x'‖ ⊆ ⋃ i, Icc (‖y i - x'‖ - s) (‖y i - x'‖ + s) := fun t ht => by
    obtain ⟨z, hz, rfl⟩ := h1.ordConnected.out ⟨x', hx', by simp⟩ ⟨x, hx, rfl⟩ ht
    obtain ⟨i, hi⟩ := h z hz
    have h3 := abs_norm_sub_norm_le (z - x') (y i - x')
    rw [sub_sub_sub_cancel_right] at h3
    have h4 := abs_le.1 (h3.trans hi)
    exact mem_iUnion.2 ⟨i, by linarith, by linarith⟩
  have h3 := (measure_mono h2).trans (measure_iUnion_le (μ := volume) _)
  have hs : 0 ≤ s := (norm_nonneg _).trans (h x hx).choose_spec
  simp only [Real.volume_Icc, sub_zero, add_sub_sub_cancel, tsum_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul m.cast_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  linarith

variable (V) [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A smooth function that is zero near finitely many points and one far from them. -/
theorem exists_cutoff (m : ℕ) : ∃ D > 0, ∀ (y : Fin m → V) {s : ℝ}, 0 < s → ∃ G : V → ℝ,
    ContDiff ℝ ∞ G ∧ (∀ v, G v ∈ Icc (0 : ℝ) 1) ∧ (∀ v i, ‖v - y i‖ ≤ s → G v = 0) ∧
      (∀ v, (∀ i, 2 * s ≤ ‖v - y i‖) → G v = 1) ∧ ∀ v, ‖fderiv ℝ G v‖ ≤ D / s := by
  obtain ⟨b, D, hD, hb, hb1, hb2, hb3, hb4⟩ := exists_bump V
  refine ⟨(m + 1) * D, by positivity, fun y s hs => ?_⟩
  have h0 : ∀ v i, ‖(4 * s)⁻¹ • (v - y i)‖ = ‖v - y i‖ / (4 * s) := fun v i => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  have h1 : ∀ v i, 0 ≤ 1 - b ((4 * s)⁻¹ • (v - y i)) ∧ 1 - b ((4 * s)⁻¹ • (v - y i)) ≤ 1 :=
    fun v i => ⟨sub_nonneg.2 (hb1 _).2, sub_le_self _ (hb1 _).1⟩
  refine ⟨fun v => ∏ i, (1 - b ((4 * s)⁻¹ • (v - y i))), contDiff_prod fun i _ =>
    contDiff_const.sub (hb.comp ((contDiff_id.sub contDiff_const).const_smul _)), fun v =>
      ⟨Finset.prod_nonneg fun i _ => (h1 v i).1, Finset.prod_le_one (fun i _ => (h1 v i).1)
        fun i _ => (h1 v i).2⟩, fun v i hi => Finset.prod_eq_zero (Finset.mem_univ i) ?_,
      fun v hv => Finset.prod_eq_one fun i _ => ?_, fun v => ?_⟩
  · rw [hb2 _ ?_, sub_self]
    rw [h0, div_le_iff₀ (by positivity)]
    linarith
  · rw [hb3 _ ?_, sub_zero]
    rw [h0, le_div_iff₀ (by positivity)]
    linarith [hv i]
  · have h2 : ∀ i, HasFDerivAt (fun v => 1 - b ((4 * s)⁻¹ • (v - y i)))
        (-(fderiv ℝ b ((4 * s)⁻¹ • (v - y i))).comp ((4 * s)⁻¹ • ContinuousLinearMap.id ℝ V)) v :=
      fun i => ((hb.differentiable (by simp) _).hasFDerivAt.comp v
        (((hasFDerivAt_id v).sub_const _).const_smul _)).const_sub 1
    have h3 : ∀ i, ‖(fderiv ℝ b ((4 * s)⁻¹ • (v - y i))).comp
        ((4 * s)⁻¹ • ContinuousLinearMap.id ℝ V)‖ ≤ D / s := fun i => by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
      refine mul_le_mul (hb4 _) ?_ (by positivity) hD.le
      refine (mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le).trans ?_
      exact inv_anti₀ hs (by linarith)
    rw [(HasFDerivAt.finsetProd fun i _ => h2 i).fderiv]
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ => D / s) fun i _ => ?_).trans ?_)
    · rw [norm_smul, norm_neg]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (h3 i)
      rw [norm_prod]
      exact Finset.prod_le_one (fun i _ => norm_nonneg _) fun i _ =>
        (Real.norm_of_nonneg (h1 v i).1).trans_le (h1 v i).2
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Space

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- **A part of small area is near its frontier**: if the images of the frontier are in balls of
radius `s`, and the part outside these balls has small area, then the images of all points are in
balls of radius `2 s`. -/
theorem exists_forall_exists_norm_le (C : ℝ) : ∃ c > 0, ∀ (σ : SymplecticForm 𝓘(ℝ, E) X)
    (L : Set X) (w : X → V) (u : BareMap L) (μ : Measure u.carrier) (O : Set u.carrier) (m : ℕ)
    (y : Fin m → V) (s : ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w → Function.Injective w →
    IsTameMap σ u w C → IsAreaMeasure u σ μ → IsOpen O → 0 < s →
    (∀ q ∈ frontier O, ∃ i, ‖w (u.toFun q) - y i‖ ≤ s) →
    (∀ p ∈ O, HasPrimitiveNear σ L w C s (u.toFun p)) →
    μ.real {q | q ∈ O ∧ ∀ i, s < ‖w (u.toFun q) - y i‖} < c * s ^ 2 →
    ∀ p ∈ O, ∃ i, ‖w (u.toFun p) - y i‖ ≤ 2 * s := by
  obtain ⟨c, hc, hcV⟩ := exists_forall_mul_sq_le E X V C
  refine ⟨c, hc, fun σ L w u μ O m y s hw hwi hu hμ hO hs hfr hx hA p hp => ?_⟩
  by_contra! hpy
  have := hμ.1
  have hf : Continuous fun q => w (u.toFun q) := hw.continuous.comp u.continuous_toFun
  set O₁ := {q | q ∈ O ∧ ∀ i, s < ‖w (u.toFun q) - y i‖}
  have hO₁ : IsOpen O₁ := by
    have h1 : O₁ = O ∩ ⋂ i, {q | s < ‖w (u.toFun q) - y i‖} := by
      ext q
      simp [O₁]
    rw [h1]
    exact hO.inter (isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (hf.sub continuous_const).norm)
  have hpO : p ∈ O₁ := ⟨hp, fun i => by linarith [hpy i]⟩
  have hfr₁ : ∀ q ∈ frontier O₁, s < ‖w (u.toFun q) - w (u.toFun p)‖ := fun q hq => by
    obtain ⟨i, hi⟩ : ∃ i, ‖w (u.toFun q) - y i‖ ≤ s := by
      rw [hO₁.frontier_eq] at hq
      by_cases hqO : q ∈ O
      · by_contra! h
        exact hq.2 ⟨hqO, h⟩
      · exact hfr q (hO.frontier_eq ▸ ⟨closure_mono (fun z hz => hz.1) hq.1, hqO⟩)
    have h1 := norm_sub_le_norm_sub_add_norm_sub (w (u.toFun p)) (w (u.toFun q)) (y i)
    rw [norm_sub_rev (w (u.toFun p)) (w (u.toFun q))] at h1
    linarith [hpy i]
  rcases hcV σ L w u μ O₁ p s hw hu hμ hO₁ hpO hs (fun q hq => (hfr₁ q hq).le) (hx p hp) with h | h
  · exact (h.trans (measureReal_mono fun q hq => hq.1)).not_gt hA
  -- the map is constant on a component
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  have h1 : closure (connectedComponentIn O₁ p) ⊆ connectedComponentIn O₁ p := by
    refine isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hpO)) fun q hq => ?_
    by_contra hqO
    have h2 : w (u.toFun q) = w (u.toFun p) :=
      closure_minimal h (isClosed_eq hf continuous_const) hq
    have h3 := hfr₁ q (hO₁.frontier_eq ▸ ⟨closure_mono (connectedComponentIn_subset _ _) hq, hqO⟩)
    rw [h2, sub_self, norm_zero] at h3
    exact h3.not_gt hs
  obtain ⟨q, hq, hqp⟩ := u.isBare p
  exact hqp (hwi (h q (IsClopen.connectedComponent_subset ⟨closure_subset_iff_isClosed.1 h1,
    hO₁.connectedComponentIn⟩ (mem_connectedComponentIn hpO) hq)))

/-- **The decay of the area**: outside balls about the images of the frontier the area is at most
a constant times the area between balls of comparable sizes. -/
theorem exists_forall_measure_le {C : ℝ} (hC : 1 ≤ C) (m : ℕ) : ∃ K > 0,
    ∀ (σ : SymplecticForm 𝓘(ℝ, E) X) (L : Set X) (w : X → V) (u : BareMap L)
      (μ : Measure u.carrier) (O : Set u.carrier) (y : Fin m → V) (s r : ℝ) (x : X),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w → IsTameMap σ u w C → IsAreaMeasure u σ μ → IsOpen O → 0 < s →
    (∀ q ∈ frontier O, ∃ i, ‖w (u.toFun q) - y i‖ < s) → HasPrimitiveNear σ L w C r x →
    (∀ q ∈ O, ‖w (u.toFun q) - w x‖ < r) →
    μ.real {q | q ∈ O ∧ ∀ i, 8 * s < ‖w (u.toFun q) - y i‖} ≤
      K * (μ.real {q | q ∈ O ∧ ∀ i, s < ‖w (u.toFun q) - y i‖} -
        μ.real {q | q ∈ O ∧ ∀ i, 8 * s < ‖w (u.toFun q) - y i‖}) := by
  obtain ⟨D, hD, hDV⟩ := exists_cutoff V m
  refine ⟨C * (C * (16 * m) + 1) * D, by positivity, fun σ L w u μ O y s r x hw hu hμ hO hs hfr hx
    hOx => ?_⟩
  have := hμ.1
  obtain ⟨κ, hκ, hκd, hκl, hκ0⟩ := hu.exists_primitive hw hx
  let f : u.carrier → V := w ∘ u.toFun
  have hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ f := hw.comp hu.contMDiff
  obtain ⟨G, hG, hG1, hG2, hG3, hG4⟩ := hDV y (s := 2 * s) (by positivity)
  obtain ⟨G₁, hG₁, hG₁1, hG₁2, hG₁3, -⟩ := hDV y hs
  obtain ⟨G₂, hG₂, hG₂1, hG₂2, hG₂3, -⟩ := hDV y (s := 4 * s) (by positivity)
  have hfr' : ∀ q ∈ frontier O, ∀ᶠ z in 𝓝 q, ∃ i, ‖f z - y i‖ < s := fun q hq => by
    obtain ⟨i, hi⟩ := hfr q hq
    filter_upwards [(hf.continuous.sub continuous_const).norm.continuousAt.eventually_lt_const hi]
      with z hz using ⟨i, hz⟩
  classical
  obtain ⟨hg, hgO, hgO'⟩ := contMDiff_piecewise_zero hO (hG.contMDiff.comp hf) fun q hq =>
    (hfr' q hq).mono fun z ⟨i, hi⟩ => hG2 _ i (by linarith)
  obtain ⟨hg₁, -, -⟩ := contMDiff_piecewise_zero hO (hG₁.contMDiff.comp hf) fun q hq =>
    (hfr' q hq).mono fun z ⟨i, hi⟩ => hG₁2 _ i hi.le
  set g : u.carrier → ℝ := O.piecewise (G ∘ f) 0 with hgdef
  set g₁ : u.carrier → ℝ := O.piecewise (G₁ ∘ f) 0 with hg₁def
  let ψ : u.carrier → ℝ := fun q => D / s * (g₁ q * (1 - G₂ (f q)))
  have hψ : Continuous ψ := continuous_const.mul (hg₁.continuous.mul
    (continuous_const.sub (hG₂.continuous.comp hf.continuous)))
  have h01 : ∀ H : V → ℝ, (∀ v, H v ∈ Icc (0 : ℝ) 1) → ∀ q,
      O.piecewise (H ∘ f) 0 q ∈ Icc (0 : ℝ) 1 := fun H hH q => by
    by_cases hq : q ∈ O
    · rw [piecewise_eq_of_mem _ _ _ hq]
      exact hH _
    · simp [piecewise_eq_of_notMem _ _ _ hq]
  have hψ0 : ∀ q, 0 ≤ ψ q := fun q => mul_nonneg (by positivity)
    (mul_nonneg (h01 _ hG₁1 q).1 (sub_nonneg.2 (hG₂1 _).2))
  -- the part where the cut-off function varies
  let Γ : Set u.carrier :=
    closure O ∩ ((⋂ i, {q | s ≤ ‖f q - y i‖}) ∩ ⋃ i, {q | ‖f q - y i‖ ≤ 8 * s})
  have hΓ : IsClosed Γ := isClosed_closure.inter ((isClosed_iInter fun i => isClosed_le
    continuous_const (hf.continuous.sub continuous_const).norm).inter
      (isClosed_iUnion_of_finite fun i => isClosed_le (hf.continuous.sub continuous_const).norm
        continuous_const))
  have hΓO : ∀ q ∈ Γ, q ∈ O := fun q hq => by
    by_contra hqO
    obtain ⟨i, hi⟩ := hfr q (hO.frontier_eq ▸ ⟨hq.1, hqO⟩)
    exact (mem_iInter.1 hq.2.1 i).not_gt hi
  have hψΓ : ∀ q, ψ q ≠ 0 → q ∈ O ∧ (∀ i, s < ‖f q - y i‖) ∧ ∃ i, ‖f q - y i‖ < 8 * s :=
    fun q hq => by
      have hqO : q ∈ O := by
        by_contra h
        refine hq ?_
        simp only [ψ, hg₁def, piecewise_eq_of_notMem _ _ _ h, Pi.zero_apply, zero_mul, mul_zero]
      have h1 : g₁ q = G₁ (f q) := piecewise_eq_of_mem _ _ _ hqO
      refine ⟨hqO, fun i => lt_of_not_ge fun h => hq ?_, ?_⟩
      · simp only [ψ, h1, hG₁2 _ i h, zero_mul, mul_zero]
      · by_contra! h
        refine hq ?_
        simp only [ψ, hG₂3 (f q) fun i => by linarith [h i], sub_self, mul_zero]
  obtain ⟨c, hc, U, hU, hΓU, hcU⟩ := exists_isLocallyConstant_near (I := 𝓡∂ 2)
    (f := fun p => (f p, κ p)) (hf.continuous.prodMk hκ.continuous) hΓ (d := C * (16 * m * s))
    (δ := s) hs (fun p hp q hq => by
      have hqΓ := connectedComponentIn_subset _ _ hq
      have h1 : ‖f q - f p‖ ≤ 16 * m * s := by
        refine (norm_sub_le_of_isPreconnected (isPreconnected_connectedComponentIn.image f
          hf.continuous.continuousOn) (y := y) (s := 8 * s) ?_ (mem_image_of_mem _ hq)
          (mem_image_of_mem _ (mem_connectedComponentIn hp))).trans_eq (by ring)
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hz).2.2
        exact ⟨i, hi⟩
      refine (max_le ?_ (hκl q p (hOx q (hΓO q hqΓ)) (hOx p (hΓO p hp)))).trans
        (mul_le_mul_of_nonneg_left h1 (by linarith))
      exact le_mul_of_one_le_left (norm_nonneg (f q - f p)) hC)
    ((𝓡∂ 2).isClosed_boundary (M := u.carrier) (n := ∞) (by simp))
    (F := {v | v.2 = 0}) fun p hp => hκ0 p hp.1 (hOx p (hΓO p hp.2))
  have hψU : ∀ q, ψ q ≠ 0 → q ∈ U := fun q hq => by
    obtain ⟨h1, h2, h3⟩ := hψΓ q hq
    exact hΓU ⟨subset_closure h1, mem_iInter.2 fun i => (h2 i).le,
      mem_iUnion.2 (h3.imp fun i hi => hi.le)⟩
  have hg0 : ∀ q, g q ≠ 0 → q ∈ O := fun q hq => by
    by_contra h
    exact hq (piecewise_eq_of_notMem _ _ _ h)
  have h1 := integral_smul_le (fun c v => hu.isSmoothForm.continuousInCharts _ c v) hf hκ hc hg hψ
    hψ0 (fun p j => ?_) (fun p hp => hκd p (hOx p (hg0 p hp))) (fun p hp => ⟨?_, ?_⟩)
    (C := C) (d := C * (16 * m * s) + s) fun p hp => ?_
  · have hA : ∀ t : ℝ, IsOpen {q | q ∈ O ∧ ∀ i, t < ‖f q - y i‖} := fun t => by
      simp only [ofPred_and, ofPred_forall]
      exact hO.inter (isOpen_iInter_of_finite fun i =>
        isOpen_lt continuous_const (hf.continuous.sub continuous_const).norm)
    have hA' : {q | q ∈ O ∧ ∀ i, 8 * s < ‖f q - y i‖} ⊆ {q | q ∈ O ∧ ∀ i, s < ‖f q - y i‖} :=
      fun q hq => ⟨hq.1, fun i => by linarith [hq.2 i]⟩
    rw [← hμ.2 _ hg.continuous, ← hμ.2 _ hψ] at h1
    have h2 : μ.real {q | q ∈ O ∧ ∀ i, 8 * s < ‖f q - y i‖} ≤ ∫ q, g q ∂μ := by
      rw [← integral_indicator_one (hA _).measurableSet]
      refine integral_mono_of_nonneg (.of_forall fun q => indicator_nonneg (by simp) q)
        (.of_bound hg.continuous.aestronglyMeasurable 1 (.of_forall fun q =>
          (Real.norm_of_nonneg (h01 _ hG1 q).1).trans_le (h01 _ hG1 q).2)) (.of_forall fun q => ?_)
      by_cases hq : q ∈ {q | q ∈ O ∧ ∀ i, 8 * s < ‖f q - y i‖}
      · rw [indicator_of_mem hq, hgdef, piecewise_eq_of_mem _ _ _ hq.1]
        exact (hG3 _ fun i => by linarith [hq.2 i]).ge
      · rw [indicator_of_notMem hq]
        exact (h01 _ hG1 q).1
    have h3 : ∫ q, ψ q ∂μ ≤ μ.real ({q | q ∈ O ∧ ∀ i, s < ‖f q - y i‖} \
        {q | q ∈ O ∧ ∀ i, 8 * s < ‖f q - y i‖}) * (D / s) := by
      rw [← smul_eq_mul, ← integral_indicator_const _
        ((hA _).measurableSet.diff (hA _).measurableSet)]
      refine integral_mono_of_nonneg (.of_forall hψ0) ((integrable_const _).indicator
        ((hA _).measurableSet.diff (hA _).measurableSet)) (.of_forall fun q => ?_)
      rcases eq_or_ne (ψ q) 0 with h0 | h0
      · rw [h0]
        exact indicator_nonneg (fun _ _ => by positivity) _
      · obtain ⟨h4, h5, i, hi⟩ := hψΓ q h0
        have hq : q ∈ {q | q ∈ O ∧ ∀ i, s < ‖f q - y i‖} \
          {q | q ∈ O ∧ ∀ i, 8 * s < ‖f q - y i‖} := ⟨⟨h4, h5⟩, fun h => (h.2 i).not_gt hi⟩
        rw [indicator_of_mem hq]
        exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ (h01 _ hG₁1 q).2
          (sub_nonneg.2 (hG₂1 _).2) (sub_le_self _ (hG₂1 _).1))
    rw [measureReal_sdiff hA' (hA _).measurableSet] at h3
    change _ ≤ _ * (μ.real {q | q ∈ O ∧ ∀ i, s < ‖f q - y i‖} -
      μ.real {q | q ∈ O ∧ ∀ i, 8 * s < ‖f q - y i‖})
    refine h2.trans (h1.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_))
    field_simp
  · by_cases hp : p ∈ O
    swap
    · rw [hgO' p hp, abs_zero]
      exact mul_nonneg (hψ0 p) (norm_nonneg _)
    have h2 : partialDeriv g j p = fderiv ℝ G (f p) (partialDeriv f j p) :=
      (hgO p hp j).trans (DFunLike.congr_fun ((hG.differentiable (by simp)
        (f p)).hasFDerivAt.hasMFDerivAt.comp p
          ((hf p).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv _)
    have h3 : 0 ≤ ψ p * ‖partialDeriv f j p‖ := mul_nonneg (hψ0 p) (norm_nonneg _)
    rw [h2]
    rcases eq_or_ne (G (f p)) 0 with h4 | h4
    · rwa [IsLocalMin.fderiv_eq_zero (.of_forall fun v => h4.trans_le (hG1 v).1), zero_apply,
        abs_zero]
    rcases eq_or_ne (G (f p)) 1 with h5 | h5
    · rwa [IsLocalMax.fderiv_eq_zero (.of_forall fun v => (hG1 v).2.trans_eq h5.symm), zero_apply,
        abs_zero]
    have h6 : ψ p = D / s := by
      have h7 : G₁ (f p) = 1 := hG₁3 _ fun i => le_of_not_ge fun h => h4 (hG2 _ i h)
      have h8 : G₂ (f p) = 0 := by
        by_contra h
        exact h5 (hG3 _ fun i => le_of_not_ge fun h' => h (hG₂2 _ i (by linarith)))
      simp only [ψ, hg₁def, piecewise_eq_of_mem _ _ _ hp, Function.comp_apply, h7, h8, sub_zero,
        mul_one]
    rw [h6]
    refine ((fderiv ℝ G (f p)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((hG4 _).trans ?_) (norm_nonneg _))
    exact div_le_div_of_nonneg_left hD.le hs (by linarith)
  · rcases eq_or_ne (g p) 0 with h0 | h0
    · rw [h0, zero_mul]
    · rw [hκ0 p hp (hOx p (hg0 p h0)), zero_apply, mul_zero]
  · rcases eq_or_ne (ψ p) 0 with h0 | h0
    · rw [h0, zero_mul]
    · rw [show (c p).2 = 0 from (hcU p (hψU p h0)).2.2 hp, zero_apply, mul_zero]
  · obtain ⟨h2, h3, -⟩ := hcU p (hψU p hp)
    exact ⟨hu.sq_norm_le p, h2, (le_max_right _ _).trans h3⟩

/-- **A part of small area with a small frontier is small**, where the bound for the area does not
depend on how small. -/
theorem exists_forall_norm_sub_le {C r : ℝ} (hC : 1 ≤ C) (hr : 0 < r) (m : ℕ) : ∃ ħ > 0,
    ∀ δ > 0, ∃ η > 0, ∀ (σ : SymplecticForm 𝓘(ℝ, E) X) (L : Set X) (w : X → V) (u : BareMap L)
      (μ : Measure u.carrier) (O : Set u.carrier) (y : Fin m → V),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w → Function.Injective w → IsTameMap σ u w C →
    IsAreaMeasure u σ μ → (∀ p, HasPrimitiveNear σ L w C r (u.toFun p)) → IsOpen O →
    (∀ q ∈ frontier O, ∃ i, ‖w (u.toFun q) - y i‖ ≤ η) →
    IsPreconnected ((fun p => w (u.toFun p)) '' O) → μ.real O ≤ ħ →
    ∀ p ∈ O, ∀ q ∈ O, ‖w (u.toFun p) - w (u.toFun q)‖ ≤ δ := by
  obtain ⟨c, hc, hcV⟩ := exists_forall_exists_norm_le E X V C
  obtain ⟨K, hK, hKV⟩ := exists_forall_measure_le E X V hC m
  obtain ⟨s, hs, hsr⟩ : ∃ s > 0, s * (8 * (m + 1)) = r :=
    ⟨r / (8 * (m + 1)), by positivity, by field_simp⟩
  have hsm : 0 ≤ s * m := by positivity
  refine ⟨c * s ^ 2 / 2, by positivity, fun δ hδ => ?_⟩
  obtain ⟨t, ht, hts, htδ⟩ : ∃ t > 0, t ≤ s ∧ 4 * m * t ≤ δ :=
    ⟨min s (δ / (4 * (m + 1))), by positivity, min_le_left _ _, by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith⟩
  -- the number of steps
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (K / (1 + K)) ^ n * (c * s ^ 2 / 2) < c * t ^ 2 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (y := K / (1 + K)) (x := c * t ^ 2 / (c * s ^ 2 / 2))
      (by positivity) ((div_lt_one (by positivity)).2 (by linarith))
    exact ⟨n, (lt_div_iff₀ (by positivity)).1 hn⟩
  refine ⟨t / 8 ^ n / 2, by positivity, fun σ L w u μ O y hw hwi hu hμ hx hO hfr hfO hA p hp => ?_⟩
  have := hμ.1
  have hle : ∀ k ≤ n, t / 8 ^ n / 2 < t / 8 ^ k := fun k hk =>
    (half_lt_self (by positivity)).trans_le
      (div_le_div_of_nonneg_left ht.le (by positivity) (pow_le_pow_right₀ (by norm_num) hk))
  have ht0 : t / 8 ^ n / 2 ≤ t := by simpa using (hle 0 n.zero_le).le
  have h4 : ∀ {s'}, (∀ q ∈ O, ∃ i, ‖w (u.toFun q) - y i‖ ≤ 2 * s') →
      ∀ q ∈ O, ‖w (u.toFun p) - w (u.toFun q)‖ ≤ 4 * m * s' := fun {s'} h q hq =>
    (norm_sub_le_of_isPreconnected hfO (y := y) (s := 2 * s') (forall_mem_image.2 h) ⟨p, hp, rfl⟩
      ⟨q, hq, rfl⟩).trans_eq (by ring)
  have hxr : ∀ {s'}, s' ≤ s → ∀ p ∈ O, HasPrimitiveNear σ L w C s' (u.toFun p) := fun hs' p _ =>
    (hx p).of_near le_rfl (by
      rw [sub_self, norm_zero, zero_add]
      linarith)
  -- the part is in a ball in which there is a primitive
  have h1 : ∀ q ∈ O, ‖w (u.toFun q) - w (u.toFun p)‖ < r := fun q hq => by
    rw [norm_sub_rev]
    refine (h4 (hcV σ L w u μ O m y s hw hwi hu hμ hO hs (fun q hq => (hfr q hq).imp fun i hi =>
      hi.trans (ht0.trans hts)) (hxr le_rfl) ?_) q hq).trans_lt (by linarith)
    exact ((measureReal_mono fun q hq => hq.1).trans hA).trans_lt (half_lt_self (by positivity))
  -- the area far from the frontier decays
  have h2 : ∀ k ≤ n, μ.real {q | q ∈ O ∧ ∀ i, t < ‖w (u.toFun q) - y i‖} ≤
      (K / (1 + K)) ^ k * μ.real {q | q ∈ O ∧ ∀ i, t / 8 ^ k < ‖w (u.toFun q) - y i‖} := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      refine fun hk => (ih (by omega)).trans ?_
      rw [pow_succ, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h3 := hKV σ L w u μ O y (t / 8 ^ (k + 1)) r (u.toFun p) hw hu hμ hO (by positivity)
        (fun q hq => (hfr q hq).imp fun i hi => hi.trans_lt (hle _ hk)) (hx p) h1
      rw [show 8 * (t / 8 ^ (k + 1)) = t / 8 ^ k by rw [pow_succ]; field_simp] at h3
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
  refine fun q hq => (h4 (hcV σ L w u μ O m y t hw hwi hu hμ hO ht (fun q hq => (hfr q hq).imp
    fun i hi => hi.trans ht0) (hxr hts) ((h2 n le_rfl).trans_lt (lt_of_le_of_lt ?_ hn))) q hq).trans
      htδ
  exact mul_le_mul_of_nonneg_left ((measureReal_mono fun q hq => hq.1).trans hA) (by positivity)

end BareCurves
