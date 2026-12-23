/-
The first order remainder of the equation of a strip, small with the bound of the section.
-/
import Canon.Lemmas.FloerAnalysis.TR.StripMapSmooth

/-!
# The remainder of the equation of a strip

The derivatives of a quasilinear map along a segment differ by little, relative to the norm of the
increment, once the values of the increment are uniformly small.  So the first order remainder of
the equation of a strip is at most `ε (1 + ‖h‖)` for increments `h` with small parameter and small
values, whatever their norm.

## Main results

* `FloerAnalysis.exists_norm_quasilinear_sub_fderiv_le`: the estimate for quasilinear maps.
* `FloerAnalysis.TR.IsSmoothStripCoeff.exists_norm_stripMap_sub_fderiv_le`: the estimate for the
  equation of a strip.
-/

open scoped ENNReal ContDiff Topology BoundedContinuousFunction
open MeasureTheory Set Metric Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis

universe u v

variable {α : Type v} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  [SecondCountableTopology α]
  {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {a : α → V → E →L[ℝ] F} {b : α → V → F} {r : ℝ} {j : W →L[ℝ] α →ᵇ V}
  {ℓ : W →L[ℝ] Lp V p μ} {ds : W →L[ℝ] Lp F p μ} {dt : W →L[ℝ] Lp E p μ}

set_option maxSynthPendingDepth 3 in
/-- The derivatives of a quasilinear map at a point with values near those of another differ by
little on increments with small values, relative to their norm and to the two derivatives along
the time. -/
theorem exists_norm_fderiv_quasilinear_sub_le (ha : IsSmoothFibreFamily a r)
    (hb : IsSmoothFibreFamily b r)
    (hcompat : ∀ h : W, ∀ᵐ x ∂μ, ∀ v ∈ ball (0 : V) r,
      fderiv ℝ (b x) v (j h x) = fderiv ℝ (b x) v (ℓ h x))
    {ξ₀ : W} (hξ₀ : ‖j ξ₀‖ < r) (h₀ : MemLp (fun x => b x (j ξ₀ x)) p μ) {ξ : W}
    (hξ : ‖j ξ‖ < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ζ h : W, ‖j ζ - j ξ‖ ≤ δ → ‖j h‖ ≤ δ →
      DifferentiableAt ℝ (quasilinear μ p a b j ds dt) ζ ∧
      ‖fderiv ℝ (quasilinear μ p a b j ds dt) ζ h - fderiv ℝ (quasilinear μ p a b j ds dt) ξ h‖ ≤
        ε * (‖h‖ + ‖dt ζ‖ + ‖dt ξ‖) := by
  let A : (α →ᵇ V) → Lp E p μ →L[ℝ] Lp F p μ := fun η => fibreMul μ p (fibreMap a η)
  let B : (α →ᵇ V) → (α →ᵇ V) →L[ℝ] Lp E p μ →L[ℝ] Lp F p μ := fun η =>
    (fibreMul μ p).comp (fibreApply (fibreMap (fun x => fderiv ℝ (a x)) η))
  let C : (α →ᵇ V) → Lp V p μ →L[ℝ] Lp F p μ := fun η =>
    fibreMul μ p (fibreMap (fun x => fderiv ℝ (b x)) η)
  have hd : ∀ ζ, ‖j ζ‖ < r → DifferentiableAt ℝ (quasilinear μ p a b j ds dt) ζ ∧
      ∀ h, fderiv ℝ (quasilinear μ p a b j ds dt) ζ h =
        ds h + (A (j ζ) (dt h) + B (j ζ) (j h) (dt ζ)) + C (j ζ) (ℓ h) := fun ζ hζ => by
    have h₁ := ((fibreMul μ p).hasFDerivAt.comp ζ ((ha.hasFDerivAt_fibreMap hζ).comp ζ
      j.hasFDerivAt)).clm_apply dt.hasFDerivAt
    have h₂ : HasFDerivAt (quasilinear μ p a b j ds dt) _ ζ :=
      (ds.hasFDerivAt.add h₁).add (hb.hasFDerivAt_fibreLp hcompat hξ₀ h₀ hζ)
    refine ⟨h₂.differentiableAt, fun h => ?_⟩
    rw [h₂.fderiv]
    simp only [A, B, C, add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.flip_apply]
  have hU : ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : α → V → G},
      IsSmoothFibreFamily g r → ContinuousAt (fibreMap g) (j ξ) := fun hg =>
    hg.continuousOn_fibreMap.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hξ))
  have hA : ContinuousAt A (j ξ) := (fibreMul μ p).continuous.continuousAt.comp (hU ha)
  have hB : ContinuousAt B (j ξ) :=
    continuousAt_const.clm_comp (fibreApply.continuous.continuousAt.comp (hU ha.fderiv))
  have hC : ContinuousAt C (j ξ) := (fibreMul μ p).continuous.continuousAt.comp (hU hb.fderiv)
  obtain ⟨e, he, hedt, heℓ⟩ : ∃ e > 0, e * ‖dt‖ ≤ ε / 2 ∧ e * ‖ℓ‖ ≤ ε / 2 := by
    have h : ∀ N : ℝ, 0 ≤ N → ∀ᶠ e in 𝓝[>] (0 : ℝ), e * N ≤ ε / 2 := fun N _ =>
      ((by fun_prop : Continuous fun e : ℝ => e * N).tendsto' 0 0 (zero_mul N) |>.mono_left
        nhdsWithin_le_nhds).eventually_le_const (half_pos hε)
    exact ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      ((h _ (norm_nonneg dt)).and (h _ (norm_nonneg ℓ)))).exists
  obtain ⟨δ₀, hδ₀, hclose⟩ := Metric.eventually_nhds_iff.1
    (((Metric.tendsto_nhds.1 hA e he).and (Metric.tendsto_nhds.1 hC e he)).and
      ((Metric.tendsto_nhds.1 hB 1 one_pos).and (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hξ))))
  have hK : 0 < ‖B (j ξ)‖ + 1 := by positivity
  refine ⟨min (δ₀ / 2) (ε / (‖B (j ξ)‖ + 1)), lt_min (half_pos hδ₀) (div_pos hε hK),
    fun ζ h hζ hh => ?_⟩
  obtain ⟨⟨hAt, hCt⟩, hBt, hball⟩ := hclose (show dist (j ζ) (j ξ) < δ₀ by
    rw [dist_eq_norm]
    exact (hζ.trans (min_le_left _ _)).trans_lt (half_lt_self hδ₀))
  rw [dist_eq_norm] at hAt hCt hBt
  obtain ⟨hdiff, hζv⟩ := hd ζ (mem_ball_zero_iff.1 hball)
  refine ⟨hdiff, ?_⟩
  rw [hζv, (hd ξ hξ).2]
  have h1 : ‖(A (j ζ) - A (j ξ)) (dt h)‖ ≤ ε / 2 * ‖h‖ :=
    ((A (j ζ) - A (j ξ)).le_opNorm _).trans ((mul_le_mul hAt.le (dt.le_opNorm h) (norm_nonneg _)
      he.le).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hedt (norm_nonneg h)))
  have h2 : ‖(C (j ζ) - C (j ξ)) (ℓ h)‖ ≤ ε / 2 * ‖h‖ :=
    ((C (j ζ) - C (j ξ)).le_opNorm _).trans ((mul_le_mul hCt.le (ℓ.le_opNorm h) (norm_nonneg _)
      he.le).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right heℓ (norm_nonneg h)))
  have hsmall : ‖j h‖ * (‖B (j ξ)‖ + 1) ≤ ε :=
    (le_div_iff₀ hK).1 (hh.trans (min_le_right _ _))
  have hb' : ∀ η, ‖B η‖ ≤ ‖B (j ξ)‖ + 1 → ∀ w, ‖B η (j h) w‖ ≤ ε * ‖w‖ := fun η hη w =>
    ((B η (j h)).le_opNorm w).trans (mul_le_mul_of_nonneg_right (((B η).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right hη (norm_nonneg _)).trans (by rwa [mul_comm]))) (norm_nonneg w))
  have h3 := hb' (j ζ) (by linarith [norm_le_norm_add_norm_sub' (B (j ζ)) (B (j ξ))]) (dt ζ)
  have h4 := hb' (j ξ) (by linarith) (dt ξ)
  rw [sub_apply] at h1 h2
  calc _ = ‖(A (j ζ) (dt h) - A (j ξ) (dt h)) + (C (j ζ) (ℓ h) - C (j ξ) (ℓ h)) +
        (B (j ζ) (j h) (dt ζ) - B (j ξ) (j h) (dt ξ))‖ := by congr 1; abel
    _ ≤ ε / 2 * ‖h‖ + ε / 2 * ‖h‖ + (ε * ‖dt ζ‖ + ε * ‖dt ξ‖) :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2))
          ((norm_sub_le _ _).trans (add_le_add h3 h4)))
    _ = _ := by ring

/-- The first order remainder of a quasilinear map is small with the bound of the values of the
increment, up to a multiple of its norm. -/
theorem exists_norm_quasilinear_sub_fderiv_le (ha : IsSmoothFibreFamily a r)
    (hb : IsSmoothFibreFamily b r)
    (hcompat : ∀ h : W, ∀ᵐ x ∂μ, ∀ v ∈ ball (0 : V) r,
      fderiv ℝ (b x) v (j h x) = fderiv ℝ (b x) v (ℓ h x))
    {ξ₀ : W} (hξ₀ : ‖j ξ₀‖ < r) (h₀ : MemLp (fun x => b x (j ξ₀ x)) p μ) {ξ : W}
    (hξ : ‖j ξ‖ < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : W, ‖j h‖ ≤ δ →
      ‖quasilinear μ p a b j ds dt (ξ + h) - quasilinear μ p a b j ds dt ξ -
        fderiv ℝ (quasilinear μ p a b j ds dt) ξ h‖ ≤ ε * (1 + ‖h‖) := by
  set K := 2 * ‖dt ξ‖ + ‖dt‖ + 1
  have hK : 0 < K := by positivity
  obtain ⟨δ, hδ, hest⟩ := exists_norm_fderiv_quasilinear_sub_le (ds := ds) (dt := dt) ha hb
    hcompat hξ₀ h₀ hξ (div_pos hε hK)
  refine ⟨δ, hδ, fun h hh => ?_⟩
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (quasilinear μ p a b j ds dt) (ξ + t • h) ∧
      ‖fderiv ℝ (quasilinear μ p a b j ds dt) (ξ + t • h) h -
        fderiv ℝ (quasilinear μ p a b j ds dt) ξ h‖ ≤ ε * (1 + ‖h‖) := fun t ht => by
    have hjt : ‖j (ξ + t • h) - j ξ‖ ≤ δ := by
      rw [map_add, add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hh
    refine ⟨(hest _ h hjt hh).1, (hest _ h hjt hh).2.trans ?_⟩
    have hdt : ‖dt (ξ + t • h)‖ ≤ ‖dt ξ‖ + ‖dt‖ * ‖h‖ := by
      rw [map_add, map_smul]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (dt.le_opNorm h)
    calc ε / K * (‖h‖ + ‖dt (ξ + t • h)‖ + ‖dt ξ‖) ≤ ε / K * (K * (1 + ‖h‖)) :=
          mul_le_mul_of_nonneg_left (by
            nlinarith [norm_nonneg (dt ξ), norm_nonneg dt, norm_nonneg h,
              mul_nonneg (norm_nonneg (dt ξ)) (norm_nonneg h)]) (by positivity)
      _ = ε * (1 + ‖h‖) := by field_simp
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ =>
      quasilinear μ p a b j ds dt (ξ + t • h) - t • fderiv ℝ (quasilinear μ p a b j ds dt) ξ h)
      (fderiv ℝ (quasilinear μ p a b j ds dt) (ξ + t • h) h -
        fderiv ℝ (quasilinear μ p a b j ds dt) ξ h) (Icc 0 1) t := fun t ht => by
    have h1 := (hseg t ht).1.hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const h).const_add ξ)
    have h2 := h1.sub ((hasDerivAt_id t).smul_const
      (fderiv ℝ (quasilinear μ p a b j ds dt) ξ h))
    simpa [Function.comp_def, Pi.sub_def] using h2.hasDerivWithinAt
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' hg fun t ht =>
    (hseg t (Ico_subset_Icc_self ht)).2
  simpa [sub_right_comm] using key

/-- The first order remainder of a composite with an affine map is that of the outer map. -/
theorem sub_fderiv_apply_eq_of_comp {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X → Z} {N : Y → Z} {Λ : X → Y} {Λ' : X →L[ℝ] Y} {x : X} (hΛ : HasFDerivAt Λ Λ' x)
    (hadd : ∀ h, Λ (x + h) = Λ x + Λ' h) (hN : DifferentiableAt ℝ N (Λ x))
    (heq : f =ᶠ[𝓝 x] N ∘ Λ) {h : X} (hh : f (x + h) = N (Λ (x + h))) :
    f (x + h) - f x - fderiv ℝ f x h =
      N (Λ x + Λ' h) - N (Λ x) - fderiv ℝ N (Λ x) (Λ' h) := by
  rw [heq.fderiv_eq, (hN.hasFDerivAt.comp x hΛ).fderiv, ContinuousLinearMap.comp_apply, hh,
    heq.eq_of_nhds, hadd]
  rfl

namespace TR

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {U : Set P} {ρ R : ℝ} {a : LeadCoeff d P} {b : ZeroCoeff d P}

/-- Where the coefficients split, the equation of a strip is the quasilinear map of the two
families at the shifted and scaled parameter. -/
theorem stripMap_eq_quasilinear (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : IsSmoothStripCoeff U ρ R a b) {c₀ : P} {k : ℝ} (hk : k ≠ 0)
    (hin : ∀ w ∈ ball (0 : P × (Fin d → ℂ)) ρ,
      (c₀ + k • w.1, w.2) ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ)
    {a₁ : ℝ × ℝ → P × (Fin d → ℂ) → (Fin d → ℂ) × (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {b₁ : ℝ × ℝ → P × (Fin d → ℂ) → (Fin d → ℂ)}
    (ha : IsSmoothFibreFamily a₁ ρ) (hb : IsSmoothFibreFamily b₁ ρ)
    (hpt : ∀ x ∈ strip, ∀ (w : P) (ju : Jet d), (w, ju.1) ∈ ball (0 : P × (Fin d → ℂ)) ρ →
      jetExpr a b x (c₀ + k • w, ju) =
        ju.2.1 + a₁ x (w, ju.1) (leadSlot ju) + b₁ x (w, ju.1))
    {ℓ : P × StripSections d p →L[ℝ] Lp (P × (Fin d → ℂ)) p (volume.restrict strip)}
    (hcompat : ∀ h : P × StripSections d p, ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip,
      ∀ w ∈ ball (0 : P × (Fin d → ℂ)) ρ,
        fderiv ℝ (b₁ x) w (paramEval hp hp' h x) = fderiv ℝ (b₁ x) w (ℓ h x))
    (hzero : ‖paramEval (P := P) (d := d) hp hp' 0‖ < ρ)
    (h₀ : MemLp (fun x => b₁ x (paramEval (P := P) (d := d) hp hp' 0 x)) p
      (volume.restrict strip))
    {z : P × StripSections d p} (hz : ‖paramEval hp hp' (rescale c₀ k z)‖ < ρ) :
    stripMap a b z = quasilinear (volume.restrict strip) p a₁ b₁
      (paramEval (P := P) (d := d) hp hp') stripDs stripLeadSlot (rescale c₀ k z) := by
  have hback : c₀ + k • (rescale c₀ k z).1 = z.1 := by simp [rescale, hk]
  have hmem : z ∈ stripDomain U ρ := by
    refine (mem_stripDomain_iff hp hp').2 ⟨?_, ?_⟩
    · have := hin _ (mem_ball_zero_iff.2
        (((paramEval hp hp' (rescale c₀ k z)).norm_coe_le_norm (0, 0)).trans_lt hz))
      simpa [paramEval_apply, hback] using this.1
    · refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x => ?_) hz
      exact le_trans (norm_snd_le (paramEval hp hp' (rescale c₀ k z) x))
        ((paramEval hp hp' (rescale c₀ k z)).norm_coe_le_norm x)
  refine Lp.ext ((hab.stripMap_ae hp hp' hmem).trans ?_)
  filter_upwards [coeFn_quasilinear (ds := stripDs) (dt := stripLeadSlot) ha hb hcompat hzero h₀
    hz, stripDs_ae (rescale c₀ k z), stripLeadSlot_ae (rescale c₀ k z), ae_jet_mem_ball hp hp' hz]
    with x h₁ h₂ h₃ hx
  rw [h₁, h₂, h₃, hx.2.1, ← hpt x hx.1 _ _ hx.2.2, hback]
  rfl

omit [FiniteDimensional ℝ P] in
/-- The bound of a scaled increment. -/
theorem norm_rescaleDeriv_apply_le {k : ℝ} (hk : 0 < k) (h : P × StripSections d p) :
    ‖rescaleDeriv k h‖ ≤ max 1 k⁻¹ * ‖h‖ := by
  refine max_le ?_ ((norm_snd_le h).trans
    (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)))
  show ‖k⁻¹ • h.1‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hk)]
  exact mul_le_mul (le_max_right _ _) (norm_fst_le h) (norm_nonneg _)
    (zero_le_one.trans (le_max_left _ _))

omit [FiniteDimensional ℝ P] in
/-- The bound of the values of a scaled increment. -/
theorem norm_paramEval_rescaleDeriv_le (hp : 2 < p) (hp' : p ≠ ⊤) {k δ : ℝ} (hk : 0 < k)
    (hδ : 0 ≤ δ) {h : P × StripSections d p} (h₁ : ‖h.1‖ ≤ k * δ)
    (h₂ : ∀ x, ‖CR.rep h.2 x‖ ≤ δ) : ‖paramEval hp hp' (rescaleDeriv k h)‖ ≤ δ := by
  refine (BoundedContinuousFunction.norm_le hδ).2 fun x => ?_
  rw [paramEval_apply]
  refine max_le ?_ (h₂ _)
  show ‖k⁻¹ • h.1‖ ≤ δ
  rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hk), inv_mul_le_iff₀ hk]

/-- **The first order remainder of the equation of a strip is small with the bound of the values
of the increment**, up to a multiple of its norm. -/
theorem IsSmoothStripCoeff.exists_norm_stripMap_sub_fderiv_le (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : IsSmoothStripCoeff U ρ R a b) {z₀ : P × StripSections d p}
    (hz₀ : z₀ ∈ stripDomain U ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : P × StripSections d p, ‖h.1‖ ≤ δ → (∀ x, ‖CR.rep h.2 x‖ ≤ δ) →
      ‖stripMap a b (z₀ + h) - stripMap a b z₀ - fderiv ℝ (stripMap a b) z₀ h‖ ≤
        ε * (1 + ‖h‖) := by
  let iG : NormedAddCommGroup (StripSections d p) := inferInstance
  let iS : NormedSpace ℝ (StripSections d p) := inferInstance
  obtain ⟨hc₀, hξ₀⟩ := (mem_stripDomain_iff hp hp').1 hz₀
  obtain ⟨δ₁, hδ₁, hδU⟩ := Metric.isOpen_iff.1 hab.isOpen z₀.1 hc₀
  have hρ := hab.radius_pos
  obtain ⟨k, hk0, hkρ⟩ : ∃ k, 0 < k ∧ k * ρ = δ₁ :=
    ⟨δ₁ / ρ, div_pos hδ₁ hρ, div_mul_cancel₀ δ₁ hρ.ne'⟩
  have hin : ∀ w ∈ ball (0 : P × (Fin d → ℂ)) ρ,
      (z₀.1 + k • w.1, w.2) ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ := by
    intro w hw
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hw
    refine ⟨hδU ?_, mem_ball_zero_iff.2 hw.2⟩
    rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos hk0, ← hkρ]
    exact mul_lt_mul_of_pos_left hw.1 hk0
  obtain ⟨a₁, b₁, ha, hb, hfar, hpt⟩ := exists_split_families hab hin
  obtain ⟨ℓ, hℓ⟩ := exists_paramLift (P := P) (d := d) (p := p) |R|
  have hcompat := fderiv_paramEval_eq hp hp' hfar hℓ
  have hzero : ‖paramEval (P := P) (d := d) hp hp' 0‖ < ρ := by rwa [map_zero, norm_zero]
  have h₀ : MemLp (fun x => b₁ x (paramEval (P := P) (d := d) hp hp' 0 x)) p
      (volume.restrict strip) := by
    simpa using memLp_zero_value hρ hb hfar
  let N := quasilinear (volume.restrict strip) p a₁ b₁ (paramEval (P := P) (d := d) hp hp')
    stripDs stripLeadSlot
  let Λ := rescale (d := d) (p := p) z₀.1 k
  have hΛ₀ : Λ z₀ = (0, z₀.2) := by simp [Λ, rescale]
  have hΛadd : ∀ h, Λ (z₀ + h) = Λ z₀ + rescaleDeriv k h := fun h => by
    simp [Λ, rescale, rescaleDeriv]
  have hΛj : ‖paramEval hp hp' (Λ z₀)‖ < ρ := by
    rw [hΛ₀]
    refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x => ?_) hξ₀
    rw [paramEval_apply]
    exact max_le (norm_zero.trans_le (norm_nonneg _)) (norm_rep_le_stripEval hp hp' _ _)
  have heq : ∀ z, ‖paramEval hp hp' (Λ z)‖ < ρ → stripMap a b z = N (Λ z) := fun z hz =>
    stripMap_eq_quasilinear hp hp' hab hk0.ne' hin ha hb hpt hcompat hzero h₀ hz
  have hopen : IsOpen {z | ‖paramEval hp hp' (Λ z)‖ < ρ} :=
    isOpen_lt ((paramEval hp hp').continuous.comp (contDiff_rescale _ _).continuous).norm
      continuous_const
  have hNd : ContDiffOn ℝ ∞ N (paramEval (P := P) (d := d) hp hp' ⁻¹' ball 0 ρ) :=
    contDiffOn_quasilinear ha hb hcompat hzero h₀
  have hN : DifferentiableAt ℝ N (Λ z₀) :=
    (hNd.contDiffAt ((isOpen_ball.preimage (paramEval hp hp').continuous).mem_nhds
      (mem_ball_zero_iff.2 hΛj))).differentiableAt (by simp)
  have hev : stripMap a b =ᶠ[𝓝 z₀] N ∘ Λ := Filter.mem_of_superset (hopen.mem_nhds hΛj) heq
  have hL : 1 ≤ max 1 k⁻¹ := le_max_left _ _
  obtain ⟨δ, hδ, hest⟩ := exists_norm_quasilinear_sub_fderiv_le (ds := stripDs)
    (dt := stripLeadSlot) ha hb hcompat hzero h₀ hΛj (div_pos hε (one_pos.trans_le hL))
  obtain ⟨δ', hδ'e⟩ : ∃ δ', δ' = min δ ((ρ - ‖paramEval hp hp' (Λ z₀)‖) / 2) := ⟨_, rfl⟩
  have hδ' : 0 < δ' := hδ'e ▸ lt_min hδ (by linarith)
  refine ⟨min δ' (k * δ'), lt_min hδ' (by positivity), fun h h₁ h₂ => ?_⟩
  have hj : ‖paramEval hp hp' (rescaleDeriv k h)‖ ≤ δ' :=
    norm_paramEval_rescaleDeriv_le hp hp' hk0 hδ'.le (h₁.trans (min_le_right _ _))
      fun x => (h₂ x).trans (min_le_left _ _)
  have hj₂ : ‖paramEval hp hp' (Λ (z₀ + h))‖ < ρ := by
    rw [hΛadd, map_add]
    exact (norm_add_le _ _).trans_lt
      (by linarith [hj, hδ'e, min_le_right δ ((ρ - ‖paramEval hp hp' (Λ z₀)‖) / 2)])
  rw [sub_fderiv_apply_eq_of_comp (hasFDerivAt_rescale _ _ _) hΛadd hN hev (heq _ hj₂)]
  refine (hest _ (hj.trans (hδ'e.trans_le (min_le_left _ _)))).trans ?_
  calc ε / max 1 k⁻¹ * (1 + ‖rescaleDeriv k h‖) ≤ ε / max 1 k⁻¹ * (max 1 k⁻¹ * (1 + ‖h‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : ‖rescaleDeriv k h‖ ≤ max 1 k⁻¹ * ‖h‖ := norm_rescaleDeriv_apply_le hk0 h
        linarith
    _ = ε * (1 + ‖h‖) := by field_simp

end TR

end FloerAnalysis
