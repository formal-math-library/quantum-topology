/-
Flat almost complex structures on an open part of the resolved conifold.
-/
import Canon.Lemmas.BareCurves.Path.FlatMap
import Canon.Lemmas.BareCurves.Path.Slope
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldEmbedding

/-!
# Flat structures on an open part

A manifold that is embedded onto the resolved conifold has an open part that is the cotangent bundle
of three-space, without its zero section.  There are almost complex structures on this part that
turn the fibres into the base, with a slope.

## Main results

* `BareCurves.exists_flatCoordinates`: the coordinates of the open part.
* `BareCurves.exists_flatStructure`: the almost complex structures.
* `BareCurves.exists_forall_sq_norm_fderiv_flatPoint_le`: they bound the energy.
-/

open ConifoldTransition Function KnotContact Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The flat structures bound the energy over bounded parts of three-space, off the zero section. -/
theorem exists_forall_sq_norm_fderiv_flatPoint_le {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h) (R : ℝ) :
    ∃ C ≥ 0, ∀ q : Phase, ‖q.1‖ ≤ R → h ≤ ‖q.2‖ → ∀ v, ‖fderiv ℝ flatPoint q v‖ ^ 2 ≤
      C * phaseForm ![v, slopeStructure (κ * ‖q.2‖) v] := by
  have hO : IsOpen {q : Phase | q.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have hs {q : Phase} (hq : q.2 ≠ 0) : ContDiffAt ℝ ∞ flatPoint q :=
    contDiffOn_flatPoint.contDiffAt (hO.mem_nhds hq)
  have hK : IsCompact (closedBall (0 : Space) R ×ˢ sphere (0 : Space) h) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have h0 {q : Phase} (hq : q ∈ closedBall (0 : Space) R ×ˢ sphere (0 : Space) h) : q.2 ≠ 0 :=
    ne_of_mem_sphere hq.2 hh.ne'
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ flatPoint) fun q hq =>
    ((hs (h0 hq)).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  refine ⟨M ^ 2 * max (κ * h) (κ * h)⁻¹, by positivity, fun q hq hqh v => ?_⟩
  obtain ⟨s, hs0, hsq⟩ : ∃ s ≥ 0, Real.exp s * h = ‖q.2‖ :=
    ⟨Real.log (‖q.2‖ / h), Real.log_nonneg ((one_le_div hh).2 hqh), by
      rw [Real.exp_log (div_pos (hh.trans_le hqh) hh), div_mul_cancel₀ _ hh.ne']⟩
  let T : Phase →L[ℝ] Phase := (ContinuousLinearMap.fst ℝ Space Space).prod
    (Real.exp s • ContinuousLinearMap.snd ℝ Space Space)
  let S : Coord →L[ℝ] Coord := (ContinuousLinearMap.fst ℝ _ _).prod
    (Real.exp (s / 2) • ContinuousLinearMap.snd ℝ _ _)
  obtain ⟨q, rfl⟩ : ∃ p, T p = q := ⟨(q.1, Real.exp (-s) • q.2), Prod.ext rfl (by
    simp [T, smul_smul, ← Real.exp_add])⟩
  obtain ⟨v, rfl⟩ : ∃ w, T w = v := ⟨(v.1, Real.exp (-s) • v.2), Prod.ext rfl (by
    simp [T, smul_smul, ← Real.exp_add])⟩
  have hqK : q ∈ closedBall (0 : Space) R ×ˢ sphere (0 : Space) h := by
    refine ⟨mem_closedBall_zero_iff.2 hq, mem_sphere_zero_iff_norm.2 ?_⟩
    have h1 : Real.exp s * h = Real.exp s * ‖q.2‖ := by
      rw [hsq]
      simp [T, norm_smul]
    exact (mul_left_cancel₀ (Real.exp_pos s).ne' h1).symm
  have h1 : fderiv ℝ flatPoint (T q) (T v) = S (fderiv ℝ flatPoint q v) := by
    have h2 : flatPoint ∘ T = S ∘ flatPoint := funext fun p => flatPoint_smul p s
    have h3 := ((hs (q := T q) (smul_ne_zero (Real.exp_pos s).ne' (h0 hqK))).differentiableAt
      (by simp)).hasFDerivAt.comp q T.hasFDerivAt
    have h4 := S.hasFDerivAt.comp q ((hs (h0 hqK)).differentiableAt (by simp)).hasFDerivAt
    exact DFunLike.congr_fun (h3.unique (h2 ▸ h4)) v
  have h2 : ‖fderiv ℝ flatPoint q v‖ ≤ M * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hM q hqK)
  have h3 := StatementNotions.CurveArea.norm_flow_le hs0 (fderiv ℝ flatPoint q v)
  have h4 : Real.exp s * ‖v‖ ^ 2 ≤ max (κ * h) (κ * h)⁻¹ *
      phaseForm ![T v, slopeStructure (κ * ‖(T q).2‖) (T v)] := by
    have hκh : 0 < κ * h := mul_pos hκ hh
    have h5 : phaseForm ![T v, slopeStructure (κ * ‖(T q).2‖) (T v)] =
        Real.exp s * ((κ * h)⁻¹ * ‖v.2‖ ^ 2 + κ * h * ‖v.1‖ ^ 2) := by
      rw [phaseForm_apply_slopeStructure, ← hsq, show (T v).2 = Real.exp s • v.2 from rfl,
        show (T v).1 = v.1 from rfl, norm_smul, Real.norm_eq_abs, Real.abs_exp]
      field_simp
    have h6 : ‖v‖ ^ 2 ≤ ‖v.2‖ ^ 2 + ‖v.1‖ ^ 2 := by
      rcases max_choice ‖v.1‖ ‖v.2‖ with h | h <;> rw [Prod.norm_def, h] <;>
        linarith [sq_nonneg ‖v.1‖, sq_nonneg ‖v.2‖]
    rw [h5, mul_left_comm, mul_add, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left (h6.trans (add_le_add ?_ ?_)) (Real.exp_pos s).le <;>
      refine le_mul_of_one_le_left (sq_nonneg _) ?_
    · rw [← div_eq_mul_inv, one_le_div hκh]
      exact le_max_left _ _
    · rw [← div_le_iff₀ hκh, one_div]
      exact le_max_right _ _
  rw [h1]
  have h5 : Real.exp (s / 2) ^ 2 = Real.exp s := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  calc ‖S (fderiv ℝ flatPoint q v)‖ ^ 2 ≤ (Real.exp (s / 2) * (M * ‖v‖)) ^ 2 := by
        gcongr
        exact h3.trans (by gcongr)
    _ = M ^ 2 * (Real.exp s * ‖v‖ ^ 2) := by
        rw [mul_pow, h5]
        ring
    _ ≤ _ := by
        rw [mul_assoc]
        gcongr

/-- The structure with a slope depends smoothly on the slope. -/
private theorem contDiffAt_slopeStructure {c : ℝ} (hc : c ≠ 0) :
    ContDiffAt ℝ ∞ slopeStructure c := by
  have h : slopeStructure = fun c : ℝ =>
      c⁻¹ • (ContinuousLinearMap.snd ℝ Space Space).prod (0 : Phase →L[ℝ] Space) -
        c • (0 : Phase →L[ℝ] Space).prod (ContinuousLinearMap.fst ℝ Space Space) := by
    ext c v <;> simp [slopeStructure_apply]
  rw [h]
  exact ((contDiffAt_inv ℝ hc).smul contDiffAt_const).sub (contDiffAt_id.smul contDiffAt_const)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}
  (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e) (hr : range e = resolvedConifold)

include he hr

/-- The open part that is the cotangent bundle of three-space has smooth coordinates. -/
theorem exists_flatCoordinates : ∃ (U : Set X) (ψ : X → Phase), IsOpen U ∧
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Phase) ∞ ψ U ∧ (∀ x ∈ U, (ψ x).2 ≠ 0 ∧ e x = flatPoint (ψ x)) ∧
      ∀ x q, q.2 ≠ 0 → e x = flatPoint q → x ∈ U := by
  obtain ⟨φ, hφ, hs, hi, ho, hb⟩ := exists_flatMap he hr
  have hO : IsOpen {q : Phase | q.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have hψ : ∀ q : Phase, q.2 ≠ 0 → invFunOn φ {q | q.2 ≠ 0} (φ q) = q := fun q hq =>
    hi.leftInvOn_invFunOn hq
  refine ⟨φ '' {q | q.2 ≠ 0}, invFunOn φ {q | q.2 ≠ 0}, ho _ hO Subset.rfl, ?_, ?_,
    fun x q hq h => ⟨q, hq, he.isEmbedding.injective ((hφ q hq).trans h.symm)⟩⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨Φ, hqΦ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.eventually_of_mem (hO.mem_nhds hq) fun q hq => (hs q hq).contMDiffAt (hO.mem_nhds hq))
      (hb q hq)
    have h1 : φ q ∈ Φ.target := (hΦ hqΦ).symm ▸ Φ.map_source hqΦ
    have h2 := Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds h1)
    have h3 : Φ.symm (φ q) = q := (congrArg Φ.symm (hΦ hqΦ)).trans (Φ.left_inv hqΦ)
    refine (h2.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [Φ.open_target.mem_nhds h1, h2.continuousAt.preimage_mem_nhds (hO.mem_nhds
      (show Φ.symm (φ q) ∈ {q : Phase | q.2 ≠ 0} from h3.symm ▸ hq))] with x hx hx'
    have h4 : φ (Φ.symm x) = x := (hΦ (Φ.map_target hx)).trans (Φ.right_inv hx)
    exact (congrArg _ h4.symm).trans (hψ _ hx')
  · rintro _ ⟨q, hq, rfl⟩
    rw [hψ q hq]
    exact ⟨hq, hφ q hq⟩

variable {U : Set X} {ψ : X → Phase} (hU : IsOpen U) (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Phase) ∞ ψ U)
  (hψe : ∀ x ∈ U, (ψ x).2 ≠ 0 ∧ e x = flatPoint (ψ x))

include hU hψ hψe

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] he hr in
/-- The derivative of these coordinates. -/
theorem fderiv_flatPoint_mfderiv {x : X} (hx : x ∈ U) (v : TangentSpace 𝓘(ℝ, E) x) :
    fderiv ℝ flatPoint (ψ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ x v) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v := by
  have h1 : e =ᶠ[𝓝 x] flatPoint ∘ ψ := 
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => (hψe y hy).2
  have h2 := contDiffOn_flatPoint.contDiffAt
    ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds (hψe x hx).1)
  have h3 := mfderiv_comp x (h2.contMDiffAt.mdifferentiableAt (by simp))
    ((hψ.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
  rw [h1.mfderiv_eq, h3, mfderiv_eq_fderiv]
  rfl

omit [FiniteDimensional ℝ E] hr in
/-- The coordinates are immersions. -/
theorem injective_mfderiv_flatCoordinates {x : X} (hx : x ∈ U) :
    Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ x) := fun v w hvw =>
  he.isImmersion.injective_mfderiv (by simp) x (by
    rw [← fderiv_flatPoint_mfderiv hU hψ hψe hx, ← fderiv_flatPoint_mfderiv hU hψ hψe hx, hvw])

/-- **Flat structures**: on the open part there are fields of complex structures that turn the
fibres into the base, with any slope.  They depend smoothly on the slope. -/
theorem exists_flatStructure : ∃ B : ℝ → EndoField E X,
    (∀ c, ∀ x ∈ U, ∀ v, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ x (B c x v) : Phase) =
      slopeStructure c (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ x v)) ∧
      ∀ {f : ℝ × X → ℝ}, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ f (univ ×ˢ U) →
        (∀ q ∈ univ ×ˢ U, f q ≠ 0) →
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
          (fun q : ℝ × X => Bundle.TotalSpace.mk'
            (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
            (B (f q) q.2)) (univ ×ˢ U) := by
  have hinj (x : X) (hx : x ∈ U) := injective_mfderiv_flatCoordinates he hU hψ hψe hx
  have hex (c : ℝ) (x : X) : ∃ B : E →L[ℝ] E, x ∈ U → ∀ v : E,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ x (B v) : Phase) =
        slopeStructure c (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ x v) := by
    by_cases hx : x ∈ U
    · let D : E →L[ℝ] Phase := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ x
      have hD : Module.finrank ℝ E = Module.finrank ℝ Phase := by
        rw [finrank_eq_six he hr]
        simp
      let D' := LinearEquiv.ofInjectiveOfFinrankEq D.toLinearMap (hinj x hx) hD
      refine ⟨LinearMap.toContinuousLinearMap (D'.symm.toLinearMap ∘ₗ
        (slopeStructure c).toLinearMap ∘ₗ D.toLinearMap), fun _ v => ?_⟩
      exact D'.apply_symm_apply _
    · exact ⟨0, fun h => (hx h).elim⟩
  choose B hB using hex
  refine ⟨B, fun c x hx => hB c x hx, ?_⟩
  rintro f hf hf0 ⟨t, x⟩ hx
  have hx' : (univ : Set ℝ) ×ˢ U ∈ 𝓝 (t, x) := prod_mem_nhds Filter.univ_mem (hU.mem_nhds hx.2)
  refine (contMDiffAt_endomorphismField_family (e := fun _ : ℝ => ψ)
    (A := fun t x => slopeStructure (f (t, x))) (J := fun t x => B (f (t, x)) x)
    ((hψ.contMDiffAt (hU.mem_nhds hx.2)).comp (t, x) contMDiffAt_snd) (hinj x hx.2)
    ((contDiffAt_slopeStructure (hf0 _ hx)).contMDiffAt.comp (t, x) (hf.contMDiffAt hx'))
      ?_).contMDiffWithinAt
  filter_upwards [hx'] with q hq
  exact hB _ q.2 hq.2

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] hr hU hψ in
/-- The parts over bounded parts of three-space, off the zero section, are closed. -/
theorem isClosed_flatCoordinates (hψU : ∀ x q, q.2 ≠ 0 → e x = flatPoint q → x ∈ U) (R : ℝ) {h : ℝ}
    (hh : 0 < h) : IsClosed {x | x ∈ U ∧ ‖(ψ x).1‖ ≤ R ∧ h ≤ ‖(ψ x).2‖} := by
  have hc := he.isEmbedding.continuous
  refine isClosed_of_closure_subset fun x₀ hx₀ => ?_
  let O : Set X := {x | level (e x) < level (e x₀) + 1}
  have hO : IsOpen O := isOpen_lt (contDiff_level.continuous.comp hc) continuous_const
  let K : Set Phase := closedBall 0 R ×ˢ (closedBall 0 (level (e x₀) + 1) ∩
    {y | h ≤ ‖y‖})
  have hK : IsCompact K := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm))
  have hK0 : K ⊆ {q | q.2 ≠ 0} := fun q hq => norm_pos_iff.1 (hh.trans_le hq.2.2)
  have hK' : IsClosed (e ⁻¹' (flatPoint '' K)) :=
    (hK.image_of_continuousOn (contDiffOn_flatPoint.continuousOn.mono hK0)).isClosed.preimage hc
  have h1 : x₀ ∈ e ⁻¹' (flatPoint '' K) := by
    refine hK'.closure_subset_iff.2 ?_ (hO.inter_closure ⟨lt_add_one (level (e x₀)), hx₀⟩)
    rintro x ⟨hxO, hxU, hx1, hx2⟩
    obtain ⟨h3, h4⟩ := hψe x hxU
    refine ⟨ψ x, ⟨mem_closedBall_zero_iff.2 hx1, mem_closedBall_zero_iff.2 ?_, hx2⟩, h4.symm⟩
    have h5 : level (e x) < level (e x₀) + 1 := hxO
    rw [h4, level_flatPoint h3] at h5
    nlinarith [norm_nonneg (ψ x).2, sq_nonneg ‖(ψ x).1‖]
  obtain ⟨q, hq, hqx⟩ := h1
  have h2 := hψU x₀ q (hK0 hq) hqx.symm
  have h3 : ψ x₀ = q := injOn_flatPoint (hψe x₀ h2).1 (hK0 hq)
    ((hψe x₀ h2).2.symm.trans hqx.symm)
  exact ⟨h2, h3 ▸ mem_closedBall_zero_iff.1 hq.1, h3 ▸ hq.2.2⟩

end BareCurves
