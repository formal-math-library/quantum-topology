import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalOpen
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.ExtensionData
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Position
import Canon.CobordismLow.DimensionTwo.Proofs.Generic.LipsStep
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Critical

/-!
# Positive births

At a critical point at which the second vector of the frame spans the kernel of the Hessian the
Hessian on the first vector should be positive.  This is an open condition on critical data.
Together with validity along orbits it makes every critical point with vanishing Hessian on the
second vector one of a framed function, and in a chart of a member along whose second coordinate
the second vector points it is the condition at the lips of the last time.

## Main definitions

* `CobordismLow.DimensionTwo.Framed.CriticalData.HasPositiveBirth`: the condition.

## Main results

* `CobordismLow.DimensionTwo.Framed.hasCriticalPointsIn_isFramed_of_hasPositiveBirth`: with
  validity it gives framed critical points.
* `CobordismLow.DimensionTwo.Framed.IsFrameExtension.isCriticalIn_hasPositiveBirth_iff`: the
  condition read in a chart.
-/

open Set Filter Canon.Bordism
open CobordismLow.Generic (IsChartBound)
open CobordismLow.Opens (value)
open scoped ContDiff Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismLow.DimensionTwo.Framed

namespace CriticalData

variable (J : CriticalData)

/-- If the Hessian vanishes on the second vector and on both vectors, it is positive on the
first. -/
def HasPositiveBirth : Prop := J.hessVV = 0 → J.hessXV = 0 → 0 < J.hessXX

variable {J}

/-- Framed critical points have positive births. -/
theorem IsFramed.hasPositiveBirth (h : J.IsFramed) : J.HasPositiveBirth := fun ha hb ↦ by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, h, -⟩⟩ | ⟨-, h, -⟩
  · exact absurd ha h.ne'
  · simp [det, ha, hb] at h
  · exact absurd ha h.ne
  · exact absurd ha h.ne'
  · exact h
  · exact absurd ha h.ne

end CriticalData

open CriticalData

/-- Positive births are an open condition which reads only the Hessian. -/
theorem isOpenCondition_hasPositiveBirth : IsOpenCondition HasPositiveBirth where
  isOpen := by
    have hc : ∀ v w : ℝ × ℝ, Continuous fun z : CriticalJet ↦ z.1 v w := fun v w ↦ by fun_prop
    simp only [HasPositiveBirth, hessVV, hessXV, hessXX, ofJet, imp_iff_not_or, ofPred_or]
    exact (isOpen_ne_fun (hc _ _) continuous_const).union
      ((isOpen_ne_fun (hc _ _) continuous_const).union (isOpen_lt continuous_const (hc _ _)))
  isKernelDetermined := fun z z' _ h₁ _ _ h ↦ by
    simpa [HasPositiveBirth, hessVV, hessXV, hessXX, ofJet, h₁] using h

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {x : StructuredFamily (fieldStructure labelType) m k b}
  {W : Set (Coords N × Canon.TopologicalSimplex b.len)}
  {f : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N}

/-- **Framed from positive births.** When the extension is valid along orbits and all births are
positive, every critical point with vanishing Hessian on the second vector is framed. -/
theorem hasCriticalPointsIn_isFramed_of_hasPositiveBirth (hN : IsChartBound x.family N)
    (hf : IsValidExtensionOver x W f univ) (hb : HasCriticalPointsIn HasPositiveBirth x) :
    HasCriticalPointsIn (fun J ↦ J.hessVV = 0 → J.IsFramed) x := by
  intro p c hc hcrit ha
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, hq⟩ := exists_inclPoint (hN.zero _ hp)
  subst hq
  have hv := (Slices.fderiv_lastTime_eq_zero_iff hc).1 hcrit
  have hqW : q ∈ W := hf.2.1 ⟨hp, hv⟩
  have hgood := hf.2.2 q ⟨hp, hv⟩ (mem_univ _) hp
  rw [← hf.1.hessVV_eq hN hqW hp hv hc (value x ⟨_, hp⟩).2, ha, isGoodJet_zero_zero] at hgood
  rcases eq_or_ne (criticalData c (value x ⟨_, hp⟩).2).hessXV 0 with hxv | hxv
  · rw [← hf.1.cubic_eq_orbitThird hN hqW hp hv hc _ ha hxv] at hgood
    exact .inr (.inr (.inr (.inl ⟨by simp [CriticalData.det, ha, hxv],
      .inr ⟨ha, hb _ c hc hcrit ha hxv, hgood⟩⟩)))
  · exact .inr (.inl ⟨by simp [CriticalData.det, ha, sq_pos_of_ne_zero hxv],
      .inl ⟨ha.le, left_ne_zero_of_mul hgood.ne'⟩⟩)

/-- At a critical point the second derivative along an affine map is that on the images of the
vectors. -/
theorem fderiv_fderiv_comp_affine {T : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hT : ContDiffAt ℝ ∞ T z)
    (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (hcrit : fderiv ℝ T z = 0) (v w : ℝ × ℝ) :
    fderiv ℝ (fun ξ ↦ fderiv ℝ (fun η ↦ T (z + L η)) ξ w) 0 v =
      fderiv ℝ (fderiv ℝ T) z (L v) (L w) := by
  have hA : ContDiff ℝ ∞ fun η ↦ z + L η := contDiff_const.add L.contDiff
  have h0 : z + L 0 = z := by simp
  have hT₀ : ContDiffAt ℝ ∞ T (z + L 0) := by rwa [h0]
  have hTA : ContDiffAt ℝ ∞ (fun η ↦ T (z + L η)) 0 := hT₀.comp 0 hA.contDiffAt
  rw [fderiv_clm_apply (((hTA.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)))
    |>.differentiableAt one_ne_zero) (differentiableAt_const w)]
  have h := fderiv_fderiv_comp_of_fderiv_eq_zero (t := T) (ψ := fun η ↦ z + L η) (z := 0)
    (hT₀.of_le (WithTop.coe_le_coe.2 le_top))
    (hA.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) (by rwa [h0]) v w
  simpa [Function.comp_def, (L.hasFDerivAt.const_add z).fderiv] using h

/-- The lips jet and the second derivative along the first coordinate, as second derivatives at a
critical point. -/
theorem isLipsValid_iff_of_fderiv_eq_zero {T : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hT : ContDiffAt ℝ ∞ T z) (hcrit : fderiv ℝ T z = 0) :
    IsLipsValid T z ↔ (fderiv ℝ (fderiv ℝ T) z (1, 0) (0, 1) = 0 →
      fderiv ℝ (fderiv ℝ T) z (0, 1) (0, 1) = 0 → 0 < fderiv ℝ (fderiv ℝ T) z (1, 0) (1, 0)) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ T) z :=
    (hT.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero
  have h₂ : ∀ v w : ℝ × ℝ, fderiv ℝ (fun y ↦ fderiv ℝ T y w) z v =
      fderiv ℝ (fderiv ℝ T) z v w := fun v w ↦ by
    rw [fderiv_clm_apply hd (differentiableAt_const w)]
    simp
  have hp : ∀ d, planePartial d T = fun y ↦ fderiv ℝ T y (planeVector d) := fun _ ↦ rfl
  simp only [IsLipsValid, lipsJet, mixedPartial, Function.iterate_zero, id_eq,
    Function.iterate_succ, Function.comp_apply, Prod.mk_eq_zero, hp, planePartial, planeVector, h₂,
    hcrit, zero_apply, true_and, forall_const, and_imp]

/-- The derivatives along the fibres of a family of points of the members are combinations of an
extension of the frame. -/
theorem IsFrameExtension.exists_fibreDeriv_eq (hf : IsFrameExtension x W f)
    (hN : IsChartBound x.family N) {P : Type} [TopologicalSpace P]
    {sec : (ℝ × ℝ) × P → Coords N} {O : Set ((ℝ × ℝ) × P)} (hsec : IsSmoothAlongFibres sec O)
    (hO : IsOpen O) {y : (ℝ × ℝ) × P} (hy : y ∈ O) {s : Canon.TopologicalSimplex b.len}
    (hmem : ∀ e, (e, y.2) ∈ O → inclPoint N (sec (e, y.2), s) ∈ x.family.total)
    (hW : (sec y, s) ∈ W) (hx : inclPoint N (sec y, s) ∈ x.family.total) (v : ℝ × ℝ) :
    ∃ α β : ℝ, fibreDeriv sec y v = α • f (sec y, s) 0 + β • f (sec y, s) 1 := by
  have hd := hsec.hasFDerivAt hy
  have hval : ∀ i, (value x ⟨_, hx⟩).1 i = inclLinear 2 N (f (sec y, s) i) := fun i ↦
    hf.2.2 _ hW hx i
  have hev : {e | inclPoint N (sec (e, y.2), s) ∈ x.family.total} ∈ 𝓝 y.1 :=
    mem_of_superset ((hO.preimage (Continuous.prodMk_left y.2)).mem_nhds hy) hmem
  have hcone : fibreDeriv sec y v ∈ tangentConeAt ℝ
      {e | (e, s) ∈ inclPoint N ⁻¹' x.family.total} (sec y) :=
    tangentConeAt_mono (image_subset_iff.2 fun e he ↦ he)
      (hd.hasFDerivWithinAt.mapsTo_tangent_cone
        (show v ∈ tangentConeAt ℝ {e | inclPoint N (sec (e, y.2), s) ∈ x.family.total} y.1 by
          rw [tangentConeAt_of_mem_nhds hev]; trivial))
  have hvert : inclLinear 2 N (fibreDeriv sec y v) ∈ verticalTangent x.family.total
      (inclPoint N (sec y, s)) := by
    rw [verticalTangent_inclPoint hN.zero]
    exact Submodule.mem_map_of_mem (Submodule.subset_span hcone)
  rw [← Slices.span_frame_eq x ⟨_, hx⟩] at hvert
  obtain ⟨co, hco⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hvert
  refine ⟨co 0, co 1, ?_⟩
  have h := congrArg (projLinear 2 N) hco
  simpa [Fin.sum_univ_two, hval, projLinear_inclLinear] using h.symm

/-- The Hessian of critical data read through a plane map whose second vector is the second unit
vector. -/
theorem hess_of_frameMap {J : CriticalData} {H : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ}
    (hH : ∀ v w, H v w = H w v) {a c : ℝ}
    (hJ : ∀ v w, J.hessian v w = H (frameMap ![(a, c), ((0 : ℝ), (1 : ℝ))] v)
      (frameMap ![(a, c), ((0 : ℝ), (1 : ℝ))] w)) :
    J.hessVV = H (0, 1) (0, 1) ∧ J.hessXV = a * H (1, 0) (0, 1) + c * H (0, 1) (0, 1) ∧
      (J.hessVV = 0 → H (1, 0) (0, 1) = 0 → J.hessXX = a ^ 2 * H (1, 0) (1, 0)) := by
  have hu0 : frameMap ![(a, c), ((0 : ℝ), (1 : ℝ))] (1, 0) =
      a • ((1 : ℝ), (0 : ℝ)) + c • (0, 1) := by
    ext <;> simp [frameMap_apply]
  have hu1 : frameMap ![(a, c), ((0 : ℝ), (1 : ℝ))] (0, 1) = (0, 1) := by
    ext <;> simp [frameMap_apply]
  have hVV : J.hessVV = H (0, 1) (0, 1) := by rw [CriticalData.hessVV, hJ, hu1]
  refine ⟨hVV, ?_, fun ha hb ↦ ?_⟩
  · rw [CriticalData.hessXV, hJ, hu0, hu1]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  · rw [CriticalData.hessXX, hJ, hu0]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hb, (hH _ _).trans hb,
      hVV ▸ ha]
    ring

/-- **Positive births in a chart.** In a chart of a member whose derivative along the second
coordinate at a point is the second vector, births there are positive exactly when the last time
in the chart is valid at the lips there. -/
theorem IsFrameExtension.isCriticalIn_hasPositiveBirth_iff (hf : IsFrameExtension x W f)
    (hN : IsChartBound x.family N) {P : Type} [TopologicalSpace P]
    {sec : (ℝ × ℝ) × P → Coords N} {O : Set ((ℝ × ℝ) × P)} (hsec : IsSmoothAlongFibres sec O)
    (hO : IsOpen O) {y : (ℝ × ℝ) × P} (hy : y ∈ O) {s : Canon.TopologicalSimplex b.len}
    (hmem : ∀ e, (e, y.2) ∈ O → inclPoint N (sec (e, y.2), s) ∈ x.family.total)
    (hW : (sec y, s) ∈ W) (hinj : Function.Injective (fibreDeriv sec y))
    (hv : fibreDeriv sec y (0, 1) = f (sec y, s) 1) (hx : inclPoint N (sec y, s) ∈ x.family.total) :
    IsCriticalIn HasPositiveBirth x ⟨_, hx⟩ ↔
      IsLipsValid (fun e ↦ (sec (e, y.2)).2 1) y.1 := by
  set q : Coords N × Canon.TopologicalSimplex b.len := (sec y, s)
  set T : ℝ × ℝ → ℝ := fun e ↦ (sec (e, y.2)).2 1
  have hsy : ContDiffAt ℝ ∞ (fun e ↦ sec (e, y.2)) y.1 := hsec.1 y hy
  have hT : ContDiffAt ℝ ∞ T y.1 := contDiffAt_pi.1 hsy.snd 1
  have hd := hsec.hasFDerivAt hy
  have hval : ∀ i, (value x ⟨_, hx⟩).1 i = inclLinear 2 N (f q i) := fun i ↦ hf.2.2 q hW hx i
  have hTd : ∀ v, fderiv ℝ T y.1 v = (fibreDeriv sec y v).2 1 := fun v ↦
    DFunLike.congr_fun (((lastTimeLinear N).hasFDerivAt.comp y.1 hd).fderiv) v
  obtain ⟨α, β, hαβ⟩ := hf.exists_fibreDeriv_eq hN hsec hO hy hmem hW hx (1, 0)
  have hα : α ≠ 0 := fun h0 ↦ by
    have h : fibreDeriv sec y (1, 0) = fibreDeriv sec y (β • (0, 1)) := by
      rw [map_smul, hv, hαβ, h0, zero_smul, zero_add]
    simpa using congrArg Prod.fst (hinj h)
  -- the plane through the point with the frame as derivative
  let u : Fin 2 → ℝ × ℝ := ![(α⁻¹, -(α⁻¹ * β)), (0, 1)]
  have hu : ∀ i, fibreDeriv sec y (u i) = f q i := Fin.forall_fin_two.2 ⟨by
    show fibreDeriv sec y (α⁻¹, -(α⁻¹ * β)) = _
    rw [show ((α⁻¹, -(α⁻¹ * β)) : ℝ × ℝ) = α⁻¹ • ((1 : ℝ), (0 : ℝ)) - (α⁻¹ * β) • (0, 1) by
      ext <;> simp, map_sub, map_smul, map_smul, hαβ, hv, smul_add, smul_smul, smul_smul,
      inv_mul_cancel₀ hα, one_smul, add_sub_cancel_right], hv⟩
  have hc : IsFrameChart (fibre x.family.total (inclPoint N q).2) (inclPoint N q).1
      (value x ⟨_, hx⟩).1 (planeChart sec y u) := by
    have h := isFrameChart_planeChart (S := fibre x.family.total s) hsec hO hy
      (v := (value x ⟨_, hx⟩).1) (u := u) (fun e he ↦ ?_) fun i ↦ by rw [hu, hval]
    · simpa [q, inclPoint_eq] using h
    · show (inclLinear 2 N (sec (e, y.2)), s) ∈ x.family.total
      rw [← inclPoint_eq (sec (e, y.2), s)]
      exact hmem e he
  have hframe : ∀ i, ((value x ⟨_, hx⟩).1 i).2 1 = fderiv ℝ T y.1 (u i) := fun i ↦ by
    rw [hTd, hu, hval]
    simp [inclLinear]
  by_cases hcrit : fderiv ℝ T y.1 = 0
  swap
  · refine iff_of_true (fun c hc' h0 ↦ absurd ?_ hcrit) fun hj h₁ ↦ absurd ?_ hcrit
    · have h : ∀ i, fderiv ℝ T y.1 (u i) = 0 := fun i ↦
        (hframe i).symm.trans ((Slices.fderiv_lastTime_eq_zero_iff hc').1 h0 i)
      refine ContinuousLinearMap.ext fun v ↦ ?_
      rw [show v = (v.1 * α) • u 0 + (v.2 + v.1 * β) • u 1 by
        ext <;> (simp [u]; field_simp; try ring), map_add, map_smul, map_smul, h, h]
      simp
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [lipsJet, mixedPartial, Function.iterate_zero, id_eq, Function.iterate_succ,
        Function.comp_apply, planePartial, planeVector, Prod.mk_eq_zero] at hj h₁
      rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • (0, 1) by ext <;> simp, map_add, map_smul,
        map_smul, hj.1, h₁]
      simp
  have hzero : ∀ i, ((value x ⟨_, hx⟩).1 i).2 1 = 0 := fun i ↦ by rw [hframe, hcrit]; simp
  set J := criticalData (planeChart sec y u) (value x ⟨_, hx⟩).2
  have hJ : ∀ v w, J.hessian v w =
      fderiv ℝ (fderiv ℝ T) y.1 (frameMap u v) (frameMap u w) :=
    fderiv_fderiv_comp_affine (T := T) hT (frameMap u) hcrit
  have hsymm := (hT.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp)
  rw [isLipsValid_iff_of_fderiv_eq_zero hT hcrit]
  set H := fderiv ℝ (fderiv ℝ T) y.1
  obtain ⟨hVV, hXV, hXX⟩ := hess_of_frameMap (J := J) (H := H) hsymm.eq hJ
  have hpos : (0 : ℝ) < α⁻¹ ^ 2 := by positivity
  refine ⟨fun h hb ha ↦ ?_, fun h c hc' h0 ha hb ↦ ?_⟩
  · have hJa : J.hessVV = 0 := hVV.trans ha
    have hJ0 : fderiv ℝ (fun ξ ↦ (planeChart sec y u ξ).2 1) 0 = 0 :=
      (Slices.fderiv_lastTime_eq_zero_iff hc).2 hzero
    have := h _ hc hJ0 hJa (by rw [hXV, hb, ha]; simp)
    rw [hXX hJa hb] at this
    exact (pos_iff_pos_of_mul_pos this).1 hpos
  · have e : ∀ {c'}, IsFrameChart (fibre x.family.total (inclPoint N q).2) (inclPoint N q).1
        (value x ⟨_, hx⟩).1 c' → (criticalData c' (value x ⟨_, hx⟩).2).hessVV = orbitSecond f q ∧
        (criticalData c' (value x ⟨_, hx⟩).2).hessXV =
          fderiv ℝ (fun z ↦ (f (z, q.2) 1).2 1) q.1 (f q 0) ∧
        (criticalData c' (value x ⟨_, hx⟩).2).hessXX =
          fderiv ℝ (fun z ↦ (f (z, q.2) 0).2 1) q.1 (f q 0) := fun hc' ↦
      ⟨hf.hessVV_eq hN hW hx hzero hc' _, (hf.hessXV_eq hN hW hx hzero hc' _).1,
        hf.hessXX_eq hN hW hx hzero hc' _⟩
    have hJa : J.hessVV = 0 := ((e hc).1.trans (e hc').1.symm).trans ha
    have hJb : J.hessXV = 0 := ((e hc).2.1.trans (e hc').2.1.symm).trans hb
    rw [(e hc').2.2, ← (e hc).2.2]
    have ha' : H (0, 1) (0, 1) = 0 := hVV.symm.trans hJa
    have hb' : H (1, 0) (0, 1) = 0 := by
      rw [hXV, ha'] at hJb
      simpa [hα] using hJb
    change 0 < J.hessXX
    rw [hXX hJa hb']
    exact mul_pos hpos (h hb' ha')

end CobordismLow.DimensionTwo.Framed
