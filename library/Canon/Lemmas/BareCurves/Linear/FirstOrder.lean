/-
Operators of order one with small coefficients.
-/
import Canon.Lemmas.BareCurves.Linear.Spaces

/-!
# Small operators of order one

A family of linear differential operators of order one from functions to antilinear forms is small,
as a family of operators of the Banach spaces of functions and of forms, near a parameter where it
is zero.

## Main result

* `BareCurves.eventually_norm_ofForm_le`: the operators are small.
-/

open Filter Set SkeinCount Topology
open scoped ContDiff Manifold

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {n : ℕ}

/-- The smooth functions with values in `ℂ ^ n`. -/
private def smoothMaps (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    (n : ℕ) : Submodule ℝ (S → Fin n → ℂ) where
  carrier := {w | ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ w}
  add_mem' h h' := h.add h'
  zero_mem' := contMDiff_const
  smul_mem' c _ h := (contDiff_const_smul c).contMDiff.comp h

/-- The multiples of a vector. -/
private def multiple (ξ : {ξ : S → ℝ // ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ ξ}) (c : Fin n → ℂ) :
    smoothMaps S n :=
  ⟨fun q => ξ.1 q • c, ξ.2.smul contMDiff_const⟩

variable [BorderedRiemannSurface S]

/-- A function whose derivative in a chart is zero has the derivative zero. -/
private theorem mvfderiv_eq_zero {w : S → Fin n → ℂ} {x p : S}
    (hp : p ∈ (extChartAt (𝓡∂ 2) x).source) (hw : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) w p)
    (h : fderivWithin ℝ (w ∘ param x) halfPlane (coord x p) = 0) : mvfderiv (𝓡∂ 2) w p = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := fderivWithin_comp_param (coord_mem hp) (by rwa [param_coord hp])
    (planeCoord (tangentCoordChange (𝓡∂ 2) p x p v))
  rw [h, param_coord hp, ContinuousLinearEquiv.symm_apply_apply] at h1
  refine Eq.trans (congrArg (curveDeriv (E := Fin n → ℂ) w p) ?_) h1.symm
  exact ((tangentCoordChange_comp ⟨⟨mem_extChartAt_source p, hp⟩, mem_extChartAt_source p⟩).trans
    (tangentCoordChange_self (mem_extChartAt_source p))).symm

/-- A linear map on functions that depends on the value and the derivative at a point, in
coordinates. -/
private theorem apply_eq {L : smoothMaps S n →ₗ[ℝ] (Fin n → ℂ)} {x p : S}
    (hp : p ∈ (extChartAt (𝓡∂ 2) x).source)
    (hL : ∀ w, w.1 p = 0 → mvfderiv (𝓡∂ 2) w.1 p = 0 → L w = 0)
    {i s t : {ξ : S → ℝ // ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ ξ}} (hi : i.1 = 1)
    (hst : ∀ᶠ q in 𝓝 p, (s.1 q, t.1 q) = coord x q) (w : smoothMaps S n)
    {D : ℝ × ℝ →L[ℝ] (Fin n → ℂ)} (hD : fderivWithin ℝ (w.1 ∘ param x) halfPlane (coord x p) = D) :
    L w = L (multiple i (w.1 p)) +
      ((L (multiple s (D (1, 0))) - s.1 p • L (multiple i (D (1, 0)))) +
        (L (multiple t (D (0, 1))) - t.1 p • L (multiple i (D (0, 1))))) := by
  have hq := coord_mem hp
  have h1 (c : Fin n → ℂ) (q : S) : i.1 q • c = c :=
    (congrArg (fun ξ : S → ℝ => ξ q • c) hi).trans (one_smul ℝ c)
  rw [← map_smul, ← map_smul, ← map_sub, ← map_sub, ← map_add, ← map_add, ← sub_eq_zero, ← map_sub]
  refine hL _ ?_ (mvfderiv_eq_zero hp (Subtype.property
    (p := fun w => ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ w) _ |>.mdifferentiable (by simp) p) ?_)
  · change w.1 p - (i.1 p • w.1 p + ((s.1 p • D (1, 0) - s.1 p • i.1 p • D (1, 0)) +
      (t.1 p • D (0, 1) - t.1 p • i.1 p • D (0, 1)))) = 0
    simp only [h1, sub_self, add_zero]
  · have h2 : ContinuousWithinAt (param x) halfPlane (coord x p) :=
      (continuousOn_param x _ hq).mono_of_mem_nhdsWithin (region_mem_nhdsWithin hq)
    rw [ContinuousWithinAt, param_coord hp] at h2
    have h3 : (fun q => (s.1 (param x q), t.1 (param x q))) =ᶠ[𝓝[halfPlane] (coord x p)] id := by
      filter_upwards [region_mem_nhdsWithin hq, h2.eventually hst] with q hq h
      rw [h, coord_param hq, id]
    have h4 := (hasFDerivWithinAt_id (𝕜 := ℝ) (coord x p) halfPlane).congr_of_eventuallyEq h3
      (h3.self_of_nhdsWithin (coord_mem_halfPlane x p))
    have h5 := (differentiableWithinAt_comp_param w.2 hq).hasFDerivWithinAt.sub
      ((hasFDerivWithinAt_const (w.1 p) _ _).add
        (((h4.fst.smul_const (D (1, 0))).sub (hasFDerivWithinAt_const (s.1 p • D (1, 0)) _ _)).add
        ((h4.snd.smul_const (D (0, 1))).sub (hasFDerivWithinAt_const (t.1 p • D (0, 1)) _ _))))
    have h6 (q : ℝ × ℝ) : w.1 (param x q) - (i.1 (param x q) • w.1 p +
        ((s.1 (param x q) • D (1, 0) - s.1 p • i.1 (param x q) • D (1, 0)) +
          (t.1 (param x q) • D (0, 1) - t.1 p • i.1 (param x q) • D (0, 1)))) =
        w.1 (param x q) - (w.1 p + ((s.1 (param x q) • D (1, 0) - s.1 p • D (1, 0)) +
          (t.1 (param x q) • D (0, 1) - t.1 p • D (0, 1)))) := by
      simp only [h1]
    refine ((h5.congr (fun q _ => h6 q) (h6 _)).fderivWithin
      (uniqueDiffOn_halfPlane _ (coord_mem_halfPlane x p))).trans ?_
    rw [hD]
    ext1 <;> ext1 <;> simp

variable {Θ : Type*} [TopologicalSpace Θ] {τ₀ : Θ}
  {G : Θ → (S → Fin n → ℂ) → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)}

/-- The values of a continuous family of forms on the coordinate field are continuous. -/
private theorem continuous_smul_apply_inward {χ : S → ℝ} {x : S} (hχ : Continuous χ)
    (hχx : tsupport χ ⊆ (extChartAt (𝓡∂ 2) x).source)
    {f : Θ → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)}
    (hf : Continuous fun q : Θ × TangentBundle (𝓡∂ 2) S => f q.1 q.2.1 q.2.2) :
    Continuous fun q : Θ × S => χ q.2 • f q.1 q.2 (inward x q.2) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq : q.2 ∈ (extChartAt (𝓡∂ 2) x).source
  · have h2 : ContinuousAt (fun r : Θ × S =>
        (r.1, (⟨r.2, inward x r.2⟩ : TangentBundle (𝓡∂ 2) S))) q :=
      continuousAt_fst.prodMk ((contMDiffAt_inward hq).continuousAt.comp continuousAt_snd)
    exact (hχ.continuousAt.comp continuousAt_snd).smul (hf.continuousAt.comp h2)
  · refine (continuousAt_const (y := 0)).congr ?_
    filter_upwards [continuousAt_snd.eventually
      (notMem_tsupport_iff_eventuallyEq.1 fun h => hq (hχx h))] with r hr
    rw [hr]
    exact (zero_smul ℝ _).symm

variable [CompactSpace S]
  (hadd : ∀ τ w w', ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ w →
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ w' → G τ (w + w') = G τ w + G τ w')
  (hsmul : ∀ τ (c : ℝ) w, ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ w → G τ (c • w) = c • G τ w)
  (hG : ∀ τ w p, ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ w → w p = 0 →
    mvfderiv (𝓡∂ 2) w p = 0 → G τ w p = 0)
  (hc : ∀ w, ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ w →
    Continuous fun q : Θ × TangentBundle (𝓡∂ 2) S => G q.1 w q.2.1 q.2.2)
  (h0 : ∀ w, ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ w → G τ₀ w = 0)
include hadd hsmul hG hc h0

/-- The coefficients of the operators in a chart. -/
private theorem exists_coefficients (x : S) :
    ∃ B : Fin 3 → Θ × S → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ),
      (∀ k, Continuous (B k) ∧ ∀ p, B k (τ₀, p) = 0) ∧
      ∀ τ (w : realFunctions S n) (f : antilinearForms S n), f.1 = G τ w.1 → ∀ p,
        component x f p = B 0 (τ, p) (bump x p • w.1 p) +
          (B 1 (τ, p) (gradient x w p (1, 0)) + B 2 (τ, p) (gradient x w p (0, 1))) := by
  -- a cut-off function and the coordinates
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ 2) (n := ⊤)
    (isOpen_extChartAt_source (I := 𝓡∂ 2) x).isClosed_compl (isClosed_tsupport (bump x))
      (disjoint_left.2 fun p hp hp' => hp ((bump x).tsupport_subset_extChartAt_source hp'))
  have hχx : tsupport χ ⊆ (extChartAt (𝓡∂ 2) x).source := fun p hp => by
    by_contra h
    exact notMem_tsupport_iff_eventuallyEq.2 (hχ0.filter_mono (nhds_le_nhdsSet h)) hp
  have hξ (ℓ : ℝ × ℝ →L[ℝ] ℝ) : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ fun p => χ p • ℓ (coord x p) :=
    contMDiff_of_tsupport fun p hp => χ.contMDiff.contMDiffAt.smul (contMDiffAt_comp_coord
      ℓ.contDiff.contDiffWithinAt (hχx (closure_mono (Function.support_smul_subset_left _ _) hp)))
  let i : {ξ : S → ℝ // ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ ξ} := ⟨1, contMDiff_const⟩
  let s : {ξ : S → ℝ // ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ ξ} := ⟨_, hξ (.fst ℝ ℝ ℝ)⟩
  let t : {ξ : S → ℝ // ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ ξ} := ⟨_, hξ (.snd ℝ ℝ ℝ)⟩
  let L (q : Θ × S) : smoothMaps S n →ₗ[ℝ] (Fin n → ℂ) :=
    { toFun := fun w => χ q.2 • G q.1 w.1 q.2 (inward x q.2)
      map_add' := fun w w' => by
        rw [Submodule.coe_add, hadd _ _ _ w.2 w'.2]
        exact smul_add _ _ _
      map_smul' := fun r w => by
        rw [Submodule.coe_smul, hsmul _ _ _ w.2]
        exact smul_comm (χ q.2) r _ }
  let B (ξ : {ξ : S → ℝ // ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ ξ}) (q : Θ × S) :
      (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun c => L q (multiple ξ c)
      map_add' := fun c c' => (congrArg (L q) (Subtype.ext (funext fun p =>
        smul_add (ξ.1 p) c c'))).trans (map_add (L q) _ _)
      map_smul' := fun r c => (congrArg (L q) (Subtype.ext (funext fun p =>
        smul_comm (ξ.1 p) r c))).trans (map_smul (L q) r _) }
  have hB (ξ) : Continuous (B ξ) := continuous_clm_apply.2 fun c =>
    continuous_smul_apply_inward (f := fun τ => G τ (multiple ξ c).1) χ.contMDiff.continuous hχx
      (hc _ (multiple ξ c).2)
  have hB0 (ξ p) : B ξ (τ₀, p) = 0 := ContinuousLinearMap.ext fun c =>
    (congrArg (fun f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) =>
      χ p • f p (inward x p)) (h0 _ (multiple ξ c).2)).trans (smul_zero _)
  refine ⟨![B i, fun q => B s q - s.1 q.2 • B i q, fun q => B t q - t.1 q.2 • B i q],
    fun k => ?_, fun τ w f hf p => ?_⟩
  · have h1 (ξ : {ξ : S → ℝ // ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ ξ}) :
        Continuous fun q : Θ × S => B ξ q - ξ.1 q.2 • B i q :=
      (hB ξ).sub ((ξ.2.continuous.comp continuous_snd).smul (hB i))
    have h2 (ξ : {ξ : S → ℝ // ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ ξ}) (p) :
        B ξ (τ₀, p) - ξ.1 p • B i (τ₀, p) = 0 := by
      rw [hB0, hB0]
      exact (congrArg (0 - ·) (smul_zero (A := (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) (ξ.1 p))).trans
        (sub_zero 0)
    fin_cases k
    exacts [⟨hB i, hB0 i⟩, ⟨h1 s, h2 s⟩, ⟨h1 t, h2 t⟩]
  · set D := fderivWithin ℝ (w.1 ∘ param x) halfPlane (coord x p) with hD
    have h1 (q) : gradient x w p q = bump x p • D q := rfl
    have h2 : component x f p = bump x p • G τ w.1 p (inward x p) := congrArg
      (fun f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) => bump x p • f p (inward x p)) hf
    by_cases hb : bump x p = 0
    · simp only [h1, h2, hb, zero_smul, map_zero, add_zero]
    have hχ : ∀ᶠ q in 𝓝 p, χ q = 1 := hχ1.filter_mono (nhds_le_nhdsSet (subset_tsupport _ hb))
    have h3 := apply_eq (L := L (τ, p)) ((bump x).tsupport_subset_extChartAt_source
      (subset_tsupport _ hb)) (fun w h h' => (congrArg
        (fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) => χ p • f (inward x p))
          (hG τ w.1 p w.2 h h')).trans (smul_zero _)) (i := i) (s := s) (t := t) rfl
      (hχ.mono fun q hq => by simp [s, t, hq]) ⟨w.1, w.2.1⟩ rfl
    have h4 : G τ w.1 p (inward x p) = B i (τ, p) (w.1 p) +
        ((B s (τ, p) (D (1, 0)) - s.1 p • B i (τ, p) (D (1, 0))) +
          (B t (τ, p) (D (0, 1)) - t.1 p • B i (τ, p) (D (0, 1)))) := by
      refine Eq.trans ?_ h3
      exact ((congrArg (· • G τ w.1 p (inward x p)) hχ.self_of_nhds).trans (one_smul ℝ _)).symm
    rw [h2, h4]
    simp only [h1, map_smul, smul_add]
    rfl

omit hadd hsmul hG hc h0 in
/-- The norm of a form in a chart. -/
private theorem norm_pull_component_le (x : Centre S)
    {B : Fin 3 → S → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)} (hB : Continuous (B 0)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hBδ : ∀ k p, ‖B k p‖ ≤ δ) {w : realFunctions S n} {f : antilinearForms S n}
    (hf : ∀ p, component x.1 f p = B 0 p (bump x.1 p • w.1 p) +
      (B 1 p (gradient x.1 w p (1, 0)) + B 2 p (gradient x.1 w p (0, 1)))) :
    ‖pull x.1 (component x.1 f)‖ ≤
      (‖pull (F := Fin n → ℂ) x.1‖ * δ + δ * 2) * ‖ofMap S n w‖ := by
  let c : C(S, Fin n → ℂ) := ⟨fun p => B 0 p (bump x.1 p • w.1 p),
    hB.clm_apply ((bump x.1).contMDiff.continuous.smul w.2.1.continuous)⟩
  have h1 : ‖c‖ ≤ δ * ‖ofMap S n w‖ := by
    refine (ContinuousMap.norm_le _ (mul_nonneg hδ (norm_nonneg _))).2 fun p =>
      (ContinuousLinearMap.le_of_opNorm_le _ (hBδ 0 p) _).trans (mul_le_mul_of_nonneg_left ?_ hδ)
    rw [norm_smul, Real.norm_of_nonneg (bump x.1).nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) (bump x.1).le_one).trans
      (((toMap w).norm_coe_le_norm p).trans (norm_inclusion_le (ofMap S n w)))
  have h2 (p : S) : ‖(component x.1 f - c) p‖ ≤ ‖((δ * 2) • gradient x.1 w) p‖ := by
    have h3 (k) {e : ℝ × ℝ} (he : ‖e‖ ≤ 1) :
        ‖B k p (gradient x.1 w p e)‖ ≤ δ * ‖gradient x.1 w p‖ :=
      (ContinuousLinearMap.le_of_opNorm_le _ (hBδ k p) _).trans (mul_le_mul_of_nonneg_left
        (((gradient x.1 w p).le_opNorm e).trans (mul_le_of_le_one_right (norm_nonneg _) he)) hδ)
    have h4 : (component x.1 f - c) p = _ := sub_eq_of_eq_add' (hf p)
    rw [h4]
    refine (norm_add_le _ _).trans ((add_le_add (h3 1 (by simp)) (h3 2 (by simp))).trans_eq ?_)
    rw [ContinuousMap.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  have h3 : ‖pull x.1 (component x.1 f - c)‖ ≤ δ * 2 * ‖ofMap S n w‖ := by
    refine (norm_pull_le_norm_pull x.1 h2).trans ?_
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_chartGradient_le x (ofMap S n w)) (by positivity)
  have h4 : pull x.1 (component x.1 f) = pull x.1 c + pull x.1 (component x.1 f - c) := by
    rw [← map_add, add_sub_cancel]
  rw [h4, add_mul, mul_assoc]
  exact (norm_add_le _ _).trans (add_le_add (((pull x.1).le_opNorm c).trans
    (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))) h3)

/-- **Small operators of order one.** -/
theorem eventually_norm_ofForm_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ in 𝓝 τ₀, ∀ (w : realFunctions S n) (f : antilinearForms S n), f.1 = G τ w.1 →
      ‖ofForm S n f‖ ≤ ε * ‖ofMap S n w‖ := by
  suffices h : ∀ x : Centre S, ∀ᶠ τ in 𝓝 τ₀, ∀ (w : realFunctions S n) (f : antilinearForms S n),
      f.1 = G τ w.1 → ‖pull x.1 (component x.1 f)‖ ≤ ε * ‖ofMap S n w‖ from
    (eventually_all.2 h).mono fun τ hτ w f hf =>
      norm_form_le (mul_nonneg hε.le (norm_nonneg _)) fun x => hτ x w f hf
  intro x
  obtain ⟨B, hB, hf⟩ := exists_coefficients hadd hsmul hG hc h0 x.1
  set N := ‖pull (F := Fin n → ℂ) x.1‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  have hδ : 0 < ε / (N + 2) := by positivity
  have h1 (k) := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := τ₀) (K := univ)
    (P := fun τ p => ‖B k (τ, p)‖ ≤ ε / (N + 2)) fun p _ => by
      have h := (hB k).1.norm.continuousAt (x := (τ₀, p))
      rw [ContinuousAt, (hB k).2, norm_zero] at h
      exact h.eventually (ge_mem_nhds hδ)
  filter_upwards [eventually_all.2 h1] with τ hτ w f hfw
  refine (norm_pull_component_le x (B := fun k p => B k (τ, p))
    ((hB 0).1.comp (Continuous.prodMk_right τ)) hδ.le (fun k p => hτ k p trivial)
      (hf τ w f hfw)).trans_eq (congrArg (· * _) ?_)
  rw [← hN]
  field_simp

end BareCurves
