import Canon.CobordismProgram.Wall.Proofs.Collar.Germ
import Canon.CobordismProgram.Wall.Proofs.Relative.Hyperplane

/-!
# Along a collar the Hessian splits off the direction of the collar

In a frame chart at a point of the wall of a collared family the last time is that of the sheared
point, which does not move to first order along the collar, plus the square of the first position.
So at a critical point the Hessian has the last vector orthogonal to the first ones, with the
positive value twice the square of its first position, and the times do not change along it.

## Main results

* `CobordismProgram.Collar.hasWallSplit_collarSub`.
-/

open CategoryTheory Opposite Set Filter Canon Canon.Bordism
open CobordismGeneral (labelType criticalData frameMap frameMap_apply IsFrameChart)
open CobordismGeneral.Generation (Coord family)
open scoped ContDiff Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Collar

open CobordismLow CobordismLow.Opens

/-- The second derivative of a composite at a critical point of the outer map plus a square
vanishing there. -/
theorem fderiv_fderiv_comp_add_sq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {τ : F → ℝ} {ψ : E → F} {ℓ : E → ℝ} {x : E}
    (hτ : ContDiffAt ℝ 2 τ (ψ x)) (hψ : ContDiffAt ℝ 2 ψ x) (hℓ : ContDiffAt ℝ 2 ℓ x)
    (hd : fderiv ℝ τ (ψ x) = 0) (hℓ₀ : ℓ x = 0) (v w : E) :
    fderiv ℝ (fderiv ℝ fun e ↦ τ (ψ e) + ℓ e * ℓ e) x v w =
      fderiv ℝ (fderiv ℝ τ) (ψ x) (fderiv ℝ ψ x v) (fderiv ℝ ψ x w) +
        2 * (fderiv ℝ ℓ x v * fderiv ℝ ℓ x w) := by
  have hev : fderiv ℝ (fun e ↦ τ (ψ e) + ℓ e * ℓ e) =ᶠ[𝓝 x]
      fun e ↦ (fderiv ℝ τ (ψ e)).comp (fderiv ℝ ψ e) +
        (ℓ e • fderiv ℝ ℓ e + ℓ e • fderiv ℝ ℓ e) := by
    filter_upwards [hψ.eventually (by simp), hℓ.eventually (by simp),
      hψ.continuousAt.eventually (hτ.eventually (by simp))] with e h₁ h₂ h₃
    exact ((h₃.differentiableAt (by norm_num)).hasFDerivAt.comp e
      (h₁.differentiableAt (by norm_num)).hasFDerivAt |>.add
        ((h₂.differentiableAt (by norm_num)).hasFDerivAt.mul
          (h₂.differentiableAt (by norm_num)).hasFDerivAt)).fderiv
  have h₁ := (((hτ.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt).comp
    x (hψ.differentiableAt (by norm_num)).hasFDerivAt
  have h₂ := ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h₃ := (hℓ.differentiableAt (by norm_num)).hasFDerivAt.smul
    ((hℓ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  refine (DFunLike.congr_fun (DFunLike.congr_fun
    (hev.fderiv_eq.trans ((h₁.clm_comp h₂).add (h₃.add h₃)).fderiv) v) w).trans ?_
  simp [hd, hℓ₀]
  ring

variable {n : ℕ}

/-- **Along a collar the Hessian splits off the last vector.** -/
theorem hasWallSplit_collarSub (n : ℕ) : Relative.HasWallSplit (collarSub n) := by
  intro d L z hz p h0 c hc hcrit
  have hprod := HasCollar.product hz
  have hframe := HasCollar.frame_normal hz
  have htan := HasCollar.frame_tangent hz p h0
  obtain ⟨c₀, hc₀, hnorm⟩ := hframe p h0
  let σ : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _ := z
  have hM : IsBordismFamily σ.family.intervals σ.family.total := σ.family.isBordismFamily_total
  obtain ⟨N₀, hchart⟩ := hM.exists_chart_le
  obtain ⟨hN, hfam⟩ := hchart (N₀ + 1) N₀.le_succ
  set N := N₀ + 1
  let P : Bordism.Ambient (n + 1) →L[ℝ] (Fin N → ℝ) × Coord (n + 1) := projLinear (n + 1) N
  let q : ((Fin N → ℝ) × Coord (n + 1)) × Canon.TopologicalSimplex L.unop.len := (P p.1.1, p.1.2)
  have hq : inclPoint N q = p.1 := inclPoint_projLinear (hN p.1 p.2)
  have hqS : q ∈ inclPoint N ⁻¹' σ.family.total := by rw [mem_preimage, hq]; exact p.2
  let T := Submodule.span ℝ
    (tangentConeAt ℝ {e | (e, q.2) ∈ inclPoint N ⁻¹' σ.family.total} q.1)
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
  let π : (Fin N → ℝ) × Coord (n + 1) →L[ℝ] T := π₀.toContinuousLinearMap
  have hπ : ∀ y : T, π y = y := fun y ↦ DFunLike.congr_fun hπ₀ y
  obtain ⟨O, W, sec, hO, hW, hqW, hsec, -, huniq⟩ := hfam.exists_graph (p := q) hqS rfl π hπ
  obtain ⟨hy, -⟩ := huniq q hqW hqS
  let τ : T → ℝ := fun y ↦ (sec (y, q.2)).2 (Fin.last n)
  have hτ : ContDiffAt ℝ 2 τ (π q.1) :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).comp
      (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Coord (n + 1)))).contDiff.contDiffAt.comp _
        (hsec.1 _ hy)).of_le (WithTop.coe_le_coe.2 le_top)
  -- the chart and the sheared chart in the coordinates
  let F : Coord (n + 1) → (Fin N → ℝ) × Coord (n + 1) := fun ξ ↦ P (c ξ)
  let ℓ : Coord (n + 1) → ℝ := fun ξ ↦ (c ξ).1 0
  let G : Coord (n + 1) → (Fin N → ℝ) × Coord (n + 1) := fun ξ ↦
    F ξ - (ℓ ξ • ((Pi.single 0 1, 0) : (Fin N → ℝ) × Coord (n + 1)) +
      (ℓ ξ * ℓ ξ) • (0, Pi.single (Fin.last n) 1))
  have hG : ∀ ξ, G ξ = P (collarShear n (c ξ)) := fun ξ ↦ by
    refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_)
    · rcases eq_or_ne j 0 with rfl | hj
      · simp [G, F, P, ℓ, projLinear, collarShear]
      · simp [G, F, P, ℓ, projLinear, collarShear, hj]
    · rcases eq_or_ne i (Fin.last n) with rfl | hi
      · simp [G, F, P, ℓ, projLinear, collarShear]
        ring
      · simp [G, F, P, ℓ, projLinear, collarShear, hi]
  have hF : ContDiffAt ℝ 2 F 0 := (hc.contDiffAt_projLinear N).of_le (WithTop.coe_le_coe.2 le_top)
  have hℓ : ContDiffAt ℝ 2 ℓ 0 := (hc.contDiffAt_fst 0).of_le (WithTop.coe_le_coe.2 le_top)
  have hG' : ContDiffAt ℝ 2 G 0 :=
    hF.sub ((hℓ.smul contDiffAt_const).add ((hℓ.mul hℓ).smul contDiffAt_const))
  have hℓ₀ : ℓ 0 = 0 := by simp [ℓ, hc.apply_zero, h0]
  have hG₀ : G 0 = q.1 := by simp [G, F, hℓ₀, hc.apply_zero, q]
  have hF₀ : F 0 = q.1 := by simp [F, hc.apply_zero, q]
  have hdℓ : ∀ w, fderiv ℝ ℓ 0 w = w (Fin.last n) * c₀ := fun w ↦ by
    rw [hc.fderiv_fst, Fin.sum_univ_castSucc]
    simp [htan, hnorm]
  have hshear : Tendsto (fun ξ ↦ ((collarShear n (c ξ), p.1.2) : Point (n + 1) L.unop.len)) (𝓝 0)
      (𝓝 p.1) := by
    have := hc.continuousAt.prodMk (continuousAt_const (y := p.1.2))
    rw [ContinuousAt, hc.apply_zero] at this
    exact ((tendsto_collarShear n h0).comp this :)
  have hgraph : ∀ H : Coord (n + 1) → Bordism.Ambient (n + 1),
      Tendsto (fun ξ ↦ ((H ξ, p.1.2) : Point (n + 1) L.unop.len)) (𝓝 0) (𝓝 p.1) →
      (∀ᶠ ξ in 𝓝 0, (H ξ, p.1.2) ∈ σ.family.total) →
        ∀ᶠ ξ in 𝓝 0, (H ξ).2 (Fin.last n) = τ (π (P (H ξ))) := fun H hH hmem ↦ by
    have hnear : Tendsto (fun ξ ↦ (P (H ξ), p.1.2)) (𝓝 0) (𝓝 q) :=
      ((((P.continuous.comp continuous_fst).prodMk continuous_snd).tendsto p.1).comp hH :)
    filter_upwards [hnear.eventually (hW.mem_nhds hqW), hmem] with ξ hξW hξ
    have hincl : inclPoint N (P (H ξ), p.1.2) = (H ξ, p.1.2) :=
      inclPoint_projLinear (p := ((H ξ, p.1.2) : Point (n + 1) L.unop.len)) (hN _ hξ)
    have h := (huniq _ hξW (by rw [mem_preimage, hincl]; exact hξ)).2
    exact (congrFun (congrArg Prod.snd h) (Fin.last n)).symm
  have hc' : Tendsto (fun ξ ↦ ((c ξ, p.1.2) : Point (n + 1) L.unop.len)) (𝓝 0) (𝓝 p.1) := by
    have := hc.continuousAt.prodMk (continuousAt_const (y := p.1.2))
    rwa [ContinuousAt, hc.apply_zero] at this
  -- the graph is critical over the centre
  have hdτ : fderiv ℝ τ (π q.1) = 0 := by
    let u : Fin (n + 1) → T := fun i ↦ π (P ((value σ p).1 i))
    have hu : LinearIndependent ℝ u := by
      refine LinearIndependent.of_comp ((inclLinear (n + 1) N).toLinearMap.comp T.subtype) ?_
      convert ((σ.str : TangentField (labelType (n + 1)) σ.family.total).isAdmissible p).1
      funext i
      have hi := ((σ.str : TangentField (labelType (n + 1)) σ.family.total).isAdmissible p).2 i
      rw [← hq, verticalTangent_inclPoint hN] at hi
      obtain ⟨e, he, hev⟩ := hi
      have hPe : P ((value σ p).1 i) = e := by
        rw [← hev]
        exact projLinear_inclLinear e
      show inclLinear (n + 1) N (π (P ((value σ p).1 i)) : (Fin N → ℝ) × Coord (n + 1)) = _
      rw [hPe, show π e = ⟨e, he⟩ from hπ ⟨e, he⟩]
      exact hev
    refine ContinuousLinearMap.ext fun y ↦ ?_
    obtain ⟨w, rfl⟩ := (CobordismGeneral.bijective_frameMap_of_finrank
      (hfam.finrank_span_tangentConeAt hqS) hu).2 y
    have hτ' : HasFDerivAt τ (fderiv ℝ τ (π q.1)) (π (F 0)) := by
      rw [hF₀]
      exact (hτ.differentiableAt (by norm_num)).hasFDerivAt
    have hd := hτ'.comp (0 : Coord (n + 1))
      (π.hasFDerivAt.comp (0 : Coord (n + 1)) (hc.hasFDerivAt_projLinear N))
    have he := (hgraph c hc' hc.eventually_mem).mono fun ξ hξ ↦ hξ.symm
    have h := DFunLike.congr_fun ((Filter.EventuallyEq.fderiv_eq he).symm.trans hd.fderiv) w
    simp only [hcrit, ContinuousLinearMap.comp_apply] at h
    simpa [u, frameMap_apply, map_sum, map_smul, P] using h.symm
  -- the last time is that of the sheared point plus the square of the first position
  have hdecomp : (fun ξ ↦ (c ξ).2 (Fin.last n)) =ᶠ[𝓝 0]
      fun ξ ↦ τ (π (G ξ)) + ℓ ξ * ℓ ξ := by
    have hmem : ∀ᶠ ξ in 𝓝 0, (collarShear n (c ξ), p.1.2) ∈ σ.family.total := by
      filter_upwards [hc'.eventually (hprod p h0), hc.eventually_mem] with ξ hξ hmem
      exact hξ.1 hmem
    filter_upwards [hgraph _ hshear hmem] with ξ hξ
    rw [hG, ← hξ]
    simp [collarShear, ℓ]
    ring
  have hψe : fderiv ℝ (fun ξ ↦ π (G ξ)) 0 (Pi.single (Fin.last n) 1) = 0 := by
    have hd := π.hasFDerivAt.comp (0 : Coord (n + 1)) ((hc.hasFDerivAt_projLinear N).sub
      (((hℓ.differentiableAt (by norm_num)).hasFDerivAt.smul_const
        ((Pi.single 0 1, 0) : (Fin N → ℝ) × Coord (n + 1))).add
        (((hℓ.differentiableAt (by norm_num)).hasFDerivAt.mul
          (hℓ.differentiableAt (by norm_num)).hasFDerivAt).smul_const
            ((0, Pi.single (Fin.last n) 1) : (Fin N → ℝ) × Coord (n + 1)))))
    rw [show fderiv ℝ (fun ξ ↦ π (G ξ)) 0 = _ from hd.fderiv, ContinuousLinearMap.comp_apply]
    refine (congrArg π (Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_))).trans (map_zero π)
    · rcases eq_or_ne j 0 with rfl | hj
      · simp [frameMap_apply, hdℓ, hℓ₀, hnorm, projLinear, Pi.single_apply, ite_smul]
      · simp [frameMap_apply, hdℓ, hℓ₀, hnorm, projLinear, Pi.single_apply, ite_smul, hj]
    · simp [frameMap_apply, hdℓ, hℓ₀, hnorm, projLinear, Pi.single_apply, ite_smul]
  have hψ₀ : π (G 0) = π q.1 := congrArg π hG₀
  have hH : ∀ v w, (criticalData c (value σ p).2).hessian v w =
      fderiv ℝ (fderiv ℝ τ) (π (G 0)) (fderiv ℝ (fun ξ ↦ π (G ξ)) 0 v)
        (fderiv ℝ (fun ξ ↦ π (G ξ)) 0 w) + 2 * (fderiv ℝ ℓ 0 v * fderiv ℝ ℓ 0 w) := fun v w ↦ by
    rw [CobordismGeneral.criticalData_eq_ofJet hc.contDiffAt_snd]
    show fderiv ℝ (fderiv ℝ fun ξ ↦ (c ξ).2 (Fin.last n)) 0 v w = _
    rw [hdecomp.fderiv.fderiv_eq]
    exact fderiv_fderiv_comp_add_sq (τ := τ) (ψ := fun ξ ↦ π (G ξ)) (by rwa [hψ₀])
      (π.contDiff.contDiffAt.comp 0 hG') hℓ (by rwa [hψ₀]) hℓ₀ v w
  refine ⟨fun w hw ↦ ?_, ?_, ?_⟩
  · refine (hH _ _).trans ?_
    simp [hψe, hdℓ, hw]
  · refine lt_of_lt_of_eq ?_ (hH _ _).symm
    simp [hψe, hdℓ, hc₀]
  · show fderiv ℝ (fun ξ ↦ (c ξ).2) 0 _ = 0
    rw [hc.fderiv_snd, Finset.sum_eq_single (Fin.last n) (fun i _ hi ↦ by simp [hi])
      fun h ↦ absurd (Finset.mem_univ _) h, hnorm]
    simp

end CobordismProgram.Collar
