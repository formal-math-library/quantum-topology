/-
Lemmas only: tangent vectors in the flat coordinates at a node.
-/
import Canon.Lemmas.BareCurves.Nodes
import Canon.Lemmas.Manifold.OutwardHalfSpace

/-!
# Tangent vectors in flat coordinates

In the flat coordinates at a node the tangent vectors of the threefold are real, and the tangent
vectors of the nodal curve lie in the plane of the first two axes.

## Main results

* `BareCurves.IsFlatChart.im_mfderiv_eq_zero`: the tangent vectors of the threefold.
* `BareCurves.Band.mfderiv_two_ne_zero`, `BareCurves.Hole.mfderiv_two_ne_zero`: a vector that is
  independent of the curve has a third coordinate.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]

section Chart

variable {M : Type} [TopologicalSpace M] [ChartedSpace R3 M]
  {J₀ : ℝ → EndoField E X} {i : M → X} {φ : ℝ → X → Fin 3 → ℂ} {U : Set (ℝ × X)}
  (h : IsFlatChart J₀ i φ U)
include h

omit [TopologicalSpace M] [ChartedSpace R3 M] in
/-- The coordinates of a flat chart are differentiable. -/
theorem IsFlatChart.mdifferentiableAt {q : ℝ × X} (hq : q ∈ U) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ q.1) q.2 :=
  ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hq)).comp (f := Prod.mk q.1) q.2
    (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)

/-- The tangent vectors of the threefold are real in flat coordinates. -/
theorem IsFlatChart.im_mfderiv_eq_zero {r : ℝ} {m : M} (hm : (r, i m) ∈ U)
    (hi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E) i m) (v : R3) (k : Fin 3) :
    ((show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ r) (i m)
      (mfderiv (𝓡 3) 𝓘(ℝ, E) i m v)) k).im = 0 := by
  let A : (Fin 3 → ℂ) →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.proj k)
  have h1 : (A ∘ φ r) ∘ i =ᶠ[𝓝 m] 0 := by
    have h2 : ContinuousAt (fun m' => (r, i m')) m := continuousAt_const.prodMk hi.continuousAt
    filter_upwards [h2.eventually (h.isOpen.mem_nhds hm)] with m' hm'
    exact (h.mem_range_iff _ hm').1 ⟨m', rfl⟩ k
  have h2 := h.mdifferentiableAt hm
  have h3 := mfderiv_comp m (I'' := 𝓘(ℝ, ℝ)) (A.mdifferentiableAt.comp (i m) h2) hi
  have h4 := DFunLike.congr_fun (h3.symm.trans (h1.mfderiv_eq.trans mfderiv_const)) v
  have h5 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (A ∘ φ r) (i m) =
      A.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ r) (i m)) :=
    (A.hasMFDerivAt.comp (i m) h2.hasMFDerivAt).mfderiv
  exact (DFunLike.congr_fun h5 _).symm.trans h4

end Chart

/-- The tangent of the boundary in a half disc. -/
theorem IsEdgeDisc.exists_smul_eq {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {ρ : ℝ} {α : ℂ → S}
    (hα : IsEdgeDisc ρ α) {a : ℂ} (ha : a ∈ halfDisc ρ) (ha0 : a.im = 0) {u : S → X}
    (hu : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) u (α a))
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : X → G}
    (hφ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, G) φ (u (α a))) {v : G}
    (h : ∀ᶠ s : ℝ in 𝓝 a.re, φ (u (α s)) = s • v) :
    ∃ c : ℝ, c • (show E →L[ℝ] G from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) φ (u (α a)))
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u (α a) (EuclideanSpace.single 1 (1 : ℝ))) = v := by
  obtain ⟨a, rfl⟩ : ∃ s : ℝ, (s : ℂ) = a := ⟨a.re, Complex.ext rfl ha0.symm⟩
  let γ (s : ℝ) : S := α s
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ a := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (ball 0 ρ) :=
      hα.contMDiffOn.comp Complex.ofRealCLM.contMDiff.contMDiffOn fun s hs =>
        ⟨(Complex.ofReal_im s).ge, by simpa using hs⟩
    exact (h1.contMDiffAt (isOpen_ball.mem_nhds (by simpa using ha.2))).mdifferentiableAt (by simp)
  let T : EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ a (1 : ℝ)
  have hT : T = T 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    have h1 : T 0 = 0 := Manifold.mfderiv_apply_zero_eq_zero hγ BoundarylessManifold.isInteriorPoint
      ((hα.mem_boundary_iff a ha).2 rfl) (1 : ℝ)
    ext k
    fin_cases k <;> simp [h1]
  have h1 := mfderiv_comp (f := γ) (g := φ ∘ u) a (hφ.comp (α a) hu) hγ
  have h2 := mfderiv_comp (α a) hφ hu
  let D : E →L[ℝ] G := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) φ (u (α a))
  let D' : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u (α a)
  have h3 : D (D' T) = v := by
    have h4 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, G) (fun s : ℝ => s • v) a
        ((1 : ℝ →L[ℝ] ℝ).smulRight v) :=
      ((hasFDerivAt_id (𝕜 := ℝ) a).smul_const v).hasMFDerivAt
    have h5 : (φ ∘ u) ∘ γ =ᶠ[𝓝 a] fun s => s • v := h
    have h5 := DFunLike.congr_fun (h1.symm.trans (h5.mfderiv_eq.trans h4.mfderiv)) (1 : ℝ)
    exact (DFunLike.congr_fun h2 T).symm.trans (h5.trans (one_smul ℝ v))
  refine ⟨T 1, ?_⟩
  rw [← h3]
  nth_rw 2 [hT]
  rw [map_smul, map_smul]
  rfl

section Node

variable {M : Type} [TopologicalSpace M] [ChartedSpace R3 M]
  {J₀ : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ} {u : BareMap (range i)}

/-- In the flat coordinates at a node, the two parts of the boundary have the directions of the
first two axes, so a vector that is independent of them has a third coordinate. -/
theorem Band.mfderiv_two_ne_zero (B : Band J₀ i t₀ u) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
    {m : M} (hi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E) i m) (hm : i m = u.toFun (B.left 0)) {v : R3}
    (h : LinearIndependent ℝ ![
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (B.left 0) (EuclideanSpace.single 1 (1 : ℝ))),
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (B.right 0) (EuclideanSpace.single 1 (1 : ℝ))),
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m v)]) :
    (0, i m) ∈ B.region ∧ B.chart 0 (i m) = 0 ∧
      (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (B.chart 0) (i m)
        (mfderiv (𝓡 3) 𝓘(ℝ, E) i m v)) 2 ≠ 0 := by
  have h0 : (0 : ℂ) ∈ halfDisc B.radius := ⟨le_rfl, norm_zero.trans_lt B.radius_pos⟩
  have hρ : (0 : ℝ) ∈ ball 0 (B.radius ^ 2) := mem_ball_self (pow_pos B.radius_pos 2)
  have hs : ∀ᶠ s : ℝ in 𝓝 0, (s : ℂ) ∈ halfDisc B.radius := by
    filter_upwards [ball_mem_nhds (0 : ℝ) B.radius_pos] with s hs
    exact ⟨(Complex.ofReal_im s).ge, by simpa using hs⟩
  have hl (a : ℂ) (ha : a ∈ halfDisc B.radius) := B.path_left 0 hρ a ha
    (by simpa using mul_nonneg B.radius_pos.le (norm_nonneg a))
  have hr (a : ℂ) (ha : a ∈ halfDisc B.radius) := B.path_right 0 hρ a ha
    (by simpa using mul_nonneg B.radius_pos.le (norm_nonneg a))
  simp only [B.path_zero, Complex.ofReal_zero, neg_zero, zero_div] at hl hr
  have hm' : i m = u.toFun (B.right 0) :=
    hm.trans (B.isFlatChart.injOn 0 (hl 0 h0).1 (hr 0 h0).1 ((hl 0 h0).2.trans (hr 0 h0).2.symm))
  have hmU : (0, i m) ∈ B.region := hm ▸ (hl 0 h0).1
  let D (x : X) : E →L[ℝ] (Fin 3 → ℂ) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (B.chart 0) x
  obtain ⟨c, hc⟩ := B.isEdgeDisc_left.exists_smul_eq h0 rfl (v := ![(1 : ℂ), 0, 0])
    (hu.mdifferentiableAt (by simp)) (B.isFlatChart.mdifferentiableAt (hl 0 h0).1)
    (hs.mono fun s hs => by rw [(hl s hs).2]; simp)
  obtain ⟨d, hd⟩ := B.isEdgeDisc_right.exists_smul_eq h0 rfl (v := ![(0 : ℂ), 1, 0])
    (hu.mdifferentiableAt (by simp)) (B.isFlatChart.mdifferentiableAt (hr 0 h0).1)
    (hs.mono fun s hs => by rw [(hr s hs).2]; simp)
  refine ⟨hmU, ?_, fun h2 => ?_⟩
  · rw [hm, (hl 0 h0).2]
    simp
  let a₁ : E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (B.left 0) (EuclideanSpace.single 1 (1 : ℝ))
  let a₂ : E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (B.right 0) (EuclideanSpace.single 1 (1 : ℝ))
  let y : E := mfderiv (𝓡 3) 𝓘(ℝ, E) i m v
  replace hc : c • D (i m) a₁ = ![1, 0, 0] := (congrArg (fun x => c • D x a₁) hm).trans hc
  replace hd : d • D (i m) a₂ = ![0, 1, 0] := (congrArg (fun x => d • D x a₂) hm').trans hd
  have him (k : Fin 3) : (D (i m) y k).im = 0 := B.isFlatChart.im_mfderiv_eq_zero hmU hi v k
  have h3 : D (i m) (((D (i m) y 0).re * c) • a₁ + ((D (i m) y 1).re * d) • a₂ - y) = 0 := by
    rw [map_sub, map_add, map_smul, map_smul, mul_smul, mul_smul, hc, hd, sub_eq_zero]
    ext k
    fin_cases k
    · exact Complex.ext (by simp) (by simpa using (him 0).symm)
    · exact Complex.ext (by simp) (by simpa using (him 1).symm)
    · exact (by simp : _ = (0 : ℂ)).trans h2.symm
  have h4 := (injective_iff_map_eq_zero _).1 (B.isFlatChart.injective_mfderiv _ hmU) _ h3
  have h5 := Fintype.linearIndependent_iff.1 h ![(D (i m) y 0).re * c, (D (i m) y 1).re * d, -1]
    (by
      rw [Fin.sum_univ_three]
      refine Eq.trans ?_ h4
      rw [sub_eq_add_neg, ← neg_one_smul ℝ y]
      rfl) 2
  simp at h5

omit [TopologicalSpace M] [ChartedSpace R3 M] in
/-- The tangent vectors of the curve at a hole in flat coordinates. -/
theorem Hole.mfderiv_chart_disc (B : Hole J₀ i t₀ u)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun) {a : ℂ} (ha : a ∈ ball 0 B.radius) (z : ℂ) :
    (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (B.chart 0) (u.toFun (B.disc a))
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (B.disc a) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) B.disc a z))) =
        ![z, -Complex.I * z, 0] := by
  have hd (a : ℂ) (ha : a ∈ ball 0 B.radius) := B.path_disc 0
    (mem_ball_self (pow_pos B.radius_pos 2)) a ha
    (by simpa using mul_nonneg B.radius_pos.le (norm_nonneg a))
  simp only [B.path_zero, Complex.ofReal_zero, zero_div, add_zero, sub_zero] at hd
  let L : ℂ →L[ℝ] (Fin 3 → ℂ) := (ContinuousLinearMap.toSpanSingleton ℂ
    ![(1 : ℂ), -Complex.I, 0]).restrictScalars ℝ
  have hL (z : ℂ) : L z = ![z, -Complex.I * z, 0] := by
    ext k
    fin_cases k <;> simp [L, mul_comm]
  have h1 := (B.isFlatChart.mdifferentiableAt (hd a ha).1)
  have h2 := mfderiv_comp (B.disc a) h1 (hu.mdifferentiableAt (by simp))
  have h3 := mfderiv_comp (f := B.disc) (g := B.chart 0 ∘ u.toFun) a
    (MDifferentiableAt.comp (B.disc a) h1 (hu.mdifferentiableAt (by simp)))
    ((B.contMDiffOn_disc.contMDiffAt (isOpen_ball.mem_nhds ha)).mdifferentiableAt (by simp))
  have h4 : (B.chart 0 ∘ u.toFun) ∘ B.disc =ᶠ[𝓝 a] L := by
    filter_upwards [isOpen_ball.mem_nhds ha] with a ha
    exact (hd a ha).2.trans (hL a).symm
  exact (DFunLike.congr_fun h2 _).symm.trans
    ((DFunLike.congr_fun (h3.symm.trans (h4.mfderiv_eq.trans L.mfderiv_eq)) z).trans (hL z))

/-- In the flat coordinates at a node, the disc lies in the plane of the first two axes, so a vector
that is independent of its tangents has a third coordinate. -/
theorem Hole.mfderiv_two_ne_zero (B : Hole J₀ i t₀ u) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
    {m : M} (hi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E) i m)
    (hi' : Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) i m)) (hm : i m = u.toFun (B.disc 0))
    {α β v : R3} (hαβ : (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (B.disc 0)
        (EuclideanSpace.single 1 (1 : ℝ))) = (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m α) +
      (show E from J₀ t₀ (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m β)))
    (h : LinearIndependent ℝ ![α, β, v]) :
    (0, i m) ∈ B.region ∧ B.chart 0 (i m) = 0 ∧
      (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (B.chart 0) (i m)
        (mfderiv (𝓡 3) 𝓘(ℝ, E) i m v)) 2 ≠ 0 := by
  have h0 : (0 : ℂ) ∈ ball 0 B.radius := mem_ball_self B.radius_pos
  have hρ : (0 : ℝ) ∈ ball 0 (B.radius ^ 2) := mem_ball_self (pow_pos B.radius_pos 2)
  have hd (a : ℂ) (ha : a ∈ ball 0 B.radius) := B.path_disc 0 hρ a ha
    (by simpa using mul_nonneg B.radius_pos.le (norm_nonneg a))
  simp only [B.path_zero, Complex.ofReal_zero, zero_div, add_zero, sub_zero] at hd
  have hmU : (0, i m) ∈ B.region := hm ▸ (hd 0 h0).1
  let D (x : X) : E →L[ℝ] (Fin 3 → ℂ) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (B.chart 0) x
  -- the differential of the disc in flat coordinates
  let δ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) B.disc 0
  let D' : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (B.disc 0)
  have h1 (z : ℂ) : D (i m) (D' (δ z)) = ![z, -Complex.I * z, 0] :=
    (congrArg (fun x => D x (D' (δ z))) hm).trans (B.mfderiv_chart_disc hu h0 z)
  have h2 : Function.Injective δ := (injective_iff_map_eq_zero δ).2 fun z hz => by
    have h3 := congrFun ((h1 z).symm.trans (by rw [hz, map_zero, map_zero])) 0
    exact h3
  obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (δ : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) (by simp)).1 h2 (EuclideanSpace.single 1 (1 : ℝ))
  replace hz : δ z = EuclideanSpace.single 1 (1 : ℝ) := hz
  have hz0 : Complex.normSq z ≠ 0 := fun h => by
    rw [Complex.normSq_eq_zero.1 h, map_zero] at hz
    simpa using congrArg (· 1) hz
  let I : R3 →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) i m
  have him (x : R3) (k : Fin 3) : (D (i m) (I x) k).im = 0 :=
    B.isFlatChart.im_mfderiv_eq_zero hmU hi x k
  have h3 : D (i m) (I α) + Complex.I • D (i m) (I β) = ![z, -Complex.I * z, 0] := by
    let Jm : E →L[ℝ] E := J₀ t₀ (i m)
    have h4 : D (i m) (Jm (I β)) = Complex.I • D (i m) (I β) := by
      have h5 := B.isFlatChart.mfderiv_structure _ hmU (I β)
      simp only [B.time_zero] at h5
      exact h5
    rw [← h4, ← map_add, ← h1, hz]
    exact congrArg (D (i m)) hαβ.symm
  have h4 (k : Fin 3) : (D (i m) (I α) k).re = (![z, -Complex.I * z, 0] k).re ∧
      (D (i m) (I β) k).re = (![z, -Complex.I * z, 0] k).im := by
    have h5 := him α k
    have h6 := him β k
    rw [← h3]
    simp [h5, h6]
  refine ⟨hmU, by rw [hm, (hd 0 h0).2]; simp, fun h7 => ?_⟩
  let x := (D (i m) (I v) 0).re
  let y := (D (i m) (I v) 1).re
  let p := (x * z.re + y * z.im) / Complex.normSq z
  let q := (x * z.im - y * z.re) / Complex.normSq z
  have hx : p * z.re + q * z.im = x := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hz0, Complex.normSq_apply]
    ring
  have hy : p * z.im + q * -z.re = y := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hz0, Complex.normSq_apply]
    ring
  have h8 : D (i m) (I (p • α + q • β - v)) = 0 := by
    ext k
    rw [map_sub, map_add, map_smul, map_smul, map_sub, map_add, map_smul, map_smul]
    refine Complex.ext ?_ (by simp [him])
    have h9 : (p • D (i m) (I α) + q • D (i m) (I β) - D (i m) (I v)) k =
      p • D (i m) (I α) k + q • D (i m) (I β) k - D (i m) (I v) k := rfl
    rw [h9, Complex.sub_re, Complex.add_re, Complex.smul_re, Complex.smul_re, (h4 k).1, (h4 k).2]
    fin_cases k
    · exact sub_eq_zero.2 hx
    · refine sub_eq_zero.2 (Eq.trans ?_ hy)
      simp
    · refine sub_eq_zero.2 (Eq.trans ?_ (congrArg Complex.re h7).symm)
      simp
  have h9 := (injective_iff_map_eq_zero _).1 hi' _
    ((injective_iff_map_eq_zero _).1 (B.isFlatChart.injective_mfderiv _ hmU) _ h8)
  have h10 := Fintype.linearIndependent_iff.1 h ![p, q, -1] (by
    rw [Fin.sum_univ_three]
    refine Eq.trans ?_ h9
    rw [sub_eq_add_neg, ← neg_one_smul ℝ v]
    rfl) 2
  simp at h10

end Node

end BareCurves
